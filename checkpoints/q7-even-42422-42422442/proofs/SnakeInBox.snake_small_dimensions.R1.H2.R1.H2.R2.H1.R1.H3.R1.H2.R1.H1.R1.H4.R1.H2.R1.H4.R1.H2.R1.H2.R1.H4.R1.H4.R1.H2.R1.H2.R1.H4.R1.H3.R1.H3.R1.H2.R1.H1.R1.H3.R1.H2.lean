import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s40701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 891789696731316236) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1008922877850550356) (lf 1108015258624950320) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 819750798149206062) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1130537656821645332) (lf 1925283) (lf 1925283))) (node (node (lf 11342520455) (lf 3178821) (lf 9076861011850404134926) (lf 11342520455)) (node (lf 90673421238059478307602444) (lf 7822284264148849655836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 138001997414448) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 747680004737122326) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 9298023791147809767454) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364884) (lf 9298167931624653324364) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584194641) (lf 1130533264412213352) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478164980977407000588) (lf 1135001675037114412) (lf 972867685371740196) (lf 10478164980977407000588)) (node (lf 1007659) (lf 9298077839840896450600) (lf 1007659) (lf 1007659)) (node (lf 2056415) (lf 137998104920076) (lf 2056415) (lf 2056415)) (node (lf 860249) (lf 101164197216264) (lf 860249) (lf 860249)))) (node (node (node (lf 1597579) (lf 3178789) (lf 972854491232206860) (lf 1597579)) (node (lf 57727112241189) (lf 1135039058432458864) (lf 1071984267011932264) (lf 57727112241189)) (node (lf 1468229559387742214) (lf 918829989951537198) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16443613413) (lf 1130533258909286422) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3391829) (lf 9002749779680795328532) (lf 42334217805837)) (node (lf 61026184060967) (lf 8855392004271011168284) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040681671) (lf 7896107289032050409536) (lf 16040681671) (lf 16040681671)) (node (lf 139104127639757) (lf 138001998348358) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810733704834072708) (lf 1008895937198424092) (lf 972878684648833046) (lf 810733704834072708)) (node (lf 6936804533563976614036) (lf 8855446048566051340318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1008923972731666518) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 1130538762373087342) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546511) (lf 864790095440904244) (lf 972868784883105830) (lf 10671546511)) (node (lf 2056347) (lf 783720901618548780) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1130537656284774412) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 1098953083654373384) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 828744804337893390) (lf 10000343173)) (node (lf 128104447402121) (lf 6641584557038233780252) (lf 1098997064119550032) (lf 128104447402121)) (node (lf 57729796874311) (lf 8265006135112823734324) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1044925281758674980) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448981879698046982) (lf 3309923) (lf 1044936278552674324) (lf 9961448981879698046982)) (node (lf 1071961176664260774) (lf 7822176178857304195102) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256791060552) (lf 8265105220901695832128) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9298240007368015970476) (lf 1044943975603830854) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532435) (lf 1134996726899245086) (lf 9076861016248450646038) (lf 118208171532435)) (node (lf 135802102669491) (lf 7527055300772736909352) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 1130493675550572552) (lf 6510288981) (lf 6510288981)) (node (lf 139104664330421) (lf 8559955857719852957704) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 319523) (lf 100066497904694) (lf 8707755006783841157158) (lf 319523)) (node (lf 16980123837) (lf 864785694911365164) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 972862741193359374) (lf 8523603999) (lf 8523603999)) (node (lf 8389533793) (lf 6051198665889813790732) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 101164599607310) (lf 4765048839)) (node (lf 11745452171) (lf 783712105525526556) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 8855446060660679245876) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404841) (lf 972868789379727398) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222795) (lf 3482023) (lf 9076770943156391444500) (lf 11745222795)) (node (lf 11216124835161333678120) (lf 7084360459103108497438) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8929188018558074372242) (lf 9298113886230101524552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 130852286480464) (lf 16175194287) (lf 16175194287))) (node (node (lf 153933104447496) (lf 1080956280485314600) (lf 1062939679261065252) (lf 153933104447496)) (node (lf 9076653869361651826838) (lf 7822284270745919422504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866671304) (lf 1130533257969762312) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805189939383) (lf 747672308155727880) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229469349) (lf 107215269642304) (lf 135252279214128) (lf 125906229469349)) (node (lf 8523341855) (lf 8855401020266358947884) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 81372115238932) (lf 876647) (lf 876647)) (node (lf 3514795) (lf 828752500785184780) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3375389) (lf 1062926485121531916) (lf 286731)) (node (lf 127005338443943) (lf 116559172321364) (lf 1062958376059502662) (lf 127005338443943)) (node (lf 5704884229) (lf 8855301942174068244526) (lf 5704884229) (lf 5704884229)) (node (lf 1876069) (lf 747682760361295894) (lf 1876069) (lf 1876069))) (node (node (lf 13490266249) (lf 3342661) (lf 828744804740546580) (lf 13490266249)) (node (lf 103915460010125) (lf 9298023790048298139676) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315529805) (lf 954863185017077814) (lf 7315529805) (lf 7315529805)) (node (lf 1941613) (lf 138003205521456) (lf 1941613) (lf 1941613))) (node (node (lf 1946329093) (lf 3539327) (lf 8781397859094644441110) (lf 1946329093)) (node (lf 11363716799950764785684) (lf 8265042151815214858270) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48934106488855) (lf 1135019264740130892) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584161841) (lf 1130537662458789992) (lf 7584161841) (lf 7584161841))) (node (node (lf 10537312397) (lf 864786796906020910) (lf 1098968476817162276) (lf 10537312397)) (node (lf 1548459) (lf 9298113868637915480104) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1130512367516958732) (lf 1728667) (lf 1728667)) (node (lf 1007723) (lf 1071957875511640072) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1107962482066587660) (lf 1089541)) (node (lf 26940786647049) (lf 138549404876924) (lf 1062958370958999622) (lf 26940786647049)) (node (lf 127008023060679) (lf 8855401021365870575662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 3408215) (lf 747678907372978196) (lf 11610988683)) (node (lf 34637770711055) (lf 963856090620674076) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966907023) (lf 900825487046672448) (lf 14966907023) (lf 14966907023)) (node (lf 132507057823949) (lf 118759605100632) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087519248516) (lf 107212853723164) (lf 1107986673470193686) (lf 954862087519248516)) (node (lf 9002857884217955877012) (lf 1080950780444147742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 9298240000213807661152) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566579) (lf 8707493781512778776584) (lf 8389566579) (lf 8389566579))) (node (node (lf 1302685) (lf 1008905283517022260) (lf 1098969576328527910) (lf 1302685)) (node (lf 4362575917) (lf 8264952087519248678956) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 698140415144149006) (lf 15101304989) (lf 15101304989)) (node (lf 8523849841) (lf 9002983960264349253640) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 738668407435853838) (lf 11074183301)) (node (lf 128105521160329) (lf 8264898035527627112476) (lf 1099005860212703312) (lf 128105521160329)) (node (lf 57729259986953) (lf 7527172400960118521908) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1071946881670430756) (lf 16040911047) (lf 16040911047))) (node (node (lf 1215997190170861574) (lf 3228009) (lf 891794095449096212) (lf 1215997190170861574)) (node (lf 8781505959233624260750) (lf 6420241643651337650206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078755400) (lf 8855446067257749012544) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574767) (lf 1071965573368102982) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782210711) (lf 878296496611885096) (lf 747687703466000420) (lf 118209782210711)) (node (lf 101717107859607) (lf 7527082322370501181480) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 137997836484616) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513849524) (lf 7305586267904576503816) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1400995) (lf 918839888039215168) (lf 1071947978161913894) (lf 1400995)) (node (lf 16980091053) (lf 900814491930394668) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 1062934733740933134) (lf 1827031) (lf 1827031)) (node (lf 925761) (lf 8559955859918876213260) (lf 925761) (lf 925761)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 101164599869454) (lf 13355786375)) (node (lf 26941055131685) (lf 7822230220953321111580) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303624) (lf 1135006070600597556) (lf 118760746303624) (lf 118760746303624)) (node (lf 128108474212521) (lf 1062940781927301158) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745353871) (lf 3408249) (lf 9076861015148939018260) (lf 11745353871)) (node (lf 3557187603) (lf 7084369466302363254814) (lf 3557187603) (lf 3557187603)) (node (lf 5973385237) (lf 963880279876485192) (lf 5973385237) (lf 5973385237)) (node (lf 1974385) (lf 135250333057104) (lf 1974385) (lf 1974385))) (node (node (lf 153937533648904) (lf 107213659029544) (lf 891813892295540772) (lf 153937533648904)) (node (lf 106115288719529) (lf 9298023796645367906344) (lf 106115288719529) (lf 106115288719529)) (node (lf 778323) (lf 1130537656016338952) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 8560036922513145774088) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905692565637) (lf 1135017068199903304) (lf 1062958370958917680) (lf 125905692565637)) (node (lf 12819292335) (lf 1008900882987483180) (lf 12819292335) (lf 12819292335)) (node (lf 13060808272824844976162) (lf 85222083919892) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3227913) (lf 8560027917512914272268) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 101164465651724) (lf 1335429)) (node (lf 6715398561535624495238) (lf 117660831432790) (lf 129754720993360) (lf 6715398561535624495238)) (node (lf 1459221260487196676) (lf 7822320302841473335342) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 893029) (lf 85222218137622) (lf 893029) (lf 893029))) (node (node (lf 11476770955) (lf 3293511) (lf 6125057704176870785044) (lf 11476770955)) (node (lf 1062952877763674276) (lf 8265042150715703230492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 8855446061760190873654) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 138004547862576) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 82468741185558) (lf 46732801187861)) (node (lf 134702322573477) (lf 7896125284738862252062) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151174) (lf 8855446078252865290324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990184) (lf 1130534364192292972) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 34636696838159) (lf 954870335063883822) (lf 9076770951952484466724) (lf 34636696838159)) (node (lf 1564843) (lf 8855446054063609479208) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1130522263121756172) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8560181037701221892104) (lf 2072701) (lf 2072701)))) (node (node (node (lf 73733) (lf 3309863) (lf 9076842996352382992396) (lf 73733)) (node (lf 10920940888539839889416) (lf 7084261378811794538524) (lf 8560262136579375169606) (lf 10920940888539839889416)) (node (lf 15503777927) (lf 1008901982499110958) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 138001058660388) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758472325) (lf 3391835) (lf 81369229557780) (lf 13758472325)) (node (lf 91277957943850287122169870) (lf 9298239962830412316700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855441318030) (lf 8855355995265201438784) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057627309) (lf 129754721378412) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838659603) (lf 810737553727979550) (lf 972859988790345750) (lf 5838659603)) (node (lf 65424633258023) (lf 7379472340983537303592) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 10402881584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8707502788712033533960) (lf 7852564533) (lf 7852564533))) (node (node (lf 1843359) (lf 98966986276916) (lf 972878685722574886) (lf 1843359)) (node (lf 4094074909) (lf 819749698637578284) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1130494775464869902) (lf 16980353229) (lf 16980353229)) (node (lf 1040481) (lf 5460875833932270125068) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1543577607) (lf 3309875) (lf 7969732108252646506510) (lf 1543577607)) (node (lf 1044936279962468488) (lf 7379472334386467536924) (lf 1108015258624950352) (lf 1044936279962468488)) (node (lf 7047159881) (lf 7822338320538517733428) (lf 7047159881) (lf 7047159881)) (node (lf 15503777959) (lf 91269867372582) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3244397) (lf 1044916484390387732) (lf 10671480967)) (node (lf 35737416622121) (lf 8264916051025648255006) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839151123) (lf 1080969472141819968) (lf 5839151123) (lf 5839151123)) (node (lf 110621361578709332567834670) (lf 1107994370387132486) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 963870386419851410) (lf 900827139132686376) (lf 8781397866791225835556) (lf 963870386419851410)) (node (lf 135801968418983) (lf 810740300359565352) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509781) (lf 1130512367248523272) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800691) (lf 8707538817509052563464) (lf 8523800691) (lf 8523800691))) (node (node (lf 29140078338053) (lf 963875884313002048) (lf 9076861025044543668262) (lf 29140078338053)) (node (lf 4362592303) (lf 8855355984270085161004) (lf 4362592303) (lf 4362592303)) (node (lf 6510288977) (lf 1130537656418992142) (lf 6510288977) (lf 6510288977)) (node (lf 3187075) (lf 675616913140924428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 891790796914212878) (lf 11208417415)) (node (lf 59926672416805) (lf 810733703289798684) (lf 59926672416805) (lf 59926672416805)) (node (lf 127557845983368) (lf 9298023804341949300790) (lf 127557845983368) (lf 127557845983368)) (node (lf 8855486620552901755048) (lf 1098969578946330662) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155209) (lf 3219847) (lf 828752501456273430) (lf 1155209)) (node (lf 12148170899) (lf 8855256897381701435422) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 1080973870188331080) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 1062968269717995608) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 253979) (lf 864785697394393132) (lf 1062950678135930916) (lf 253979)) (node (lf 101717040857256) (lf 7896107275837910876200) (lf 101717040857256) (lf 101717040857256)) (node (lf 104576584825608356753915930) (lf 698139315498287116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986913385) (lf 891787497708060680) (lf 7986913385) (lf 7986913385))) (node (node (lf 8412490009117514285188) (lf 954875282128011340) (lf 130849266335792) (lf 8412490009117514285188)) (node (lf 4362592305) (lf 7084360467899201519662) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 1130522263658627092) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 9076536751577721241612) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1107986672799105036) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 1062968271664152664) (lf 8486322024707295297670)) (node (lf 1468229559387750471) (lf 7896125293534955274286) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 827429) (lf 1130522263792844822) (lf 827429) (lf 827429))) (node (node (lf 7453250302387237781643) (lf 3211601) (lf 738671708118220820) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 8265060165114212745244) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 129756131049612) (lf 1080963974583681078) (lf 129756131049612) (lf 129756131049612)) (node (lf 110016824881924623227781164) (lf 138005084799024) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 99516339626117) (lf 900805692213190684) (lf 1071939182068629526) (lf 99516339626117)) (node (lf 134702591025317) (lf 954849990877544478) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1080980467258097748) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175169768) (lf 1130538762238869612) (lf 16175169768) (lf 16175169768))) (node (node (lf 10551960982613777399830) (lf 1135002774548742190) (lf 9076870031144286797860) (lf 10551960982613777399830)) (node (lf 1466523) (lf 1080956278002286632) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1130533258238197772) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 972852292208951304) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 828743704826249230) (lf 2483200005)) (node (lf 92919941079177) (lf 9297870667660967264284) (lf 9076843028238220197958) (lf 92919941079177)) (node (lf 5973286983) (lf 819754096684089396) (lf 5973286983) (lf 5973286983)) (node (lf 7986798663) (lf 137999715794980) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 3408225) (lf 1098959680723877908) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 6420223629252828135454) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 8265096213702441074752) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 138005085356148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650327059) (lf 878307491057238046) (lf 8560262110191096102934) (lf 30238650327059)) (node (lf 11437512780695877238806) (lf 8855211866882985787432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401685) (lf 698139315229851656) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 828743704423596040) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15101075613) (lf 1008906378532012067) (lf 1098979475289178150) (lf 15101075613)) (node (lf 8389107741) (lf 7896071249239915102252) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 891797947900542990) (lf 8523620447) (lf 8523620447)) (node (lf 8523620417) (lf 828740406157099020) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2617368583) (lf 3473717) (lf 9076536752677232869390) (lf 2617368583)) (node (lf 7181033515) (lf 774704906270769180) (lf 9076870070726705397868) (lf 7181033515)) (node (lf 48933703852041) (lf 8265096207105371308084) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 891803996086911014) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1302671) (lf 3211631) (lf 1107966880113098772) (lf 1302671)) (node (lf 62125695672361) (lf 7379481342685233922078) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 9298077857433082495048) (lf 14295916691) (lf 14295916691)) (node (lf 16175194347) (lf 127553751547984) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675913) (lf 954870334661230632) (lf 891802890870849572) (lf 1543675913)) (node (lf 7010591510958326464662) (lf 8855256902879259574312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905638600) (lf 1130522262853320712) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975260727) (lf 738665111048454152) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413531813) (lf 1135012667535654947) (lf 127555697705008) (lf 99517413531813)) (node (lf 4228309023) (lf 8855392013067104190508) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 738671711003901972) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293443) (lf 7969669056758351577100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3440961) (lf 972855590743834638) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 8264961085922410414108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 8265042165009354391606) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 12349300784) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3441021) (lf 8560027923010472411158) (lf 10134659219)) (node (lf 16308920467) (lf 7822284265248361283614) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269854716114) (lf 954875279644983372) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856716849) (lf 1130537661385048152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 918841537910636588) (lf 8560181053094384680996) (lf 1269899)) (node (lf 499763) (lf 900812292907139112) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 1130493675819008012) (lf 2056413) (lf 2056413)) (node (lf 7986815065) (lf 1062924286098276360) (lf 7986815065) (lf 7986815065))) (node (node (lf 30239724216359) (lf 1135019269370642508) (lf 1062977062656868400) (lf 30239724216359)) (node (lf 12953559225) (lf 9297969756748374245422) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 1130533258775068692) (lf 1892547) (lf 1892547)) (node (lf 3211535) (lf 7969741114352389636108) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 76971183046668) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1080980469741125716) (lf 108863999836230) (lf 88859811120685952352403462)) (node (lf 5704884297) (lf 7379562416274619760686) (lf 5704884297) (lf 5704884297)) (node (lf 1990851) (lf 1107970730417373204) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 3195205) (lf 6051207677487115059220) (lf 13490004103)) (node (lf 95119232770189) (lf 7896071240443822080028) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448843) (lf 8265060179407863906358) (lf 5436448843) (lf 5436448843)) (node (lf 16040943819) (lf 10402529328) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3408255) (lf 828753600967917590) (lf 1220629)) (node (lf 64324987297813) (lf 864777998329970718) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716052) (lf 1008918475173527628) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7584194609) (lf 1071984265065775208) (lf 7584194609) (lf 7584194609))) (node (node (lf 10478164998020038606868) (lf 1135014320024813612) (lf 1044925280483409956) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 918826691416653864) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 101165472776204) (lf 1826971) (lf 1826971)) (node (lf 1693418338862825560) (lf 972878683709308936) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1335443) (lf 3195173) (lf 1044912086343876620) (lf 1335443)) (node (lf 26940786663433) (lf 1135039060579942512) (lf 1108015263054217324) (lf 26940786663433)) (node (lf 14430052551) (lf 7896161322331974303790) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 1071941933532561430) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887652997285959254020) (lf 3424597) (lf 9076536755975767752724) (lf 9887652997285959254020)) (node (lf 34637904994319) (lf 9298113862040845713436) (lf 34637904994319) (lf 34637904994319)) (node (lf 13624729743) (lf 8265042170506912530496) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639725) (lf 12349300816) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954848892909928580) (lf 1008913529384468508) (lf 1044936278686892054) (lf 954848892909928580)) (node (lf 9002857885867424759972) (lf 9298167906335885885470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 9298239994716249522262) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 1130538762775740532) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095703) (lf 918833290969448500) (lf 1044926379994775590) (lf 12819095703)) (node (lf 9224227824150015983770) (lf 7084360466799689891884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 1107970729880502284) (lf 15101305045) (lf 15101305045)) (node (lf 8523800687) (lf 1107960283043332104) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 675618014800035854) (lf 11074084997)) (node (lf 101716168319113) (lf 7084306414808068325404) (lf 1108004263508508752) (lf 101716168319113)) (node (lf 44535120453641) (lf 8855301945472603127860) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1130531060825522212) (lf 15638257863) (lf 15638257863))) (node (node (lf 1215988393071165446) (lf 3342691) (lf 1062950677062189076) (lf 1215988393071165446)) (node (lf 1071952929991475342) (lf 8264898036627138740254) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271052884082760) (lf 8855401031261475225664) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298226494919463764140) (lf 1130531063107223622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145171) (lf 89620801896478) (lf 747687701318516772) (lf 118209782145171)) (node (lf 105015777091751) (lf 8264925063722461151272) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 747682759421771784) (lf 6510288981) (lf 6510288981)) (node (lf 134705544077493) (lf 9002677715489687502856) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 417827) (lf 107214598553654) (lf 972868784883367974) (lf 417827)) (node (lf 12685058221) (lf 7527172396562072010796) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1130522263255973902) (lf 15101321431) (lf 15101321431)) (node (lf 8389533761) (lf 666609713886167052) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 9597689991) (lf 3473719) (lf 78070694674446) (lf 9597689991)) (node (lf 15772016811) (lf 7084360458003596869660) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 9298167918430513791028) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 1130522264866586662) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938911367) (lf 3252619) (lf 8781695095570539806740) (lf 96217938911367)) (node (lf 11216124835161333661736) (lf 7379508364282998194206) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1744981) (lf 954873080621727816) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 138004682096720) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261056275651919880) (lf 1134999476013858856) (lf 1071946878650023972) (lf 1261056275651919880)) (node (lf 9076653868811560468630) (lf 7896071247040891846696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1071941932593037320) (lf 778333) (lf 778333)) (node (lf 135805928259798) (lf 828753600028393480) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 125905424130181) (lf 918844280247222307) (lf 108857020432432) (lf 125905424130181)) (node (lf 12953575607) (lf 963864886713696300) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 101165472841748) (lf 843811) (lf 843811)) (node (lf 3383707) (lf 7305649320498383061004) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 9518673074317735018500) (lf 3391773) (lf 1098955282677366796) (lf 9518673074317735018500)) (node (lf 100616656707719) (lf 116561319805012) (lf 1071965575314260038) (lf 100616656707719)) (node (lf 1459212463857270788) (lf 9298023799943902789678) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7315726437) (lf 85222217875478) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812293645844612) (lf 3162439) (lf 675621313334919188) (lf 900812293645844612)) (node (lf 130304812884133) (lf 864776898818342940) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448781) (lf 8265105215404137693238) (lf 5436448781) (lf 5436448781)) (node (lf 68727060930667) (lf 127553751547952) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3557007381) (lf 756694358065217564) (lf 9076545764274534137878) (lf 3557007381)) (node (lf 11363716799950764670996) (lf 8855337962174994251806) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426915254295) (lf 8265105231896812109908) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129454063665) (lf 1108013062084804712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684861589) (lf 900827139535339566) (lf 1107975676206120996) (lf 12684861589)) (node (lf 1548443) (lf 8265105207707556298792) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 85221547048972) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 1107986672530669576) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3162407) (lf 8560262104693537964044) (lf 872488965)) (node (lf 57727649128485) (lf 138551552360572) (lf 1071965570347958342) (lf 57727649128485)) (node (lf 118210990497927) (lf 963865986225324078) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 90170355744804) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472331) (lf 3424599) (lf 9002758786880050085908) (lf 13758472331)) (node (lf 61026049777679) (lf 8855446047466539712540) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 7822338327135587500096) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823917) (lf 118759604838488) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 756694358199435294) (lf 891795194960723990) (lf 1237015)) (node (lf 9002857885867424645268) (lf 1134993975972691998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1080987064327864416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679221) (lf 7305550239107557474312) (lf 7852679221) (lf 7852679221))) (node (node (lf 12953313437) (lf 1008913530995081268) (lf 1107976775717486630) (lf 12953313437)) (node (lf 4362575901) (lf 9297969755648862617644) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 738675560569667598) (lf 14832804045) (lf 14832804045)) (node (lf 8523849825) (lf 8707908112678497615880) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 738671712145571973) (lf 3211569) (lf 828752500919402510) (lf 738671712145571973)) (node (lf 828755251310133384) (lf 8855193845887406506012) (lf 1108013059601662032) (lf 828755251310133384)) (node (lf 5973352521) (lf 7822320306140008218676) (lf 5973352521) (lf 5973352521)) (node (lf 16040911015) (lf 1098968479434702884) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 3309929) (lf 8560181044298291658772) (lf 10671480971)) (node (lf 26941189365801) (lf 7084324430306089467934) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 69826438324271) (lf 1130534361642156102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782145159) (lf 783718705078321192) (lf 7969741127546529169444) (lf 118209782145159)) (node (lf 135802102669479) (lf 7822230227550390878248) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 101165472743432) (lf 6510288969) (lf 6510288969)) (node (lf 1103514964915290292) (lf 675614716265152520) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1466531) (lf 918841539252813888) (lf 1107976775717748774) (lf 1466531)) (node (lf 16980091037) (lf 7822338316140471222316) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 1130533258372415502) (lf 14967038111) (lf 14967038111)) (node (lf 794689) (lf 8707529812508821061644) (lf 794689) (lf 794689)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 972878684111962126) (lf 10134610055)) (node (lf 24741897609229) (lf 7896017197248293535772) (lf 24741897609229) (lf 24741897609229)) (node (lf 127556839325832) (lf 7379562420672666271798) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789159081) (lf 1130533259983028262) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722761) (lf 3424633) (lf 9076897043945958047764) (lf 9597722761)) (node (lf 7717953587) (lf 7379517371482252951582) (lf 7717953587) (lf 7717953587)) (node (lf 7852433429) (lf 9298167929425630068808) (lf 7852433429) (lf 7852433429)) (node (lf 62129856946281) (lf 138005219033168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 153937533632520) (lf 783720904101576748) (lf 101166076264484) (lf 153937533632520)) (node (lf 106115288703145) (lf 864783495888109608) (lf 106115288703145) (lf 106115288703145)) (node (lf 778315) (lf 1107970729612066824) (lf 778315) (lf 778315)) (node (lf 135805122822326) (lf 8707610875103090622472) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 125906229436549) (lf 1135017070347386952) (lf 118753162035248) (lf 125906229436549)) (node (lf 12819292319) (lf 9298239971626505338924) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 137998642053140) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 8707601870102859120652) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 972878683977744396) (lf 1597573)) (node (lf 8486322024707362447522) (lf 1080987066810892384) (lf 130854232637520) (lf 8486322024707362447522)) (node (lf 1630279) (lf 7896107279136445759534) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 137998776270870) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3342663) (lf 738671705970737172) (lf 13624254603)) (node (lf 1062944631225090188) (lf 9298059818845317169180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 9298167919530025418806) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930162339885) (lf 130852286480432) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516339626131) (lf 810737553593761820) (lf 972859988790083606) (lf 99516339626131)) (node (lf 103916265447589) (lf 8265060166213724373022) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 9298167936022699835476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124990184) (lf 1099008061853302892) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 52228882882575) (lf 1008901984982138926) (lf 8781695104366632828964) (lf 52228882882575)) (node (lf 1564827) (lf 9298167911833444024360) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1044920335097200652) (lf 6510321749) (lf 6510321749)) (node (lf 8389566573) (lf 8707754990291166740488) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 9003074034455920082956) (lf 1409392645)) (node (lf 10920940892388331929608) (lf 7379409283991684235292) (lf 8707836089169320017990) (lf 10920940892388331929608)) (node (lf 8486466154191170060422) (lf 1080959576537169966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 891802896575283236) (lf 7986864231) (lf 7986864231))) (node (node (lf 11611119757) (lf 3490139) (lf 972858889278455828) (lf 11611119757)) (node (lf 91277957943849737030778894) (lf 1080949680932519964) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130856783528078) (lf 9298077853035035983936) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127590605) (lf 138004548485228) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691241495) (lf 819744752982736926) (lf 1044917583902015510) (lf 3691241495)) (node (lf 65424633159703) (lf 7527046293573482151976) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 698134917183275016) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 5534689829625983565832) (lf 7852433461) (lf 7852433461))) (node (node (lf 15101075615) (lf 107214464335924) (lf 1044936279760633894) (lf 15101075615)) (node (lf 8389107765) (lf 7379562415175108132908) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 85221681004558) (lf 16980353181) (lf 16980353181)) (node (lf 1040449) (lf 5534662810227242549260) (lf 1040449) (lf 1040449)))) (node (node (node (lf 2617319431) (lf 3375413) (lf 8560027918612425900046) (lf 2617319431)) (node (lf 1044936279962452104) (lf 7527046286976412385308) (lf 9076861052532334362712) (lf 1044936279962452104)) (node (lf 5973286921) (lf 8265060178308352278580) (lf 5973286921) (lf 5973286921)) (node (lf 1908841) (lf 137999849750566) (lf 1908841) (lf 1908841))) (node (node (lf 11745222791) (lf 3309933) (lf 1062930883168305172) (lf 11745222791)) (node (lf 62125695688745) (lf 8855211861385427648542) (lf 62125695688745) (lf 62125695688745)) (node (lf 12470512451469814947858) (lf 1135012667670364224) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 13503521126143666995246) (lf 1130538759688732742) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870385950048390) (lf 918826688060915747) (lf 9002758795676143108132) (lf 963870385950048390)) (node (lf 105015642742935) (lf 7379517376979811090472) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 85221278613512) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523800663) (lf 738665108900970504) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274378863047984037892) (lf 1008911880586788928) (lf 108863999754288) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 9298077842039919706156) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1107970730014720014) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 828744804203675660) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 7969885230639977381902) (lf 13355901063)) (node (lf 59926672416781) (lf 7084369465202851627036) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 864791192469504054) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 1130537658029604902) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9530605704) (lf 3375485) (lf 7305649325995941199894) (lf 9530605704)) (node (lf 16308936883) (lf 819742002056183838) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 1135017065716875336) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856913457) (lf 1130533263338471512) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286299) (lf 878307491996762156) (lf 1107986674409717796) (lf 1286299)) (node (lf 105565532897448) (lf 8265042157312772997160) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827037) (lf 1130484879725854732) (lf 1827037) (lf 1827037)) (node (lf 7986913369) (lf 74772159791112) (lf 7986913369) (lf 7986913369))) (node (node (lf 8412526037914533249156) (lf 1008918477656555596) (lf 134148203872304) (lf 8412526037914533249156)) (node (lf 4362575921) (lf 7527082325669036064814) (lf 4362575921) (lf 4362575921)) (node (lf 1876131) (lf 1044920335634071572) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 747674507178983436) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 891789697402585100) (lf 1597575)) (node (lf 1384489) (lf 1135030264486920288) (lf 1071975470918910040) (lf 1384489)) (node (lf 1468220762355195910) (lf 8265060175009817395246) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15906709733) (lf 1044920335768289302) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3244369) (lf 7969732111551181389844) (lf 1155085)) (node (lf 1433647) (lf 918820094346887196) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 1135007170112225334) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091627) (lf 135250333057072) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670533) (lf 900827138327379996) (lf 1107967979624464406) (lf 117108525670533)) (node (lf 134702591025301) (lf 8265105202209998159902) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 1135023662786642004) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913395) (lf 1099009161364930670) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399822) (lf 95668451393582) (lf 101166210220070) (lf 10551960982613777399822)) (node (lf 2056371) (lf 1134999473530830888) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1071941932861472780) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 1044909887320621064) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 172037) (lf 3391789) (lf 6051207674188580175886) (lf 172037)) (node (lf 128104447402149) (lf 711654511487467548) (lf 9076861042636729712710) (lf 128104447402149)) (node (lf 7047028807) (lf 7379562419573154644020) (lf 7047028807) (lf 7047028807)) (node (lf 7986798631) (lf 972867689868099620) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3514795) (lf 891813891221798932) (lf 1171471)) (node (lf 131404458746023) (lf 7084306415907579953182) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418185) (lf 8855392024062220468288) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 135252279255158) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47832446984211) (lf 900827138461597726) (lf 8707836062781040951318) (lf 47832446984211)) (node (lf 11437512784544503480342) (lf 9297933724652820332584) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288983) (lf 1130484879457419272) (lf 6510288983) (lf 6510288983)) (node (lf 134706483601589) (lf 7305577260705321746440) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1843393) (lf 1008906383028650038) (lf 891803991053746214) (lf 1843393)) (node (lf 12953559221) (lf 8265006130714777223212) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1130512367651176462) (lf 6510338079) (lf 6510338079)) (node (lf 1024113) (lf 639588118269378572) (lf 1024113) (lf 1024113)))) (node (node (node (lf 4764852231) (lf 3506485) (lf 747675606690611214) (lf 4764852231)) (node (lf 11745468587) (lf 7527055294175667142684) (lf 9076897092324469669996) (lf 11745468587)) (node (lf 57729796874249) (lf 954862085505450036) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 1130512369261789222) (lf 7047028777) (lf 7047028777))) (node (node (lf 1433743) (lf 3244399) (lf 8560262109091584475156) (lf 1433743)) (node (lf 62126769446957) (lf 8264925058224903012382) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 918844283602698312) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 138004279394384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972877333) (lf 963877533915988008) (lf 90165322580004) (lf 5972877333)) (node (lf 9076653869361651925158) (lf 819747499614322728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687700) (lf 1044920334828765192) (lf 123159866687700) (lf 123159866687700)) (node (lf 69826975031351) (lf 7969732104954111623176) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95119098552453) (lf 1135012670153392192) (lf 129754720993328) (lf 95119098552453)) (node (lf 8523341879) (lf 9298113870836938735660) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 747682760227078164) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 8559964867118130970636) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751537159) (lf 3473729) (lf 1044913185855504398) (lf 2751537159)) (node (lf 90673421184014633310388236) (lf 819740902544556060) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 8855337975369133785142) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 12349038640) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3506557) (lf 8707601875600417259542) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 7896071241543333707806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990910679573217428) (lf 8855401037858544992332) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584194665) (lf 1108004263508508699) (lf 7584194665) (lf 7584194665))) (node (node (lf 1286173) (lf 963864889196724268) (lf 8707755005684329529380) (lf 1286173)) (node (lf 499755) (lf 7822338313941447966760) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587)) (node (lf 958569) (lf 1071931485487235080) (lf 958569) (lf 958569))) (node (node (lf 88858040197222780681601030) (lf 112161125810252) (lf 1071984262045827120) (lf 88858040197222780681601030)) (node (lf 106115624304824) (lf 810743598894448686) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 1071941933398343700) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 8560036924712169029644) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90119) (lf 3473689) (lf 972854491231944716) (lf 90119)) (node (lf 100617059377319) (lf 1135023665269669972) (lf 972886383511928902) (lf 100617059377319)) (node (lf 6778626121) (lf 7822284274044454305838) (lf 6778626121) (lf 6778626121)) (node (lf 1990819) (lf 738675561106538518) (lf 1990819) (lf 1990819))) (node (node (lf 11342520453) (lf 3227973) (lf 6124994653782087483412) (lf 11342520453)) (node (lf 130303739125925) (lf 8265006121918684200988) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167996941) (lf 918834387998048310) (lf 5167996941) (lf 5167996941)) (node (lf 16040943787) (lf 16844980272) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946329107) (lf 3441023) (lf 747680006884605974) (lf 1946329107)) (node (lf 11363464594523139899412) (lf 7822320294045380313118) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1761367) (lf 9298239989218691383372) (lf 1761367) (lf 1761367)) (node (lf 62129722499121) (lf 1130534363923857512) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478164998020038606860) (lf 94568939765804) (lf 1062939679261327396) (lf 10478164998020038606860)) (node (lf 1564861) (lf 8265096200508301541416) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 138001058463756) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 1044936277747367944) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1062926485121794060) (lf 1597587)) (node (lf 57727649128487) (lf 131952335110256) (lf 972886377069412422) (lf 57727649128487)) (node (lf 15503794375) (lf 8265096203806836424750) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1130538756467507222) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 747678905225494548) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 954848891365916700) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040681615) (lf 8855337980866691924032) (lf 16040681615) (lf 16040681615)) (node (lf 130307900154029) (lf 12349038672) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087519248530) (lf 1134996726765027356) (lf 1062950677196406806) (lf 954862087519248530)) (node (lf 9002857885867424759956) (lf 1008893186406088734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 1080981566769725526) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 7305541231908302716936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579351) (lf 954862087988478004) (lf 1062940778772693030) (lf 14966579351)) (node (lf 1548349) (lf 7527082324569524437036) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1130538755796418572) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 8560262102494514708488) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 8781325797102559870990) (lf 10000375941)) (node (lf 128105521160357) (lf 7527028272577902870556) (lf 1062977062656868432) (lf 128105521160357)) (node (lf 57730333745223) (lf 9298023803242437673012) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1062939682415673380) (lf 15638257831) (lf 15638257831))) (node (node (lf 1215997189164187654) (lf 3178857) (lf 1071957876316946452) (lf 1215997189164187654)) (node (lf 1071961176664260750) (lf 8855193846986918133790) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513271053890756684) (lf 9298122889031309770816) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9298240007367613317292) (lf 1062958374113345606) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985488007) (lf 107212987940894) (lf 828753601907441700) (lf 100615985488007)) (node (lf 105015777091735) (lf 783718702595293224) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 1130494775062216712) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980628) (lf 675614714117668872) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1351843) (lf 900825483422728227) (lf 1044926379995037734) (lf 1351843)) (node (lf 12685058205) (lf 8265042159511796252716) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 1044920335231418382) (lf 1843423) (lf 1843423)) (node (lf 8389402689) (lf 828743704692031500) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 1044913185855242254) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 7379508363183486566428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 1008905281033994292) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 1044926383417786406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671480967) (lf 3309943) (lf 9003056024455457079316) (lf 10671480967)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 5973385299) (lf 8855401035659521736776) (lf 5973385299) (lf 5973385299)) (node (lf 16040911023) (lf 134150821412944) (lf 16040911023) (lf 16040911023))) (node (node (lf 153937533648916) (lf 1135014319756378152) (lf 1098968476816900132) (lf 153937533648916)) (node (lf 106115288719541) (lf 8265006128515753967656) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1130534357481406472) (lf 761939) (lf 761939)) (node (lf 135805928259766) (lf 747672310303211528) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99517413499013) (lf 918844288233209928) (lf 972886377069330480) (lf 99517413499013)) (node (lf 12953575599) (lf 8855446056262632734764) (lf 12953575599) (lf 12953575599)) (node (lf 942187) (lf 138001058529300) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 738667310071709708) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 1107962482066325516) (lf 1106053)) (node (lf 100617059360903) (lf 1135024764781297750) (lf 118759604551760) (lf 100617059360903)) (node (lf 1459221259950292996) (lf 864786794422992942) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 860261) (lf 101165137092630) (lf 860261) (lf 860261))) (node (node (lf 1138699) (lf 3211591) (lf 7969669061156398088212) (lf 1138699)) (node (lf 130303739076749) (lf 7527172387765978988572) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 8855401025763917086774) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 138004279394352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5704491029) (lf 774708756574732316) (lf 101165136478230) (lf 5704491029)) (node (lf 101716973740197) (lf 9298059819944828796958) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907527) (lf 8855401042256591503444) (lf 65427317907527) (lf 65427317907527)) (node (lf 7583965233) (lf 1130538761970434152) (lf 7583965233) (lf 7583965233))) (node (node (lf 8117414155484147122316) (lf 918829992434565166) (lf 8560262117887677497380) (lf 8117414155484147122316)) (node (lf 2056381) (lf 8855401018067335692328) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 137998105182220) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 891787498379329544) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 8707836057283482812428) (lf 1409359877)) (node (lf 57727112224777) (lf 6198817663272125448220) (lf 1098987168514834502) (lf 57727112224777)) (node (lf 15503909063) (lf 8855446057362144362542) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 137999715532836) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537246853) (lf 3539287) (lf 9076545763175022510100) (lf 10537246853)) (node (lf 91276186993368266130636814) (lf 9298167905236374257692) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783528134) (lf 7896125303430559924288) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091597) (lf 127555698122856) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080563219) (lf 774708756708950046) (lf 8560181045397803286550) (lf 2080563219)) (node (lf 1499191) (lf 6420241649148895789096) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1135030259856408672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566549) (lf 639585919246123016) (lf 8389566549) (lf 8389566549))) (node (node (lf 15100797085) (lf 1080962877555081268) (lf 891813892429758502) (lf 15100797085)) (node (lf 8389140541) (lf 810742499382820908) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1130493675953225742) (lf 16980353237) (lf 16980353237)) (node (lf 8523849793) (lf 9076842994153359736840) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1105927) (lf 3244337) (lf 7305649321597894688782) (lf 1105927)) (node (lf 1044936279962468516) (lf 756690507761254428) (lf 1071986461069115472) (lf 1044936279962468516)) (node (lf 7047094345) (lf 9298059832039456702516) (lf 7047094345) (lf 7047094345)) (node (lf 16577781959) (lf 1107975678689460260) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3342697) (lf 9002902902068126203924) (lf 11745222795)) (node (lf 35737416622125) (lf 7379472335485979164702) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 1008911878103760960) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 1098987171132375110) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 819742003734659206) (lf 864783498371137576) (lf 8560036937906308562980) (lf 819742003734659206)) (node (lf 135802102669463) (lf 8264952085320225423400) (lf 135802102669463) (lf 135802102669463)) (node (lf 794713) (lf 138001058430984) (lf 794713) (lf 794713)) (node (lf 1135041811574325428) (lf 7969669054559328321544) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1351717) (lf 954868685058244672) (lf 8560262118987189125158) (lf 1351717)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1071941932995690510) (lf 1826975) (lf 1826975)) (node (lf 7584096321) (lf 9002677717688710758412) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 1044936278150021134) (lf 11208351879)) (node (lf 33538393350181) (lf 8264952078723155656732) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044953874296258696) (lf 7896071254737473241142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992019110461640) (lf 1071947981182058534) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171597) (lf 3449251) (lf 6125057705276382412822) (lf 1171597)) (node (lf 92487031301390908245950482) (lf 7527091324072197799966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 1008916276150272072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 1044953869060997208) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 878297596391964716) (lf 972878685588357156) (lf 1269787)) (node (lf 864792845495992488) (lf 7527172394363048755240) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007711) (lf 1130538755527983112) (lf 1007711) (lf 1007711)) (node (lf 1112522164304265398) (lf 9002758780282980319240) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6641602578041397330052) (lf 109962102554696) (lf 127550328799280) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 1080958477025542188) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 972862741596012564) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8781388846397831544844) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1044936278015803404) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1080987068958376032) (lf 135252279214160) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 900815591442022446) (lf 56630687899719) (lf 56630687899719)) (node (lf 958565) (lf 972862741730230294) (lf 958565) (lf 958565))) (node (node (lf 11476787339) (lf 3457357) (lf 828752501322055700) (lf 11476787339)) (node (lf 1062952877763674252) (lf 900805695837372444) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129757137707210) (lf 1008906380545622070) (lf 129757137707210) (lf 129757137707210)) (node (lf 68726792233005) (lf 138004682096688) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670547) (lf 864780749122306076) (lf 1044917583901753366) (lf 117108525670547)) (node (lf 103916265447573) (lf 918821193858514974) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 1008922873220038740) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175186156) (lf 1130537662727225452) (lf 16175186156) (lf 16175186156))) (node (node (lf 10551816850382935736334) (lf 1008913530592428078) (lf 9076843009546522525732) (lf 10551816850382935736334)) (node (lf 2056383) (lf 1008898683964227624) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1130531059214909452) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 9002902895471056437256) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 9076861010750892507148) (lf 2483134469)) (node (lf 10920940892388331913224) (lf 7895918118056491204636) (lf 8707908146763358076998) (lf 10920940892388331913224)) (node (lf 1646665) (lf 1135002772065714222) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1130512369127571492) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758603405) (lf 3318163) (lf 1044916484390125588) (lf 13758603405)) (node (lf 96218744414351) (lf 1134992876461064220) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783495310) (lf 918839885556187200) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104127590573) (lf 130854233006190) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 864777994168983582) (lf 1062931982679932950) (lf 5838725143)) (node (lf 11437260579116744491030) (lf 7822194198753371848744) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603593) (lf 1130480481410842632) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329169461) (lf 6124985639985762959368) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1581213) (lf 864791194952532022) (lf 1062950678270148646) (lf 1581213)) (node (lf 4094009373) (lf 7527136367765052981292) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 137998239137806) (lf 1826911) (lf 1826911)) (node (lf 8523751521) (lf 6051171644292049518604) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 8781388847497343172622) (lf 4764803079)) (node (lf 1400875) (lf 8264916049926136627228) (lf 8781713156148537688168) (lf 1400875)) (node (lf 7047028745) (lf 918833288486420532) (lf 7047028745) (lf 7047028745)) (node (lf 7584161865) (lf 101166211096614) (lf 7584161865) (lf 7584161865))) (node (node (lf 1171591) (lf 3342701) (lf 1071938082557263892) (lf 1171591)) (node (lf 62126769446959) (lf 774706005782396958) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 7822338331533634011208) (lf 14430150867) (lf 14430150867)) (node (lf 13503584177088541573166) (lf 118757658394704) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 963870386419851398) (lf 918826693899681832) (lf 9076545771971115532324) (lf 963870386419851398)) (node (lf 135802505322663) (lf 7896026211044618059816) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 137997836746760) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800631) (lf 828752500516749320) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274414891845003001860) (lf 1008913531800387648) (lf 12348686384) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 918828890439909420) (lf 8523358271) (lf 8523358271)) (node (lf 15101321433) (lf 698140415546802196) (lf 15101321433) (lf 15101321433)) (node (lf 3219847) (lf 7305586270103599759372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 8560181040999756775438) (lf 13356032135)) (node (lf 59926403915789) (lf 7379517370382741323804) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 7822320307239519846454) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110232232) (lf 1107976778201088038) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1204243) (lf 3391869) (lf 738672807629848598) (lf 1204243)) (node (lf 12282388627) (lf 7379562407478526738462) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 8265096220299510841420) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584211025) (lf 1071975468972752984) (lf 7584211025) (lf 7584211025))) (node (node (lf 1302683) (lf 900827139401121836) (lf 891802891542118436) (lf 1302683)) (node (lf 105565532881064) (lf 8855337967672552390696) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810643) (lf 698140415009931276) (lf 1810643) (lf 1810643)) (node (lf 974953) (lf 972852292208689160) (lf 974953) (lf 974953))) (node (node (lf 8412526040113556504708) (lf 1008918479804039244) (lf 1044953867785797680) (lf 8412526040113556504708)) (node (lf 1441187619047702576) (lf 8264952088618760306734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 1130531059751780372) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 828753600296828940) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 8560181039900245147660) (lf 1204363)) (node (lf 26940786663461) (lf 123156242088032) (lf 1108004267937939544) (lf 26940786663461)) (node (lf 1468229558448218118) (lf 8855355985369596788782) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16443580645) (lf 1130531059885998102) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888523) (lf 3342673) (lf 8560027921910960783380) (lf 24740957888523)) (node (lf 26941189349391) (lf 7896161312436369653788) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 7527172407557188288576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873101) (lf 138005219033136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136348821) (lf 918841536836894748) (lf 891813891356016662) (lf 117110136348821)) (node (lf 134702859460773) (lf 8855401012569777553438) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610110881943) (lf 8855446079352376918102) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896691) (lf 1130537662861443182) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777367054) (lf 107214061682734) (lf 891803990382477350) (lf 10551960982613777367054)) (node (lf 1400987) (lf 7527055302971760164908) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 1130534357749841932) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 1062924286098538504) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 303109) (lf 3440941) (lf 6124994650483552600078) (lf 303109)) (node (lf 101716168335497) (lf 6346436651858344083484) (lf 1044953867785797712) (lf 101716168335497)) (node (lf 4899528713) (lf 7822284277342989189172) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 1044925280483049499) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 3162467) (lf 101165002522644) (lf 25840603750411)) (node (lf 131403384938639) (lf 7379454321087469649950) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 9298113881832055013440) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 108862053679174) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832447049751) (lf 1008913529518686238) (lf 9076770944255903072278) (lf 47832447049751)) (node (lf 101717107957927) (lf 774711503340535848) (lf 101717107957927) (lf 101717107957927)) (node (lf 729175) (lf 698140414741495816) (lf 729175) (lf 729175)) (node (lf 139104664461525) (lf 666607517010395144) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123158188507292) (lf 1008913531129298998) (lf 7969885243834116915238) (lf 123158188507292)) (node (lf 12953559213) (lf 8855301941074556616748) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 85221681266702) (lf 8523604055) (lf 8523604055)) (node (lf 1024097) (lf 7969633027961332547596) (lf 1024097) (lf 1024097)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 828753600431046670) (lf 2617434119)) (node (lf 11611234443) (lf 8264925057125391384604) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 8265105214304626065460) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 91269867634726) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96217938911371) (lf 3309935) (lf 8707836061681529323540) (lf 96217938911371)) (node (lf 62126769446953) (lf 8855220868584682405918) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134419) (lf 8265096218100487585864) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 129752774836304) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972877321) (lf 1008898686447255592) (lf 972867685371478052) (lf 5972877321)) (node (lf 9076653869361651925142) (lf 7379562412976084877352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374647496) (lf 1130531058946473992) (lf 119311374647496) (lf 119311374647496)) (node (lf 113039213249465437307715638) (lf 8707601867903835865096) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 125905692598437) (lf 1135014321366990912) (lf 130854232637488) (lf 125905692598437)) (node (lf 4228243487) (lf 954857687458938924) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 1130494775867523092) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 6125057699778824273932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899282953) (lf 3506497) (lf 1062927584633421838) (lf 4899282953)) (node (lf 90673421238059478307651596) (lf 7379562406379015110684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 9298059833138968330294) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 16845832240) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3539325) (lf 8781388851895389683734) (lf 12013723795)) (node (lf 1482805) (lf 8265006123018195828766) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 963882478899740748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695761) (lf 1130538760896692312) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 33537050976269) (lf 1008900885470511148) (lf 9002902910864219226148) (lf 33537050976269)) (node (lf 516147) (lf 8265060171711282511912) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1130494775330652172) (lf 1827027) (lf 1827027)) (node (lf 958553) (lf 1098953083654111240) (lf 958553) (lf 958553))) (node (node (lf 88859811120685952419553314) (lf 112163273293900) (lf 1099005860212703280) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 7527091332868290822190) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130534358286712852) (lf 1990891) (lf 1990891)) (node (lf 3326223) (lf 8707610877302113878028) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 286727) (lf 3490073) (lf 1044912086343614476) (lf 286727)) (node (lf 96218610196615) (lf 1135023667417153620) (lf 1044943977549987910) (lf 96218610196615)) (node (lf 5167980549) (lf 8265006131814288850990) (lf 5167980549) (lf 5167980549)) (node (lf 8929278100447367282850) (lf 1130493676490096662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004101) (lf 3293509) (lf 675621311187435540) (lf 13490004101)) (node (lf 130303739125901) (lf 8855301932278463594524) (lf 130303739125901) (lf 130303739125901)) (node (lf 6241787981) (lf 8265096208204882935862) (lf 6241787981) (lf 6241787981)) (node (lf 9224444023324234301610) (lf 118757658394672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 3506559) (lf 8707610882799672016918) (lf 46731190509587)) (node (lf 11363716799950764785700) (lf 7896107270340352737310) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 65426915254343) (lf 1080976069211586636) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 1099005862830047336) (lf 7584161873) (lf 7584161873))) (node (node (lf 85837127663780156267462668) (lf 107213927465004) (lf 1071946878650286116) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 8855392010868080934952) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 891797947766325260) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 1062950676256882696) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 1098955282677628940) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 131954482593904) (lf 1044943972181082182) (lf 57727112241161)) (node (lf 13490512007) (lf 954858786970566702) (lf 13490512007) (lf 13490512007)) (node (lf 1099008067021611172) (lf 747687708499165220) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10537246859) (lf 3359063) (lf 828753600833699860) (lf 10537246859)) (node (lf 25841409253391) (lf 8265105201110486532124) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845511) (lf 9298059838636526469184) (lf 16040845511) (lf 16040845511)) (node (lf 139104396091621) (lf 16845832272) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087049461892) (lf 89620667678748) (lf 1071957876451164182) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 9298239963929923944478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 1135024762298269782) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 630578719991365640) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 963869287243235380) (lf 1071947978161651750) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 7822230229749414133804) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 698139315632504846) (lf 16980386013) (lf 16980386013)) (node (lf 1040509) (lf 8707836055084459556872) (lf 1040509) (lf 1040509)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 6125057700878335901710) (lf 11074117765)) (node (lf 128104447385737) (lf 7822176177757792567324) (lf 1071984262045827152) (lf 128104447385737)) (node (lf 48933166964745) (lf 864790092957876276) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1130533259848810532) (lf 16577847527) (lf 16577847527))) (node (node (lf 1215997190170861578) (lf 3211625) (lf 1098979474081218580) (lf 1215997190170861578)) (node (lf 1071961176664227982) (lf 756691607272882206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271053890756680) (lf 963875881829974080) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1957999) (lf 1130533262130511942) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 774711505823563816) (lf 7305658340891777351716) (lf 118208171532423)) (node (lf 135802505339063) (lf 7379508369780556333096) (lf 135802505339063) (lf 135802505339063)) (node (lf 729173) (lf 85221278351368) (lf 729173) (lf 729173)) (node (lf 1135041812513980596) (lf 828744803935240200) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368227) (lf 900825489529700416) (lf 1062940778772955174) (lf 1368227)) (node (lf 16980091061) (lf 9298059827641410191404) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 1130531059349127182) (lf 15101321375) (lf 15101321375)) (node (lf 925793) (lf 666609716033650700) (lf 925793) (lf 925793)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 891813890819145742) (lf 11208302727)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 127557845983430) (lf 1080962875072053300) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789388457) (lf 1130531060959739942) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222791) (lf 3375481) (lf 9076843000750429503508) (lf 11745222791)) (node (lf 3691421747) (lf 810734802801426462) (lf 3691421747) (lf 3691421747)) (node (lf 7852466261) (lf 9298122893429356281928) (lf 7852466261) (lf 7852466261)) (node (lf 1080995317913796782) (lf 138005084799056) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1261056275651919880) (lf 92369916510248) (lf 1107975676205858852) (lf 1261056275651919880)) (node (lf 101717107974313) (lf 8855301938875533361192) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007709) (lf 1098963530357309448) (lf 1007709) (lf 1007709)) (node (lf 135805928128694) (lf 7969741112153366380552) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 125906229502117) (lf 963880277192015907) (lf 1044943972181000240) (lf 125906229502117)) (node (lf 12953575583) (lf 9298167914032467279916) (lf 12953575583) (lf 12953575583)) (node (lf 876579) (lf 891797948303196180) (lf 876579) (lf 876579)) (node (lf 3211529) (lf 7969732107153134878732) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 891813890684928012) (lf 1204357)) (node (lf 127005875364007) (lf 117658683949142) (lf 127555697705040) (lf 127005875364007)) (node (lf 1459221260487163908) (lf 7527172397661583638574) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7047258149) (lf 891797948437413910) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3227975) (lf 8559964871516177481748) (lf 1006739467)) (node (lf 846771849111306380) (lf 7822320292945868685340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7315496973) (lf 963870384271835190) (lf 7315496973) (lf 7315496973)) (node (lf 68727060930605) (lf 129752774836272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5704687637) (lf 783715955829489692) (lf 891795194289455126) (lf 5704687637)) (node (lf 101716973740181) (lf 900806795349000222) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 963886876946251860) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1071986464089030764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 918841538044854318) (lf 8781623046772594769956) (lf 1302559)) (node (lf 1564851) (lf 963862687690440744) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 972862741059141644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 7969885227341442498568) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 8707908114877520871436) (lf 2483101701)) (node (lf 57727649128457) (lf 6641539521041959993372) (lf 1107994367903793222) (lf 57727649128457)) (node (lf 14430036103) (lf 9298167915131978907694) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 101166076878884) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988677) (lf 3359067) (lf 101165002260500) (lf 11610988677)) (node (lf 91277957943850287122169894) (lf 1008892086894460956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122059348295822) (lf 8265060184905422045248) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104396091565) (lf 138004280049768) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691175955) (lf 783715955963707422) (lf 8707754997987748134934) (lf 3691175955)) (node (lf 30239992635415) (lf 7084324435803647606824) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1135039055949430896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 7969633025762309292040) (lf 8389566517) (lf 8389566517))) (node (node (lf 1581215) (lf 1135006073083625524) (lf 101166210482214) (lf 1581215)) (node (lf 4094074925) (lf 8264961094718503436332) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 747682759824424974) (lf 14832803997) (lf 14832803997)) (node (lf 1040497) (lf 9076861008551869251592) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1006706695) (lf 3309873) (lf 738668409583337486) (lf 1006706695)) (node (lf 1044928033423917192) (lf 7084324429206577840156) (lf 1099008059235991632) (lf 1044928033423917192)) (node (lf 5436416009) (lf 900818889976905780) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 1130538757407031332) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171595) (lf 3195245) (lf 972858889278717972) (lf 1171595)) (node (lf 62125695688749) (lf 7527046288075924013086) (lf 62125695688749) (lf 62125695688749)) (node (lf 7718232147) (lf 9298239982621621616704) (lf 7718232147) (lf 7718232147)) (node (lf 13503584177088541573222) (lf 1130537660177088582) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 963857191810515078) (lf 900812289282998307) (lf 8707610890496253411364) (lf 963857191810515078)) (node (lf 100617327796375) (lf 9297969753449839362088) (lf 100617327796375) (lf 100617327796375)) (node (lf 729161) (lf 891797947497889800) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 8559964864919107715080) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 954870336271843392) (lf 8707836071577133973542) (lf 29140078370853)) (node (lf 4362592311) (lf 8265060173910305767468) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130534357884059662) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 6051207673089068548108) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 1107986672933322766) (lf 13355835527)) (node (lf 26941055082509) (lf 9297969746852769595420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 8265006136212335362102) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992019110461608) (lf 1130534359494672422) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171593) (lf 3187075) (lf 738672805482364950) (lf 1171593)) (node (lf 12282405043) (lf 8264961087021922041886) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771155) (lf 9298239987019668127816) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856946225) (lf 1130531064315183192) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 237595) (lf 810742501865848876) (lf 1044936279626416164) (lf 237595)) (node (lf 105565532897460) (lf 7822320299542938452008) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007699) (lf 698136016963354636) (lf 1007699) (lf 1007699)) (node (lf 974965) (lf 101164196954120) (lf 974965) (lf 974965))) (node (node (lf 8412526040113757855906) (lf 109964250038344) (lf 129749620490288) (lf 8412526040113757855906)) (node (lf 1581121) (lf 1135001672554086444) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 972858891627593748) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 9002749775282748817420) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1062950676525318156) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1135030259721961507) (lf 1044953873154637912) (lf 8486322021408760414342)) (node (lf 47833655336967) (lf 7822338317239982850094) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564517) (lf 972859991139221526) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3178833) (lf 7305649324896429572116) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 7822338307344378200092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120960038027404) (lf 9298239977124063477814) (lf 120960038027404) (lf 120960038027404)) (node (lf 110016382146554406048989228) (lf 134150821412912) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283283) (lf 878307490923020316) (lf 1062931982679670806) (lf 117110136283283)) (node (lf 101716973625493) (lf 8265096195010743402526) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 9298239993616737894484) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175186152) (lf 1108015261108060268) (lf 16175186152) (lf 16175186152))) (node (node (lf 10551960965571011592206) (lf 1080971124630487086) (lf 9076861023945032040484) (lf 10551960965571011592206)) (node (lf 1466539) (lf 9298239969427482083368) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1062934733606715404) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527037) (lf 9076689871766028861448) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 106501) (lf 3457321) (lf 6051198666989325418510) (lf 106501)) (node (lf 101716168335525) (lf 8264852999531353325596) (lf 9003056051943247773766) (lf 101716168335525)) (node (lf 5436416071) (lf 8264961099116549947444) (lf 5436416071) (lf 5436416071)) (node (lf 7449927719) (lf 90170356006948) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758734477) (lf 3375457) (lf 1062930883168043028) (lf 13758734477)) (node (lf 131403384971431) (lf 6346436652957855711262) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770662473870) (lf 7896161332227578953792) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307497500845) (lf 138004682702958) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838921751) (lf 864780749256523806) (lf 1071939182068891670) (lf 5838921751)) (node (lf 11437512784544503578646) (lf 8264916056523206393896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401685) (lf 698136016694919176) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576213) (lf 666607514862911496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1843357) (lf 900819991971561526) (lf 1071957877524906022) (lf 1843357)) (node (lf 8389107757) (lf 7822284272944942678060) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 138001058480142) (lf 6510338135) (lf 6510338135)) (node (lf 8523751489) (lf 6124958620587021942796) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 9002749776382260445198) (lf 1543626759)) (node (lf 3154485291) (lf 9297933718055750565916) (lf 9076861061328427384936) (lf 3154485291)) (node (lf 57730333810761) (lf 7896161325630509187124) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161833) (lf 138001058676774) (lf 7584161833) (lf 7584161833))) (node (node (lf 11745353871) (lf 3162479) (lf 1098959680724140052) (lf 11745353871)) (node (lf 35737416605737) (lf 7084333437505344225310) (lf 35737416605737) (lf 35737416605737)) (node (lf 16309199059) (lf 8855355999663247949896) (lf 16309199059) (lf 16309199059)) (node (lf 13503584177088541540398) (lf 138003205521488) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7896026205551422750854) (lf 918841537642201128) (lf 101166076002340) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 8264961092519480180776) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 972862740790706184) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986667575) (lf 7305649318299359805448) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274414894044026257412) (lf 1080969474624847936) (lf 118759604551728) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 15101305049) (lf 738675560972320788) (lf 15101305049) (lf 15101305049)) (node (lf 3227907) (lf 675616915288408076) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 8707754993589701623822) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 7822239228152575868956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 7896107283534492270646) (lf 1679563) (lf 1679563)) (node (lf 1080992018976014504) (lf 1130538757541249062) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1543675923) (lf 3416479) (lf 7969732112650693017622) (lf 1543675923)) (node (lf 16308953267) (lf 7527136360068471586846) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 8855392030659290234956) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584210993) (lf 1130534362850115672) (lf 7584210993) (lf 7584210993))) (node (node (lf 1269907) (lf 918828892922937388) (lf 7969885242734605287460) (lf 1269907)) (node (lf 516157) (lf 9298059825442386935848) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 738675560435449868) (lf 1810635) (lf 1810635)) (node (lf 974937) (lf 1044909887320358920) (lf 974937) (lf 974937))) (node (node (lf 1368103) (lf 1080976073842098252) (lf 1062968266563715120) (lf 1368103)) (node (lf 12953575609) (lf 8855247898978539700270) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 1062934734143586324) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 747674509326467084) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 8707754992490189996044) (lf 1335435)) (node (lf 22542605918217) (lf 123158389571680) (lf 1062977067757174888) (lf 22542605918217)) (node (lf 12027736550504451858438) (lf 9298077843139431333934) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241445) (lf 1062934734277804054) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932939) (lf 3342675) (lf 8707601874500905631764) (lf 42333143932939)) (node (lf 26941189316623) (lf 8265096193911231774748) (lf 26941189316623) (lf 26941189316623)) (node (lf 129757137707148) (lf 7822320312737077985344) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057873069) (lf 108864000450630) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283269) (lf 954852741669879836) (lf 101165136740374) (lf 117110136283269)) (node (lf 134702322458773) (lf 963857190132301854) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 9298167937122211463254) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 1108016360619688046) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572064459407374) (lf 819754099167117364) (lf 91264834207782) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 8264925065921484406828) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1098963530625744908) (lf 6241755165) (lf 6241755165)) (node (lf 1139548160517701820) (lf 1071931485487497224) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 675618012652552206) (lf 9463472261)) (node (lf 128105521160359) (lf 6420223628153316507676) (lf 1062968266563715152) (lf 128105521160359)) (node (lf 48933703852103) (lf 7896071253637961613364) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750407) (lf 3195235) (lf 972878684514615316) (lf 25840603750407)) (node (lf 855780147877691534) (lf 7527028273677414498334) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078755400) (lf 954868682575216704) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8855504637150434525356) (lf 138001997496390) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488019) (lf 1080953531370700830) (lf 8781713111068560949270) (lf 100615985488019)) (node (lf 101717107957911) (lf 7379481348182792060968) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 738675560167014408) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461493) (lf 7969660047360073564168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 303139) (lf 1135007172595253302) (lf 8560181054193896308774) (lf 303139)) (node (lf 12953559197) (lf 9298023798844391161900) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 137998239399950) (lf 6376054815) (lf 6376054815)) (node (lf 1024065) (lf 8559928838321111941132) (lf 1024065) (lf 1024065)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 747675608838094862) (lf 4764917767)) (node (lf 15772000427) (lf 8855220867485170778140) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 963869284760207412) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 137999850012710) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480971) (lf 3342703) (lf 9002983966861419020308) (lf 10671480971)) (node (lf 11216124826914795126824) (lf 783713205037154334) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16309182611) (lf 8855392028460266979400) (lf 16309182611) (lf 16309182611)) (node (lf 132507192058031) (lf 138004547862608) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972860937) (lf 1008913530189774888) (lf 1044925280483147812) (lf 5972860937)) (node (lf 9076626847213796245654) (lf 7527136365566029725736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687688) (lf 1062934733338279944) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805995245751) (lf 9002749773083725561864) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517145063557) (lf 105564056043584) (lf 134152767569968) (lf 99517145063557)) (node (lf 8523341871) (lf 8265105209906579554348) (lf 8523341871) (lf 8523341871)) (node (lf 827427) (lf 85222083657748) (lf 827427) (lf 827427)) (node (lf 3449251) (lf 738667307924226060) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152082650513412) (lf 3547567) (lf 1071934784022380558) (lf 9740205152082650513412)) (node (lf 90673421238057828838834188) (lf 7527136358968959959068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 900819989488533558) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 108862053597232) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 3359103) (lf 9076536757075279380502) (lf 14161207443)) (node (lf 29140480991253) (lf 8855301933377975222302) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098997070630109332) (lf 8855446073854818779212) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129722695729) (lf 1062977065811017832) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10478020865789331144716) (lf 1008913530458210348) (lf 9076689887159191650340) (lf 10478020865789331144716)) (node (lf 417835) (lf 8855355982071061905448) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 85221546786828) (lf 1827019) (lf 1827019)) (node (lf 7852597337) (lf 891813890416492552) (lf 7852597337) (lf 7852597337))) (node (node (lf 88859811084653856798556166) (lf 1008922875703066708) (lf 1071986461069115440) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 8264961095818015064110) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1098963531162615828) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 101164465389580) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p40701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42649d08e391c6e1034240848f1fca01140c48129024649cc00e80b88bcf460c9d793970bce46049d993c4a78f461c255904ea78b1ddc8c553b38bce46049e1914900a64e643f388f111064ecc8b553c38c86071c8b5823f27830d2c10b53bf8062103a2f3c64307fa117c21985210a3e43d402893990fda1fac43988b511be20c48c5861b0cda19cc374870f230e456c3d186330d9e179c8b5823f22914ef60d78372a77318f498e53afa30646149cb93af23024ee48a4805327321fac45a8831277a0cb402981c10c864efc8c5863b277707fc9dd91870542456a9dfc7650e3a1df48c453bd80a607043f588b5106208040fd86372776461a9d9c031081e4dd427493b323120c6c84c53bb8956413c14f915aa77346149d791810c864e548b553b79016205a9dac26307454c369868882a76700c4207937509c6462430e876aa75f190c1fe845f0866148428f90f5231601449cc87ed0fd621cc45a88df10624ebc8a493b1838218ec1998200a75f190c1fe845f0866147c8c581c722d608fc10a867505361ba437091870cf618cc3695397a2ea4e5c8c153ad838218f410053ab8c8a4b429cbc031272e462c9d4c63926394e86271840ea72f4e5c8a493a1274f0d2c8b553a580624c729d1c8f71172174a9d0c645038e085c11f916aa72f0154018939700fd4e7e016931ca73b0a7c0ff539b91de1f949ccc03100fd4e5e3f6887311264c6a9cad2d102ba43d29c9c189008a4b929c8c6390a0e107a9c7c77b23114e36323938b8ef64ae48c45389881e4e1e94b888ca70b21cc4495383801a005c27b831b024d4e0645a8830a6634cc4440537f8eea462a9bec5fd0dcd4dee28e85190b1d4de620e92f31189179e2f385e126ef0a840ff53758c2a139c20753738fda4dc6439889308394dbe26a852ea6db036c827536b89d2103a9b4c5610846156a9b3c33306554d96017802b1fc94d8e31c850f083d4d860d29338a6bf22d43f5535d80ca022a1b0c64d00d210ca1afc35f071e0d829adc61d0ce54d6602b808f00150cae0e0832aa6af010c034808aa6ab03049a9c82f26a3238c3fd534f8c0617dc9a6c52108654d2e007800d02994d26006814e865718c402e8200864f0cac1c38326a52b1724211852a975701d494a415582aa31141db8ba282ab0eb41d383a9175505460aa801702a14d1e0e2804703d91d3623b84ae8e9303e409046c58e9a17bc3a446c18d8a17b4360483f91c220fa9a2c72f0e6632f29a1c67d0dcd4d0638e8746a67f0d1c1a083a284330fac1f68218a67b0fa41ac533b8c0a009a99cc0f9029d4cde2f585ed0dcd4cd626f858ea66721cc466533191de222c20e41d3837e00d413a81d2a65f0474192532d8cfa1b0a3b5c71d0e951d9e3b385f70ed54cae8f791f10dd647b2994c1c7264f193c10c532587ca4aaa438c38310fe21c2430c8ed10c14c8e3a98c94a643135c392531f83920974013531d80aa4c0a98dc63d08394c66030841ea62f071c3258606a62b22f43f253138b8a12ba988c23d0c96019c10a530f80fe208e411930d91e21f9a426c8e310994c2e32e81ff261322f4462530791de2122982d2f3112d4c0e20e930180fe222c97fc8ef0fc94bf63b88eeaa5f7116c2208d50a5f3096c15f48a391da228a391c6070f1a1c8c2c752f78c7e19ba97ac38310ea240443348eb837e4a440eb47df8fbe23aa979c8ef11154bc62bd858d092d4bbe0df81d2a5d31e3497452ed8c1a113420652eba5462092974c71f0b1d4b9e3a0879ca5cb03e409152e38b56125a970c17107b204cc0cc52df8e7a1cdc30352dd8a2622ac40c52db8f761e9c69552d9a5b2333466487a919954b6696c8d2b0f5a34a296cc7b70f8634b23cfc5b10f3d4b5e3c5879d0f3e1c743108606824b04940078128a5ab071402186250632090c0f947d580161f543e9480391da200a969c61f047619c2968c1c7069208fc10b52cf8c1e074a966c51f08654b2e17b83a2a5930bbc1ad52c7a41a483c3bc9214a58b117c38b52c381f2054a960c4d50b1d373e2d5858e91af23bc46b4dcd9b9e37342c752bfa576231a95ec8b5110d4aee4788822a5731c743b4482985fa0dba3eec7dd105102660bc8098a56f169440ac477092d046e08d8814a56b193c10b52b3838e0862958c0f902994abe23b84b2a55b03a4162411b920222da08ac11b022a009a955c25b05894aa62d584faa54f071c3288218a54b2214951c8e30fe5234647188d0a5431c743a2529f8b4a125a94ec5a725370f1c94cc78b0f3d4a5e4788882a52b194410b48a79202229a949c80b117120ee47b883a91571f7c4555291910e22d4413528f8b621272946c3bd24fd4a2e42b88ed10194a2644188f1118d4a1e32b81cf22bd4a1633e86bc8cef096c16046758cea17ac33b52838c8e1d92164c363072e0b22940c1c903960e8a93fc25b052949f643b880b91ee202a93dc1d907860a3a42ac8f710a949e61ff84010b1d49de29b84cd09d949d6186926ea4e70bbc9375271875a0eac549526f84b60f0c1d1526d82de16840c147e38fc6229c289526b85ce0cda934c821117b23bc41547d18fa222f42f4484791c2211a421c9011085499e26a84fc91eb23dc47a526590ea498e4808814a4c3241c40ec8bb103923fe48088fe8fc31f84408447988f2125292fc687073a163a92ec47d0959) (ReplayFast.packedGroup 6 0x1082467d15b27f23d648b59183061e45d412484350ce6186c8c2935b231217bc30486750dd21f4c031904f00ce452403290f5009a1e4c46793f30666462a9f9c32d0ec9233e14f863d0382080c41688f1119e4fcc139848f0d314fe69fc9174a80f23c446744218842080aa01c4770b1d12d6120808a896312c42bf84b4a77b063c0a747d3a2ea1f4c8b55389818a4b3647787f691b7238c46d47d3861e10d48c1915b280609249ff808b213200a401f8fe5110e18a4322863f0c8245248c3918b05421f4c96690f4a6b309cc308848f279d4b369de832d27111f4e0e0805f01ee0ccc101882d11e21f4c9ac93e8910f0c3c21a91830cea1ba4339935b0c12186c8c4918504e6123c9668887116a234ca02c7930d31500e9fc8f58a8034c1c16f4421906621cc4498420a7c707049f153ff8082022a9fec6d3106621cc46f52cd8c124b3401d8410a7f700fc7f253f9887a0c3a433c90110ce0e0a1aac43501150c3e1aa830f00de413c0348f5900e643d403a9149009a4ebc8ad81c104460a7c9cc87eb116a20c49ce81fb0c760cb48c593f18a3e1d9a187c355230645d48b5830f00ce4524031904f22b60a7c026806521ea18f40e0824927e24604284841f111a224447888b5110620c4101832d06e2056c84c831b23124dd401b93f381e23f929f8c0672292018c827915b053e013403290f50c7a0704124800d002e38e423280f11fca4fcc84c9383231218549f88203065a0ccc1b8837323160c540da8641024619cc27a92e70c36461414c849f04e6123c5e9c79317a54fce07b803327e50c3e8c1835522ea0c3c8a4863d1eb24fe48ad806b209e013411188e5273b0704111939ca7f33d6487a8031061e45d48a4804d279601fc31e87ed0fd621cc45a88931062107c09b93aca78b17142ec53718e3a1d8a966c61d25990c3e7ac807121ea4ebc036904f00e243d48b5823f0c8a45d40268019001a005c018815921324e0c187918906964f12187ce391c6e0dc41b98213061e0c541f2829b07460adc8c385e5111a223c47888e311061fec9b880c50246023c0c48fe4a7eb186c33e870f0d7d4dc636793a08a07176c20e435586aa3d648c1850326e14f1e0e38baaa713070407880ef1fca413c047829f00b2080c3f9d3530189140e321846322d609249ad86750ce6462437486090c3646140458029008200fc84c8fe509d6123c2078887110a22d447188d30fe6140c139915a8a071a5c052867b011e4f1a27fc4ff0aea140a9c2c3bd051d4dc68ba83551eb2460c8b58249271243d49d5914926e211948c080f11fca00dc9c25371a71243d49d591490492022c124863d00c207049de80ef065a456c827829f26e14e26124805f271211948c0850901e23f9401b80ef22b6413c04793f9229218f49f9829f083e04b49fa888ea7f3017c0e38645042e08541a5829b23164fb49b1538980be092404580110052010401f90991fca03dc077915b209e4fcc8a48645042e19cc9ad834b0c1246248c584eb27124d8a9fbc50502a14e1631e8061038203bc8ad904f011e0a7c9fb8373035e05340a880f50a0a002c20f93850fb54fde31e81c1065a0d34101918b10664e149c853f591c61fec06053bda77a4d2a9f9c63d00c20704047829f26b21f6c3ec87d310e622d4478889310621fe420f8203027a03029f8c63d00c220b441988f110e6220c449841f0a0a157401b93a0a7df10749f6c0c526a2223a9f5c5850afe14aa9f4c0ef209d4f9e1cb82bea7cb19bc30382630db60b129d9c88311e201849d953e383fe0b84983d30710554f861c482bea7a3190c30481c7047e2eac339834b08be4f429efc1a1095e4f762c2852aa5a34b449d646cf89ee1b3a9edc3f9062a0dd29ecc52327af0d340a853d586360dd29e9c34d06e506962d181a50bb14f3e33d8696a79b0c6c09253c98a0a1d9a9a6c64307fa4d329e1c5d709ea15829a6c45f26994eee2fc85fb004d4e6e1999363275a4e069c08890a72b17242c752cd89d646222f3c3fd0c82117c96645e58c6a10721aad1830bce0d542f293cca6e3080c968d371106517961aa821b0c121914339916b25a243d430891850bca45d422f93ae91cb4e6c41546cf8c2a46221aac3550bba176c30488e5272a1b3c9e845df8e420e8a1aac5db272a177c1aa914900a64e643f588b510624eea1aad3c327290d461a8835507451b3e32183fd08be10cc336851f0a421ba4387918b21ea461c02893990f461fac9e786cea72f176c98e5395a2ea176c9d248e58c22461246ec07f02ba057c014936522d643d484c818906361d222f3d1830bce4e5c30d821b11ba190c339845f22b64604111916b272a452246ed39722ea179432293cc8ebb1dbc8c446d182b243d22f2d3c9231618e402a861b043619bc374870f230e456c3d1822322d6452496881c7042e085487a832d05364d8c2878891116a237447286d10bca1d729e4c21b0c82456c111916b22920d2c9d3c1c7042d4e5e9cb93c9274e4f468c5877723014e9e9e686430436071c9d38216a7934e5c32183fd0436117c219935b0a3e4f229b6c0c526d94f3e45a88dca72f45d48c2821b22d64e5c9e6d1492797088c8ad53c9a3124f163b7918aa767223498d539780aa071c32292d1042e085487a834b0686462c9b1888d11e2220c9cb53af82ba46029cbc03102b2)) (q (ReplayFast.packedGroup 6 0x15dc25947f7834a43d43fb805727d11fde3fb90f522924c0445f48b38ae20e0c9c188b2a603069402e93008fef001c0d2916b261646049b687f6a6671b8438b504f8076413a985c1a5260318cc003915b909e4dfa467c2252615213e23083fd0a3e0d82319c00722ea10ec003937722b6001c319937e906719f435d4633a66645ac319800722ea18bc0d2936d0a460d348a482252616233a319d15b22ea001c21d90f5000e18cc8a4860d22ea001c112862f109e21cc41993ad026e4c02319d16b034a4db4319527387d249ca408c81107064e0e45d886ea6f703bc2584217847a019c0e393110c960adc15d8216a6ef1e048c0536d80ce08f4441536590e620ca10bc217269b0cf41d153338c1a001a993c47709354c2e0e082a10de64c2a980c41f112222d446587090cb94bfe33e925ca56b071c1ab92b4a5a31614298527d853603128c3c34b06e546160e3834b0c9e084a8c1c12d0185426623b84ac82530c540c581289107071c44148cf919e461a450c8f71141413e306936a9eb349f41fa48bf917e460271cc64f06964ae25d5c4eb081d08060e08200834b06948ad48df865a4b4246ec3c70745233e9c68006919b01c40e38357264d213e44980070a3b18bc20e41a59eb214740d28505109e45d4003815d21ea14a43fb48bf8f02001a445c5dd0cb9213e003845d045e18bc02a841f111623bc3f2877f11ba46220d2c0071eb214740d2916b02ba43d4039815f21324b0c1a687f78ef2462a3e9c1c71755141e0708026834b001c7ac851d0a66194c8ba846f22d61f4c1278007045e11745b885072316142487a834d0a66054429d853916e606945b747d38fa6057487a807106924b0a3f5c509083d1b460e093768a3b3d6400384550fee46047ac87eb2132147429086d08a3b3d648c0851d0fee1fac84c916b02b243d431980730c9a4f4c1a683f906e2054c95c80fd06511fae3fb9181119e45ac3fb8f590fd643d403980f902a60d3431947eb80a222fc8a48007045e00c403f80070c6208bc3f687eb10e622d4466883111be213a5d5c349175538de318939c91bf001c2559187110f183431586f30cb91fde3fb9180909f4e74827482ba74622823fbcf5922ea015400384490c5e147411787f7229245ac4158505083e224444588b511de20c43f293ad065a0dc442790f50a46462c3b891890636461484c484f800e056484c831b271d20ae8b587f7229245d40038f590a3a20ac87a937f00aa001c317822f27b24f4c0d083ef209e0a7c38493e290573d64003865308d6056441590988fef45d47ac8055000e1124317851d045e071c8b587f70a0a107c44888b5109e221c87a80710692085c1b982110c960fbc14d91870de60b82441c64f27811fde45f916a8a3b001c3298253049e3d6411788df21ea01c41a4851d07fa194429092a70866054414d80e9086a063c827804f0062032403f92ff0fed1476003865304a6237c87a824f1eb245d42358055000e1124317834900e2071c8c18505083e222c47787e52602426407c851d00aa38e471b93c326f649e4441802926ca024c013530180aa001c224822f230b00b403f51838abe3f960d8815091bf001c3298253049e221c45f851f26fd23661a58766919f147c319c6332315221e7ac815921320144003865308d6221a45fc00726fe001c327834b2715221e4158031000e45d431784490a0a107c44588ef0fca08bc03f4883800e18bc224822f10561414980841e9057001c2ae84f7271d1fee3f693330cb918ce3ba800688434ccc3f6430f8b4a500a003d15b061e10d48b580071eb21084034918304924ffc84c8643110e4fec0454007800e4f2c8c18421061e18cc87a8073269a1fea319c633000e0ccc8c593af0c660cb49f884208c671084187918308a6460431990f50ebb01cc9a64633861e460c8ad875d08a6460430d91850c3a4624304800700a6070421084351c7238dc415806f209e0a7c0fd882d11e222fc0ac9099278618cc8c5863b0e3617a433d9187085e157425384a1109313c42c74633a3061d7418784532302186c8c287030c6520ae18791830eba114c8c0861b230a18748c48609000e014c0e084210c860ff421a8e391c6e10cc2f385c90a2e462c31d871b040220b44788159117e42642f493c30cf6163c25091868ebb0c3c3ae87fb88a646023e9c15f213112a6254858e8ebb1fec8c5842122d61f4c03990f502b242649c1875c8fa7001c0e080530ff6462c31d8201106621cc46f830f086a460c21086430cda1ba41fe8e391c6e10cc9a685c90a2e43d40ac90992786163c25184a1209e461c14f87d28ff70c3c21a91830842190c33686e90d9e43d49d78633800e014c0e084212306179c319806f119e07ea367c3fd00e614a42194633905e238c3fd882b11de212441688f11106001c029918308420c3c21a85e70062147c00a800d00e601bc87a904f053e031416f808f04ce05647f2855d2132062427186cf001302e42408410800f45248b591830842190c1878435047e4d6c8c48075038e085c1a5918b0e36085414d86750ce64f4437486e10c36461c8c286330cf61b4c46c88df11e221cc45f87fd0bd2001c004936c919f0a7c82747d38f461b5a210c7d3009a45d48c193f91eb20194033806321ea452482781c10c7a233c31f8641230e462c155850f0666) (q (ReplayFast.packedGroup 6 0x4e8c02080290962230c2e6874d1c7a45ac1a4864b042a0a6c8b4805b02fa03243179351111e107271ece3d26a6016c9d58fdd229a023c48c915b01854eae02d9189111e4d4406180c9011e0a7c7ef5353a2f2451c11291589c7b38f45b6931126c1454600388ef001e00fc98593a300ca10cc47093af0c52053c0a9818f07d6173425982c708ee45448298fb5208e4124245822516d945469a993ab26c245448a182a5181d4eae9d68225053e4eac7f453ada2c63f7c15593ab8916303a9a9ce4116da4d4c9b053a380ca4e746099155011e10cc4708629273601640a78153031e0cb4061938f26a20a7c9c1c82f04054e063859048a6c3122c7ee530b810a23ba984d28927814b9e98493c0a587122c7f05155886e4c2a609c44d1fd1297e9e0860d0076231c94b840e91df0194045806511de233c10d824104924514825915722d218f414f805903fe20bc9a880c5011e03c47f048ef80ca01e4003808b01e2297c60988ef047a412c8b7915722d21c2c317805b083a223c43784c70b9e15342af916c91df086c71e915511de4d842e7855f0a1945568a1915526224b9c19692c2a6c3153447751558c6641248a18fdf03824624988808f0066224c19687db01ea054a609c21b0256001c21986cf11c24ebc3148e4126fe304c299855f037606c438b8b0b19ca32940b485bf07a61ffc9318198982709348aa8c1320a24b3e829877920b145568a5914d0ef24552609c21b1c82016414f935303fe063c417815126a20d1406282c7011e304c29e8fe69c8341248a191631fbe01649674a5f80ca022c10d80f1000e297c9d693ab274638f42208633229a39047f44a5f80ca0ff421993af0bf6297c07c9361004e4dde23f84b294bf001c03280f10116086c47084330c524ddc12693af0d9e4e049bf855f036e06c438b8151068a0d9c163939b14be0a7c9ce4a5f94be30a46198bf702161d4c8515381a71e001a9bbd37727064e0402c829f03fe20bc9a880c5011e3fa422b8fe691df23bc829904d208e1c2c9e8d38b231123be47784c7112e22f497993d122f246248a653d1a796451c319851ca797016414f863103fd23be47b870b229a18f49a988ef26214f0e43784c6a783183432e53af8c9210ca9d6c23d22de11048b453aba0a6110482653a3a2b211048af539d889a414a9cdc44d22994e3e226915ea71b18bc385841d27174c142635383a0a2115c8295381a296115c8a6535380b20a7c0ff935301914dfe38586f923254dde8ae845722bd4c468c493812569413e31d93e29c830a7c047863d24bd38f68268fe3011e451c8ac829f00b24c4406280f926a2054c417832d03f5246624592ec8a1b18cc828915d25a6452a151c05b25a50a76827918882fb04ac8af90531c7a39048ca8fe9213a016c31c808f00661074447889326a20314061829d0546063c0a780f50fb6070c4f3850d0332205c3eb83a502fa063448c5359a52e4bb29a7c0330fa94c860d8855ea63715f42c284aea62345648269147212e3f8c0e0829f00b200cc04780c50ff24d4441781fb065a054c07a87d4a61711348bc53018e1e19b2053c0a7004d4b9e3199093206e4244969d1890c7a0a7c82752cf811e0aac92fc0c526a607fa827c89326ca07fa71bc64b04292406225843722ed230e2b988c28fe71fcc10148f7a2b21c2c8bc48f18b8a1d32477c18f11db0cb40a848e391b61b4a470c6510865233e3218432918715dc25748c18c62233a45dc78f24bd22d60278e3691631bbc9ac48af80a64e7244fc0612735226e0df92ce90ff1e2c973418382de060a0cac1710329066e0b8819a8f2b1e143ca41d7837e075a0eac1bf03a906160b78184830f05bc0c3417f82de05fa0c0c16f0301067e0b8819e833305c40cc419782e2065a101c1c1040507ee0e081fa83ff07040ff41fd838207f23d2c7870f4921ce228904e903f21fc40f481390fe204a403c8bb100d1f6e43987da8ffb21cc3fe47ed90e61fb23ecc8b50fb1224645a88908feb22d43fa489591c2225241bc8e1106d215e4768856906b23b441a486b91ee21aa3ebc8f70fad15c6480857090bb240442e486f91c6226a3f8c8f10fe11f3e47787ce8bd3230c2f4486d918217a22b8c8af0ae121ae458857089a7227c269438390de0e0a434c86b0705214643683828faf21a41c142ed90a20bb2005c7d700151f3e3e7800a8fb31f6400547db8fb6002a2f2c05b0bc94ae6039934ea56b01849d6436187fa0d8210cc1c704314a9e0e39310a3171e3499041d38c26074a8c4c06126351e7e3c5879ea2eb1914969410182ee0402392c78d0e4909960e48264842b071c10a4213838e084a0c6c173031907d60e281f483e707140f941ef838a07ba0f8c1c503e108460e382108d0f1e3c343479d8f161e723cdc78b0f351e663c5879888670ff421942fb83960bea270c40109c107b60e281ec834f05d40d347a18f161e828b5c07125691b3e32686cea29301c49d547f780ea4a9a319c05b00c2411a14cc39707220d6a0d2c0270bf20852003c007053245d43198061229206943fb806522d64ad49bf516b853245d431980612292069411e916aa30313542954299834a0a64003515ba59a220214cc29922b64602065c0cb004d43d611e87d285331fdc00387790efe45ac8c591890a5219341a692b885270a4c1c48298917f) (ReplayFast.packedGroup 6 0x4f0e19682fd06d94ef62d285d8a73b16ac9c3c47709294e0e2d38798a703230c2ec535391864f12973c33f02a545f67e7815b1f81456e439915aa2d30c6c27c40c3811e122c06188810815030e96687cf018603d49de515b8ffa3f02879c08902f942762d184faa12f4f2c38592e6a0b306240925057831202623f9c5a5092918ce442854d10de13021b0c5ab102905f6003817d0fe60d8403388e10c6640ec826805f212e022c014803f00823ed481b848b213a414c322935b2096415c9b6861509d64164208938726c5427602f93f8a12f019c470904d0436090482990490c5e339638593c1118e4a5c07887fd1f6918ce1b080670c66090432282150cea19cc30d86e10e2931ee062915b081531de8798fcf00b6023c245894fa7060312319c36100ce23843f9817d000e18cc02b8c77011600a401f8041129e279c63d936d19ca45f47f4919509164d8c386930509853396672918d20ab056c84e4ce58c5e1c2c20e888d111e4a5c43784c70c1a1ff420785431fcd31ee8b793f91fc1279e8af93f91fbd253e02b91791fc6425c3fe848b011e03dc4408885259a1f3c95189e7129e029409a80c10596456263bc00702fa1fcc1b0863300ae019c470823d22d22af463b917d22dd31de8b7916d0c5e1c2c20e888f0a9a4f0a583c11702012af68af862f01e210747ef888d12334a5c3fec037123118ce03388e10c66022c01f93f28c6708f487843618ffa41241b08e35209a411c0be903b0fe6001c8c4888f10de2af467280f11f6a122c31984c3065a04dc16e888b035e328255ec24920951ff63f9817d0ffa2c1c876914301e23f74047805b157a001a583c7fd00b605f43f981c10c7a4624446889326ca2c1c07893ab026604b4101829f017a3f7c01b87d498271ba42614b0b8c2a103a583d189111e4d4402d90ef053e031404780f11f9d1ff61b08e35228e456414f817d21e6015c00387f30ffa03c48bb8fe3011e122c06292cd112e17442604abda6c200dc38693a3098604b409a889913ce1f52471c0f11fc5222e2868b07026631da286c137026a2baa1b0c7f302fa001c286903b208e414c824870b044a0d84826888b16e22af428481b10abe4142445c50d02fa411c3f990532092222c003436180d20d82445c2250e1618c481d808106c241348c492f3118a4f021b0c2250c6201741b093af20b241549b382a1118220bc2ee88e28a1b1fcc0be800711161434078941d00ae33949a98b0b229a450c317870b083a223c437936109852c2e02b8c1323124eac4498133026a4d94101829f22be4fec7ef450d91161fcc0be8007283a015c10d80f11616143463d914d27f63f7263dd31102664eaa286c0570a12143463d914d228645f6317870b083a157c44785cf278531ee988813d27552c2e8bc914722b23f8c318938e91171fcc0be800700d24ebc219862918f6022c014803f0082222c38b917d26fe2c2a8bec05722be450c7ef90930382023c48c80f71c793396672915515793906383915e911743e4876888b044a43ba55ecb71026a2af2672cb71026e2d4a63dc069086618a49d787f302fa001c10d888b01e239049bf87171617339409b813518f62c2c8aac5cd21fb0fac0d34901853e07fa445d0f921da43f402c82ab0de207fc41788bd11b6231444586d28fe71fcc003939d1c6a4e023f9c0070fe6019c4708901048219149ad941926da10dc8be876f22fd24063f9806711c245523f9c90102fa001c3f99409086e1ff2a01c38506c5002e00580c48ffb015c0788007228e45647f1829f0e1a023c2af85cf09161ff4062539b8dc212c28aad155000d4e3e047925e982718c431e91788fe705f4003806906c2233c9d784330c52500c02b938f011600fc9cd8c13011e508415587f3089a4652a10c44d23254e3e003817d00d2233c21986292806015c10d80f1271e304c047939b24bf0a7c92f49019202001a3f9c3330fe5507e32086728ffb13143fe889ca83b43b402c90f321f243bc11292d2a83713a452f5419886e45a2a0bc64126e150560e38026a827071c32593a7004e504617a8100a81f45bc8a2822522ad50362758cd4a817176c2065409886e43ca005d3510015500e22690f8a7f700dc3178919270e107a9fcc037123218bc99853f39f9e43e487993f18c5e016c01b933112314c8643788849203240403488cf089611348c6530b9f9e14247f348f791ee130a71ac069119d23be7198e350b1d0b261f482c88ab30e5c1b1417d800e0194477800f005200fc0be9321029e054c0c7832d261615649e98fb52092122c31993e9a292412a319c633208e4c448c4863d111e224c437936509860b4c10153d380b64eac9d1916b0c8a085414d80c90ff24d4494b888f083a176c31c8ff1275b122c20653a380b63f749b0808f01864e0e3fc9351252e223c281c5030819156698588ef001e01940a7818f02a64c840be88cf008200fc0148007209a3f8c84b808f091606c49c18645042a0a6c2ac840b11024b34063455989c613a42ac9176a70745648268fe3011e0cb48a3916900b20a7c1a680c122fe4d4431d9382a64301940be88cf11de003c00389012642053a9c0c437209905f600388ef001e00fc9d1802902fa414c7da848b12324546442886f2702130a71ec7cf110105f6985806511de003c0a9832d029e063c8a88007007e)))) (q (q (ReplayFast.packedGroup 6 0x45ae95d88c70cb9456e26a9394a2a300f430c9253240203bc078908124a240d4225826f0916023c95250f391121f740ea50a38492022a829c26f20a5425e115821d24ae42468e891492445415614481ec9c6f10d4900846324ae49441128e369f9f0a847e7923aa0a718649779291081d4146322861f274e08540f9927303e141361c88294a0771dfc92d5037808607b27f8c5c9255d3fbe3bd925a9fdb4aec0ea4fe789d24ecc2074fcf8956496271bc63101d640d438380c898ef494463b9081240236b6318909698ef0894900449f8c62089c0ff4499893215dc24f49e78c7a0184150829c909300ec9f947eb8ca2036c10a4633857a13d632592b282fb0af471b40c9a6121ff2063c4f51091030e02f87ea8007000c061817d000e18cc82680c92076279c063905118ee12c46d68dab042e056c9ed90369c9f063c0de4c778006412a063c00302fa11948298007086a031a4f3d03b00be10d410d824120a64124317870b129f4de49e040c98006030c9f48003018643cc003817d019241448b592ce819310d423280c88c67000c0be8435000e118c064d053018f03c47da848b22a21ff2001c0c30192090403380f10c8a085414d817d08c6119421a800713ce016c063863300063f9c047848b006e253a001c0670482191410a829b01e2016c63b930b1f9e35dc6bc841b111a223c94b9351018a056c0018fc126ea3fbc7f0831b042e0fe41ba4c7780b6023c01b80c518ee4d44284888f0835031e4f3805b000e030c064824100ce03c43228215053605f42328435229245ac0638fe72322023c31c93ee818f016c7279339031e031c9e99351006e223c9c88ff09c9f3f8402d808f006e031463d935109d2223c9c890a293cf030c064817d08c609040788fe3000e122c21a84b122b250aca11917a91db1c34261463382fa032423184b08193030c0be84350192104c02d88ed26da03c431991951fd218e4047841d111e4d44062829b254e12c2319c0070192016c0be84350c5e1074447886f26a2223494b88ed018603c43198e4f098e173c4f3860d0ab6138c7f692a705360314001840e9fdb016c317841d111a4a5c9f88fed081e000c2854e4f81e2393a319c05b086a18bc20e888f26a203c49b686332122023c28580c520aa0a6c95350919fce1de47f85055a3321de48c74e4f8e16129c7ef92a7011e49f2476c0c9000e05f421a88ed22dd381e1438681012131ee047848b18f533ee1f183fa91ef00dc24585038986226444b929725e6140a476c05b0c5e1074447886f11da23dc2614abd8bba424247bc0f1258523b638591568c6723b48ae450b80b6179415293ec894f1c2c378916284330bbc19041298c9e0852064c17d086a001c064853308c22af40788fe30ffa122c442886f11ed032610c80c922f245dc061936d0ef245fa064c17d010e001c0618219047a019c07886510fa6085414d93610186019c328936d047a08549e3833d06861f4c064817d07fa001c07881c7086a18cc38691930942129c37082b70132009c0bb850b19f603ec0944cfb800e456c82a90f88a17001c2bc8d791c9e381c40a848b0a1633ea094c3a30b1e0fe40c581290b4606f28add15b110a21bc261848b22f9464e14d800701e21e047f4803723254d8655e8fe721ee023c3fe8057271222028c9cfe90916464a319c63322bd4d3e17b918aa327464c9bf84c31132225c94b88d7081a17742ed86d28c673f7c3fe848b0c654cc61318606a29b15f42c284b2843350848b640c984323f72063c0c9000a031a8a3c5830b1a12ba848c2a50da5411e2fa86ba9fbb17340d34ce58d0a02460488264957b2af48bc846522ed2af62308463231923b63bc915726da459a471c7fd09165022061c0c3208e001c0be88ed209a18f48248435157a414423288e320a52af60619047000e05f4476904d209210d438685d127a123b6824843508c6414c31888e3844a3392061c17d086a001c471805b11da450c061914b08ca45343178abd0839030e00388ed2286238c02d817d086a030c876850908362af6446888f0fe24d4443780f11fba4d8404780370986029416780c4818710d403280f11fba016c9b080372746063c99c909109d2030c20585e3266123b6471805b02fa10d431e9189111e224c9a89365157a11948a3829f0192080c476934f026643da9a7c8e302fa10d40039189228e223c437854d0e1a131a8a3c8e302fa10d48a390ef01e2462444681c100b64eac7ef808f006e04b43ea4abd82fa10d4471918911264d9444793510c7a016c2098abd053e032410188ed0266507255ec17d086a238c003805b1579451e8c4888d0382016c03280f127563f7c0c7808f2672053c84980f5269d23b647680c891c705f421a800711c6450c8a38463229a03c438593611fba130c99087fca8571844047803704e64a9605292a50819238e003817d2856456421a88e328530a7c02c9428a857016421a846108c603c4a158fe7231a45740478631044a497aa15d427285618c41129096a8570a7c02c8fe92853023c01b848b018a1fe496692970fe2225c20680a50986176c16c925ea84f1e048af54258b9e06f2093c4f9024d23b60c788ed0405508e31f861b0e1e19ba9fcd189111e21bc9fc87c7098550863c0916ea83312249765409a642130a9fcd189260a13029f9c4e90815) (q (ReplayFast.packedGroup 6 0x488ca16925b0c2e4fc41518faf210248040278fe703aa40d417e937500fe06243f38125252e4e82a17c04701e550b630e823f25ed4fce11d81f2a587085493993a6975718243128baaa4a701c41a493a6863f0124312831f03e54246848923b27e60a8c7d79081009e4804117803100fe4944385860d0fce4a5c20784e30fd221bc26385cf0a824da492950918c5e0a8c7d78449240208bc9d245098a124b0c848539fa73e43a2a14c60f1fcd4b0e3298718a123495c78bc23f244514263749081240203143258f1724ae49447e79223229245041518faf009e003403a923b0a1208a496191968a130a8c7d7844327e201fc98e87e70fca1fa42ed929725e621bc20d84c70a0a14242e792532742156a7e7c6e104293c66133860903e13c5e1518faf045e1ba4062864b009e3c6478b92232122084c9e393a705760adc91d8017001a50a48cb8fcf07460c3417d85ef03e5424691182a31f5e08bc37480c50dc242429e8c84d05bd3f3e1518faf009e50a48cb8fcf27a240d2a14c62f089250a2848c33d0686031432582a31f5e013c10a8015001a01d491d84490c5e42448cb9429805e507630787faa1233c6478b941d27a240d47e79090a7a318bc1518faf08924f42a0ec1ed03e20c4c2f6826507451a163428264a4b317f42f6874aa2d7183c31586f322d63f9a55ec02b009e01fa3e9c2370fa50316a0e8abd206a496406292570c5649f492886f10191508693e807e8ff71fec03f541d818a495c9f9c2a3272a3eba28dc51b0a2e163a55ec0c524ae0a8c7d78abd272b116c928536189021032828d27d054601fc7d74abda0a249f41518faf01da4204027807f01da420492c80c524ae18ac93e87e526be235c46592010de62af432e41a185463ebc0ac81a0a1230a0c1d15051854600c47d746d5862e0482062c2a31f5e0314028805321224502062d25105463ebc36a803101891b56151844f1f5d0316900925924a21be493e82a31f5e01fc3f4886f0daa031481a46d58916130a368c23b20a112a625184a88bcb18dc36840c581da480493e925905463ebc840804f054a488c9f89361117a4bcc96686d523a2191411f80c5011a023c81a85e5247601d49e3821506860b1412d93950312011405c848124a21be49ba807f098621bc3f45395a102488c1518faf24b248049b088bd0daa47448a49394a6c3488c9f882a31f5e013c93e87e526c14fc61518faf005200bc016919721d24c26122861f0daf0c5c0f945e5a612179236ac637115d178636a85e10dad4d869b0807ea7df12049f6c61908194fa621e841ca7b718649d653d38c6a4f46015931ca7570bbc1ae41a1834245029d1c63700a60aac03f9351a62a07fa93ed27d26a2495c1518faf2402088c11491d12446465c8a48049272b41548a04891912210729c7c6432713117c339537f85463ebc0ac815f22821d749294bab9756496a9bcd2cf24754dd61518faf26c3113c92852c384360a8c7d78f191e2e187c0f9936122824b0c9b2c07120a14d861518faf02b2488c18b90e8a6a30a8c7d7822f24014c2e3288214a4fb0a8c7d7927d232e08a4900530985463ebc967c44324a149f61518faf244649f4961d1d10446480293ec21b05463ebc900822f24ae187c8a481f322820c5c82ac15921d13f3e1899054854703c4151821b244608f48e892011f9e450402e824924ae18c41219197206a00d4137889b104222f4480908103fe0a8492c92bb118e1834255923b24a245fe38584410cb90a8e9289201206a3f3c8a0803709160a8c0779081011e015c8bf806900ce48ec8e88437285145fe7e79141206a48049ff808b21d2010c07b9197037e09bc3e787ef01490a8e1519201086a1184232923b24ae017c38585029f9f40d415192011f9e10d4232925124ae454624587fd0e16502284bc86f09853f3e81a8fcf24024d7402191970526425c13792512077122c24c8b329f9f488c900821b0486092411e919724ae4744307826f0c623f9c4108825257622f442688c727964204928870b0cba0b7c2208fce9fdb01649c74fe7806a09bc9774e3788ca010c123935c98ef18940f94355807a3fb446342a39e323c5c9299151232e010c15180691fce45fc92b835523a24f1c71b8651042a49cc63b81f09c6f45fc92b8fe722a2465c021925303e631de312903a86ab0a8c93e917f24ae0d5471b8c76a54b15cc297527d854601a47f39151232e4656021808aa3270f0c93f517f9fce0a8c0349151232e010c231808aa2fb02dc24c43559fce0a8c0349151232e010c1aa4fe7a2a2465c1219222854745448cb92532476464c92b844501e23f9c10d823923a245f415192009fcf45fc8a89197008640d47f381f3078646527f3d2532476464c92b84450c5e3f9c8a891970086189492d803726ea220497980c326ba45028cad17f24fe494c91d919324ae11147f39151232e010c900919923a246548be519980ce022a8cac225053e2cfa8c9d23b24a6464c21f9250a32745f48a89197048e187c7f3923b01e2480481a808f0a1649648c8c63f0ce545fe91d9151232e010c929920101de03c48409251206a016c21f917f24ae091c8c7c61f03e145fe38588f69fcf48ec044808322a2465c0218f191e2e119c828861f23a207cc911843522a2465c92992d5062e496c874861500763f9a8bec0ef2101) (ReplayFast.packedGroup 6 0x11aaa69d31500fd25e60f881c50be2009a4bbc17702f225dc4bc8026a9a3534410e82291a85534671382231a7d5336a66822b044a389aa66ce3f043a3992448c17702f22244a668026a99f16342bd849aa99b0e2c1ce8295038a39146cb826f0b1a15ec24e94c512ed531e044824e91230e2c1ce8295297a365c2c6857b093a2244a638e44912339a41fe8ec50c7a00dc2f881f10436224477f82471abe532e21e931c9123086c73483fd1d8a018431e843b0c1a224431e88cb22fe3b72a5ec58d02ee15ec0bc81c7004e0ff42f8849d297a365c7628037298e39140f8821b047208ec6af8eff08aa5326317931ca98f09bc4bc94c589163b72a61c61904de00dc1fe8ec5129209046af94b9887a52e2a60c3fd1d8a10ec115889b12ea2524413808926be357ca5fc05500fd52f62bd858d093a52dc2bd858d093a09c44bc94bb891e12246c554b980aa4202a5bc5f1296e09cc2478978a96f35dc0f882371b0552d66cd8d970c160e2c1ce82951afe05dc1c981791af60b04150896d04e235dc0e2802707fa361c030843b118125b60bb817912da25ac01354b384e235daa58c043009234cc6b8845514be13ac6cf86251b0608dca574197826a065a43fc5ad078e21faa57c31903dd52b605081848d3b1a743548606a737108c074939aa9571e3c341858ea95307240e382bea94f165c9b954a58282051c01354a384c20b12a50c6a70d36181a1bdc7390e7e181a140c5f70bd61d2a13dc28106f609ea968c5c925a212daa4fc5b90b762c0aa4ecf9b087a489aa4dc437089e3dfaa4cc2050585525e06a842f0961525628d84aea9270f2c3ce545d8b665172a46c3a9059a5232163c62503e90b0e16383910585524606d86e10589523e165948d84ae09f2a45c689253152263568494a90f081414c82c0a90b169c94c54838f621ef467954818c9e084aa3fc4dd020151f6217874ca8f70f0494c547980da0842a3bd3c7096151d61d781cf061551ce23f8098a8e3188c0f853958c424e5435f537d8bee4df2943c2d9250d51be103820d06e151b61348304a8d70d2403892b0a4c31e94930819ea8d3026c13f54678c4607baa32c1f90559518e31286230f41516ea2d830aa8c31504276545f8d364b5aa2ec3cb2531516e42b883ca8b31b8406d84b2a8af10c42585455899a14dc289545388fe033c04c54518d561a7c303543d879250f2a25c0af2895513e0ec8320a89b1914336544b8152009aa24c1d90495511e1778324a88b15fc24d54438ca61e0aa20c337287f218440c543d8b4e50c2a1dc64b042550e603682c4a347087c8d15437841a034c15f48a590262292a1ac62303e550ce2168606a8631abc94c542d84864652a10c6b1016e0a529f8c0db26494ece18d86c4a73f0a7c19a485185ce07e44288847055d4dfe1ef83e115b14de63238762a6eb4ba43a553738216060a984c329072e0a42981c391052149f6277858ea4af0b9c4335251860209fa91dc6450425488e8cb8160a40318940f751d182d6060c8cbc80b100140d6945830a9f5f01240f64f17840a0afa71ac61f03dd237e30c8fe68a13187c151c04303e106862318e34818b0a8c7d780310342031428484ab24760a8c7d792510886237ca1041a1818a1424255923b05463ebc9288443206a06843f292f323123c5c8e851418c7a07fa874c74b0e8a0bbc46e5081a61e3f9a828c5db03fd237e06285090546237c7d750358a1203141518faf206a237e02a88dea06b142406288df05463ebc01882a31f5e495c224862f26e641427f7c02f261e50a2158c63100a6127c15882008343142406284ab03410ac617383d705622eae4238850961718c4307870b0cb9068691d81a1232e0314284817d23a218f49ba82a31f5e00bc029927d2605068628480c505463ebc0d084ab26f1068606285090342237e255923a83430a8c7d781a121d200b4062850902fa474431e927d263922be2758b0a8343068492b80492612488a0d0d223018a14240be91d10c7a0a8c7d7927d03420c5c9cf41a18a123fbc45790e903424504062850902fa474431e82a31f5e014c93e8bab03e6237c9a54bab85463ebc01693b317553fbe1518faf02b243a4457c31f1fdd05f6036817c8a130a8c7d7850923a222bc81a821f26fe01248cb5035a6ea0a8c7d79081009e00c403f87e5117a14248e890351202480281ad22326ea0a8c7d79081009e00c403f87e725764a5c457850923a2176c318840f24ae138c92d919703aa0bf409292011fce062481a53958bfa1d2a154c60f005e18c402787e70fca4aec45e889b03aa22d424f820105ce0ebc15382a910ce20e413e537f915e14248e882a31f5e087c113919724464c2492b48af915e488a9b5c02d08a64daa967c04703e122be87488af24ae480428491d105463ebc113802d2102013c9e5883126be4e5403f48af85463ebc016850923a2420402788af232e087c9bf923b0c7a4804480883126be4b3c03f48afa402091430f80c50c7e0a8c7d7802d0a124744840804f04464dfc91d863d115e19cc848c83120ab10d49af807e8a130a8c7d7909124ae488c8a491410a1241529d0c82303a914268489257244648041518faf24b6465c1148508a4b701249844509a122495c911823f27e214241518faf2102013c92d882726be01fc21a8674a4b70314284909124ae))) (q (ReplayFast.packedGroup 6 0x3b02a5bc58d0af6126c34c827307160e7414a94bb296e1c1438c8bd0a96f104c03c8ed9089211ac5e1469991aa224401494b70c2608a4a5c8698a80b04143e746998d3208a43098fe7104a2344139807901e612ac75e8ecd0e0a1234a0246998452184c7f38825109a4a8c4688273005252ec0528005210210d430e863f04e619b437486990f7e0b8aa67c4ab1d7952de46a827311220e2c1ce82950b1a15eca5b94cf0092077c122849d091e5392a73c1730216294aa72c17314a62e940858de2a99f09cc03c838b073a0a542c6857b299e126c00380f30e0a2f4433584ab1786110c71954db881a535e986807ea96f535c139807907160e7414a858d0af652dca68849b000e123459954b784e622441c5839d052a16342bd85890092187c24e94b7295e1404a6d82231bb639c424794e389d62f2aa6dd4bb166552de1398e55044652daa6bd4db0476535aa6dd4db11a953862fe93e4a857123ca1554db82fa536603c80f2a96b0e642c48883296952f61cc85891aee364c6c1861f0c8a220ca5e54c391a64af420654bd8c0e52d6a57872491ab0e741c988d5280f036c16253fd89d60c0c5d3484ba576212a969c3492695262e30894bb0819260e2278d8a922305dc0ba81591c5e38141a4814c91ab22441c5839d052a2444a5993fd0dde2354a5a8d3f297a260c4c58e269307244446a94b5297a260c69f838b073a0a5444893fd0dde52cc01492d329864acca0394d7847e38baa03c0291a7e094c71f83491c0a0144a03845500fd501e30586ef0cf61f9ca038697299f123400354c38c5219443228e331c7e015430584490ff55306210807ea5a74b4c59c54bd9a7e086ca68822f042a191471f54b591aa2444a5a821b29a208a411582150c8a356aa5ac98307160e7414a889112224ff433d94b30dde52f24c1c8d507160e7414a889112224ff437794b3005235dc699861304524bbc41088bd130652d46bd80530bc952d63778d770c2600a411492ef2576231ca5a8d93047e360aa5ac62b08aa19725cecd7102b235d24c1c38b073a0a544c18b3925a635ea46ac38b073a0a54448891127fa52cc46a8d77173a086c115821d1b2625dc6bd4b9d8c261bbc33d8029296a4bba46ac57b0b1a224424e838b073a0a5448893fd296623545ce54bd8c26074ca5ac82511a252ec34b4b9d891e021459948d58dde086c46a848f173a2f4415092d31c4d2356247821d0c26086c02086ef0cf600a40b98a530d2e2f4446a87dd25a6075c0858ddaa7fb52cc2c6857b1b363924a5a849d091e2ccc115821d27f952de2478b32a96b184c6cd821b03a6209c95e8d9b005216340b9857b093a123c529840d082250546b18041021a37eaa0ac44f1dc12446448838b073a0a542c681730af6010c024849d1222366c6b18dfb091e09cc529941503be52c60858ba4a82b2ccc111822f27fb39b478189778c8a0852488c57b0b1a1274448804300520e2c1ce82950cf61bbc4bb93fd1a6624446bd82150c5219146c9822f296124461118910a7fb1bbc139848f0c2222c45ce8bd111a60a8495e840d25a6350c983c44f1cb94b4e10a89978c8a1c4a4c1c2a104462cb24bbc049008600a40ef898312ed262e150863700a60b7c98381fe930709cc0b9848f0c2222c45ce8a53174a234c15092bd081a10440888ddb1a7208ec22a8df292ef086c377867b008634cc4888d7b0476364c31594b092230a8431b805327fa07fa448c38b073a0a542c68177072615ec0bc8891130607140e6897925a6009c24e83fd12ee244413994b71b36361c6bd94b505821bbc1508d93132e091c3358d33087a262a488c3fd0af6163424e839d02e60e4c6cb8f0f1d8a50541608e690542263c0508910a82b18d401b821b047208ec6af8eff087a015403f86f308424f024bbc38b073a0a542bd858d093a25dca0a94c51b2d50561c5839d052a15ec2c6817902ee260c24e8977038a009c96981cd11220e4ca5b82c1282a535a4c1c89107160e7414a8177072615ec0bc94bd299e52cca6082c1038e009c94c89870f4e260aa60d4b312ee05dc0bc896d29ae50547878e45054200d473481c7004e17e4a6082151dfe086ca61541592da25dc2c681770b0605e42468ee1095a0a841fe94151cb9535ea5d8d96a967535ca598d96a9af09bc1398e44a97f52fc152829f1cd952fe2c685830af616246d782a11b9952f61c5839d052a16342bd8e8f297a35fa448c38b073a0a542c6857b11223a3c6bf92d3297b126c715827512ee123474152d39afe3a3c1c5839d052a16340bb857b02f207144bc8027093a086c1fe848f0c2200dc73f92d313ca103404488891a8e1fb4a5f52d3887610f474582471a8d22461c5839d052a16340bb857b02f252f444894d729b653640e28979004e12741fe94e11af635bc6c3805925a610ec21e8d93048e34caa70c27329c553661c9838b073a0a54a5e94d7057e22442c6857b29b25382a71c48f12ed53866bd8d6f1aee0a7c138896ca9b752f42c6857b29b6536624d94d8a9bf160ca6ec3fd095d25e60bb817912f1536e10d94daa9af22441c5839d052a52f42c6857b0936535c10d94d929b735ec10e82251aee463c6c954d7a9ae536613994d8a9af362c38294d71aee09c4a6cd4bb12ed535e2558d871b1605dc0bc81c5004e52ec21b895713ee2794a6ac0890cd6) (q (ReplayFast.packedGroup 6 0x186c2c685831216351c0618e7f08c619c438780ef0965030e061843f1d05030e6bf81c51c5600d4061888127b63a0a061c1c71ca2018431e817702ea4bcc0619391083e382c74d850502ae0d3473c490b9afe071471581c71ca20e2c1ce828f02e6087c4a3890b01424bc44aa498b82ee05e49dd41d39316074c10d8011002601ec6bf8e8325e2122c9f294231d2650147418e870b0615ec2ec85d10dea33faa02ce931d063a1c1c585830af617642e88d030f461e9c74d945f1a01262e4c58d4703a6086c6bf807b1d06113ca02845f1cfe0154a58d46b28463a4aa35c6f511ed501603d81d30436186c9f2867299b71e8c66d53e58b1a160c31f86430959262e03d81d304364f947438465008638ac30c80411bbe0e2c1ce828f0c3635fc0b98e8325e2122c4c581cf271e39fc21b8a8d021a186c2bd858919aa3124280874126b64ff62fa86c2a7cb01046ef8d7f0af6162429984e909f63a0c978848b0896021c66a4bd389d22dea0e9c1d31d0e35fc5e98d471d0640ec229802902ea012471593db11121fb403f815d00a639e4705946b1ca140ee0af8dde97a7074c74380411bbe13a42c4857b09f635fc74192f1091602145bd41d3805235fc0e986290c8639fca658d4708ca3a0c978848b086e02145b641d3805201ec6bf839d0716074c02080491a8e0a3c7158acf1d263a0c22793d327b639fc444875d0fda382c028807e974b10d422f93d31cfd2b3e30d858d0af61c3c33e8891892e1afa0e9c02900f6186c6bf81731bbe074c387867d0d3210d422f84651cfe3a0c9788d470096015424586bf00fe07940ed87e71692291494b81110815074e6ef8d7f1d2622440218d471d06113c9e981d31cfd2246025846500f6186c04286728d33186c98041ef8c8a19ca0e9c75d02b2382a03dc6991afe3a3c448838b073a0a542c6857b0c22123c24e81d304ea38ac02180491a8e377c03d815f1d0d01ee0248ddf0086351c01481730af6162403d8a53081a220445e8acf03de189474b850109d631440858a96959f01246ef80431a8e05dc0ba821b02b2382c73c934b029e08dc19685211ca24ad473f407b8086351c0ef81eb00f6115421e8e8b271e39fa03dc1df0092377c0218d47005205cc2068881159e278c5b68a8d00f60274a024acf8092377c0218d4702ee05cc0ba81591c1639e49a5814f06ca15540de41d38af6163424e86991afe3a3c247889107160e7414a81d3009239e45678ddf0632539c5d24acf9bbe15ec2c48e970a02538a0e9c57b0b1a127434c8d7f1d1e123c308889100520e2c1ce82951c56262c6a3804b1cf2074c18d87a117a63a5a529c44f1d05074e2478175159e18440b9812509c6104444487dd03a601f410f8bc31ca251ac705813502ba2f342a98e86931738ac0b98a53005201046ef810b02e6075c41392bd131610427e7c0bb228d3c3e2c184ae8d331a641c5839d052a22447878d5f0086391430c80411bee52cc2bd858d093a365c7e78edd09162f2a7e7c69911223c3c6af80431c8a365c01493e51f9e40ec77f844d1db940ee34c88911e1e357c0218e4507160e7414a8d9727ca52cc0208df71dba15ec2c6849d09164ff481d53e5873a0e4c10d821d045639a477f8645280e08527e7c8df104e4af4a584f0f8d320e2c1ce82951122365c01480110026538472280491f9e3bfc117845527ca52d476284ab1e1e1bcc31580c91db952d622a94af845e53229f2c69907160e7414a8891002600440148d9729c239140248fcf1dfe11541178dc9157a1f9c94b87fd1db93f3ea708e4527ca3f3ca5753e58c3e16341ce83930436088c7348eb10c8a0854a5a86070d0e05f49f254afa9c2391430f8df729ca1f9c3f2929725e622bc78994c51d8a4624734823b295e3ac2a62c61f0c86531422f8673048a3ac2a62cdf71de2531442454e582be056403f8ef11c3e01543ae8ec4a9c308a446f8827257a3f3ca58d3db1db93f3e2278edc9317043452948d5811e029234cc38b073a0a5444888d50d32262c014858d0af63f3c24d8d5301e609cc24687050c2252c4a5ec4350ff552c65e184ab086e353a7e7c98b0af6163424e8041008609cc308848f1796375c6f4870517a20214599821d1bb6192c7e74bcb810a021c5e58bc3008605cc52980291666042c086841111121f7432d81d71c7d2f2e0218041179618fc9fe935a979705cc529838b0af60e642c483290a022e940888bcaa7fb05cc529804100860e2c1cc8249064252c24c5c0290b1a15ec699804300821274a598d771316364c31f93fd297652f4232935b0492360aa5ecd710af616246c784fb09d22f2a9fecd711aee0e2c2bd83990b12367c194850127f952de30e866c931708ac44d8827257a50646c547fba812103234cc6990ff6361c03c94cf11a91fee34c88d5112200a4a5b87fb1b2618fca5e898b0886362a4c5c02900aa01fc3f392970052262aa5ecd9311220044009838b073a0a541c9821b044608a46bd8d77297a085430f94e0a96f00a43fd8d931b16110ca5b821b044605f46bd54b780aa01fc98e87e70bb618f495d8d7b02fa08eca5992ef1aed1fee02a86ff0c1608bc224862f0ff51a6603c88d5296e1a642468ebd299f12ac0794699a96e16342bd849b0d3201e446a838b073a0a5407994cf04e601e4a5c8bc3095611aaa5cc45b0956) (ReplayFast.packedGroup 6 0x2ec0ba867911c215ec24b817700f60e740b6838b02e60a3c3f58bc702561d746c1814d040a38bc1378a51159a2f0c5e4859f0f0e4dfc2e0819d090a205c829848b10d6139476a4bc78b0616342598bc71b0609bc7174bc78c3619440e383fd07260e6406d87f706ba1d7c3038bc90cda1a6c3d38bc697fb19445e9c89101b64aca5a0c1591c2122461c983990bce1d741ae467981860e741c9946b0cf2350c4488b410582358c1508d431aa634cc2c683930af60e6424b844b0916355c2f3875d1ad60d8c69e833317f92d06448843528d6190c1fe92f1295d224660986791aa634cca35864300f6186c1fe858d02ee15ec2c48179168219f43878891038a009c24b8049295e1afc2458d3908be076c6ab84fb17a5224603d946b16821c3c33e861b0b1a0e741c5857b051e22425a0cc130cf2350c6a9946b01860e741c982c11ac60a8437c8d531a6616342bd849709162d04607866b1839304e33c8d431aa634cca35807b0c36030c2c6839d072615ec2c4821b29a2352c92d938f092e34e427d8d57091613a4a1182c11ac60a8460b467980f651ac30d80c30cf2086c11194d11caa496c9c78ddb1093057c7304679818651ac03d861b07fa16341ce8177071615ec0bc86791af6014c4248497006201fc3f288bd0bca304c6cd498380fe4c542f24849930619e6a35864307fa212421a80c300f616342bd8497295e505498380530bca20b495d8679089e35d4003467980a6179441788db109a18dc15084350c3605dc1c5857b02f2071401394c50dd21b4c16f867904ce1b0c3ce935b048a113c75154c5886a186c33881db12161b02a57c07b0c360e740bb838b02f219f438786bf0ce20a3c0ed81c5004d2126061946b00f6186c1fe858d073a05dc1c5857b02f2125c4248c138cfa1c3c35f828f038a009c0ed9422909300ac32183fd02ee05e4a5781c5004e0124a62805300fe1f9c3f287e9252e22f443785e51dc237ec24588af10923c6c77a845f182652daa62d4af02f205dc1fe81c5004e0124a5acddb02b2057c704875d1cc152be01594af1cba389c46f93dba5224f6aa57c02b00a601fc3f387e5257622f42f288df1c9151ae0ef80c31b26356c76c8e6528d6533c781546b80a6088c01585e510624d7c227807ea0a700ac11490528dab05dc0b980490da950a69698e1aa77735ec7368e590a1636ba975c635263945ae1148e2ea2a308fc3374d9fa5d60292485c38b0af6242a6bac22911bd35c611d866e99ab10d421e8ec10c7e19b20efc1df11c711542268d528c67221c77a41df81864544117878103be363c6c5870b28d635c46bb860f005e35d49af88cb0cba18aca678d9a83bf030c8a8863311c61c240ef48e3a99e16342bd8633092e030c8a88cd50f02194c6cf870b11c611c42458cd691c7030c3c091510c66367c38588e29b3f3b5477086f311c518ce06191510f0250a43198d9f295e52d26cfc0c322a208bc003870b1b3e392431580c89b3f030c8a89429299e18ca66ac0c322a208bc3c0807b0dd2367c0158cd503be5324319c22f0ca616342c1857b0b1223bc7f7916b00a6013c0288ec91cb236e4707817d0c660d2412941df845e194c2c6857b092e11ac01581df1d7a18bc02a945e83bf07140bb817302f2122c06489e516da2a34317802703be0124624810b1bcd33568a8807b01861e046cf86530b1a05dc0b9857b0b1205e41fe93bb1daa52d471d81c5004e125c2388049091613ec6f68a8d021a3352a5ac22f1fde45ac0278ef5095637029ddc07b01861e048a88d9f0ca64eec38b54b38bfa1b0a471c3fd045e238c463929729661ff40ac933b1c21238e44388e31dc14eee37494af07fa00ac117867d0c924eec3f3935f252e232ca5a81c50c4652cc30387fd278222bc3168ee50e3a3ba2a5ac7fd000d52ce0bb8179038a009c02487fd1bd14eee0158abd00fe014499d93baa95f08bc7f7916b009e014499d8e23277712ac6d44d9f8dd208bc6c78d8b28d60ff46b88d770c1e00bc6ba87e726be4a5c95d88cb03aa2c2c6bd81c70dd208bc17e8d77005e183c1c5857b081e221c9e084e30e66366c314862d1b3e19f49dd92d70d8935d603f80511ae935c6117946b07fa05dc0bc81c5004e01246b881591aeb4cec6ba546b9b0e18bc02a803128bf53049e05429805652baa02c58d0b0612b2285c08f0a15454669980c322a2354a9f2c22b285138e628f8e38a77708bc6d18e4d1fde45ac02a804f1e3e3b442558dd2a72319f498b516982ee05cc2bd8589024645a4090533b82ee05d4290814e93ef079414749f3843608b473c86d71c55262e0bb81790c064cea061ce8301863a2c6bf870703a71ff4442886f0916113426140c39afe01ec2c681770af605e40e9898b0186009c1fe8e7f1d06125c245843713ca27cc74384651a8e01544fb870f28d63a4a4fbcd7f091617fc30d839d07160e4c35f89f7051e19bc12287c907f6272a4f9c5331d06160c2bd85d90ba227d2485d4b70f39030e0618e8707160e740e2828f0c0201ec30d8d7f0b1a160c2bd8e83092e122c35f870f1d2627ec3d18e9b0bce12b2061c1c507160e74147860103a6262c03d861b0186242c3358955a5e21afa485c1c507160e74147861b1afe19b4741853302e6160c2bd85d90ba224844be8a1d01421e9c4f986ad1431030e0e9898b00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x368a717c5db27593816221845b08b23b1477f875d1de1368e3f292f302ee05d48c48ec500e605326c5ce691b07088c747413983824b3445e81fb018204e43e74d77843e116c318941c9aeb17040cd4d6f80c601ea699c44329713356990840c9893182c113865c9827238ca2f4bd38f662e525e6ce831dc2179472e4bcb80ea4c2a43dc83f10f52f0e2c68583013a2f0c59880f2978f11049c64bc381aa027259fcb3f1ca208bc7324b3f8446089c7454b3180d212ba596c58d0b0612ca567c0d501e52a3622193d2931f027441280d51a6d25b615094010bc9252630d890f8c7e4c02412c0bb01e5140e30d867083bf18c47f640c380b2497a04ec09d00f6243c4b6898f01863b64120942281870274487898f151a030c751888325aa3ba43b88ee48187263c6c580c3121e25b4546864b042a0a6c04e807b0cfa16342bd8497073a0e2c2c4828f1292001c11593e50a062ccc4128041010e213459881df08061afc59a86210a012a3604e890f131e08f4751498f813a243c0e380c302ee05e45468acf0436090411c898f165a38fc760848b006e09bc30c92ef086e4a442064b2d8b1a160c2bd85890e1611343fe80c9111218bc3ee93e511dd2b3e0618acf0e16074c5464acf80f6243c2c6857b013a071c24b896d284605f40618a8d073a05dc1c581790916451c1fe8027008601041478e3f1be609bc30c8bca951b25b403d8a8d159e508c6c94acf8186243c4b68a8d02fa192c10a829b013a071c2c681770b0605e4567804316592b3e226870b159d2cb6a6e8026959f35dc115803d0c1a360c4418da30c5a4f0446388c9257621340ea82e105fa0fbc1ba4a8d813a243c11e8d8292db0274487896d0b1a160c25681c702ee05e44c7c3fd010a009a4c6d3d1104925b6487839d07261394a02496b87fa12b24a4cd8b04de001a002c48b0009243e4c7838b073a2a341478949018601ec5e1890f297e2b3c4a3896b27ca209c95e87fc92d7371414f8e64928f389c14f8daa921f2f0c1c9839d057e0e2c546828f02e6251c4b5890f01424bc44c649479292030c5e18393073a0afc4a3838b151a0a3c04e807b0b1a05dc2bd8179092e2cfc4b68027178e5334596826f089a38fa596c08516592f1e2c68583178d2cfe4a480c307260e7415f894707162a34147809d00f616340bb85830af605e424b896d004e2cfca668bc7a7ea12ca59fc087010a2cfa5e1c39d07162a341478949018601ec2c685830af635ec6b78d77043a12cc24b8bc327ea36b46c94bc38b1a15ec24b93f5089a364a566c58d08263c3a546c09d0b1a05dc2c18179038a010c01383fd095e263e077809c92f31194339496d87fa02740618d87091603bc1fe8e59073a0e4c15f8db9053e263a4a4c09d02ee05e44a38ebd07fa25240e28043004d252672e8d8b013a030c1ce838b07260a3c003826f043a03bc15f8dbd053e2cb4042896c928f104c04e86798b1a160c07784ae8a0705dc0bc89471292009a0efc6e905be099c13780071d46010c1218978833b104ca02409d8a06354c0ce8ebd00aa00c40618d8b03be02742c68583095a12bc5468b9d1cba05f4528821b0cf2001a546c19d0a063af421e8d528a0701ec06181df033a027430d858d073a0e2c2c1850309022a3401884ad095e1c3c9fa828f19aa29442458acc973b088c9dc4acd9b0e35ec31e931d044608a46bd8d771b06496c8a48b9c951b140c2458d328a0701ec06181df033a02742c6857b0a0634cc6a78497280a4fd4133870d0009294611d817c800b10dc01b84c311ee226400287f10149242e06d80f28fa7186c3e94503889e140a3e9c67d0e1e18fc48586bc8a07030c03d81df033a027430d87d31b0e0154528821b044635ec5e180310dd2140a528c055006223b603f87e7252e4e5c20647d3818600ac4aa8a510186077c0ce809d00f616341ce838b0b0615ec2c487d3051e23bc476821b29a245ac8a488831c0a14c4726850f25e22f32476d3d315191f4e528802b0186077c0ce809d0b1a15ec24b8acd0fa6086c11d8e5900a601fc47687e88fa705e40bb81c502e61f4c5998a4512ae009c02481e51bce042c5a447d384461f4c72c48ed90de23b2566c0c3005601545664bc38c8a19ba566c70d0a052946061807b03be0674528809c951b2b3c7244a5184ce16342c1857b092e4fd425647d39d3e452492d8e0f02b2379a083ce491d6a496c6fd409d8b1a05dc0b9857b02f205d46c98d5b1db23b04015844300aa122c3e9826f1c7e071424b846b151a278c4f2809d004e01246f981070fce01fc11181591cca50a47564107a52e1f54083840a8fa7364c6ad8ed91d82122c221858d02ee05cc2bd81790fa638fc0e2849708d62a345e189e5004e01240f28df3021631223e9c055088600ac1148679a72e42020cec0c303be067476c8d5b1b2605e40bb83fd0cf2071c013802912aa38fc0248df30fa6056470d47d382f205dc1fe81c7004e00a46c98ed912aa38fc3e98eac92ab113c9ed8d74833b19e403d839d0716186c0ce867d0e1e508c11d828f12a91fae11f9422833b19e41ce8393033a08fc272d30b0fd60b120cec679033a352c2c1858d096619445e9848588a6113c76a419d833a117c1c5839307f615ec2c185d902e605d40de419d9a96160c2c684b30cf2067411d87ea833b030c2c1858d0966) (ReplayFast.packedGroup 6 0x114023816d05521c2c15884ab0c1a212444393c11c9237ec3168f1f1d6a0d2c994829b0c662214444884d0fba0b840ea83ef105118ce44388af10e63c6c71c8632909300340ba88c711964a5c95d935f081e01fc028876b1baa4b4c6f1476b9b262442158c70b001a011c0228b3f056205d444492970fda231c03f93c1009e01443168da91ba60d5c9a542b18c1a1c2c59f840f05621f9c03f804f00a2151c6d4933b1b810ac6306840f167e4aec15888cb26be01fc0278dab1b26369a158d2bb0c1a103c2718b3f00f64f0431682b11bae380c0ea82fd0e6637fc310876a85632cfc9e0862d110e4aec306840f07fa01ec4578d931c923934725867d0e3a188498b42a9913e00c46bd8047008a2cfc715860d1bbe03b46d9804f00fe1f9c94b92bb1b26103a0b6c89f1af60114006803111de2cfc0b6807f00a601446ed8e09267621220b6c89f1af6011c0228011006223bc04d8b3f26be232c6dc82a900a605b2154d35f11961f9c94b83fd167e01ec7288df71bb61c2c33e8649115e4f04738862d0c4239d438e860682db183c59f87e72576075444d83af26be232c3f288bd02da2c2c6bb849f1a621bc412b82a9056136e67158e270c1a1c2c318865c9af7227c0188d7b11de0ff409d8b3f1b7212049ac87e69af723bc1fe813b0062227c59f817302f202e41338d7b1136209c9af8db980fe014c02780ed1b5d35ee03d817902e602e414683fd02762cfc7158e270e16014c318945e91df227c01888ef1af63af2477cde7167e23bc3f3807f00aa013c0768db891df2cfc03d858d02e6160c2bd858902f24a5c95d92ed090202e4133828d113635ec4774de7808e011459f81751bce1f9c03f805500a6014472c8e0f25a63a7a6f3d2bb252e2cfc306840f1af6379c7198d93821e07526bdcb3f299134ce13380b8930700a498e489f967e02746d18e0500da34cc70d889f1af639649e98e6c913f2cfc04e8e0500da34cc6d18e1b130600c4318809d009a2cfc03f87e5117a127c44f82a1263a39fa44fc09d009a2cfc318807f0fca22f4100832d25e601ac7648e23113e107c9e48f1e930702740268e8b1b263994781802b130534ce04e8e0500da368c6998e2f1d163b046c98e6500562e72717cda31c0a34cc04e804d167e239459f8da31c0a34cc717862f274938be59f8da31c0a34cc03d867d013a01ac036804d0032006c2c685830af6162473f8d871cb2383c7f7936711de3b4431186471c5e181a699cd331db2112475e4e2f9d82361c72c8e0f1d7a00ac22d807f0fca22f49b38ed10ef61c747664e1f8c1a103270dce1b0892110c76c4e1b9d82116c75e4e059b46451a6fbce65110e39b26d1c09d00de536259fc07b04362f0c6d18b3f1bee357c04e807513e7086c5e18da31bee357c04e8b3f00da27ca6fbcdf71d1608b47154df7845e08a471f49f39b4616342c189f3096d368e5e188b30436263c6a38d5b1abe08ac69f49f39786086c59f864b1b46494c4f9822f0452386c71f86231abe027400681f3062e05646f949f39786086c7058e8b045a38ac3118d5f013a00344f981591bbd368e756822f1cf12f0e10d8da31abe2f0a6e4d3bb1ca1357e0238d5e9b47186c459821b0b1a160c6c58dc91a96508c6d18df7271e12b26fbcd6b0eee355a6e4c8b31b16086c6e48e2b22d6186ca118da31c9a50149c787771c75372610d82291cf2508c6cb8da3873a0e4c8c294391105365e74d8d970ede3a5a6cbce9b0c8a186c8a8935b0e1e501422f87771d0d362ea688e511c56087c6a34d838c8a45426afc623051a07c2598c00d007e027255fc38b0af61b0435f86210f3922ce4598abd81e20272459c58d0b06018c598407b80f63b720c9c041024506460c881931165246698a81fa827705dc0bc81c700ea009a03dc9191c8a186401e857b0b1a125409d8dc900f6365c1c5817302f22afc6af844f009e2af403f89550fce099c94b92bb0172103c0ea804509c60bf46fb88af1e264a643624abf873a0e2c0b98179007e0a4405c4abd923239141148e8e92ab186401e930f25dd246603d8d9702ee05e40e28047123239a44aa8abd004e0ff47628e8f157e03ac6af8d6f80622e7255fc07b1b2e05e4023858d02ee2af40e294df004d2af603d8d97157a3f3c0768dc8957b01344aa89191cd201ec6cb80470b1a05cc2bd817900d201bc6af8dc9092a00c405c82671d1e0a7c1118dad00fe3bfc3f4861f0c86213416f86e91d62091433749559b462af40348954957b01ec6cb8047038a05dc0bc802707fa255621b8ec4923316342c1891900da362a48cc07b1b2e011c0e2858d02ee160c0bc802707fa12bc09dc07b01da365a03dc09b157a37247028e2f1ade357c6c189551ade357c55e8dc90136246477f807b0056014c03f87e525e622f43f381c10b1a15ec04d849b02e605d4037806b1d8a387c758863d256a107c122813d02762afc516809f0fa924666b78d5f0056014c03f89190fcd38be734806d013925564aa8e449c0b35bc6d1c44f1abd25566b78d5f005625547474d6f957a372404d8d6e957b2af46af80bb0b1a026c2c184af00d201ea55ec0bb0b1a026c2c18abd013a362e03a84ae957b39a46c1844f011e013c7348d8b1c3e00ac55e87e502720a7c7474d8b9cd200ac0278d8b1c0a2af43f387e5252e38bc45e8201065a)) (q (ReplayFast.packedGroup 6 0x231c95d8d9282af117c6ad860d1a8e354c38584351a8618c46d693c11a6e231445e84ab00de350c31884351a8e05dc0ba8d6311820a8402e81fd084634f419681568733041c4c7807b0732356c2c68d3f1abe09146a5458d820e263c076810700f617741cc8d5b1a8e263c2c685831a6e178c3e984b28bc71d7469e805700f600f430c83fd167e099c05792ef027620846a188bd0bca25246b1439991c6041c4c7807b0732356c076858d0b0625242594399820e263c6a98d470bba0ff459f870b073204ec6a180ed1b5a34da1ccc60d001a0e6446388870cba358c31693af0a3e35aa2eec679020e22d44c74399a5764a5c3068029008a011c2078d391b2634fa14ec06105390c0e457830321e50676076898e82db00f430c92ee820f01ec0b68107086a186c487940502da01ec2c68583033a0274037869909650676076807b07fa067409d816d0553190c1ce8393057e1dac5964107855222d408342a9820e03b41fe819d02760aa4029804f1b5d0aa61fe819d02760aa40bc81770bba009c0e2898b020e05b403d8b3f07321c3c0e283fd033a04ec1548b3f006201fc3f387e5252e22f42f186d309024fb4206894720a11b4e59f819d07fa04ec0b6807b038a178c018807f0fca22f432182a90c3605cc0bc80b904ce19b44aa8423128e07fc0fd863b065a1da472645e382e605e471385e30fd625522eec10702da01ec1fe819d02760aa459f817302f201340378699297e0e6414680b9090200c403f87e70fca4a5c45e88d7081a2f342ed81ff1cda177438686d28d33190c30d870f084e19b21ccc699073223945e6469982e605e4724802f12aa01fc13387e701724a5c9f7439982e605e437c839904ce02e424085e30bca425c41745e39c4e00bca6b93ec873325b44aa8e26820f368c59f82a9020e0274026807b02da361c015807f0fca22f48a3806d1cb217941cc8ec8820f00c408384131169041e209807b02da027408383998cfa1c3c31f8398820f015459f807f0fca22f43f3809d055205b42c685830af6162434c887300e24c742ed85e30c6a366c6e68e232102023c3ea80f7020d21ce2098dc9297e450234cc09d00da2e7498e86351cd90e662c6858310e61b9a154c16d167e01ec1548e7f0732226c01888ed1d261a6444f48ed80620aa473f8399167e4baa34cc6410d31226e44d82a9116b16342c180ed095d227e9d48e9a913705b444d8e8300f60aa473f839900aa2cfc2c6839d071615ec6bf8497174a3a4c9fa94b1051e091473c489b855201e4234487381ce12ba1ccc4431d050aa652982a900de36cc1fe819d027639440b68b3f00f60e64743845f12923a4c01893a287330aa4039887285530ff40ce813b02da05dc0bc802714a60aa41cc487382ba382a3f5c4811a650e6673c8e8722d240ea154ce5107260e642f3875d08be3a6c1b18e0b066626da0cec2a914a60034154816d00f606743f58e78833b0aa40ce8e7f001a0274014816d167e01ec72888731d264e8c0768db290e7190c1ce83930ed6212625582be833b0034154807b02da2cfc02a8e790fd639440ce863f0ed60a6c14e47eb847e220c6cb42a9855250140b687eb0c8a0aa403d858d0b061dac15e84ae8fd70aa403d816d073a0e4ca02863f0ed6121606d82be853b18f414e42a9801a02740b6807b0b1a160c32182a9090a117c34c80ed096512160298643008e0114014807b167e12143f58dd700fe25543f387e504ce4a5c45e93ed0bca12049fa8dfa8fd71214029804700522cfc03d807f0fce1f9494b88bd0bca1fac9b5840d1c763bd4240895504ce4fd23f5c047167e01ec2ed861903fe392414d876b8cfa0ac638786e6855301ec0b682b105521dac272815f1d511396006807b073a0e4c272476b82da003404e82b100f601141ce83931bc6139611f87eb09c90aa6321800d0c3616342c1845f0d320aa45fe84b2856305b4006809d008a52d2154c23f271d05b603c816d11c605b42278ed882db2cfc0b682b11cca1dac76082a90c7a260a154c16d05623994029889f006201e459f807b055201fc71f87e70c46357c14681f5252e094418b83191be622bc783476b82da0ac47328053113e3a2c0188b3f00f605cc0bc876b001a01bc1548dc500fe38fc3f387e5051a4a5c45e80b912021204a05476b87fa05b444f817702f21dac71f8829838a011c013476b913e0ac40b68e65167e014c018807f0fce4aec94b86190552103c0ea8045021e37ca158c16d113e05d415883fd02761dac756805128511dae0b6889f05620ff409d80471c7e18640228df300ea00c459f807f0fce4a5c95d876b081d0ac60188b3f00f605cc0bc8ec100aa0ac471f828d008e02e424088ec8563015415480451be6186402a8031167e01ec0ba807f0fce1f94756929725764bcc20788af03aa138c78382fd0c421d2c38e8f0b26c650a2154c61900622cfc0b9817900fe25543f38267252e4d8405c416d80620aa40b688ef056239740298e83167e12ac6de94d311690ac6154816d167e0ac4741463380a62302158c0791dc218ac3798e5d00a6304a154c89f11de0ff409d804502da37a459f88ef113e18340b682a90fce4a5c95d840f00ea0ff409d80470c1a1daa154c3fd02760114023860d109201fc15484ab1dc2221c74142a9809e36f20b6c8ef113e2cfc0188d7b001a) (q (ReplayFast.packedGroup 6 0x2062994c55309aa4aa20f5c1eb064d4c761309472a61f11f48ad530ba3b6455c13a8ffea60f50fc19a5303864245040f853018c461af2973c20905854b763ad87a4a5a31e3c9da46e38dc61b9430352c189aa154c2d584f8a4eb051409f8026a4df0eec7544d3f8f1a34fa932c2c5057e497e32593a68d0b16ac9604095812a1a12829d321097d2cb65969052a447151c68551a38f6630c2394c7290fa1414e8298d2ca32f19ac38b4b2d8f4e2cb28bfc4d50a0145ae26e858e9b371d046cd5169903245564018164a2a312cc258847d286545061908625064943ce23e86c2a10301cc0a950538f66332a770c4771dc12e961778ba4a0a31ebc592503b8f5e2fa2732c5bf0a7239920b0c819100605827f7c9070f493f3e126825300ce4aca7b0c6c70e293c7e3d78aae8d031a0435f4dab86460e3c1fd427d9b5609f278dc62325093c5e035814c822f045c1924f138b96069a787cdb91d893c2e5dd8f078f662fa2781c48911c1058e03c81629dff1ebc6944ef587ae0f7c64a4ef18eae133429b813d0a253ba66d582769c9b204c7264ee587ba0f7c5924ee189661b7434e84949dbb161c2bc84fa84f7203c41f827a9db305ac2a38d109b731ecc6dc4ed58eae133434cc5bf0d313b468cb816a9d9316747644eb59d6a457c8d18f769d6b3ad4113822d22853b362ce83ab1d9304340c14ec59d823322188c39706220a42760c7af19993af698183fa98931e2c1e18c49052215ec18c87a09c930f0c1868e489d6b3d4c1108f609d631abc38a4ead821a49da754c3e507f5386e1e181e51c353a7e009802502453a6e3d78b909d27217419a4e8f8c961b9a743ce8719293a2e1e1873f0d6a1e6a743c7af192139fe59287af164139d611782232365394672888189ce30ee49364e6d884a12c2734c64504a51a1ea2886870c0d399626686989cc31d4c6454e5988763e3272ac2ef06b1394640181689c9b23f43ca4e49850a0e8a722c065029938fe33086069c77108c71cc5c9095938ce1cb828e9c5f16842cd810d114a49da715c3b9244649b2713c85d1011388e70287551a95386e01f828e9c1f1d3c3d24e0b91422002704c067274d13d603384f497fb04cc19b45af8b5e2ff26f9d43b1be538162e092e09bf701c49684df7a63614b26f9c7f728f212c26eac1031ba9379e17880f90641376e1cb83289baf0f1c6d94dd5813605fa2c6c6af0b19374e2e488729b9b1d3c36387a49b9307641494dc5884a11a2073c6e5004e039ca2b487b90f652326e0c6af28b936f621184689b731f246954db38d5a1e7a6d7c423096136b60e58d6a8a0f0e3c19040e58f1e097c1d140cb81ca032a073c0e70a0d038e0bb82f124dd037607180dc9b5720fc4074da994ba07e45244da780e2085208cc7450649044e0898119004d368e2d584949b370f149974d9789d6297a6c7c13702c9361e1cb8389073a358a06ec0dd004d35fe645813515dd35ee17987249aef01240f8487d900e21f2343c47d0d0d35ae17880269acf357c1944d63a5024cc41d14d5b808e463a6a1c3d11a85355e03688829a9f01b49d34d4ba87e0ce26a3c1d9049d350e1e78bfe9a7f0bcc1d146278e86189a69ec3a32502097c303496b87fe25aa624c3c3189134de93283f49a67096c1e1810724ea0a3a698c09504c9337e0f2829298930a44609c30d07452ff608e818c979b135c27c4ba587d60e8a596c7bf19992c2e09e8acd8b7e066255fc5850929294e0f8804308e126de36c86dd0c0d263e0e6825293171724259498384b60a424b6c6db0dbe181a47bc43711ed18b62e2862c929f18c462449498b2651824a3c62f22fd244611d936481931134064490f889a36b2480c44127f523be02a93e8832f16fc0cb48ed87624dca07ec0fd25cd0bb602c89008387070c1764829876a20a2472c5c5255d238e2e293bc8b130ee42c448e1807a4fb2457c03b115d235e0329338916b187c9f9489f844a4f2a44dc3c12909221e2d994928a13091c284487380ea2382414c59f29591fae2cf8f592959166e2cd810d0772060a3e9c20526791dae8f5815d22211b4e6c88d8f0b1d05260a491548d334b740cc467987220e14148462d896615dc2ec45e38b7e04d40cc45dd87d23c5a2c6c397070e076414845898b420612272c1330329127e35c879e87331a2438a433b8c424e4219cc33b06fa0ce2181c053093d0aa62d5819d88ee456a0abc17702f220a209dd2971c3d041e08388b30606353c0ab807b033a0aa408388b302ae0c0c6a783fd027613946a54303833a2b320abc8b3020e354c0ce8d3702ae355c6a38b3f1ab61c2c22b83031a9e016c317894e8607055c08388b31aae354c6ad84571a8e067469b8b3f07fa0c0c09d8dad1a850c0e6ab8d531ab6115c6a3870b131e15ec2c4800d008a11c469c84fb1b5a352c2748d4319be297c316862b1ad6358c370834b265107f6228941a833b041c459819c82af055c2ee80691579055e03d8107167e0e6421a85dd08be356c30683fd02ae04ec014898f008a34e40238d3f0606359c3108075038e351c6a9870b02ee512c05881fd1ac618ac4438a5f118e138c95d81d505fa1d2c2fe8717157d07f6083898f0bba0ff459f839902ae04ec03d843508be356c3068029008a34e40238d3f0606359c3108d471aa61c2c33e93170e3a35ac31693c114be) (ReplayFast.packedGroup 6 0x519c9a384989427284c78f8eff1a3a127c1f183c107f61e2c50981af054e3a6c76c9281250e4f4450f8b251a0630c408586570b3e3b9416988ed29b2202440692631006228c3ef85e31a421724a3b825f28be345409285470e6642cc3c1816509da4da4095874f099614c2a2fc5c928b61354a898761085a04aca2f852aa8ef4a041d1828f067e03b4a7553d18f5e284a943c0db2a693b662bd94d1167d34765098f1f054e3bfc1e0952314260ec474d87af17d2073c943810b28824f4430d8c310cde036c3724a15839e0b648ab8faf215d284e1f181af054e34ac5098a1515562e4459083e10b82042c77f878b07820feca3b849f19fe167c4768809101a498c40185e31aea066468e80bb02565364a75825b1db153661e0878b039a54c4023944127b6003414282e5013a0e8a76cc5c907c60f041fd878b054e2e4450a8a1329d6097ca7c82872a26536476c55138b92516c26a8761085a14c2a7cc3c10f3651ec2bb85ad09660a0437354eb851e0a440788689167e0e8c17a833d2a36512aa3bc3e307820fec3c58aab02160ec41538b91142a284ca938be52a464f4461680db28821a2459f8d7f04c61b94a2d8d110e6640d49f6545b8b5a4b7c3ce46e5841e1b9416154418782042c1d8879b28f61c9c2c894fb06154f461e082cb04ae424c09285ad28f61e74344872728b609e2983c7a916450586173810b27a24c1c10f8160a7a30b9c1d8810b1c0a4f44182530787c204cc98354398a7a240e09a91690bc515b639994ea854f52bc4818369035e510459282a7036a2aba153cc9505ce54440b88133076250e41e0939f24c621749708195066a15b44338255054e30c41f29476a883240c1b49440a95b0f6ca89539f9012214ca9b4903aa3a06bc4818eff295a0f041fd83e5079a06bc0da890328822abc5928c31192a042c173813329f20b3c5f4849f1a06167c476880924c621749cf8194a9f342bca7c910caa7329e4641859f11d951060d79440aa6f0ec408588ed06121644393879ca71b202493192e0a60f4c1c7024903a71a34aa422c6c90b8205c417383db0f0e0b3ca8782571206205c422551d8e620f0477f4485840a1212422c8450f4a5474157553584b635fe1d1833d057d2c6e58d8d7e97fb0f645fe52858c364a12a92c6250e8d5406a92950118c554963979524aa67188c0fa5311886a4c42a98cc7703e6188c3cd552f83e6005c2f782faaa5b072c0118019029e0d8aa95d20128ce1e62a13d42722b94f4e1ec93d2aa5305bc0b88a36a5bb0f6c96e54ed821653b2a93cb91039e2f92a92c72d18b1548e90094670f3505861ed85c1026605840cc552184ae2142a8fc2e729d554761998198aa3710bc03b551989b6163aa8bc20928c11c8e3268722aa2b043c93b55139c0a1d545fec81910c22ff2a88c3d907c23252a87c257075e1f5a5fec2e717f954361d98794a8831ebc9c6cc61164232449c682e707c21d540999440aa172154184550990761f5c1808278aa0f0f241d14e3f8cce38faa82c6230d7553ae1d894eb27d9540e2d58500aa031ccc6894d8f8a7a363aa7fc3b102de214c42d88670fc2159c47654fd82160ec40b793db060a159ca5854fba51623b2408c2e710214f6e1d8810b27b623b2a7cd34b0e9122fe2b988bea9ef137c3924e618eaa3982a7ac78d05f20e8a96ec5bd25b953ce3938794833b321c0ce8c8aa9e3108c23754ef8f663102a76c10f153d127e1e4849e849b07140e3824ca9d704449dd543982160ec46969439251649b2a74c6ad0f310f561e783d51929539e09a8164a9cb202c0bf54e38cd61c62a30c24d28c20942a70c5bf1a4152e639394b8a9bf1c743b24e9b9d362e52a69c23f0e2d5346344947aa99f16b43ce54cd90ba219c19a825503ee0afaa46c3c10f391cc61f1948c8bd31cac39885e8a9971ccc18454c98c86181aa62c7b3155d52fe2d886ad264d52e63448798a96b1c741408764a963215c43454af98c252b63d78c64a9273bd45ff83db186152361b483faa90b0bfc13b47d387c217041f2820506d21f4c40e890707f60e1c1c4835b1b9a0b023e9c36907c217046ba8199017604ac3e985dca8ef0f6442e9263066a06540fb80bb057d1f4e1cb87d2a8d71b84a4c5155a2aa203204ac2b90129518602182c6a8bf14cc0b25457900e216aa1fc6890e3109a61348382a8733254173872f2867042c184542987a60fd2a0ec28f27f7188c9fd541b841a0afaa0ac2f50745502e02394058c3e07caa00c22d23b14fee02181f2a7e7187c149430790aa0c1a9f7c5a111d94fb61d8859d0222060a585c3d916154fa62f58746a7b7203442b8304a7a704f42df8337287e06629e8c85710314f2e30e8746a793095443353bba5160c229dcc8fb0fc223b2726c5a1077239342c453b5852a0a449d6c04718ed4ea6023804506414e963aa87571a414e8e7029397a76e20a29c6ce051a554dfe3358252a6e719fc25949d593aa1ecc50f4f779ee61c1c7bb536b801a048a9b3d2e526054d96192804906454d8e2e083e103314d861e387410b5a1e826bac3e11ae94d6632f933d884a11aa24ec5ab093a161428048e1886a238266ec54f0a8e337243ec87d02d14b6e37092ae9dff4b6c77f8d2c9bef108c2e48df681d303a499e4b1b826e04cc58d533d8dc20b0a99dc6e1266351dc161532f9006)))) (q (q (ReplayFast.packedGroup 6 0x4e62181c0530bc2086c181845b08923a1444f85e51dc63afc2558dbe86070a743c6878b11b60a742f08c1f0606232c9af803129850c0e306821b0c6219743858ee700620c0c16a94c30fce4a5c9df878b0e661cb43d78cd306d631a260fcbf30ef63a625f9c78d0f16236a210c65d0842530a46dc3192a491786acf829d048a36dc6ae8e6700a63a3410d8edb17e6178478284ab1ade3b0a2f0c6370542179437c93e3105e21bc46d84c70f7217825f9c29d048a3a347338edb0f1e0e7c2c5878d0b020e542bc878b038a0afc6e39549095e537414f86490c0e188c31281e11e024e1c7848489183e1cbc5f9559f853a09146db959d9aba566e2278edaa993279c7824eb78f1e1e341fe94c893d70ff4391429d9b6e09446db8d4d2b363a8421e8e570436071430f8e7d053a18fc4f5429d9cfa395c10d878f0f1a181c14e89eb93ce3ada14ec21b0f160a7433589eb0f4e27ba14ec78f0dce0a6c14e559b8f1e1e340e283fd2b363abc30f94c8ab3736dc3298250ab33123c2065597889a35523b6c51f0ed9565627b87449b6f56546db8243089a3a9aacac24704863aba6dbc243048e3abc07782390486565473e88bd1cae227c6db5595848639f446282430472091c10d8eaf19ab395c3188cd52781564e31786311cb549a638493c099ab1c2c75344c98912184466a84c8a0a718f410e82ed24d205b2781cf030912414a425c27125dd0b8e115827102da212c17155918c7e192c127558f886e1224308841d00021032ac6c10d22aa3b22ac5c13322d24b82ac4c37506b9373e23b8dce91d7186447553ad86324eb2ac3c06527fd56164108151065a22f495a54c380a6088c03f53198c7a4c62458c48f006e530c4585575807a55d2ac1c03d03ad5606020919884f7073c13d5527aa4e3182abfc1cf22ad55f62d184f92af715f42ec4dab877636aa475c8eb082155e60338214a6d7005c9b54ebd877a3af2abbc1b5024555d6948841096771a4459d5573830255c694985d290570f043cd45938b2616dc4159276a4cf168c2a89266aadf39c49db8198aadb23b49db85e2aad70f046d955698762060aab3c06d12ed067e1f0819ea94f1d4c28a498b931612c2778c5bf1de12f1e02d8bc6921f089448745af875616ba98ec3b1294d0386070931ca9ef0be4a7b439d873a041c344838b052955960178006832305c40c8413980ae04e2a4ac5c929291fae1da87eaaac74da42358560aac308ac10e91c4a9eb05dca7a5441a882205aaafc5212a8d46c62e491b0aab7556c05c555d889a3e92aadc01d024506161da8184aab30e141ae54dd87fe53722d7c3b50b5d555e00a800d017106960e381a4aaab3dcc10f919e8b7316e42dd85b7163d554e7b9843d23c555462c084aeaa9f0f4c2f1554d85e61cec392554b90e612c2aa4c5810b1612ca296c5c90a5912de2be84b6aa8f01cc21955458ca2181a4c5c98b08651a1e303825f0d0d550e1da81828f430f1c3d0554181f6048aa9fc21d04523d92a9bc1c52a6d39d673a8e7caa7b16042c584ac8b5f0ee45df43c5878a16ba583c4d9160d54ee03e8168a3170bcc8c555398452001a5d2c175174939d66a6822f1d5d395673a8e54aa6f072414855358f6232a2a98c6230d85548634481069ad735ac8f7551d84e209bc812551b821a0592a89c3dd18010c461e18310a9f30ed416b87eaa9d73c9ca6cc48f1f3953461e3837b0f41284e2b98a12a99b45748d0821f1ee939d673a94cd044a3d8aa66ce751f0952ce2f794b2919b233429553dd838a4f72a5dcb0b13a152be0588026960f0bc458354938be6180436142a38c460a8a9fec5eb27f949f63a18322a3171cec8c544f389e649f2a3bc327064a0f0c0f841178e76045a69ec3c31a79517e2479210a883202c0c253dd838e092a9e8c80b10514c26912923d08923e62983d4bb00f54a1e1688eb4a4db0f0c98451b1a7ba12b252bc38f070a0ca242ec04106512116422885c875b0eac1d483ad14ad046e08d819898270c4c6094f1f8c56197277fc39707120ca272ad19b1ede089c8ec4d6b891e400a5c8c06b00da395255cd2811ad60e8a55bc5f70bd61d12509c5770959217655d8ad705962b2a428d1d723620a8490d45498a92150464f4845908a2ae41668ab6908b0b4416b8ac8896f161425b4119a2820462420d1131eea0564859476b8ed63dca41cc2cd23ad1b2630185f10e9509ee050869104f620a2153c3dd0bc50676165819c82c306d40b094ae833b095c1574161942606bc153819d0d922e545578b25192a54440b083bd10820b9c0998839066921060fb81f918620f9406d92f89073042c1d8885f10ba202c9cf926d1a5905865ca8be9039e325417381af164a544455783b12a5205841f280db021604cc18293db10a6159ca6646c98f5e06720b0c16105a60b645cf419d942606bc1538b9082c3524c0b08b95155e2fa46188c95039e095c17394fc82c3058451b8a7914aa211452e41619dfe54a478f8161250e2b6a0b0c3b10f0e54a43649307033a05845d7419d9db21e2c1d881cf04ae2144a20868904f220e442092630fc2178ca9c93ed0b620672983cad12a422bba78fd3071e3e4a1e0b08bfe9e3f3c7c3d48be69e3f1b241d887870f52095c4288c929dff2b0c59b8b43108a2d5a5c8cd2b15562e4459081611921284e50994ae9a3b) (q (ReplayFast.packedGroup 6 0xc0e0028611089200ec24a823701be1e3c3c6878b038a0c0c34b8edb09122e044ab8953170610345bf868b0c0e22043768629117a3c143e893170c8e399c786875925691a5e1818005092a037c34b84890dfa2dfa34bc62f000a112411b878d0f163a1437f8696860750fc002c449092a08dc06f878f0f1a1e2c0e280051dbe188c35d86e906063b6c317869794be138c27587451dcd0c0e3c7878d0f161a5c32f860712ca1e9c4b44005800a17842248103000a3b74209823701be0c0c329846716de13a42758ef88607112408180051dba1254209823701be22bc5bc84eb16de2564234846712a2279a002c449092a08dc06f800506061cd44578b790c2a13ac5b7895912a23c044f38dfc92a3037c3c7878d0f1607146af86231b2a181c32f86ba915f040c06f838d0af2026c245818d16f604345224735892a0014181844901be18bc39a848b01922dec38584eb1d311cd62248005060618bc081823701be0e343c5839b16f222bc275877111022e2452f92f30e5e1ba43858b4b183e46241928db71ca50c0e3c6878b0c4a1d12002c4490206125411b85790b0e140439a81c50b021e342c5878f01be08dc2098625000a154c2a8895116da2dcc30384bd16ea1b74256400597e6189420980df0f1e162c3c68581072a0e6c002874f0606256c5c7875516aa4bec1ad43038e9e1e3c3c6839507361d4c3ab896916b60d6c98b953c800b189411b80df0f1e1e2c5bb8d5f0d761b0c3748267060600146d243038f1a505c18187631d1a399c32394c896ef3c04a0b80c48e6b138c317870714bd112624a80df0f162ddc224848b232914363c7878d0f16071430f86070c82197c35d80c488932ddc06f8735063e161c2bc844909f212543c5850d091246525a9c62f0dfa4f02286c0df063e14345a984e3046e361436b86231e023a444a388c7118a4a5c979905696f3037c78a8d5f1b412d4e30686151e11143627180df063e104c92d8d3b0a1a37e46fe8d5f0c2a3c52286d25b0c3e08dc06f8581072a0e6c2c384651c6e2de49ff941f0a62018c1ae8b71034e2d4c286875b1c4937f611b80df1bf2357c6b080550062535c9df4d3b81be1e2c2448b810f263ae25bbc7351a762ddc76d4d3b8e6a112474284e31a763b7c31780df063e3b9c30a82370dfe19744639297277e37f47008d5496ef496c7534b4997021cb45bd4a8d8f161e4c5bb4449951a1cd402480df1d4e0c5c7d78b49089138060788d8c9bfb00dcacc4d3b81be188c36b8ea6951b1cd469d8a8c93cf187c11b80df0f1e1e340e28f151d2237f430386450c7e39ac4f38f109bfb25444ac846509ce3bca6fcc61f046e1e3c3c58d351b3200c435d870f25d6367269dc48b091234ec6c2cd8501be357c7594d3b81be1b5c18b86231f5e36645a4c0b302492d1e209953c951b037c24a878b23291cd624a80df1bd62a345a3873516f6037c3c58b8117e61cb47004b478af2161c2808bf31bc92a3606f8489091637e46af8d728e6b12546f587350f1a1e2c3a28deb082608dc06f878f0f1a0e343c5839b038a38041928b4703e6004c02180470c0e34ec2358d73151a18fc6fe473581be0e342bc878b0736161c3118625228237e4700850109122dec5c08735169146565c187a71701415e20780010a39178631285e09c3b088c7464db78f1a193c1a587649b2f22bc44092f31b2e193c8c48e669b2f1e343b187650a0a0d2c98c8e66968f2ddc5b78735168d1fee3c98f088daf012436b476d8ee2178477c46eb8eea1dbc78445e181be1e343c5831f0bc11a5e5bc87a716ed178676e8744846f178411b843d086e355211bc5e1046e35442278ebe892b037c2c58579092e357c24a45e18bc2018c2c082370b1612ba2f0c43501be4652224c0df073e0e340f681f30c460a5214ec67b0dd61a5a11dc7711ad108de11b844d08aa10d406f93571aa908de06f81e32b36357421a935683c7071430f8eb6824f1e34326876c81bf36dc14e823b01be567422a959681bf0a7406f82371d4d037e0e2829d01be189470f84492731037e2f0829d046e08ec10d81c50ff649a49f18e1f0c12078c0f080df024e1bf49af865c824f3874018848900a2536a06fc0750436037c7578eb91bca1bf46cb40df87fa15e42c380f9004e049c1cf858b0a424ce43a480df20ad4f8e224829d273308dc750535f918e4a5c980c031283149a614e823724d2188c759526988920a7411b81c51d42387e3c7878d07fa55123fdc29d047608dc22485e10c5207143fd878f0f1a3acc311860707fa3a823fdc7fb0e0a1bf474647fb8bb600c424487fa8bc30a7411b8db71a9911266db84491aaa0a7411d8db70892357430692690c5e352410d870b128e032446388c51a6a4a5c979958f0bc2188c6b045e18c5e1e3c3c5851d2b1e00046b08e1f051a178297dd317095949a614e823b1b6e11246ae841325f63552224c29d0476112411b8eae8bc312043614449889218bc02a829d046e086c73e926900625302181c78d0c9e1d8a14ec29d0bc20c0c5f9877b1ce539de9808e6317e639cc6b787711ced35be3c68d6ea6030ff43c7858b074216042bc81c50ef239dc39186250efe39ca181cdb7053a0c0c2f08bf30ef635a26b7c64d0a3e1d8a60fc78f0f1603146d2828d2601236e76787711da50c0e181883126be178410d845500a6) (ReplayFast.packedGroup 6 0x162c2c0878b09124c0466c89e316da22041138ea11cb62fcc1818ecf1d9619ec3158728853b08ec00280310986125411b81c50c3e0a7476386110912103444288d109ce099c2f084291d95178637693ce89cf0014261829d1d8e122411d8031046e184420688810c3e037c3c7878d038a38d48c780130c0e1bac76783191d4108ee2618495000a071411d861f03c60a7476384892a7a10a63c7878d0c7e181c3c58950853b00140f1861f0986125411b80df0f1e1e343c581c51abe22bc3458d891d96122c4a886070c82197c66d8ed28477001411d8d510986001476184291d8e08dc06f8e81053a36242738e5b121e03ac6dd44e7aa7a037c4a9429d8dfa1834458942b053a3b2c0be8dba88530014261849501be357c4578d891d021ba414e8ea117e64db446d429d9cb6564c273423b8986125406f81c504760a742148d611abe188c45785871a6a387c6a486e90c56139c6a2458787fa130c24a80df0f1e1e340e28d5f0c4622bc70f86070dd218a43248d9d1d2a39bc273c225019110a621483fd092a1e340e285e109ce1dfc3bc8f151e4622bc285864d28a1139e1fe878f0b160e842c08579038a3bcc77c86230ee21c8c77e442980d2010c06f86d6853b08ec1fe84c3092a08dc06f878f073e1e341ca85790b0e07147808d5d1abe188c6ca8e1f0c0e3a342458e670c923c1416082a1181e11842148eef18323abc29c8bf309f2305a11dc23704760a7427380ef1b8e03c4746942b1b29139e02180df0e3607143058e1f0c4a08dc06f84e71d323c740be8dd1285603c46d044e7838a182c70f86250b0e15e427c84c309121bf4344849509ce1c4c3ac8ef689cf08dc06f858b0b0215e42c3817d0eda139c7448dc3285603c4369476d81be2f2c3708cf68c17130c24486fd00861a241fe8495046e037c3c7878d0af2161c0e2876d0c92181c312860b1ce61f4473184f909ce1c6467b47d19ce601a42bc858708c24ffc6ee85012819182e034860b044a3a643bf86d71d11182e31884890dfa182c32e909711911db67378e950e2608945bf471b80d21b5e230808a853b08ec1fe878f0f1a07146ae8d650c92181c3128d690ee21dfc6b68d6f1ab108ee14e8d4909860a742448d5d0dda1b1c344849501be0e7c1ca86d70e2630745bf87d1058239d4037888317e608ec6b6429d89861bb43638689092a08dc06f871b0c161db438984891162335c23087d101d60a746c886250efe36823e8cb7f0d8e0e7c1ca82c51796307415289588edb130c24a82370eda189437686c70d1215e42c387131d32122466b84610fa23a223b6c4c30dda1b1c34483fd092a08dc3c7878d038a181c3898489084a335a14ec04301be07c4133858107fa07142bc878f0b160e84391860b00d2130c244829d11a64af43fe94191b4a00ec3bc876d1ae611849ff471b89861bb434484891d1a1b1c24a82370af2161c3898cd708c23bbc38d86251e121f4627c875989ce33da38dc237092a335c36380df072a071470f8a531cce19dc1508c1c8dd718a431f86410c8a3b2c7698e5b0cf61c6c0e087d08daf0a6c1508bcb1a891a5e98694c28a1b088c02993512985130e0028ebf03c63b6c3ac84c28a171e3c3c5953089873b9c3b8877f1dd635bc76b4005898600142858edb0a1a3b9c742822f044a35547538e5f26da4bf2286ce85045e355496a8ea68a17130c3ac84c3046e125430f86970d163b8c74280df1abe36342858dbf1dce14347538d570ede3baa286c4c31dce125430f86970d163b8c7428689046e0e7c1ca85790b0e397c16082a11d4e496c6f5850109d6309c60889910f46143234bc4132a7a130c76f861f01be1e3c1cf878d071a071431f86070026463c14a86971d4d1aee4ee87a713c11a5e26180df0af21e2c2c3925b275a37ac2808ee709d61e4c50344c3800a125406f878f0f1a07145a384c30c3e18fc3038013231e1a2c1cf838d0f160a5434b848912a11a5e748869702fa39ac11180eb1ac11a2e3c7878b0e1e1aea261c0df09861224245868b1e02357c6ca468b968e130c24589568987125420982370f161b5c45784c31e023a343828d0519ae11ac75792d50ff5130e24a86d7115e2d1c209823701be1a2c0be86eb0ffa220444292f310de462426186fd1cd5255e209858b0b0212bc375c00501be05f437589571ca608bc0758d4492af0014113822501d63522375cd81044a35f236bc7190c462d1c00280df12ae1bac36b82271c391b5e375800512b6089436b8d5c8dd7399c3bd8e7317e6395a36bc005046e037c1128eaf25aa1b5c78486eb1bea365c786495b9d1a35243bd8e7d25aa3a6247bc05b11ed25666e38db5044a36c24abc41312a7162c2c0830292a327f43d389f8915f1e3c3c595048d2f104c345c58b2aa1112602d851c860705f42574005892a08dc06f878f0f1a1e2c0e284490076001430883030c3e1a5c2448b6d1702255c4a98b83081a181c44086290c7e190432f8b7f0dda1a2c79087510fa11a5e181861f000a112424a823701be071434b875997e63a9a39ac78d0f161d1234bc1030f1e1e342bc878b0b0e14047738a8d09d62d245c489590d1a181c32f8b8686070014224803b0206125411b80df0af21e2c2c383030c4a140434b862f0e6a3b9c2758b8916f61a3452f4735a8324a245a946979db63c2424484eb16f5))) (q (ReplayFast.packedGroup 6 0x55c49f649579d920434768423b8476483a4a9c10f2b15253e2e99293263924f61ee956c9247042c0b2491d8f7a16ec515892902664b8440b88191016200c98e81651366043443f8a0a91d7165c2ca891c8a0f141c1fd48d38d5a5172458c3c90d5e1e6a457c3c928610466475892302322752408c1cf05ae455a3b8c5b10ee1180e9f688a509d914362a2840180fa05aa17dd54f026a45a20f9c0b507890466408811902f6009400981211162143417d8119135607cc4de82e711a507ce4d588af0bf217c400d801306d2257c0f982150802180c85c90ab043a4282301c5f10c061d1c3a588f98b5a236e357947a91a704644d583b1115e234c200830891a7215c47c885b0fc204644d588af0802234c73888ed14361644a3d48d3916204644d583b10d121abc50d85a10f2922c628682fb132a04644d583b102f605bc45785f1004a004c4bf81f504ae22c41b48121137a0b9c1eb88db08020c24429885b10ce1f842b38de104de061a200c4010e4e1cbc3998a1b11a6280246dcdd929620c12458c5f1002607d44bf8995135622bc012895f039e0b2c09090928a1b253c50d83c10232143440886af0f3651ec2d686c8902304640b0450d823225fc0b082fb132a095c4a78a1b078204644d583b102de55ac1fd89f5143e0f341f188290f0e20444de42fb943e0bec3d38a1a85f71e1c1f2811913560ec40bd816f115e17e401286030f160f04458895f0e6226f417d87650a1a0b9c1ed87551c060e8c9e4939e91630f0408c89ab02f622bc2f880250026008410d81f302c255ac4fa86b912fe02e40e780a102423f0235cc6af130514360128013024104661dd811912be0dac7548a1f0232257c1b583bb02f622bc012801b002626542868731137a06bc49e814d0b8204ccab78a1b10fe048c844411991b605ec0128013024604641b281af0bf2086c00d93a7137a28042a388af004a24f40a68133210a421c84682250446158484784651e65046610d88af004a006c08c89bd035e24f40a68133211104664578de31bca0eec2f880130c060bbc1f188b121d20464190930305060a1435c8fc52186123c4fa48db929e21fc50d48af820623ac49188af0216236c4d549518796063246dc8db1436253e3d38a1e928f0d9467d48eb836a275246dc4010e82234e2d6850091a30b9c3ab93d2919345948a982231ebd1ae61ff86b9016e4a3a460c78b02e616cc93c48b185de0d9419248af821a2802425c10d2ae51fee2f88603036e1fec0dd8917278a169c2d189dd1d3e273c3a2872d0a8e043486f47fb8eda1f463d987bf14551dc61ff94888edb169c9e24759848e07ca394c59f2ad9160e2c185d88b5316a42ec4723845608748e6471b8e66437a369d1e922b209d4800467b87ca4be2309c6131095182633d860907fa10e4228844b244e1b4c12492028e27169c36bc5c30bb119ee36b86090da619ec124843724191bae138816c8daf0ff43698609244a1134918824924091b4e30484350036004c045467b886e10ec91e46098c1219ea34bc03d11d51a2e34587b50f56288a345ca270f8228aa33dc3fd0cf63e3c21b8f988cf7113c1fe843d244918ce2e2896a8c4b09bc829460988a60ff4304460b88aa3962304c44b08723e322f0c25b077a0a422c5c3c303b2376c93d458785de0f0ca27458181de11a22a0c3fd29a914361ee81af1279142e1fe83ff0b9a036425744e78a82282a261c0f12042001c13791ea892b0d0c9a644298bd617d435f4421821e042c52343039696043452042e1809e116c03f429d8c2e09bc4c68fe6847708ac8ea42378c1e08ac4a341e3a53251742d381bc824f169ca4640df8aae1762002c1c5000a0a7470f8609024e078c11d84c3046e037c746803109121034382940881bf0714002829d1c3e189406f93c7024e078c11d80790986125411b878b09120b8474c83031cea0d2c3b88e9c86072db43b884711ade3a72170c48900621bf41178b8317021eac264429d8986049c11b823b000a078c14e86fd26024a5c463894f1ca608bc73b8cd4853b3a3473380310c22122434b840c824f00140f1823b098608dc0938f010062183414e8e6b1d22089c318870b08410a7609381c50f1a1e3c00283fd06063c4432486070c4a3c5411d803103c63c04261823701be2f2c0be829b053a3a446e5870b009e01fc3f4884d05c21dc41f780c5230e3aca181c127000a037c1cf83950d8e0c0c735940717950c0e093800503c63c04306823b046e014c4608e90824f049c00281e307fa08ec2618495046e037c3c681c51abe188c457850b28a2387c324848b1b2a36746c08d7d0c1a18ca093c00503c60ff411d8495046e1e340e28031024e3c0431188af0a16514470f8e8d0c5219247338f0505421432093c23b006201e400281e309860c0c2388495046e037c30692ed11024a5c45e88c7053a2e0c09388af0b0e1ba478f4127853a001411d84291cd618c40298201065a1d5409380c4885300140e28e1f0c4a35bc78a877101890c0e24a823701be2db414ec29d000a078c11d81c51d1a3a4411386231c3e394a14ec00503c60ff411d84950f1a071411782231e02399c457850b0ca25142002c23b00f2130c24a8005046e037c14e8ec308d60c0c7638d5f1b123a04245822f16d90c0e002829d1d861834261823b00f211ac24a823701be) (q (ReplayFast.packedGroup 6 0x43924f4d14b044a4632274d17123b609bc80b4033877e0eec0e38011003207144f4821b07f215c466a8cd901de03c4045843508ca118c01180110242071c01981cf121a40e485790a720a642ea019c1c7038a001c8259157212a45147f0916d053e016401984e918f533661dd89e9182f33541fc83bf0776071c0e28c1719af1b2460fcf6f043e466a60bc1c7038a1b2401180110242071c0e7821d0452243479a49e9982e30741df83bb00f2307c66a81bb19ae2864044859713d2042c476854b1da1335e66a81bb0f7a168460793b92a1933564d781bb0f7a26a260fc92503761ef44904c17838e071460b8c1d92c606ec60cc7bd12b9305e1fc824a982307240e583bd2a6e54841d14a21935a1cbc5104c0f93521cbc50c4bf3845208747b6491f8216247a5e8c011004606e4090475b8eb649aa5c8c5a30dad244e086810f12252dfe5bf843d089e43225bfcf3b086e3cf25bdc5a7277a1ab4a224b79a97626d25bbc1730f160f2c9404b6f8bf6071c302876306bd2db64b7872f130124364b7810b12192d6e3d9896696ab1ecc4c24b538f961ef44ed4b4982ee05e4013897329512d1e88f90bd02b23e024e1c2c513860afa55cc5c908461d32546d1551ce104f609e875707b249aa52fc5371da9294e30e92a0948f1ec464c4a458e6613b2145d2770516178a520c4230a591a2e12d868a9457096c955868b857e49fc345828e944f151cac64a23a2d2066250fc3c70f39180e2ce81110c05286e09a8e648517228c40c4285850a0a2c1d14a1194221ea43db8b6894232e6c3e18b6a94174c6c94a45e58446179228ec441097e4c1428e4a078062113c02994da94030a8c24c449d815a12724fec7b3173127e632392990cfa25d24fac67d0c92181a18ec5c32301046e2dd811b0ba50a260238289063a0b1a009c0131a791a1e009868693df004ca6849e7802636b24f2c0131571278e009945a8227004c08949e1802649d2371c0130dc527760098ee093ab004c8a849b7802626da065c0130195039e00980e681bb004c06e49cf8026358a4e5c0131b0d270e00993908677004c19d49bd802651424b6c01312d926ce00994a49357004ca50469d80261a721bdc01306f504560098114933b004ca2549958026504a4c8c013263d262e0099316930f004c96f497580264b5a303c0130c0d009e00980268a0f0eec283444988824e2c224475980861d624b5c12906ba08424b4c01327ba38fa4a2cd4d000a08a4718491b800a246c7168d8104ea3a4249dc6450482382249cc005045608bc6a04929820638aa48ec92b125e0b2c496491b800a247448d8e46923b09c41378d98923709cc6bc48eb843a08a46a248c1800a394c716821f1a911fee002878d071a1e2c1cd861d139e4f2a3e8c5eb0ec513e626a855109f1060608681808ee3004c1f4825b05de49cc0718179073a4ea40138b9128351af61cb8389064102b600980ab295d029e00980ad014d0c0e21083028d770b5c16e8bd08d17004c311939082af004c0ab809c8c67003c9a441198f621f2c65a4025804a123c2449020804b48fc245902c8027009400989cb02310ffe1f692ac8027004c01283ff0231006e1f286768027009408c89ab0036004c7584609876a3b222fcd1711f0e08a48ed458187c2178a2b8d40f0a1715c4115821d23650ffe3e3899087fb036c161401b8036142c1ff801307fa03b425843ff87fe125c35e84988a17009408c801b2ad626aa00dc025002617e41fe801b07fe1604256898b0a16172405d81b50abe18244ba89e513de24ec48d93971ae917fe13a826f23dd17c615a84948b03009408c81b511d60ff400984b101b60ffc25685cd1c7616042f8855b10fe1ec44948a11133a26cc49e89448be3004c2ff85f10d861c54345458180260ff42c084b0804b004c3194021800e54fcaaa4013804a046400981b900421e4448e4021804a046400987fb0fa217544604013804225ac00987710d751f463e889dc923b1e9c3e889e08d771f4435d4917845208741158f688027004c010c02503760462009c013004224e44f08917004a046440492631aea02ec48e4917804a04644b58917287a1e9c4ee491d87fa0ffc9894021804a06c408c40138fa2009408c87fb0baa175c4b5801b002600843c5943d24f202e404e46c9a28a455c1118f548ae3466c11091d88a83122c81744e789163ff2241c4cd090615c2012c7b1004a272c4d5945d105651ec2d684e70d92212c4e1891d035e2512012c0251395069669b954e804b25ac38789bd13fa17c4012801b002600840da8929132a12e44f786e10a8226740d2896913561abc4c380b903e202841658fdf200e08847f9499592d626f40da892913fa27540508995130d27564b589bd002600844ea80b9132b1abc4ca49d592d61a24083870f07fa406c6c69003204610ec4f7846b0a8225a411290111fee0fe410b49cfab2a0c824a3d20f0876480a425c3bb128d150e2a1884a93971f2c3d889e0937b25ac3b889ab8f6226563de8a2a92e703b404e4917922e25cc41489ca8d7b17fc2f886bd0d7d25fe05b92b692d70ffc1fe897f095e171408c896b13231ec4513497f8bf217fc06d86e692d717e42ff86e707fa0ffc06d84af0b8a1f1c08c49658a1e44ca4afc005073e0e3414846bd8b621af24a7c597129d256e1d5958c92b3) (ReplayFast.packedGroup 6 0x93627c8167049a0d9c43e89258f7e1ecc43f8a2890fb004401181cb038a048c19483a5078e21f43df89bf140a1d960998a26849b00cc0de876509f20934011801102422d5427c8011038a007c3df87b30f9228944a08a29217242842d3879904de1ab405c8fcc921b14f417d476589f2008c0088121006606f493387690eca21e63d989268ed3243443c82fb12f51d9693385a30ed2042c3b285332af613f23b4c9a72a9e1efc3e48817135e26b440594e91052268a3b2d26705f6157e3d98a0e89f3059c01980110032008c0e289710eca24dc2af89d3036e24541da84f906ce2684090810b0ed2499c4e8814f026a14f4843908302ca09bca7288008ed3245408589cd0ada151c2ce89570e660df486f828b13a2435c2aa844f138d13e61da89370032008c4da836f029a04cc27c8a27139913e64da81330b461da408184f9136a27445bc932f1b1d1da64da85fb0c0a072c0e2832924ce0f1c3b489d116f2276c3ab88170b42446c87f880b04de06122afc5cf0abe06f248fc2ab054a467a48ec1c703920fb466a4913874e0ea44b7487d8f7e249243cc53d12f520e63e587bf1431157e4438b528663276c3d389de849b244c48f89a483471efc3d98a2882cf093401981670346271c335832393ae1ebc4ef41a382ce4f7404487b313d9059e019816716aa25c20b3d3dd01de01e40e381c90396059c0958331075220e40d881a3057e157c1ad854f02d2200c43c8869059a0c8a434c3f50f96350a2afc43506460b3443e85238a46157a41cc12b27ba00640778079038e072401181cb029e05342ee886906b6148c41c887090fb153c8eb48398a9e20e2434c869059a21c63d9899a90d30f341d4854f10fa0fd2198c16702564f7403c854f0eca24dc4ef826d9ca24d8a0b3d3dd01de03c40e381c504da0d7c19889b502ce04cc49b8765836216ae4e987b113bd0cc60e3835f038a059c19885ab0f662702300c5b312a116ae09983338f66250a198c1c706be07240d8833106660b3419183ed057d0cc63e589ba86471f2c4c9426da7ba10d407785fb049a17cc33681c70392072c13685dd06b22dbc1c283cd07d60c8c3e587bf0f6628744cd8a29036e0b346d989270fd627ea191c3850bf617cc21a866d13be17243d887a713a6276c2d381e30bb21c3c28f84b084db17ec302876482cf4434878826f1fa500ce30085ab00660f941f183e7079a0e142fd8019004618143b28323130a250c4cd8167029a071c199836b125e259a0b3c94302e2095c0e381cb038a0b2c4b3836b27ba0224190807910e227b408181330a9e440c87891291c1a059c198826d100621a2191c60500660f8c2fd87650c0216ac1f283e7079a071c00c802306460dac0a6892b123a1704496894b0eaa04cc885829f05424982496c1c7038a1d5409990ff043a442a495c92b0eaa24b2497c1f902664402496c1c72356446c0fc8133125d24ae49587550266446a199d1e1221a0ccc8cd48718032008c0a64323864606ec3d887a714310c8e2d581c500660e140e5832110e20c8a300c601006521c63a08011004655da300c3e312c627022d5c03307ee00cc1f3898107ca24bc49685ab12620f8c499899f1256008c00c8943029a2664167893f0bf6181430081b50eca21c43aa906e93330f9c1f18933038e0fdc8cd85fb221a477c19994df23c126064c08998933f071c0e282cb03f2073c8a1499980660f944cd89850b56266416582cf12ce28944cf83f70c031804302824d01de25a24cfc3e5133626141678a2507c62704099802300320f9c0a683f7036a21c4820499987c62704099802300320f9c0a683f72219260601983e31302258e0dd89629303008c1f1801907ce053430285fb0eca1d5409983f72251258e3d889ba90e3008c00881210be6071c30281c5003e0a7c85391b9121a1d1cab580b9228a09bc7fa45ab8b5600cc3938127070a21c43ce85ad0f6225064d88733141121c639389a90e66533c4ff45ab8e4e00cc1f283e307ce0f345b68bf310e2524c4b18a29135e25044df89990f0e0b9c0b8950f10be1ec409e8c0f0b5628324b1c72f12c516ae2d584f890e318141f185fb0eca21c451089810d1e267a4c0c7af145121c61f383e307ca26041e6938710e126065f985a3181e1ef44c048718c0a17ec3b2887117a21a544cfc0c50e5e26c43aa899e97a31cbc4d149098aae4f12438ca29135e25044df89990f0e0ebc0b885c105ce1d5412b887112123d843d24033837600cc5bbc7bd0f4e2872019c03303761e2c55eca290f6228624c0c7b11451258e3d389b0877f258c3d38966806700440e480190396007c01983c116ee0e8c083809d0d121e7c05c40338066305c0e4801903960fe455e4033982e306401983bb130217cc302874716da0eec1df87bd12fa2f4448690c69833072400c81cb157b2af41d14033982e00cc07881c5183230741388fe0983b1a240e2930a9833071413a827322ad305e60c83f927ba30741dd8c16983300cc2f981c7039218140e581c507460fec0ba81731b1606ec60c836906d61d1c66c8793181e26bc4df89410b761df4ac5810b124933660118173002204840e28e971bfe392c138890c983330644b14bf397e626bc3998a0497e71cbc39689a48067041c0199280919323245f991a9043e3df266ac0d7057d31ee85590b9044a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8402e498980de233a2ffd51d0bfd261e320834d29bd26161f48369290d260630d867282a7054c9ae497192e233b43e08cf292f3098404c4975809250124b8c7b50f5233aa4b7c0d9096125b62e290989287250c085810f151d250e532810d189507ee14f805903f508e611c89c8926f188433f805c923b08ac0ea4011802226fa48ac011138d23a6008896e91cf00444fa48b3802227e224ec01109391dc60088770814f004405340ad802202b243cc0111d6d1a1e008868690e300444f748698022278a089c01102251da600889ea8dc700444f0469d80221b8a303c01113b917ee00889808be700444db40cb8022032a06ec01101b9177e00889bc89f300444b643bf802226ca1bdc01113550c8e008869c839300441bd4115802204520e3c011133907160088986834700444ba405d8022181a013c011004d00ce14281f0804701749d8401f8bbe1e7200cc3870f2e1c92008c01900221da200cc011064600440d1878b0046086c2fd85f3038e071443883f70cde15c2008c1a310d200443b683be802321e40d1886900661e2c011821b038e00440e48019038a007c473857106ea0dcc04583c7174a22cc4f283cd09f2155447487b3126e2612474c1a310d200cc43c81c700460714473857104360dd443f84f90a6601e44b881b7122a0ed44ab89fc91cf008c10d85fb0be625e243cc023123a068c43488e916aa00440d1878b10d200cc011821b06ea0f1c0e48019038e07146c5801f13ca0f3443f88e90dd20b5c27c81b711ce21e249bc3a900460b5c4a181a5141d23a60e381c50046362c01981a30f16086c2fd85f30022072400c801f12e224741ba837310fe0f1c4f28ba5139a4cfc1f48345126e151c4c482cb1d6a27fc27c86730aaa23a44e88135223527fe01181c7038a53324b3c0ed057d0efe01984f88347068c0dd8a028397056c0af8f448047259c0dd83bf00460ef4a9b8689020e27fc0e381c90396071450180f112660fdc1254a0396ee2af24b3c3bf0046068c43487690645258633594c692bb031c2ae494d821642ba1dfc3bf16b625340198869037625844b387b512b927fe0e481c5270a00ca2d5c3c70e9513e627c85aa924b0eac7ac8ecc8663023c49241a383460cc206fc5a301bd27f64e687b31411260e1f68932923b071c0e286c9123a307a0eec1dd130527ee2d193c486a71c5c33e8718869f0d4c1a783a293e303dc02b87ce8017015c047800a93db0bd4a3f49df8c3e190c2318672827304e441049db8afe15f49718dd5255113b62ce811109d9275e26b8dce93ab16b44e9c61d0c361e624e5c31918ed054e007800d02a527260219198938f05dc4ce839c938327044e387c9172d271e4e087c313f927065b387bb16d108ee11d8006937f0fa412d82bf041a1e2c1e489bf133a05dca0a49bf87921e2c1f4825b073a4b2c51549bba17e05647c145ff8bfe400a4dac5bd294d0a160028284924f0f6449341818b3a06022c1c57b0b05182e226860a890b0fa42424911800a2442368c0050da124262d189088bcb014c2f249b18e1e4a1218ec551063926be1de8ea8935b08f4ac049a98c32560a4d3c61d2681067e2e0819e873f0e441cf47598c3e1d624d2c1c71c3d268e0028e28934300146a0499f800a390a18ac0051c59062e18a818b0249266e1d7950893330fa46bf49938c3e360a4c0c5c913a91a1e4db868692fb001472440e78bf6039a08bc2f3022d25ee0028c12873f0e7c4e5496f8552451c0bb842f015a4bc24b1c7c70f622e624a8c2f70e49252e26a85531481250618f8292927f172496d4869879221a2499c78b2a0d24c633d80ed051d249601a8d9f25dd248630c8a06923b071c0e289138d9208741148f6290e3304401948698d5e54da35cc3c90d7120e62118a0a8ed31ecc3e48a248c0b0eac2cf81828abf0f0c1904301899a180a11ac07d0469008e01181b7006616ac1808033004606dc3e585aa866716ec970424d8a9a33720b3c2cd07e9008e126803300460cc42f986050e8a24943a34023907221a4199886902ce24841b38913123a20e43b483d3004600640a7893107d221c416683f510ea498caa7855e926317ec0e3860503961d8c1b1492190d220e41268167006624841b749278266297a48ec869107209340b38033037a24741b389218e821ecc4a18927075627043b28a0891cf0eac3f583f510ee202c7668a031b6627c2434c839049a059c0198971037a169c43485330a7a1b5c4e84869837a24541da8937038e07240e2892106de21a44c485dd07d203bc127891d282e54b2434c9151342042c2d383b50f161c9c1ee886911ce2474474492186ce1d044da89cd0266563248ec5f30c0a21f43a548e993a21d4c4ef48e7838e07143c18653049e01e44ab816b139a1ffc49592630bc62742434c3dd076a006447388e924c6202c2f18ec9105205fc4e889cd1392026c04e82a8907300cc0d885ab036213e63e583018f662872126c4f9049a24c40d488391226004401181c5036224744be89a9124204844c9810b02de0f4416682572126378485c83f506024bd241cc24d126206a427c816706ce06c448e897d1242264c1d482cd10d221dc4058ecd13fe21fc41c49318f9613e2497c5b129d124b616687ea849b13e412683329257170c2a885d890fb15445c8424d849a06dc27c88871071) (ReplayFast.packedGroup 6 0x46429f84b92a6a37fc3d8888702e616cc6ab945d0d4e018c6bf85850d36108c2e48543293e173c6068b030a9a0f740b180bb0336206440188390aa6071494a80ef1a9d20e66238cbf0e96043c38e89ef02c9058e0318c4728ba1a6c1e585b31b5e37d436e88b30e1e04ac4348839033232fc40c9563021e200c0b14063a8ba1a6c35388870b92018a6ffc543284937f621185c924c623fc0cd8199017604ac6d7931b0d8e383c2984dfb817637860958ddd93da37d22a1c1190a7e12e4a9a80d9029206a46ab85cb02ea108c4f68daf263622bca5586dd12b21ec41b78c0d151615345e088291012150c6f085531d5525661e381c90f39150e4ac8a8a8a7f1f2c6ee87cb0f9a150c3d8853e9bf31b740e2453f996a16541ee85bb1aae153408d85d3025622dc45c92631016066c05d853f0b660f2c443945d0d3637d46548403197e071436e8d3a9beb17242118daf263622cc298453f951614fc6f5c8291781150e2a187b11605379636e88689a7705cc2d98d410f1612c44fa842d1a75378e39f87390be617ea2a1c5cf139a1f2c2a18ddd8f6230326eac5951ba9376e3e38c088a87377406c81a9029204642ca8dd10a8621fc1b78ddb1d4a20243d88de182de31cc5e08c4707ae095c1da92568a8704646e887b10b2a2f0465f882901420434407880d0a86100c44a88a30ad615a4a9a8949092227b4a5c4ddd8352036429fcd570d5e22c4457871513da1c9c2d686dd0db2072429f4ddb905223b45d14dd9954a100c54a4dd58142150a6e8c7b11515373e0868c3c8a5f33542974dcb822618020fac1f50092011c3004d7f8b9235fc9ba4dc78fee4acc36e84b087674cdc4734155875a0ecc0aa49b384b626ca6e1d52f24c936fe2a9936e919b35f438c452d8b921fdc466852c9b77010c02086bd1c35084610885c9179646141a485309b2b365400348cd8fee23326a0c78f261d265e02e8a8f1a8124e649c8d488427084ca1d89969b6f1ef464b4db58f8e1ec43de8d2e9b631ec43de8b9a8ec31c5c38a84b10c36108c21686728a931d7c3b085489b5b3dcc8888159216136963e38b289b43199c02e42b18cfa18fc1584d95aac236526cfd2e1180136763de8d089b330ec44ab4c338f6230ca6cbd04920ca088482d4d95a33e08848f64d9187c628a26c6c4230a61361e3de87c71a2d361694c879b0b5a0a026c0c7c70f7a2e5a4d9c20d1366055c1d149b385ee083c4d9497b92f60a3a6bfc78b1afd15261a085489aff16b48ad4d7d8c364fca6bcc397020226424a8c4db12a110ae215807693db108c4614143828627b24a8c75f12a135ce127959125651c8e391915d234208848fa4cef8b9e25c467787ab19e135be2f590469adb4cac6b492450de649326b4c6ef0dfe491a108c7f728f250ec10894811bf524e649c8d5c9acf433c7cc81592261359631f85f70bf5358e14a8623051d1a9651486a48a93039402e453f8a921ec45458cbf188e32a430185690a7d256665f8c4713f231ca1d9c3b307622a223e6c5cf13991f163de8c0a8a7f165c29f89588f830b9ca19454b8a96046a3dcc7c10f9a1ee43e28d2e8f831f043d587b5199d1f0666887c119a535663e58d578f621f1c6684abf8aea2afa6a8c5f3085a4262313c1e70cca189a6a7c64d0c8211ba343c5c909aa14ac216954d0d0d35360868cf89a8f16c4438498384b6260a6a2c4a10a35350e0bb916a9a83097c14a4d3d9f0246bc11191d49a7707144f54d3780d64ac269ad31b0a61349e17c947e9a3f052c0a18026988b4d14622872d187934162ba92a499f719ac6a346b785de0d8a352c6b70d4a017267bc4770a35336e305949c81bb0fb406e429784be0a5a392c4db0e493366357927e99ab4da42984c5784b60a3a625c2e703f20cd24afc5df12bd307e3de87c7164d30763d887bd165530663d88c5e982f125451484f90581304e27c82c298231ec467e4c0f8dba1c5a5fec7c70f6234925f9c54d24452f463d98c2a97231ecc5544b798e7e1ce41bd8b778be62dbe32f871696db1ecc5f140638e7207242f993591cda10940758063095a180423f8112939f155c23442c98592083c4e74b5b86ce1d9a5aac7b31a492d4e3d78cc68c0f11dc9748606965b1ec46634abd90760e9c1e88257290a543a503c547140d2a3e35a86a300b92996663875518d9297e6928755191929163ec886c94571ecc693401b8dc21c5400d871694531e34965469f8dc2238c962896c80371a24083861b077a26bc12d932500361a7c11f86451a9e01743c6849489db151c2764a258216043462b4a21821a55ba50ec72728e91ac6358849894331ec46934a0f9a4e1ec43d38d1e9367177c4d94a0d8b66236a505d38d105128265fe92e0940f043c522471191621abc74587390be61a1c32f8710940b03640a44a03878221a24ffc5ad038a1e624fec4db1af527e6173856c93eb05cc8ad949708fe04524f7c12b0a6127ae2d9917e93d307e419c49e582162dfa496c3d11259278e1d58f5911d927862d385d893bb1ccc30148a5914a3b224e8c5c10f4922b60348026903f22b440f8580939b2cb43e58b2d0f7a1ec466947238e4627a24e4c28312f5271e39d805c81bb03740d349bf8c8612c24ded3610e82359a4dbc2ef288e0ca41b392ce9367096c1c382f5052249fc0238026935723b4713926a933b)) (q (ReplayFast.packedGroup 6 0x1cae3e38d068a5b1ec40c880631bfa1ec429681910a9a018c0d78b1507ba16ec39583dd07821e246a6879b109632143edc13314451e6e6a68cf902f6315409288ed076227e4399880d12ae3214301885707c61cc4265830b07f62e0c4908229042242923c4c3c110fe23e42d68c5517aa1e7408588ed0e4e562c4068c8510ae1cc4a3a8b828e5716ec08d894f026631542f4c84b190915be095958c88eb16ec23a84bd18ce3264085958a88eb16ec08d894f026630e20c8c19100c61ec423a81af1b4911d60c8852d0f6211d4031456ba91609f212cc5bb04b24b843e388171a3238345f6447588ea06d4269c7c7156511d61ee85bb078211d443f884b0a9a1244099811b097a37dc68c44918f8e326223ac3dd0b760e0c476880924c6066c0cc80bb025611d42a6894e88eb37746ab43838f8e319a0c8c0630a5a06bc3d881910a9a09dc56a8de5035e20a40508809101e20343f08843107e22544018857114611d4573887f163204340b283831baa15ac2b4849112921a246ff4383825606bc4258af307ae21fc58c83b502de095c1e084b9161e2de46ee8423142602ec6a086c70ade0ace1c182b288eb0ed41e0810b09a62c642d692990f3a1a24393948f0f8211d2269c73313f251d423acaf30e622b1a13bc1af0782283447c88b10d5e1c9c7168a3b16320434573812511da0ec44fc8603101a255c579856910ae1cc44a7830b158e08a424490b6832316ec031852d07821ec40c88277109615342f4881924c6200c45b84d30ba604cc25c81b5152a2de42118169142601e436c86dd03921e6c158846a84ef11d41ee85bb04ee17a440b881910c2134c099854b036a04cc1ee85bb02e229645388a950a9a095c1d7895314120b9c5f58aa50eea1f5c33585531dd917a697084d3836a29ea13bc5bb07821cc40da9523149a296453881cf0596153412b83af09a6205c931883b116e09e413b848d0ba5134e1ee85bb0336066405d812b1bba001c25c8a9488eb0f745068475109629ec099854b0e222a5223ac8b1141a23e4552854d0d5e236c2dd83c114e20494140810f12a629ec3988d9d24c622dc6ec85d30912122c7e580ed13d906461ee85bb00c614b41e087b11c62064443f884b0a9a09649708133102e288c405810d10522f7212cc17b0b762ec46b48c891012375493184b9033606646fd8c7e832316ec1e0819104b22eb45058c3884b30f742dd88ed1012498c0cd819925c202ec095854d129e12e46ee8c7e83230f043988191175a2d4412b83b50596153413e86891b1906461e083e307ba16ec3c58505021623b41d88809101a498c40188570336066405d80bd017e04b42a6816b00f203cc6c686891c0e041c6c883a306f60b94314856d27b60c240df802f0e561f6c2f484d30f1211d412c81909b1b0f04a3d882b0b5a3632718c0630a5a0f043d888f911b622c4357854d1b1a38b67458e278e7237d62f987149b1b15cc2ba83dd0b7637d4a5a8d8d25c204cc40b880b263a387662d8df7821a288a6c6c5bb191230e4086894f144612e40958d8d18fd37d614083dd0b761cc46fa8c5b1b3a205c931880b116e060424585d29b3b0f746ce4df58b7623b440492631b3b1c640cd8df526b514b62968cfb8f62367213ec829014209f2625c3b70d2a1e1441480a11012203c7268867107e49425f5ca7118962932313c7bd0f8e2faa296cdb50a5a018c0d78c1c8a5b018c3d8852d0c4e06d4343c5bb1c52282c70f462787ba16ec2e7884b036a389470f8e1d075e20a4050854d1012203c4a79263107e12e40cd8199290602ec09584231b5e37dc0b1875f0be6199438c8689291e558c0448db08a5b018c3d88e271c5a2fbc29681b50b76387c714854d25c204cc40c88030f7a546c68d452d89aa0f742dd8e2925c204cc40c854b10062184a4185530c4e15340b480790d0e14b43a78cfb067207e46d84e2d9c4e38942a68e2d036a387a716c5bb0216562c714c7bd1935387670f8e1d1c49389e1ee85bb109606d470f8e251c3a23b4085854d024a2024406894f0286498c40184b903360664a4180bb0256108c0b18e2717df1ef45f74e2787c60ef41fd816b00f20d2c12f4e258f7a31a270fc7bd156938761ee85bb11da202493181990256252c2a694830972253a707c3b512ad383640586088a9712e42a54e09812a49746984b79a5322de43ce4e03839e424a700c597153537fe393882a9bfb06d454d4df5817627b26f2c1b5147534d607785fa923f34d448f90630542417a6b9c64b1b4d097e0798077038d07ae3a1811f03d507a60e38a8f052a0a4c12f899103d201726b4ca7b10522ec26abc4b9097a33c26a7cc150806309a6a0c3b50142095c1e08595021a281c4a48ae70e4e1224425879d0f3609fca478a1311860734563870f01aa02246b94d3baaae03ca69ad1f123920a7c83f4383865e0e0a276c73309d926f61e389bc9243087c49040338c4600ca1d9d37d076533663828d688c4f1aac31347c187621f0248ec60f1239275e3c689d68eb70f6c3ad47b98f724b625a4c3c919b127d612d85dc93bf091c4ef45938a76164a3adc1370eb527be1c98b488ee30f0c3b842e38dfe0b8a41cc0cf1071018e3e58062907303b46e5406380c61f322a1c3e11bf914fe1e585b302e635046f285b30f1634ec4fa80ed0c01058e2e48d3480c7) (q (ReplayFast.packedGroup 6 0xf0429d8595168a202440692631006215c451872b076a26dc5738c4f026a178c1e683dd17f62dbca48958d04c621a462d49b78782042c1d38d8f12a62c6457985ad0e621e7450e8ac68e5736945d6810b12a509661e0853b0b2a174c45c880b136e2d1409a872b14b229c43988259149928662d6947b0f3a1a9c34d87ab8e6e2ddc0e247898b2a2cb41e087b117c62aa458f83b510520284404880f101a498c41f88570666323c3988b8f1096317c0e7810b27b60c2c1bf872704fe1a24415460384ee180a343cb790f56387a301cbef0b26042460e85cf139a180c3c4884b0d0d1e263d58581272e2de2301c5950c06387c712871191da042c406880312a5180e3d583e116f255b44de45938f7a286200dc0630036145413b88af0b5a153445887270d5e51740d787b1151632fc266810d0c06164c62384b90e2232a228ac1af165909de2e781af1399006e00d86af28ba018c2e78789037a22bc2d680630b9e156c2a685950f6209dc35780630b72165409a8a2502a244ec5d0851524c622dc24485d2944b04d445785ad0d5e51745a8884b144a2a945308a7107ba043c5114a25826a28941bb83dd2b1a309a512c1352ada38724a7c10d18b51e2659686af28ba22bc2d685cf0ab615342dc859517421ec45548b1f1a1e30ac08683dd0f1212e46748711024a122486e47898236253c0998c5f1096323a00dc06300351cae2e9811b0f120f6453d4515a5c2544c2f1401b8f7a006c5bc81098b9e06d44e6401b983a1ef450c81350a76173c4e685b90b2a1cac25c801b183a286409a853b0b9e27342dc889507ba24f42f188191006218445589bd109605443b387b119361d5c6c78515223605a419c8109173926f63d88e248e57046c4a783dd07c20f643958c9a878b2b7416d8ac8823b0bbc08e83c51b360d9c4de43658776054431982ef06ca1cc49b34a13944a29ac0878a9c8f9f1f3c03f43a78e665452105c3a9074e2eb2089c0b306ce076493d86bd04ba044c040820b289126de51d88ed15cd254e29d94e68f1322e440588ed14262b9a395cc6912a630d208ac0d5010603ca074c0cd01a603b408a406380c603a408c406380c603a43d8872a80c706d40d780e90f62380454d854d162a16ec03187bd190a34241ec81330f123534511406380c603a458a85bb0a9a1ef44258d0918aa0f045d0878911da042c3988bd519f220345c1873310ae51d212cd5231ad103a64db8d5900c626dc07485d1097209641f680d71e261f342e581a902921b849cd9459292230cc2a588bf096211f41c48d9d12b214844348125128642fa074c9b701d235624dbc1af04b103a612c806307da035c0a48f130dc203a44db8717096208fc290854d24191a463488cce9b5f0ebc173810f299536963d88ad49b3f0dac7544d9d8dbe4b9a6c6c7cb16d535fe3d887cb178114b63d8852c822b04543004bef8f622fba6b4c1cf000d312643f8a031827083c104837084b309646ac8c1304b235043e580630b7616542a685d309721b84624953496df1b7c5b74c1384b2356412c8d410f9622dc93185bb25c2304c3d88c729827282c03149b781b64cc23e7c7cf0fc9156610285590bb926ce00289b290e332fc2018ca882e71e2c0b983cb07d20bbc1d1826125a216cc107820d10e207246e581130d4e26da4f5c3e90586528c1068114814f18044f581430e6e1cf460980a69aaf02cc5a44c13841a304a6a0c7b10f962c0a699cdeb1515325e06d946a84b306d412c4c4981b636ba619c0db267509660318259186630e63d88da4986730741e08c019d52152e06d86e11802534c16142598f7a018c12c854b17d71ec4269454b8b2a2de43d88c3314f604cc1ec854b17d52de63d88ab484b31ef40318b791b6a0f043d88c490a9a1f1c64b8c3910fe12441ec8258992f0f042dd85951096319c5a2810b129e20346ab880302ca036c6f0427b85b209ea624c0630f6216ec2a687c717da30e443f84911a3204cc1ec8df698731ec423ac59509220f6423a4c178f8e325a5bcc5bb0b2a1ec460b8ba10a9a30cc61c85d309722de4414880924c64b8463f80db0dc2465c9984c39916e22e4931880b25c235a2619c3c10e62300606d8c0096f32de45e44c178b76153400d8bef0d0e212c634894f09722de4a414c018dc21d825d0c3c11d520f9412d88b10d721abc5d093b5048a1c624e1c0e318921a2435a81071a6634fc0e380d313852fb606d801097d72de454a4ba18d5e31225bcc0db0dc236ba5a8c01101da2d225a2c8ed10522eb2509c8b71172498c40592e111da30e2506c3892921282e06d86e129321d824a9c36524dd248612d8c57073a358c0028c16833b0f5c0fc819c896f1e2c2e48d7f25d2163c4ac85f3085a12da0c8c829097255c2031c1911242165403149218f623082031c19100c615be3e38c3280c7064403181af036a22541e087b10a9a298456f85bb124212e460a856f174220a41da8809101a498c401885725c23004398884b168a2fec0e7810b02ca0c2c09587331296309a2b7c42311b622c435788f90aea15cc61387190e2a187438885f317f61c741d8856f0a6124862dd85d3129e22dc5fd92631096367a44ac7bd0f6230d20c8c063036a06442ca85970f371ec454d452d8f8e2fb20ccc42307ba066c0cc80bb025612c44f688b302c506460c887b10a5a) (ReplayFast.packedGroup 6 0x2ec5b9876108061b6436e8a031709029e41d80a7150a2eec620853f16ca2c2c0c68ccd07d204440de8cb901ae052466085bd0ea614f417f812b034e15fc0748caf0d5a368a074ca851776044465c85ad0216073c1d788291432167c407880d27b620fc42b837f04fe52e4a3a40a790762eec620853f16ca073c585818d03ea0dd450280a711a627f2053c0e90796029c4f586db0dbe21a2502cccd079616cc660875322e6221ca0b88b30e2d27f66578cb9021e42540c48fe10916001a41dc83b1e0d2536a768e029077299c29f837510762f4c16b8811298a3ebc4a6483b8a7e07d41ba8bd31022299a2b2cac310222b922acc3e124c623fc6ba9363017604aca4c8dcd0ab114fe0c68c971615082e0568498830f2a1450c859f030d06360c681bd07d6082c3d98a0518822a1466085bd0ea614f417f852f82560f7e06c8fdc85ff042c0b285650a2106360d4820b161627f45dd8c41180e2bf4297818d0a7e33020c6c17107be0ebc12b83cb0b661e1c2c09439102e040c41d950f28ba063417f868928d114be2e083df188232e408785472872288c660812b079616cc2e4888728ba4964140837b03461c7c29749fd8f66082e5858ccd18622fa4632820b07a20b3400d8877140e2c940d48aaf02de27f2503cccd003621dc450887524c6063caa781bd1a420f2c29f8d1511a6340c2cc8403140e33b42b4819893fb1fac4fe8d03013652fa574c3dd031e06f40fa85b302e233345f48c6504160b3400d82571cf6455c43a886705fe42bc57481890bd2340a585cc11168a34ac5f28db919922c2c5a28c111b72212c6644b0b992206d40d78aab1642381440b880b0c122c2a608cb451b7205846644be3969a0b9c5ab4af381b617245794b83986232540fc8b94968b2d140d78f0e8acb15943ff41118e6604449f68b79a51651d25a2d03b20a21ebc5bc8be31706325409981b5155e0ed4513887f1a2928269708a092b16205c3b98b4497f72ffca568bf497c72de44258b82976318244148cf4975b2df44148a48973b1ddc8b34b8382c22de66dc8ec096ef14f45f94b4590aa1f021fac3cf07520fd41358876961721fc6884af388ee3fc42c784db0d3909ae0b7810b05ce09aa55ec47715792bb62e094e0957b350c2e48ff10e9a0ecc2178aec93fb202c0c2817f0ace2af24cdc73913f909ae42a880b030605fc18283090ace09d4135899a95db02b49934ae9816a205256ec3a3056e0d8a564c6b31a8d09a60b783a9021609a2563c5392b192a762b981a6952f0dbc0fa82528ab30fa42ac4a6ba7ce0d8a0fac3cb0b66518c0fa4a678f66319250ec0d5004d09a62cf80a1030a203442b87e105ce0c1413487ea827b04f47788a1c944b0974a2948bb88fa22ea50eccb910fe310250ccbbb01422a1229bc4cd0a6e27724c0cd0b27da31724a4c257189523469fe898089fb168c27e48c3838e0a4a45cc5c10a8522de39c837a90e30f1c3ce92990e7e1ce427c837b0e2e191416147e38b4e25623d5c5f30e2d1e6e0508ee910511afe3ce92990c421afc33e93728f1315546de472b86224ed215dc25b040e0aeca7a81c68c0748f42298f9a83bb0f2435a81dc8bd347542458ffe823f047c02545d390c227a22dcc1350a23144447645658aca1f8a2cac137026a2bb228ac51514ce043c54b45158216043462844d3a76e182225ec011023206d425e447588ea202225ec4bd002206bc08c44bd897a004408c8cfb0f361454269887f0f6233e449385e88a2b1ec458a44d3826a14ec3d8851518a912f603180111821059e022955a80370ea41e8816680231f2c008801b1ab1096612c848b030111d64539454802306bc008425984b220221c1c7b10705065e3de8ab08023006c008811b836a3562008c063003636d40cb85b900222ff408d84bd0f622ca423a8cd08237165408d85d31172202c26988290a59046e2ca8c39026a0f8408d4011803630e4031801b1b6a065c0088d5900c636d425e8bfd032e1ec423acab3026a180c2488475124e21fc68c460390960e0c28ad31d0a23042c8aa41978a762ff2008c5b917fa30e42ca81350ba6046c45b83dd07c20f64931819701761244008856e8973031c0914483826e04d457443a78cc21c5a183c257059609e212cc16f0905006e12c81a900c616e412c87b1036a350400d8d7f00c62cb42a6860304b2517434d88870b9e0c1c623887f0392156c1d384b91952197c2128466874f04d42ca811b07ba30345b78870860f16541838cbf021e0e9c7058952860f221c393945d0d3616540e28307097214446544307875e04d42e9811b060e22dc1ee81cf24c630346c6819701763672183c5d3023622e41be83068a23517434d86a70f56221a12cc25900c6006c30187b10a2a16dc29d81af151634cc2e68809101a229c40188a301b21cac62383c710fe32fc266810d12921c9c3b7879d0a22104c461472b8216363c0b28c73025643f212cc5cf037a018c00d86030f121ec430185cf04b221fc425855b06ca1d9c3958a3b154a249c53d472b8a76165439588291012203493188031146234458c8af3021a363a468c135161644f4644876f1d591cae6d28bdd124e2ec212cc603078214ec2dc85cf04b212e43958a59147629c454a88d114f61cc45269523039e26dc2ad8125154a043c84d49b787822862395c2590972)))) (q (q (ReplayFast.packedGroup 6 0x2bbc1f085c10f4a1b1c0b981d117fd05ce36383b504ae0a941cc827c8293029c585811d10fe06bc09e81b5146e2a7c2a3884b14f21d5409993631032218419c81f704d60f842e09363103a241c3d286c71032218419c81f714ba36a4150836b23c2443442891970a45051e73081511636156c3b3913d0a7a051a09ec0a7023a06d442581af10fe2c9468a8c95046a2aba08ec0a7023a04f4657887f1972151c0a4817303522a141da958d01b204ac053887f19720f1c6ee8403194505ce6668c6f0eaa32e42a385990f0e1d9c660855b0b7a04dc2668efb28aa22a4455886b120a11cc96e86c701b217342594149814e21fc65c8547161633341e3878b03520fac5d28a85076a04340c38809114e05cc0a48cc082e716f43a984cd0a5e144a09ec7b3027905260a480d71a62025434d8714827b029c43f83a9023a04f40d483d51a2a32545578269059a30c406b83ed144e04ac09b8f131a4104f6053887f07522c2c0d483eb155e340c68a8829144e202c0958877003630c406b8a9d10e104760b9813d180e04746378afd199a1d5465780a7161604cc70288171032202c40188610fbe21fc414833919722a142a38279110e05a45b28727044e1e0a0e8c8bf04a904f60b9811d18de2bf46578ccd0eaa029c5858e0504fe206454288611156221c09e81d1198109fe1da82570b820f6405383c71052202493188ff1aea1e9405d86c7054a22fc2b5411d82e62bf40de8b0b014e333408e8cb9041633040e8888684170f843a98a1a83a31cfc39c81d082e7029c0b9820b0f660ea443f8b25192a2abc3b28d14841705cc3d9820a84f3221c39f873909f251741d3837a84ab036c438420b814e2c2c43f88870e7e1ce45928c951a2a249c1054173837a09543d98b0b014e30c40b9826b8dc20ff212ac255037909a668187eb155d095605388870e7e1ce43d980a716162c9400d887524c6553c105cd2103a317cca4b88390bf506362d687990e2a1cf439b84f8817f095c1d7827d0f3635d434981d1017e02f45224141992a27e468a40e98b92350c05640a781d206bc0a08ad1014e2ebc5d494ad17d105060a08b0b01d255ac1e081af014e06d40c685ad0f3a1c9c1058a6d15ca314c9d18c648417082c0fa87c110a6216c93187e11c0a20a4589420b955e095494587c0831b06d4ab581af031a082c5368ae518b208d61da8764841707d45d88809101a498c42b8e050f821ccc58b41f5a95a28da0c6c18d18c9051e5f9855b1cc22c6c89e4141961603a40538c372ad6320c1e081b514f2042c414880d10ae05042d6947b0f3a1a6c39381c528ea2d5c3308c0e828329e461b83af190e0c142a3840306e2255c63c80790cd6558c23840e99e1608d40a080e9150a042c0b780a718de0b9c13f83af06de051c06b83ed199a1e1c1ed875503ea3c4c095926b10be09e413541f598de33343aa83db0f0e0b9c3b38cc123c21d6c13c885e828f2a14085816f18de0b9c1d78b0b180e095c1eb94fd039a33343c388671012061c0bf8caf013609bc356930a828309fc07480a716160dbc3d981f5060e035ca6283f5021605bc1f683cf07963c4c0958141028e0e0413486ad04150e0617383810ace53fc4d5876f0f810f2e1738767274a348475d8d8f04f22002183d4c507ea0b348d14305a9da04941d78a79190e1ccc2a393ed0ada04444ab90bf101a2f8c03c856110ae19ac4c7830a84ff03a40de4279875e2154a3687d684d32abc1348d0284ab2abc4148d0283eb1ecc64a40e99e16029c0fa80e9046a0dbc0d4825504f231bca568ccc84f320445e942558aca2bf2074c0e9046b53bc63240e99616029c1b781a901d208d4443945d0e7a1cdc34d805d0cc2545a11ac18d0f6631bca568afc831b34545928c95021e151c0998daf28ae0592074c0a706de06a40748c41186e2fd4572801b10ea498c7028ae881d32c2c053836f01d2221ca2e873d0e6e1a6c02e8661152e518427a871681d32c2c0fa80a706de221ca2e82811f9e19ac3878cdd0ac2475c8b6921b04de404c0c480ed217e41ac08782a51849029e58580a7035e0f04ab581b50e62548c074818d17522b445e78a5517d2167c1f0956d14162f7a0c6c1af036a55ac0c68a6d15ca314c632882907c2202493185e3141631720c6c3c107c60fec0c685ad28f61e74310869b0e6e312427c83fc831b06340e78ed9075e0f041f183fb036a55ac0d7878b29da08d45d8880f101a20fc42b830506160dfc393882b0d1209fc050811119e908d6a7683af155e28dc54f8a990e660c2c429885924c620fc6ba800701761224245899904aa09fa0c6c3c10e6206d40d78ac314922e5408583e12872282c5c540e99616029c1e081af2ad61cc4a9181b501d22ea45cf8b3715a22f3c52a859f021623b449e8809101a2f7c4018be90b82150c5e2854f080103a61e08731036a55ac37480e9169a2fd45368c5304ae0b2c1da88290f3609f44068689100651ec2d6812518b204342868f03216103a61e081b52ad60ebc07481cf031a16b4a3d879d0d121c9c11a810b0616216442d883f0fc220a41838c1a846b16b4a3d869b14061a2452e8257059609e441e89b7181e20d4548865304690636092894d059629740888c2481d30f0439881b52ad606bc5a18ac314922df45d683dd02162024a1c926317162e542e08d750a86) (q (ReplayFast.packedGroup 6 0x6d42dd8687057e05945f786091012498c97082e98f6238a215fc7bd057d09fe03184770b9236d43c585b104fe350c06a80ad10290b563de8197182e04342dd87da859f026c05b81850c4d0afe3d88d1a85770a5412a8c3900c655ac12a8c1c852b0a5400882bb052a1f2c65642bb80c60a5614a8d588567095c1659464852b375c3e6427f8b921e2c2d88abc84fb20840eb42798b9251f213bc27705aa0b34569427795fe0b3c565426984ee09a43de87c717f207745fb427784d21f2c5f8426984ee09a42b7427784ee12f46eb87cb0f8909de3e58dda84d312f4ab5889484bb17dc9f4425582e60e0c0b987cb137a0774113c7b1188d07d63968a6883c315c481b8e5483bb55ac25e41d188ea3b220e5c1e124f9065e3e3819683871d4c5324187830e1f320b9c277078e06bc0b984bc83530f1c24f8db30a59069e55c9482834b1b7423b89d70646368a0ccc3ef0f71061e6ac83c71b6612f20bac8d3097905ce6d98d5882cb02dc35840bf8b821e1c1ee8257075e20a4404926311fe219c9b18d7505ca0bac174812b06ba1d3c3d286cd0d960a9405f4147864612620a0c5c107c21dbc3d24113875e167c3cd837f27b503961e981a481b3036406540e3814e273206ec3872805036622584510c05035e7cd9309088a3e32065d55d1f3102ce0438083004d029e053849f014e0f243c580d9016605d4065825b07fe035c1f689831a7e1a2c15f80e3015e071c325820700e22a3c06e872b0ae61e82065c0b3035e032a068c8410396421c0ae8f368197039405380b3035203641e4878b1d1621fc78786af116222bc18885750ae6052406883730426044c0a3814107220a5405483bf0202071c06580f10e2a1c642159190828305d4499814104ba0efa0a3c7670ab62ddc0a38c8b264648720a0c1010196069a089c31f25ca0a441498391028103460a48ba504ba044c0684149815e337a068c25d07d615cc2ba86e31af203440d3411387d60c7c14980af0dc6044a0a3c767274a156c5bb921c828b12248da411385de0c6c09193ab02260d62072c0a701b20764059817507923a2c78786af116216346e486790e72039402e866101e2564438b414181da069a059c0d9014e0f243c581410166096c93783e5138502ce06c80b30282029c0a2887f1d1606d40a386af1c4e22c20a3ce7f1d0e3a6c0999511028e38143d787551032174c6164147955e34545c1810d0a8e289c0b283791d261ffa0a2c3c903b20dac1fd8dab1d7a0e4439c927b151e03c47349448828306f405385b3115e3c3a094c3ab12ad0476323805c8167036442580b28227005c09440b3837a03640538f0f0d5e02cc30081131282221a06cc0d9023a029c5d08160827b167c9ed411d814e03640da811d028a23e40d7813d17ea30dc6328a6d18b22b9477a8547021a04cc2e08a22827b029c45888f9296a06d40d7814102e604f477a80a711f206bc0da8141028e1e1c46d85910d5e0f240c382e70291061e1d885730aea321c513812b19aa341209ec0a7036a23e40d7813d02830504557417397f62b6a09ec1f514f1047605380d9036a0f240a286af11f222c46c28731276a0e5c08e871926b618743a5871d02e604f45fa4173814e0f2435788f911621cc41f183fb276a0e5c46d857b0aea06bc0da8ee5030e29b45728c590b82151c105810d144631740958172830f029c45888f90d5e0f246c287310e3218743a5871d26b64ed41cb81b5027b04f405388f9036a53b41f183c907f61cc446d85910af615d445881af0d5e05cc94a812b0a6614440b28a3711721ffa0b9c2110e320d8c30e8548827b53b439381250ab64dc45bb90b321c21d4c5538b8b1302342c1d8880d12ae215c114830a823b029c06c814511f2236c2c883c9035e06d46328c31155e2c9408e8d1511da151c4ee813d101215a49318198828b058406c413f801a048208ecc31127a348206cc0a701b23c3c6ab81bd16921ae40238b5104b60f240ba83ff01ae0fb44c186db057e370c15d81dd1315036606c813f180e32bc0a2811d150a167c6208c6f023a2a1405386af05ce0f5c1e48ccd0f0e052608583b102de4f6c0c181cd10124f241484145827e3b1209ecd15027a340a06cc0a71e1e1abc1e48173027e036457e413f8f66052206cc3eb01b20f7c0a2813f038e0a4c14a80f3008626420a4cc3107a23c3c08e814882e73c3c08e8e4e8293029c3578d0318ca30c4557859f13c60b444578719172a16b43358d15027b100c676411d9b82029e58580a7078e36cc053811d027a21fc0d78bd715a2212c0da8baf14aa043409983d90a8e288c2e08be8827b3c2c08ec13d014e047442581af10fe05241da817319ea321c58b859f0142510470241739616029c08e854702920ed443f81af109604f40a383c7176220243f0926302e638145138c01027a0f6c4218787023a06bc0da952915b6095c433832f161604740d78adb04ae04ac09e83db014e21fc42581470f0e06d4a9481870176035415982ad0d8e0b2c38b8ac30cd619841b58561256621420c3cb13014e0f1c6ee8403161105ce0a480a71616047443f8bb1101223fc93181af109604f40a381b52a520f1c17e8aef190635d40b9818718022ffa0c3c75124c64d8c0968d7500ae0f844dc83b50f0e095c05e8867038610243ec417381762c2c053884b035e) (ReplayFast.packedGroup 6 0x13ec653853f0b4a004436b8cca8a7f32f429dc403196514d6008887d199514be04c80b284b316742df82588a474dac99c44fb99a613ec3d78cce89f7004466585c509f615dca2c8c0b0b4632f42ba84f91512175c0d88b0107ba04342918cc513da290471d9295017604ac363874f032a334c296c81d0b823fba291c0111996168c65e850d8b7e04d429c8a2289f7004466581b116024f144848555197a33141058cd289f300440db8cca89eb04d44da44e98c3620ca270c1b1160113363c6878f00b912f6881910d04463d1a248c61f1ae111ee1c2904c88eb13a413882731fc111ce251851a81c7004407140d981b211542278602888b3dbc22791d4803721ec00d442b80221ecc67643ff87fe2e243978b4a87ff1cb43998b4e87831efc1e043fd994e14d465e43f587ea1e9c3d98b6887eb2e6c3df8b6a87db1efc3dd87a719a10fae1f587af0f66333a1f5ccd30f9234ba1efc5c50b1d0f063d98c6887071e9c58143338d1e1a345da42eb8e3e1382174c1c5269d0a4612d83e9145213e412d83e9145219dc10789b30bbe0a4215fc10f02162a920eec5c90c0d069e12d83bd251a0e7435241098c8a0d7a055c5730afa25d427d406380ca053a008c0ab00c60e0c0318011034e36d425e83c1036a16c43988beb0f3a0bac1d8931d02161c9c17393ba80c7004405583eb0022077400883ed021202ac2e7859300c606d4343931d0216202493183df0f621ef42a68c35035e30742dd833307ba0ba40cd873108ee172405d838b071a1a1425782bf0d8a04949b4871a87bf04241ef859287db069c00880ab07d726f4ab58063021230620d3c1a712c600446da83c1097a06d424f85b117d614b43ce83b1263a042c0e7872720690bae24887b5148d069e17e801105d6018c0da956b02ca0ecc0d7868717de36c460e8597039e4c7408593db0b76001c404880d06fa17449318803033605ac05d807d034d0bae008810905d50e9e077800280231f2c2e783a7139a0424596801101d316c43c594bf08ee09e407440118212018c00843df80c6046606d893e8023004465641098b9e042408c83a717d6165c0d780ab18721c441c143d7870e556208cc11903ba046408486870b2e02ac4de88ed0216203440181af12a63072113d0ef21da089487c411981561f2c3e681090b6e14ec6e88227097a16b43568799023254d423c81c50cbe1c62113c227021237443e683d70a760c04393892f097906460ba8dce823316b44578d7f0322046435687990e6e1cf46fa41918b2e06421edc7530eae31ca1ebc7b1197d0f56370826b01b6552a0bac10b021e2a02084c1b51ab205d408443cf8ea61d5c53d43cb815228720f0c21b03c101de069807685670f5c15943c58b3a3ab21d9c1651a390e9e6ac8f0e84130f4c1044255815e095213cc0d504f10d962dd8aec8023120400840a981522892197c3470a91007e3c6801e860f17fc00342d58c421d1a15dc6950d210a5611582291f3508261f083dd181907ce922848f204506a68a683b32635065e13b83c4830f0b5c51f4173859a0b4451e411b8e5a2a02068d3eb0c9638e2065c6430ce502ae0c380ab05fa06a425e83c304b60f9493780b7073a25ea055c4bd019602ac6eb8108819705cc2e781bd01560bf40d4827f109630ca05ac80b2a8502ae25e854d02e60bf40d485cf015602d460f87b904fe212c6c083cf02660ccc40c880302d201f467740b5823616c405a8477065d02d617e81a9078e16c405585cf10fe15843ce8173037a09fc425867507ca0fec18c831b016a0d940688d670e1a065c22780ca832f222c5ba9139045643da05ac3c70f3e1a2408385b1074e1e2c17e8af3035102ae0b985cf015607cc43f81bd183e212c1e78333102e202c1b08295032d02ae17e81a9016a0f1c3cf85b10f3a1a844ac80ab0e720c141048089060e094205ac1730b9e307c3dc8d87036a212c16a40ab816a021c17e81a90156020c4f380f1140202cc077807902e6173c1e385b10f3a372c0de83e507f6212c18d83cb0ab60d940018c3917fa14b409a82bb04de3f621e5c17328fe30e409581690ffe498c1999363092102d617e81a90156173c1e581b5016a1ee46e580d301e50f2e0b985cf037a212c1e58c1f1b0e0b5616a83d9079f1f1c6db43cb8b9e05cc0de83bb0f3e16c435089590796156c6e243cb85fa0f2c0d4426181a625ca055c261019a11ec05580988797036c55c43a78bd617b45644399a5820c6c99442079e8e08bc89140778102081c03b4397888648c21c0c04310b90dc61158b38865f03c424b4311808650ba183c319049d0c16331866900b907ae9b281eb138d0b3e104866304a109fe1dd8d9e84d34d54101425584b60f0c4fb41a9830e212c13f826904aa061c18383dd0bc6205c40581a9097a0ba416781b50d0e165c18242cf924e0afa14ac597059d06a612a827f0a0a05441348187060e0f742f188191006205c405813502e214ec1dd85cf0f1621fc2ad8e151c2e077425e81a90f3e127c12b86a1036a2fac2cb83b5030a1f5c04d82e5224205a41fb8079052a0e8a183cc1d097a55ac61c42bb8b9e15342ad9112852b34c4079427f852a09fc15d82eb83ba164a15dcbfd04ff0a5403182bb036a09fcab5884b0d0e0ba417585970666205c405830586c2026c05b818517dd0bae42580632ad6))) (q (ReplayFast.packedGroup 6 0x204c42b88fd0bc11ea610783e904b60ef448a8a2912be12522f0c7a70e5e1524a3a830b0f2a13440e686890bc11a2e42581608b331e9c289453b837614ea12ec25d26b514ee0da885a81a70d74425946f01a624ba1aec84b0376029c4c0835d0af612bc3d4857286bb26040dd80a7035e2534425853b27e226141f4898b0c061a2c2cc85a127de4f6c40482e524c60d74095936309f5262e08589850f76260e2b58a150add14ee4c081bb036a14ec2b381b50376029c3d485ec93030fa450683fa92f72de49f74975908215ea4b1c4752615253642586e11299254e8ec91d308924182392c72529ee053a4a6c1bb02c10f7e2d2847707bd1a364a6868d16762e02346c68f0d1a2cca4a6c54316721a545cb494187d250da49fd1db243e08ac117917100863e1a49ec0f108ea55fa497c3e914d524163c5825891f318640ea48d38f5e2a2a45fccb30f4e32d20c8d0051f86056c7e84175832205d453148b18c361c523cfc4af02161e7a454ca8b0f4e2a22453ca770eaa2a9244ac88b194e1e9c654488b8f7e1ecc67948878dee1c24871487b8cc2368243ac875087610dc9254875a45e113491c4871a2da43c40ae8f5490db480c21e8f8090d706c441f4867899e1d542e9485d8f4e133a42dc7a70acd2166a02871890a71aa46a8832290a31e9c26848418f4e15ca2c6c10d0b1920fe0d780e2907b1acc4ce47db8f5a133a2c3c3670b0d0f6e37483da88bb32ac3ed8af9187a1ca465b445b8f5e2c0a1eeca430f6e2932145c3dd0b3e04341458cc30b8617642aa84031949116655887bf150d115e88f8f8102ba4832223c43f08823e9221fc0d7072e115c21f8f90872f116c22c839681af035c984845d088e489a2f1c1351ca2178a41dc32905de0dca3e6c63326b9182e30587cc884f10bc213855c907304d46634835826a2a0a415cf3d089a3d0240fd2110916405a408c59502662c42190c3730641203e90a848b20311fae3d48cbe8fb730141ee8af88faf1ef468647cd99b6113c21b8f908f971eec57f47c78f921efc593429787921a8c14b42e985d201723d8c7b1150d150e3e38cb10376150a3e3c7b31a0d1ef63d887bd0f8b1ecc68c47bd83321ee6086890c833306640d887b58f662ca23d8c7b10333029c0cc47b1836e1e863d98ab28f3f12bc0878aa085930fa4164479b8b4e287a3c7c54f2a751e1e0e38d7c87b7029c0d787b88387070c1ed8cc68f071f243d78ca88eb7195432b8b708ea30eac51345698ad2293c3d98a588ad306ec2b447478b4a4e1a39fd125218605647c3473d9e8e44840af90888e5704d409b8af08e372d046f44711820e377c69c8de90e0a1322371c39b000a0c82128c66b04a11b5e55b935a8d9b492c24590308d9733646b686f90e16495235cc66f25ee39b2358c4ab0e2d1abe3d385488d4b0e1c71944c9889e13222bec5bf026a2882257c57d095e310a2bec1bb0af9004600894ec8d2700445c140a78022029a348c0112a011476008851c8893004422444c980221322345c0112a4d058600881608d0f0044a88468580223b92334c011178d189e0088a168c0f004461744c180221302301c0111a5118060088d008bdb004455644c78022131a2e9c01118f117460088c928b9f004464a45cd80222c5a2ddc0111a2516de0088d148b67004469045b180222c222ccc0111641165e0088cca8b270044651458d802231622bec01118c115ee0088c628ae70044632456f80222f9a2b5c011172515a60088a548acf0044557456580222a422a6c01114d915260088b94898b004426244bf802212fa2a1c01119fd14ee0088aaa8a6b00445914523802233aa289c011164913ee0088d2a89f3004468144f5802234b2270c011186113460088be8899f004467644af8f66319a20bca7b082e00440dd8a78882f1ecc53944159476553c5544407880e08ac1168d48880f35741148e8c880b096c24243fd8a72255a1f6d0d1087643221f5c7bf0f662ad2187c12502861572148c7bf0f922ac212cc3ed07d5067e62389e5195103ee34486ab020e0a4206ac3eb0022332c0d88b010022332c06a80fb198a154465e84fb194e13e45448259101218240cf8bbe84b3004466580d501f633142a88cbd09f6329c66985c324c635d405d84031966169413c8477256e1d349c380ad085a1aa42668d42833f059429d40fb8022332c270819f19a632cc07d80d50a66096207dc581002203ec66784fb194e04d42828ccb07aa302c20b841508260f842df80d50a66276440c881d1156241c3a985130f4a133c26886c70d9606dc2588a8901da03bc21e8437080e1014793886d013e1f620cfc011199603ec66785bf0a0a13ec18784130b8a0f5484c874d0412334c36380bb026a067c40e89070ea61e92187c0d50a66334c12cc81f09e903ee3d78cd281ab096407d8535198a13ec65e83fd01a9096600889fb199503ee0088535198a332c0d881351601035600884e309f22a2466585c50a6a33140d88b01021a148c07d936b01aa37bc23b8259196503ee0088535199606c427184f9151204342918b010b8a33141878e151c2e423470c82591966169423b84970b1e03ec056430f802204345808ccb0b8a331499c814f1be237b46f780ff04b20c3c65940d5a6d603548468073095d148e8988523219d14fe38c86dd0ce514d60088ccb0a6a) (q (ReplayFast.packedGroup 6 0x43943ba90ea84f71ecc3d78895176650f4652420f85861c5c10789d30ce506e667481b902f609ec65484cf057a0b9e0d88b0e857b1efc48687b919e6042c671887f189d09ee0dd84ce837306dc2674195a87a06520d9c5752af506be4158455089e43420d6c1ad07d90046008858d0a9906b62268437219506ae9c180a6832b1f24678417b8aca05ec0dd8a7c82f71ecc54a415382f6054c635417b8376174a0a9c7b318fd034615e8153229253c415e914901b20d240fb812b02f606c4068414d8f063292068c12b03ee0d240a9807101a24e9c0a6817b0a4a374c958819503560dac654909d19c61d440db8a94835731fc1b78c4f03720b9c54a856d10fa338a0cac17b032a06ac1b781b91c462b8c51989f910fa2c120d5c36b1c461ecc57a419595d64d8c40b880b032a0dac1a0419586de06e453a81950bb105ee41f8867036505361a4814d02f606bc13d417b82a605342e593df069201c4068814d02a6172c0d593a703ee04ac3a781ad0672217c40585d90b22169c2d188ed02f60dac44a417b82f6250c7388c4c835b0d240a681ab025606b42d385a318fa31d41dc8a26835b054c2e585d8832b169c2d181ac829b06ac1a4807102a607dc095814d0e9e149c0d9819515d631fc9b188171016176443e85a7035b31d42cd8c7c832b0ce442f8865101620740d683d9032a02ec9c041ad8bb2169c2d18b0d0b362c120d5c34900e2054c0fb812b035605343a78527036616a45198a95035a29d20d9c5b1099e174c0d6c5c11a964b820d5c1530b960d240d5827b035a2a540d98a7c84f7133c2c987b704f6063a0d9c1ad0bb2169c3d68a92835706ac0d940d182a6194432780d0836706cc2b2414d8256053407f852b0b6a170c2d885d325c22064430886706710af61a48071047a497c87a815326da46c20a9c3491fca054c1a487f722920d24999826107b605420a9d149057a054c2378337067a029c4b843418f6631aa19bd14902a611bc15e8349066e0cf68a4815308de0af41a481510b8e06cc2ec85a711290cde42e818e862b1c5c1304153a2920d2411e846702a50af68a48349086a035c11e81528573173c13fc7a70f5e063a0f3c6ab03ce1d0c93641cf8f4e1382089c6070ade17b4300856b0596073c089427b8fb6164a0c7c0a7031d025e04b83a2831f063c2cb87b309e9063e0c780a7035e14d2131d4fb0f81063e13080e3014e174413d80a70ba2063c27a83d90b82381440e89070eaa1e943638716831f029c13f818f0ad606d41fb85ed09ea029c2e8813307b217047028755103220744018861120e1e3c4f48339066e1e94291860703ee0de43638b6f0cca19dc16087650e2a098c1cf85bb0d86462c1cc876684ff029c2e8818f0ad60eec0998ea90c0e13d4702881910c21d544f4418f8776029c2e8813307b2063c1b5827f0c0e06d427a85ed0b82381440b8819103a202c43089070eaa1e9436387150e2e029c2e8833706720de415582a11d92418488691e10b763c5c07781510a4e14a497f811712d10ade393944284f715eca5684f484c3029c07d8602841b217429141ed849219d206bc0d7087e0e5c2238f8e834f094ca26824a829720442ca8c80819b06ec06641478e662a8a069c5ef0fa103360da868b01a603340a3814b034e216a0a5c25b135e25040a541a78e5e1e9c085854912f613420a3c0cd1096210207dc7bb0f4e13ea069c73107121212066c0a7019a15ac0d785350fa613d2066c0a7036a17b4425857b01a6086c0858261041a03342b7920128ce38d47d781ed056e31ec007800d028e1a4424e860304f61802066c0d307ca0ef412d867b0cee03b40668647251a358c0d380fb10650836002820d0696055c15b856f077a096c1a842b78436099ca338e351f5e4d1c0f6893f1f8a09cc85742619096029c2bd81b50bda042c0d785350436034c1308357041e0d2c15b856f1306073c30190f1212a04d40928a0f0ebe0ae4078893d1fc20c8c0508600857321c47aa855300fa148a15bc0d3069608341de825b051e24541a880f1128a39f2130c0a704c215bc1de825b1261098605382610c060ad63d784f484c3212c053857b039e051c2b886c922ae03bc07884750e1e0b0a0a3c84b014e15ec0e781b50bda042c0d785350762034c13082c30d8e191c27a885507c205fc414943901361804507875f028d098605383f901a60d04425857b036a17b408581af0a6a0f94077826102c20e8c15c87150e2e186c320839f09ea1d7c1f09439141d05864d1831504462682069c1bb109605840dd835d014e14ec1b4856b109615ec1f281af036a0fe429a85ed02160ec427a83e12872283c069814b0ade10041a48c13067a0ad415e86c7056e21540bf88290136180404e87a914520c8a42ac809101a23fc42b814128e91ea604e891b15b90af6053857b058a098c38a80a70ad615bc08885bb0762042c38b861b0ce61b0c2a992c11b7e1c9c5bc89da856b0f9413082bd056a4b4438a87171452186c02e4401814e15ac2bd81110b76042c27a83e12872283c3d480bb1aea205c40c880b10aa200c41494750c021c9c96085230efa10023d4c3e10b8224bc0958a2326c61df440b885528e9052e1fc83e504b61ea44b3892081a7052c069494da3f21bb48fd45e18b4e029a29dc84b06ba210429d85a107720da408593ef101a) (ReplayFast.packedGroup 6 0x17142f085d90a6606ec3a089590aba10940a986450c82203c0e1835f02560f9457f8cbb051630221f2c3f32b1a1f5a0e1c1c30f7a297a1edc78909ba02f4254820c87a31f5c65d4399971a1ef45b3434f8412240a0c1c5430f62167c302818306432bfc6618377287107a6246945e81cf1c14244854280ef0afc538401f8bc20f2494c801f0d6a1a8c05385c5036e17841e485d90f3a03c407684f7024a4b944ac873908020f6c2fd842d11660e6200fc28d01ce0a1c35180a70b8a06ec2f083c90bb203c40768077003e24242a8887f10d207a418ec63f137d07a605e815310e6093c1ba84450e1a1c24907401f814e06c41e485e10f3a17142ec801f0d6a029c0dd83c9050207a42ae83e5267907a617885f7028617ecac88320803f029c0d883c90bc21e742e285d90d12041c35a86a3287a2a3c4ac871f0e42007c08081e90aaa1024290815283d31c7c39081010d12041c05381b7287a0f243c5855d02a20f945f6834f068a4df41278e5506060c7481c90c1215e243c85e40778bc2029c07680f107921e7435a86a3015250f40e381e907a2071403b43d188620fb425840778d460f242f0879d07a2029c0d885c50bb21ad4a1e8427050212c40a9866f268627d40a8807687a3029c2e285e10bb21d044ac855d084e0fe210cc0bd0aba0c3c239836f0419039e1e88219038e03c405380a9079617142f085d907921e74351843f0e82256421380e709620ac40a941e983d210bc2048152887f029ca1e84af079217843ce87270b8a1764299804d093e150c35a86a3037606dc13387b10b3e042c1d888ed101a200c42b843f084e0a040a98b7f0cde086c0b58955061510fe4848869017a10c45bf421987a20862215c4d90a0106be05e81af119e2dfa201c5fb09624ae469342198d12041c143828d0d6a1a8c05381b7287a17841e4879d036203c40768403017a086443e840902a606bc21689590f3d10266b294b68433005c053943d0432233ca5b836d8c7e12c210cc0bd002e029c0dd81b7287a054c0d793af10e64534127821905ea0bc41b684088433093c05381b7287a0f24080893302a20d1410c84099caa12bc0858a4a8807029c2e285e10bb214cc0d883c90f3a127ca1e85430d4606ec0db87890f62167c1f28153084a2a3c4ac871f0e4212bc080812b0a210f9635a86a3014e50f422f86b9263612c41828721020205445f682b087a31a8c05381b70bc20f241e880f101da0f94484812512b2100621283f99cda0fb631f815287cb17141edc5d90f3a13dc2ae43d1814e21f424f943d0a8606ec1cf840301e21e2405e439f8f8a32ea18ed1b3236e1bcc8cd41e5814e02a4007800d07a207940d881bb287a17841e4839f063a4d2c5f681e30f3a1ad43a5828126fa19b425880ef02a50e7e006800f073d0f460f4839f8362053a0f2c0a70376127c05e887f03ca1f243d78cb5080632fa0f2c0a7287a003400781bb0362053c43f81b7025607941cf41e981661e220f2c0a7079202bc0f2828f07220034007899b03d206eca1e812b017a153c1e88079036209b43d98afe87a302f40d8860b269619d4322836725910efe05381bb015206dc2e182b50733058c29884dd07950ad605e80a7287a04ac15a92e5077e347c1cc8b7f073e1ecc65d810d150d0e6609580bd0a9e0f1c03c935d1c8a379c124887507320e7e6688ab30ea234621ccc26d0eaa2bc215ac1d903ca19d49ae815281d3517407440fb8dd2029c07d82b48277108c2334001897e147444c800102750e5e0e7860686f314f4491435d8b2216842cf88db0c010d5e085810d174d0d0685d903908924302167c089059d0cf6362830307fe431a173c6a906461334a8c42738da609cc7f18271203d09ce137827322f509ee7ab826f1e490936476810b1da1083e12685610d8a0494348801121bd0836a4d886c83733dc421b8f72832b062c4ca407d80fa02f206bc46f01ae02f20bdc81f091240420a9c46b0c1602f20a6c403017b065410680bd195103a694d8124817b06541068593017a06c457a40bd829a02f40a9820d032a52b40748894829b06541068593017a054c173817b193e08d413d40bd841a22541068195067a2bd42e082e702f602f465081350ea6082c29e82ff193e03a643f8c3a817b065410680bd01d2053205ec20d032a164c19e8af50b860d042a88c9f0a66169c4e282e702f632740dc88af17660ed4304880924c64d8c6ba8057025a02ec1078c03017a0d4461d811112ae10243e743519bc61e6a107c33d041a065457a92631aea02ec2c985a7115e2ecc2e082e702f615645ae820f02221b7c36d87e3187506e60ca820d03710d060ca820d13c2164a19ec195041a06c42c94339821650e219bc1d91b5508360dd80a704190b9e0da8195036e164a0dcc7af194906563e482e7032a1ecc21581b9182a338c1e8833883730cdc21585a70f6624ac0dc4339836e24940bd433785ce10ac19b81b1036e49c443e87bf161a03946734337866e1efc6704337885606dc0bd892507a20cda173c2e711150cde0ca842b07a606c456c42e7832a1ecc21582e7287a2f241668c1485cf1ecc67841958f660fbc19b87b3085606e41738195075221f467181b702f61d945058152866f1e0c67842e78f660b9c21541958f662f241f788950f66065421542bd857a1dbc3bd90e6857b))))) (q (q (q (ReplayFast.packedGroup 6 0x8ce0428081004d048600e81208433003c00b808a83cb0c1454541db8f62150c257859f1da255a20e4c73d1376056c0ae8f3883871cdc5e6413d9ace04f40ad815f1e9506e6328864502a506c67c4912702b243120d4c1b1014d069e0dd80a6827b433c845815d1e79036606c84710179007e3c585e1003e003c057800d013a06a409e808501e6029c2e281db0526176410381b90d6a0a5c0db943d034e012c0a981250cc607220d3c1a7279a012a0dcc01f015e04f40ed8085014e17142f083c900961e742f080a709ee17620d4c3c9033f17843ce413d8792007c09e80a7015e003404e85c5037650f42f085d925321a8c35a819f010e03bc0d481b906ea0dcc43f89590aba0cbc21681e50a6106e605383c9003e02bc0cf8043051e0e4435285e101de0104043879d0e4e4a6435a85c50bb204f424f81b1001a06ec0db943d1b7606e443e86750c660e9c0d6896b0a16150c25787b106b22d642cf8262837302f439381b9109e2f2c14c81c3035a15c42578a4b170e547c5ac41c38812233a0dcc4b1056206e20cfc3c90bc21e7405385c50bb2007c057800d013a003c3c580f3033e081c0e1820d841a02f2103c4a908e613bc17541c3833e007c05785e107924a6435a86a3014e17142ec85330f3a04f424f81b1001a06ec0db943d1212155431981c3035a1ec41ed910d07ca081c5b341c3814e17142f085d90aaa24240d881bb12ee19bc14082190a861ec40e185e884331f243d78183097a2daa0cfc01f015e029c2f083c90f3a06ec1ba83190636012a0c1c7c90f5e20e4581413d815e095493f825b283a242a00fc0a70b8a17842ec801f033e03cc09e8089015202cc05381b1037606dca1e85e107921554230855725321e7498d84b10d4622cc0c18a8f12b21c840928c7706ea0404147815104b63a3c14c418387921784053801f033e1e74393813d01e61184258931b0aae11942aa8533011202a40598083086a127c03c81b1037606dca1e82810c96279c17893d525aa040409581690ffe200440292631016228441b82190f620e7c08681828433086411983dd07f20434222954f158108ce6ca87070e1a479c119900709164fe210cc341043236521a0c3dd07f211141e282fb15810bc6053801f033e04f407984650aaa14cc24f8079036206ec0db943d05e2040c0b58801101606b40c142f1814e50f40db81bb003e067c079813d08ca11842ab82f905e20e7c086834121790bc600f819f01e604f40538557037606c4044855508ca0bc422341ad835a1c2438391d485e3195c0d6d20f0e1a476209ec01f033e03cc053943d0bc20f2409e8d7d0f3a1024a5b81a106d904f605385c50bc204f42ec41a389b222b498d413d817a127c05381b1037606dca1e85e107924a643ce86a30d6a068c2a8887f10d213bc27b8737027a239c34e81ad05f2042ca1e82f1095d0be617c87b0827b029c00f819f0a66127c07981bb015206dca1e84b100d2194401382c3027a04ac15a82f9014e50f40db849f03760ad40d882f18f921ebc1af42b58a861ec4257859f0a2104f6080941105ca1a941b781cd056a150c3d8813d095d0ad632a920f0dea48820d1c5e10792029c00f819f25321ad4351879d017a03cc1ce85c5037602a424f81b7287a1e2c2ae94950b0a0bc4140812503460ad409281b90a62347c1b742f185e2007c1ce85e10f16067c053855d292a16141e4879d25321ad435180bd0b8a06ec0db89590e7210b42fd88b30a624b940d682f90f921ebc182c10d197d0bc600f839d0bc21e2c0cf80a70aba52541e492990d6a1a8c3ce80f3015206dca1e82f112b21ce421685fb11660efa178c0bd024a1e7c0d682b580d21284201802684331c1c38690b4837306b428a879f0976251a0cfc0ef0796007c1ce85e107921e2c0cf81530952137426f84d9037210945479298837302f42ae80d8833f086415a80ef014e0bc4321819f0f1202f418281b9089e554a182c70d0dee3e7c21e922a833f0f242f080a707da1e740cf887f05e20ad432285f50bee086407781b103761574182843f088f0fe43e4844595762dac1058b60887f100421f86f50e1a458c7bd821f234d10fe4e584318dea1c348ee44018042272c69e43f996c61edc5c7419f833e0fb63b680a686bf2c0c6638c47196a0824394419f85e2190c10c80a701de06ec0db85e107921e74140890909ee0be43e487af033d0be63e488d285e3007c6be8219014e03bc1e580db03620e740db943d0bc20f243c589970cda17f426f82f90f1212a423485330aae2564092810102560bc405381bb036e1f245418a311516082c54042f1814e06ec24f82f10f921172178c59d0ea2144461f8ae10416311a15ac0ef0796007c1ce80a70b8a17841e4878b095612940a9858f1afa18fc26f89968433029c07783cb003e0e742e281bb015206dc2f083c90f16176494c879d0a661a8c1af83ed10fa1e24239821902a62564178831b0c820ad4a3f43ed893e029ca1e8543036206ec0db87b10b3e0f6c28884af0e820e7c086915503050f6e053943d05160f6c09a8b5487b7029ca1e87b486bf0f242f0879d25321a8c05385c50bb214cc24f943d0a8603bc1e580db0176007c0d8839d037606dc3c585e907b61ec42cf81c3095e1444476880924c60a2c3da81351aea3492145caff026a330a0e1c727014e) (q (ReplayFast.packedGroup 6 0x32ec54383b50979165e21e844f245516563d98a3a86fb1ecc5954379826a16fc29e833902160de417f837d10021dbca85459380fa05a22c6c43d225515ee451857b0789116e3e4845a8af71c9c2014333866648b421e8fa08aeb034ca0f4571a48a15be2278faa8adb113422a8f9c8acf30fc3998cb6828f051c5374097812e163a2b2c5f70bd610a4130439d807a001a199c44f07390b861708a5e83d3150c0bdc81f03d205ea15dc0d506662ef434782bb0a850ea61d583a90ad10d5e1ab85688ac748fc914955f226915862a783ca8ab3153c3d9814d1a35153e0a6854c87970f2c45f454d81aa1e9c65f45459c9a1efc29dc7a7151514ae06c942d08690aae15591eb089e3dd21a6d295069a2902153c607054e283a291c0a70a45149e90785258876480a291c5670f4e17b228ec6c50022049434890c68a171b14008812521bd05860b088eb118113ee2aa88e289d30e149f044e190a215ba268c6350df2062219ec1250679133e63987a718e111ce2398988898f2a040a68a7e894f408c228902088db09fc2a444438ae61cbc27a4419886e3e5a205d22f087a3e8a1cecf95086e3e8218ac8b708050b863ab875319310aae1ac80bd1ee506f6000915d08ce0186000915d173a06f4030800108da01847a9800122ba455c0ae90ef0556261c8b242ab80021df48ae41bd800245740308f5302ba43bc0af909301f2455c0de91670a520d3484041bd80021ddc8ae4061819200040308463284d01868ac80610c7218f48b3914326da455a030d15901e2001c7ef848b006e0324000915d00c2223494b85470815018603084190193001c000835922b90186000853d22b9008e46284748003008c8af80070e0e00047a991570556001c011915f01924124027844922b21834018806100ea11bc44e87ed05c2086c441877522cd01867a982ab0046457c8a18eb50c6201820c4c4c70839032618a80070046074c8af406188ea41544654001855606242aa80070046457c230800322b218bc00080610192133a030c00700463902000c02322be0aac23091590c5e06242aa8003000e086c0758fdf09161ff444092f3000205f40304189837a008c8af80070312231c94b87fd062b03b47ef4189837a062422191590046457c3068007055612ac25391630c5611d20dec1890556110c8ac84611ea600c4011915f0c1a001c82482e10fce4a5c20784e326d10626155844322b211847a9802322be086c75a81b917964f1c8ab925321de0c5407980cd10d606f40c4839c862b001c0be84a70629110e00380230826054c2218003099e1344011915f091613840be8001894e0002270c02322be1ff444092f30c5e0aac030d14300c21072268c0890555133e0758fde8887008c20981530a0a001c8af84432092016c48080f11fbd110e15585050046457c31780eb1fbe1ff444092f308310aae011915f089a001a011c2ab1ea611940119159086e001a155c0070046456415584430c7a450c11f91568887008c8ac84430556086c0188055083a224c3f6807e899318e420e43c3a60a11c2155c2ab004645641e1861b22c21c0422343c388864bdc33791630c521bd41e144c7911e21bc23742ab80460aac8ac44c5917a080a1e1c46f260a23ba155c6e908860154223846f22c2225c38792f322c618d420e4023800e117c155845f0786213c8b3875d21de190c22f86e9000e131c9ad821b0482450c011882f01e221bc7ef848b0989131e8b2884f0ede459a1e1c1ed22ad0e760ac90928557113c7a9428f8f662f52025c04b004d096e12d828f054a0a7c884428fa07a0a84822425ba2024464155903e84ab0bbc1e1839d04b609548c983e900660a3a23dc48b29b1084e3968e2e83b31fcc6af929e8227044c2bd414590960ef43748ea907f606ec75e839108f6063c0ec942101e2084c3578d3d0f4e13e4349814489831c3c25844bf84fe144a25ec34100fa255a25dc5550e2509462e681bb09762be2102c367040a094225dc7b3163112961dc83b70ad1127e2d98513054e1382072c3a901c9047638e811c893b1d6c22e8b8c892311742208ac4890b479c8df821d22f110d639183591b2901fe21a807e88eb10d432e4471886a1302237c435098d103e21a840e881710d4205440d886a103220fc435083d107621a841c883310d420c441b886a106a229c435097d02f622980bc88d7196405e445588aa02f2228c4510179119e2a780bc889f113c05e444d889a02f2221c443017910f621e80bc887710ec05e4439887202f221bc4370179117632d80bc8883195405e416f82de2522000c44100010cde1b5833688971724429444780621322128c08904a1070e2d681c2887f1c3c274442d8c8a1242212c5e112b110261c686e288071e6c05340bf82de02fa1fcc3e915b90f962e085588027133400943dd9326054a1edc7a718190f2e3d987bf1a110f263d987bf186904fe869848f1f8d005e00b813e877f18cc3a440c38c76030a1acc44b017909de8ea91db0dfa47620cbc277032e2b5a1a0c5450179098e08583d90266098c2b18a0884c7098c28887731355098694c85ab0f3103ee07d8260865f187c6bb43058d9635b44a68d6d0de21bf48ff42f18bae11ca175c6b102a50a662398432852f18fc2d389d30baa155c336870f0f3227fc27794aa8503001c7c0822923a9) (ReplayFast.packedGroup 6 0xe1c1eb8d7306b502568b890fb06920502008c0e30cee1ba4008818f015e1b840e78095057220fc25f80e3017e04cc1dd83b90232029c1b5846d03f202a4179873b23161d3c4f4885f10c621944058837103a201c2c48e710136040c19481cd02260f6403c8824822705a43c0823081531b742ef85f30e3219940f3807d1251029e00886e9031e038c05f83b90232025405480af0dba1b6415c883f097e04cc1dd814507f6177c1c7873b022e07ac6d58337064a009c146846d0206045403e8e2a812b1ba4008818f01c602fc1dd883f097e0ae405780a710a20edc04a846d06d606d41fd8523071e0e4c1ca8119039617cc0b7811329661a540a1871882df0aa42f987672315046615c883f097e04cc13f8a270b6d02563748011031e214407180bf07760ae4057821b012a3aa40e7943b03f20b2c8cd4095812a1ba4008818f10a2038c15c883f097e02bc36381b50a4616840cd86890d2a1c64089816f01360614404926310864b840ce83650232073a0cdc6e90022063c07181b50a4616841db82b9107e12fc09980af020e39343ca80a111e623ec08992630fc24d8c9708ec90b6a06942db416f812a1ba4008818f015e1c3c07181b50a4621440cd8e4d0d2a05ba0cdc851014205be24c8112812b086c3748011031e214407180bf077602bc3c9810702de0014186817107ee0e8c04a84e501e505c66af8d5b0e3105be07186770e4e004407180bf057220fc25f86e9031e04cc1dd817105ca0ca4081816e82e3004410d86e9031e0edc41f84bf0d0e05c415c80af0d8e1e1461981cf033a095c5d540bf802202fa0a0cf5d0446453a057c6e90022063c41f87150e2e1a2407184bf0572050423680af028704cc0da8523077216840a181031ce2204c47e879502df1df454641438b420ee41dd836b07f60e3c2838325048e1c9c7268795013623cc079926301760f620a0c0110dd2063c10d81411866073a0a0c01101c606d4291814107ee1ba40c780bf0776086c15c883f097e04cc34387170e2a0a6c91d81430176096c3b08150828707e42d083b902661a2408380a707b2205c40d8819101623d442388611ce21e54159833502061c9c27082e512fa0ca20a0c01101c61ba40c780bf0776086c15c883f097e04cc38a86890e2e0fec75481b5071e073c91d852303f20ee42d09103236e466c15283d920ba205c69b88f529e60c9205fc2b9107e12fc07180af883606d41318522802302bc07180bf036a148c20d80cd107e4fbc404926300221e9c24f4011817e029c07180cd072e004427081b50a4620fc342841b02de044c9f7881311fa203442b8809021616841d785c904ba05042219475061654342a4868904e20da438a8e79034a14720a0c5c924c6029c6ba88b90281044e3d384f8817f038c1f181b50a46106c00880a709c20ebc41f80cd072e1a1429a862709ea0de45078113017e1802089c5c90a4620fc05385350b82044c40492631172066c0a0c20f017623a47f883a10349044e13c84770b92029c08588ed02fe4fb42c8809b0b76027424d89d7089502fe05f83690225004600880af814e212c4e64011814e038c06683bd036a148c398816506ba106c476880924c6004422180af0d8e1cbc41f80a70a6a35d415380bb0ec102be476880911fe20fc053872f028214d2008c0e3083620fc05380cd072e1a1405783bd0e6206d429183b102ca042c1ae88ed101a215c184837f0616050c404884307c60fec05380cd072e02a4008834d00f201f4114821f055a0abc05d86c701e639b438a8717050e2f0c6c885de869b23b44049263107e029c12687a70a6a0a9c1a684668837029c4ba425d907e029c2cc4143814e15aa008c6e9014e142c1078011024a1b14282842321ae050c866846f0166225c7a192f300aa106a057c0e302ca06d4291835d077a1cc41f183fb014e033441f851309ea15cc2a483b927de042c1bc880d102616cc42b88fd06161e540e6868901521c541498719015e03c468f825d041e1b1433289510be5097605384d51296084412e88c88d4b04940a146a3a1ce0894856469d9796559c2584553a86a21621a6c55309aa0d32349c71711ce054a348c4371e910f0e1e1841c8d1f32ec3d78cbe8d170d6430345998b3214d233dc37b2705139628482a30e310426339941f02110b569e582d50e310f661ec84e48ad71e9c2b54677836a148a337c13504d9199e1ac845123d9156e2aa93c484cb099469893768a171a442ad8b770a15089e48b82268bfb4c8420645cf8b9e17f2331cb33029a2cd232ed2972576364c207465ba0ee01648e045418a8249122f2c22300a642442f24659805e08a403f46558caa48d421b92448cab113421d92288c9f1bbc301464b891e09d613a828e8b2f165c7cf460b8c163d92320d203087a3e02317d5750dd518ae31580bd087a4892315cf8d08723e62305c43d237518262508d4512b9181e7d080bd2481180e7b9843d23c517f6914843d1f3917b62f68d16851f0a3c5da45f58b9e1c14376844f1ef5174e333861b0c3a174a2f6c7bf1975174e07d93830ba303ec0dd82588b9f10dc2278f92890b10dc24245cd95f604cc63645cb81124dfa2e3c7bb01a916c63d98d0e8b5b013c03f45ab90760dd22d4c5a9089e11347c245a99f02115490745a7889e44ca235c07d08d63e6a2cdcbbd16ce))) (q (ReplayFast.packedGroup 6 0x1c01281f70a56199c14f805908a2492c31d80f103fe129c061c82d2576237a046c359004a01040f6838f0cce01a4045821b02721b3c07c8027011a1144061924a827301041ac81ed071e01a4045821b004a199c14f845122660f64078942d094e001c04780370272237a0f6c20303d90cc697282cb11ad07b615581ed0729080e155819c825f0aac05f4025804a04bc1ac82ab08a210e48e2819d237504be1ac812f0682080c1988239135a0f62198c38f02b60f6487a8451226508e622890d0840708e403382ab0c8a090449d83a30ce2140c10c8977019a00fc020861d0f0e0c1c27f81ab176e2f643e18bda825f0aac09780d8804b0aac01282032386194419880bf01b10cc632882ab017e08e4003803d037e194403a8873066226b411e90f5219e022cabc9131007e0a6c07b800b094d0cc619891310a524b1a198c00723d648f41158619007a06fc02b80f10986129c977808f1042209c3ec92cd2305080e012844d089e080c19891cd0472463401e9217047246340df865100d226b411e90f521b6022cabc9139007e0a6c07b800b20550cc6155819d004909a630c826f0661080e15580d91ece04be0dc80be804b080c1eb8393071e0aac21b91bd22ea191412083a30ce2140c0cd803f008218746be8499004a09cc097420387ae0e4c1c782ab238645d4322824107460dfc3388503033600fc02085ff0c3a35f424c8025025f13fc33186bb176904b6839843720f10306060812d025e09a2060c1c10fb21f5441887f9040604cc06043a380ce12d2155c2ab01e20fec28242ab851a13ec28384f502de21ac37483d7055603cc27e8643097213c4467954710e60f54aab936b04ce07242278f2f1ece3d3479f829f0a164d6c1d184eb04a204d4611450b843609147ad898d02d9141e146850507f603c41ac84fc8a0b0f8c1eb44fd89ea0f5c321816f097213c4467954726d604f21fdc4f507f613ec07984f1034113ee27a80ef07ae13c44c44397889a0e5a27cc44d231913d627c823103f2083c186819b0ac213e411881f9041e0c340cd84f489f3036407880fa89e312e4278819b066a13d61e5814d09c913c625c819b066a1582274ca8d0f4e0792272c7b309c31efc68d44b9841e0462251cbb70f6e2f7224bc63f017d0ede3e383b6886704dc0998a3485ff1d4c3d7828b0f620bfc25743058f26035215ecd23164e0bec06a4299859614cc0b7819b08664ebc46782ad039e0c142a187b10b3e096443f8185095e01e4126406f841e04640cd8905059606140a981cb041e01bc2518973086613cc0e78798803b007c2f0878b02a6007407982eb00de15944b98298803b17840a9855d0a3e145c00e81cb02de066c00f80ed092e0af425bc3c70d7d125e0a985e10e321a9c34983530e2e1a2400c84a1020e12dc3ce42bd8bc2054c2ae851f0f161afc1c58d45092e4e5415e84b909b31f240ba44b9910e42c438390b4857b1e7c15e4497860a150c3cf849721a2115479e4497891211342b742e186ea16a20c2c01f02de03ccaab81cb10d61784131815310e610cc9d784b30c9a303c0e7847f030a1afc18280b905c218cc06e401d839605bc00f878b092e03cc02280b9003a05e404984b8892f054c3c5806f12e60bc42f0878b092d13562f080e8897f17d42cb85cf0bea193a254c4d90ab9125e2ae84f10951110e24b844d086e48da150c44321a10a76150829c89773f5c21b8fd4893f3d2c2268f4e893710ec8f14497a49210ec916446da45e10ec9254467a44e47b48e2905320f50a660378298889713a462b444388764322214c0f101de0264119433189160cc20efc4a7247a47ac83c81df2385108e91e91eb20f2227c8e1441b889a40aa1ded557159d0e3e1de838e87270e841c943fb83ce125c2bf81f887ef21ac3e643e381de0cda1ebc62b06b218ac1eb84371f1d0f5e227862a877b0ef41ac83d687bf113490b43d9a41e114490643d78872489a1dec451071d0eee229932111c105060a08229043a3daa1dbc7cb16010e8e303868b089e3ea21cac39506b210e490143a186b210e48f143978cce47d216cc2d916be02845214395a40a10dc9064393a3ca10dc8f5438f871e489421d923c871f10dc226923086ff001c21b9176802319ec008436b8e8e00421b4d29d00210d962ad801083b30764008435d897600421adc4fb00210d461a8801085e30bc40084297852e00421a6c4fd00210cde9a98010836706cc00843358e260042194c3df00210c964bf8010861b278400843098d3e0042179c96d00210b96478801081bf037c00842cb90fa0042160c90900210ae65bd80108567160c00842afaafa0042093c12700210ab64728010855318b400842a7a77a0042146c8e300210a1e44d801084ff50f400842798b860042131c551002109762ab801084af155400842318b8a0042107c5a3002107e62ec801083d7175c00841e78b4a00420e7c429003e35ba0e5c5d5002106ee07880d8836f004405885a5015a27bc99a41b591c24c3432c419d8c8602fa0cdc1bb0021063e00885a5102a03ac4784185830a3e8c2268fac830b1154227924a82df06dc0084145a186050e0bd851482334f140084117a25610ec899411590920b02089d291081d03ee95b801081c7273c00840bf8cea174c3364011802203ea057c617274102a64898cd6814f) (q (ReplayFast.packedGroup 6 0x480c31291ae850701a414142b58262066c12e820f0ca61c6438b8689020e0b6415a83751d4e051429242b5856a21fc0cd83f485b304c4329816f0336072c131825d05a71c64344810706a61c5c107815305d60b8425093af0c9203cc00a800d01721aac2ef876923150ad612e845c826321ac0cd826304ba14cc1ac82b5072a110412e8263033621ac1ac8533056a0e5433a816f23da05040f481cf072e44cc1d080ef01e241ec81182d9006e0e8c16983b3026a04c449a800a87672ee43dd801f01a90e8e5b1813515750e8633a819b00de11ac508439784c609741fb955f02a50e5633a828b16ce01f422e8f9b07ee44ca15ac19b0f9219d40b7886b056a483c1ba839390fe096215ac49d092204d4aa782b5103221fc401859313810d662e8825d0cea066c43f806f06ea03bc19e80690531069638c87170d12041c0d2433d886e113490343058bc2274a180c0bd06d21b5c182833285bb131444b428383424ebc38b427782ae003c1b580bd02de049421b844f0912145479d424b886e113c7bf415783d64e1c0078643017e1c54255855d0a3e07ac0cd875d04ee0a0c37081571796371c2e9889110f235120abc55d0c8602f416e935b0ff6092c0ab8d4485bb06ac144c48907950a0e007842f0ab909de32180bf06ea0dbc2e9823f01ba4a6436289511be9094e21b844f1ee1087e21b91e8840f1c348fc41e9a3de1c2492241418e0605020a2c0691a8a4eba0a0c6fb23d900ee2ae800f84ba003c01d808908ca05040a2828706ea09dc37f8705241d0516362814503d21bf437f91f283d347f43829248828b066c1ff8375188a0b7413b41418076119404480f1033612641ba871903d100ee007825704ba14cc01d819b10d605bc0a084af0f3e1ec41e8859d07621444476895700a20a2c406880b10ae21dc0cc94290e660c2c114802e82831c0c12e816f024a066c38084d9216100be01786131046196201dc03b001e09740cd816f024a538c38c837508be050485e9203005a184402a8145081a22243f6807f05020ecc28a4145824a42f40bd940b05020c0a0a0c6e9088d00ee374800f04ba066c0b7812529c60dd479c803b1f0103161ba91d4812b066c1ba403b8912184401d94bc801f0974007807b82de0492007c0c504ae066c435800f00f60252007c19b001e096204ac00f018a09740b794e30aa60dd42fc833c80f718cc39f94e306e9003e0a0801f050e17843c580c500f6095c12e853302de135494c81ab29c60e24393809506de003c0a290b702ea1f243cf414582de087c0a2400f848a0a24163815301e6003c103421f82ea1e7c16d8356828b05bc869909f0e1a12bc1e887b106022f84661826f059a3f2c61480ed0bb902560a081ab04ba1354435801f018a095c39f8633058e094c22f80952185050600f82870bc2031412e837502de1354a9590c30bf20c0a062c25d011203c40cd816f09320dd40928144812b02541ac8f87017a3e747ae8f790e1a0eec23d8f29033603b4798805b031218e431e80c51ed608fc8c3409586d60d6402a802d017a01ec0ac839304ae0e5403f821b033621ac0a09135224a388488b84d106e60dd432c8223227e0bbc04a9107062629448c3849507f203cc1418ce4828301ec0a886330282476c2fc8223122246d20a0c21b017a01ec1ba9149068a0da40a091ef234a0f2c10f848b00c240244e4918e82830da410d807b044605048e3918f079627242734395872605643f4886f017a0e841ca9135072e445a1d0d21123b60e5e386846e872b02f443587e525e601549ec84c901890e4e0af815900aa00b405e9219227647dc4359149239e18f4111807f0fca22f497992b5083e0cb49fb43599f260d640af923286b33e4c91480bd04ba0d6480f8499033605bc245851506d20f2a1acc257005a47a40ac9209225e21ac076914902a241dc8e0865b065a0a7c111891900fd02f605e85ce820b06fc08280a1013e1f6441381d6817b01742b6857080bb0e4c02e80bd1f3a0d640f58fa6817b0e4c02e80bd089e07ac91f43939ac2113c76f405d872a0e4c4398f6b119e01ec08c84731e621d747a880570462190c05f84270dd23de438a829f09420a5c37086d90b1e0f2426b805d0ec6187c0628141209d0e4e08c864300f635141c94395823201ec22784130a66190c2b1823102b2434c05f86090e290e4e38a80be8707113421b90ca86ff0dfc226846c86ff48e421b846c8683102c18ec44f08310aae24d91ec84d31f243d984af0f622ca41bc8d2484730544583836e84070dd435b837283ff093c5c68cc3250e30a20fbc86b033607b61c180d483bf066c09cc12d198e04be3d380d4825b1efc51540c396b6507a046c90b0561009628384f5004a0aac06180ef033a04b2012c02503ee0234061812f02720e5c078841b03be13e421a826883bf04bc046813901860e3c034942d07bd04e615580bf01760c72097c0bb02720c740978139804a02348f580c303ee02ec91e822501e2077a061c2ab018503e64d882ac811b0aac04680c381b206741eb408d86b2023407c81ed0872030c09c800683db080c1d04139848e010c4ef935d2192056c89540c386b203e4012829f0872016410e80f1027218a432181ff0186406a09cc2ab017e03e60468359071e08e40ad845101f21b3c89940f986b20e3c03483d9285a) (ReplayFast.packedGroup 6 0x11409080b8854303c4077852e852b066c38c836904b1014e31d805321220802142c257001e18cc1429532851f4c447fd423b88c2119412e82570dd2003c9fd816f01de0e9c092823b060642bc85d90bd218219a481c423b8476254c11583bb0916405213ed3fd29661d8a13ac3e10a5a1602139d10f222a112481f41138c32044c4d44253858232fa125c7bf06f908b60ea92bf08e9087e2269238840f0c541b441ff852a3dcc11691ec83d31c6c6a941d782b2115486840f986d603ec19280ed01f106fe3958c8d02662c720a4d3f50355045e0a48116829f42f421b90ba828305043838701040d05060a081e88297052c2c68f4a8297113c3484149889a10dc896413187ce054208acf3d087a4322065c25d055d010e11884ac807f032c435803e808304546ca403f82964d7402180290f9a148428c819b03d603bc01f804102620454969833c826309e41fa801f078e0d4435f403f8f9a0864722935d2b0e010c0cd80ef02de0424098830304f22cc401f84b12956052450582550dca1094360868d0ca90526258814f26fa1b9c99b81cf04c219540a4868c829f0d441fa414b83ce4d7401f881482633654969823a822b1134242410987060a82082c0290ab903de227844d1ab9032e01481530a421572060c49f08aa169a05bc3b106f1027e19e852680e71ec416d856880bf0dcc0eb8526805300a41b08029041e4e1c02f825d01da098c0e58029013e069414c80730336241407882e110fe21cc05b80b110d61a24a388493020e13cc0638eff14ae04544e083b700fa008475a849f0e1a04d40ff409f8cea0f5495782b106d5019e129860280bf00a407681cb0e99015e0a782aa809b2cf43d98b2e80830dd419e402984ba013421b826300be019c02183a7037e0104014825d02620a0c07880ef07ee0134271809f0706113430c9075203a44b4245808f00ae03dc71e8410813f0974098805f01e2098c14180670086066c435804d07ee052c04f83a709c6032c06081090d2e0bf41ba409f84ce09cc30d809e8183066c131886b009a097402f83f701e204c414180cb02120dd40a5806716620034244848b020a3624060861b0c8a4b0c04f410980be019c021825d0262098c14180f107ee066c0848d7d0c3609cc101c17b051d032e1b9911d0196403a0a5c26304ba21fc4ea8375223a403c08480ca80cf0974098805f04c60a0c077804d0336019c43f8375067a275410f40cb8916052a033c05f04ba04c4131828301e203bc026819b00ce032c101821f86da19ca101c44d086e07be80e848b0795032e35588cc80cf0974098809f0196019a0ebc3730679032e2f7874305a9019e12e8131013e017c1318283009a032c30d8067029f10dc22691e680cf098c02f825d026201340458067019651c41d3809f0c36005414180f101de0fdc0b7886b033614cc0f78203029e09bc0eb420397021efc5af41ef845612120ebc25d04c60a0c25d83d5108a068e09a8138829f01e410785690b3e16bc0d1850102064742065c28301e2066c38c918f074e0314065810504e212241474105886e407a065c26f09160a3a062c0c5043e123413a40c5886e400204fc09f265a14fa04fc71711a21c5202fc04d026205bc0cd81cb04c60974169805f013e094c065941f0ce60c7431f87150796031434480d50ede122c2a240cb84ba013404f82530336098c0e5816f02620b4c02f861b0c3a02f4199879301aa03161fa83d505a20f2204fc25d0336013413181cb02de04c4169805f10e62624321875d119e03cc33995570c36187c33c8575040602a41fa405f90fe27541ba86730c86092a026c13102de066c0e5826304ba0134169805f10fe2754065809e80bf066c098804d04ba098c0e5816f05a6017c43986430ce6187c01083f480bf066c4358131009a097413181cb02de0b4c062809f020a00540a7837300be0d148a4806b01e60fd405c807d0042354c4e4405f8336017a0a7c131009a097413181cb033605bc169810500be01c40eb410584ba066c4358263041e041402f814f267210ac9ad864503af34f41fa4105833621ac0628263041e017c8a4814f267210ac20083f4818b098c12e800d0c66233c04f887f00bd027e1ba864080bf098c12e857507ea04e41a0807d1e96143c7c6404d84ba098c098828301e203bc1fb8219056a05bc0cd804d011602749ff802900860e9c0df827d018a1c5446183070c320a5c1478569027e042c2ba81d7104207bc082809f20e2017c82141efa03612ec814850f0271027e247809f13e244d2062c19b056a097413183f701de03c402693ff011600a402183a704fa031430d81ee84fb06fc8f6913320f6408c90790d1011e09bc30c837513e20bf413e40c584ba0134045826302620a0c07880ef07ee0ad40cd80c510fe030483d922700b60b648f640c184ba186ca0f867327fa386c6dd839104050136098826304ba019c026828301e203bc0cd87190e2a18fc339861f1afa0e9c183828f1ad60304325901b1f76414c7fb40c1a45241f482991c6809b019c026825d04c604c414180f101de0fdc15a835923da44448319003233e478c387808f006e18f448f80c086b30ad412e826307ee03bc07881310506013403384c105b344cc83d9023244e471431e808f053e00dc06040c581e203bc0cd93fb06ea03141d3901120d2)))) (q (q (ReplayFast.packedGroup 6 0x66c0b7886b023a110c03182030ede045c1bf93d9013d04761c7855d033605bc435853302a601e427b8109043e045c08e8a3104da2a2a10fc38f020a080c04f810b03da0d9c07f41ed95c204d461f411d871e1574435819b00c6110c27b8109021604140a8821f044e092c00487190e2e0d4c310811d188e1d4c0f6424b95c216fc0b7853305fe311a113c38f09de13dc0a9808101e202740cd81cb041e21fc2c383670e8610242c790f30caa1c6415d421f833630fc43f813880c70e3c2ae820f02a61c9c10f811711ae10ac031421f871e0414299815300f2087c65685cd0b3e027c1268367187d087e1c7853302a601e409a848315ee167c04f824d06ce2b82101c835146107b610f922e822b41d4226907082030dbc04f40b1a036113480e4043841e4c6c2588df90a0100260fa841302a610f421b841303ea019c02e80250052083c00480430e2a040400b81ed000e059455f84792a0602c4163873b10f5010e0fa8413004a01740148437001205bc435819b022a354c2e98661099a083c38785970406089c28085850085089e02e8025039613cc49b873b0e6e1c741a083d5044d080e3878413004a072c84c41018c32017401280290436138c05e87150c5e120400b40c7829e03e2004c1f5086e104c012805d09ee0ccc30a81cb0052174c33084cd1aa6031c033821b09c61ba40b7820301e6040402280930496182c31e82ed053e20b44179297109a083416f925b04ce0e74004424b80ba00941258028840707d4209805d004a13dc0148437043603b40f6824b0826019c101800724b60832125c23f0419089e07487a30555085688281592151080e3748f9f1f423d9414e8f2683ef2db45dc41f5882601740c781f5002e009401481f70486027a0fbc437082601740c781f5002e0e9c012802901de03c402b81f7047a10ec0ffc46704de408a0fbc05d002e104c04f41f588264dea0f6c70f0932005a0dec1bd03bf1ecc1f780e5163e0eac0be81df04ba09447648537101a15ec57341df84fe2b540be805d029e2c5449683d515bd06f60b7859482fb066c1f680e5849607b2054c595146101d655480e5147500560ef80a900ea06f4322821b0e1e05f43708df31796369c10a8337005205bc006801526d62d1c56780b904ee0bbc2af41df815206f4322821b0d3a1c5430d81df2712036c15441df8d3a036c25841d987a21ec44ad958d021a0c820e4c1ff000d00ee6eb82b90d5a00ea0ddc3b9199d06de0828024826340c47ed850f203903fe24185cc81f712941d680d481d70d140988372819b033c07940ad815a2cfc344836a815b0dac05682f30436508c17281e7102a03ac0a940ad851a086c014853300ea11dc0f3886b033605bc05680fb01e203b40b081d9055a525419480210c9203fc26f81c91d6a0dac3868227107a0c8c3d883d1051604343df82bc815b086c0148427015a03ea03ac21b03be079c11880750ca2072440a81bb06d61a2459f8477019a269428d887317960c240db883d0ba103361b586b30d52086c0ef8bcb278e033412c4001880e24e4000822f133d0726146938f0c360daa0dec1c91eaa06f4117916e83bf0b940be82f2839307247c2822b1edd07261149400816f0b2c05b41af8a6614540b588011016049400e80f31e72029c04d837506de05fca4c8a5a816f05bc05b83d3035d02de53f80b7195906be3d98a9b067233f20d5c46907ad06a67bb870d0e123e6a0c6c19b079502ae012805f0a62054c2c280ab0851055e310811c828f051c39781f482ab167c126414f9b661ab41c58715052e1c62080c101089e10f483841019e5a10dc79540c389b6135c2ae40ab89ba12a204cce831aa60fd41148223000e397475186d522921c6a02ec55d0049005e053843f0972097401485d300ba005c6fa80c32315005e25c802900ba0924055825d10d6029c00b814b03be04d412581f6802f066c02e836f097200a411f8245049202ac2e9825d02de083c053843f0956233c0798df5002e555c26b82f70cf214044d3836280bb02ac25c825d033605bc053843f0132040446781a100ba005c1448b468203026425c80a7087e04040cd875901e2050e1498202813302ac25c8b07013212e4014825d02de040443984ab119e512469d40998c7e00a42e984cd0396020412380f101de08cc04e81430d7a0c9c04c873b0d0621ea0a1c25d08fe2572080c25d041902ae053843f09720974014875d01560834078819b02f60f2a055c86b02a205bc1b38249077e02f40ef80ab020203a41de81ae820305bc0cd8155079603540fb853b0d2a0de45d140ab83360f2c0b7886b080a02ac07480d50f4e0aaa074c3c102160faa055c4890229029e31f85e1003e4fd414382af0352081c0d5929928ba0e1c1c28389071603a40a1814f031a071414b8683004a0c340d993710cd602ac053815102020484101414f8286007c9fa85e1055e18fc103803b023104060e481010541050e074801f27ea178415792990716517431f82070f160d9419a82cb09aa050c3ae814502ae2d1a0a1c20d01e2050c0a740e9803e4fd42f082af25320e2c1c2838728ba18fc1038305050e0dd41b7866b0492091411f80bd004a0a5c13080e90aba09dc3af800706c61d74033811504e20d5a157c01f27ea18fc05f83ed06d2003a155c35f1515080e4b182028243) (q (ReplayFast.packedGroup 6 0x12bc1e8810f02de076a02cc0890bd2016404a405b8c1e08b202cc2fd0016119402c83530e2e1ba42f4805701060274011846104ae021c044819b01de0dcc17780e50f16007c1e38425042e51c4314806100b6183c01e822c81cb066c1b983f50272034409a80e506920d14019805a81cb09cc88840d1833621ac072405b80c2365c6ca82210402467202cc00b0bd212040cd80ef03d6072c12c8089012a007c25b40578046002c230825d08ca022429981410e32003c1b4816f00ae35ac0e984892011015e0bd848100f2016c02c810b091e015c183829306e2001a02bd2d500ad016602c902505c61dec00392d5204d016617e80e7203e01647f592d50ef640ca02cc60d046e08ac1aa40238016119401180f100b2034407a84990e32150c0f984890a8103468f6900701a2114c01b83bb1132018494b92d5081a18548fe40f5810603c404e80230016118412b8465010e02240cd80ef06ea0dcc19682ef01ea1204089878b003e100c1e394710c421ce4091936d06920cec1648717039e55e2091c3a703360224093804d04de0a3c80e411381ea002c011808903360dd41b982ef02de21ac02c808301e20274230825d04ae1194043853300f2048c38b813907ea044c12a92a7024e00cc1a383450d9a04c42458965244d049e1d38d95043a049a089c08903360fd409c848106ea0bf41b980ef02de021c03c947104fa03ec1d3821d02260d240ff812789163fea089c131006e09bc2b483fd022503d6005846101ea063c0c6412383b2016c14540f580460224005819b06ea05bc435805904ba095c232853300f203d408cc1d9073e1ec4094828a81eb100c39c86210f5503863238043040e049c1ba405b87de0fcc14889570bd90166374800b08ca050402c8481039e016c8f686f7248e19f4011808903360dd43e484250b8d01660448087001611940a0805b23da03c481180f5006e008c02c840d110a03bc95188d501c103d6133826f02d1016e005846501e21184386900723ce034401b805b01de419202dc05b08e2176c2fe40e1a0f61c34832402381e2002c2328461240e483c0d6901511ee03bc836400b804a022404380f101de0f8c2318023001606b480a920f20da122c01b83bb08a645bc44c92970fe2103478c88d480b3186430a800725aa4922005c0250112020c04380f101de0acc1f180e10046118c0b78119051a0b042f0818d01a2016409d848b247a41ec8e29133006e070414f815b0016434407a8122827700940b790231ff640ac7ed870d02b611bc7e48899044e049495d8fe905fa00f430c821d03a90166078802507c6118c011828d023217840c680d102760224041808701de0acc070886b043e054407e86cd065a0d140c890231ff63efc386863b00b20a7c16e846e8323122c068907b238a07cc31d8fed00663652068d1ed0916401a011c02507c6020c15980ef01e221ac043808900461c1c06880e1032a06cc0e98191200a087c3bc900c836700940448083010e03c407782b307c60344070819500460a34012816f02320b042f08125031a0c6c24590050efe402a070c1b321ea03820cac0d100461c1c01280ef01e205bc43580870112066c0ca860d03f23ef47db8631044a07f423a8fb1118e23141988227257622f47d98fb5065600f49e1891c83f3008c0ca890f01e21e047fc41958216008a068c0230e0e03bc07880d103f2042c0ca41f983a63ffa0cacfb9121e3fd2068c023004a0f8c15980ef01e2021c044819b04624f1c5e582a703f20fa42bb85e112f20634059817b0bd20bd401980d104560fd2068c10b1fc1008e01187812419008e1f1802501060acc07780f1010e02240d980d1004603861188bcb03f20b0415480e10af2065410b402380461e048e14227863e0c5c06581248047034401283e308c603bc044819b0c62008c3c0877b27aa4902011c023222247ac0ad90b081a300941f1846301de21ac068821f044e18c4011878123d5089e8e187792395087e29493d680471c2401287810846470c30688bd044a008a100c707089107be1f588a8837b18f431c91ca826f04dc1004169a8e2001a032c0650a420174141815781de0a6209bc137083d055647c8006822b208c03f405b80b60f0a085c70b03a5036606c8025029e21fc13f81cb041e1cdc277946110f6029c34d88ba81b30974044866b01b102c62699362814722941e24073829a0632031c49705e5015e3bd924e808719f40ab403582a6063c1c7815301e2066c0b7886b01de015c082821b013e08f412183a700e6045c08580430f6210cc00481150162023c137803501461fbc3fa88bd104e07ec9f291be8087015c0a9838f01de03c40828063013e08f412183a7021601cc08b819b10d614cc03c80430ece0d9c0aa800903be02c409a826f025a007c0fb41558a860554257410b8e121c340ff404380e6045c1c7855d02a6041402b8063013e090c1d3823d07e60204078809d033621ac077837f00860dbc43f87c90eea06fc0ff800903dd010e0cd81cb02de083c1b380dd021604d4096878b003e067c0f184f309ee19fc02186be8217077c1344073871e015c031809f033605bc43581050a66054c03c812b11ae05440b4810906ce1ffc0749263003e01cc085811d037a116c257411d82d21ffc931954f04da317a039c073082a4d8c0de4063871e) (ReplayFast.packedGroup 6 0x60128105033607ac00582e102a600d417587170e3203cc32486891abe081c08383f50002351201ac0250336002c0b7802904b2007c00e80ad006901160e58024808708547b240418e2a1a24083861b05960094005803f039605bc00d820d019a242c179953d159e497471c8e090d8616140208661048a081c1b78125061e012a020d41f06e60dd429882ef068a237201fc0ed0037002c079809b004a072c0b782c3007e1c5c38a861b0d120ab425984b12aae024c87988cf0bce02e41a882cb008a010c1d487b3008215a400d8a60808305bc02082bf129d010600580f301360b0c012853302fe2034020891f00b3353c6104043801603cc04d816f058600942998175098e010c48f90d521b21e8c6064043808220340c0817f076230f2020c803089e05aa01fc00b04b200ee15684b1033a008a01ac03717321ecc2cd4023804a061400e400b8006004401d85e113a6002c0db86730bee18fc69a400b802200ec00f85090336008c001800b049209043308207006a157413c80f101de01ec020870f0d360dec25882c30eba349c1329473046500d60088241049200ec00f802300160b2c06c814f029200d201dc011033600ec078803f0492091c020c499028500fe00581eb01e205bc008802300761c5431f819b000600a410c83f50dae19cc0c980ad0c3e35f40c68143260e16ac1c68145007e1b842b083c905a20314064403f8006008c008803b0e2a18fc005819b07ea02b40c680f10ce635f430f802902de08640c98307027e15a408684e5176d00ee077802300221c3c01a82cb0336000c156818d029a13942a740358022008c001800b020a06840fa80ef04360924120920b20ce46b48e980f10c6e3fb4807401180461c6400180110c4200ec01a82cb0e6a000c0058011007600d416581cb03d603bc0b7886b013e008c38c871700861a24083819b00821e5c0b18351007e1a94080403f807e14647228233068a0cfc04b40418006002c008803b006a07ac07780230e321a2408381dd00f2002c29980110076000c01a81cb00461c6438b8043059618843a280c30a6204ac04f93b3021205bc0cd818d01a209b40f2814d09c100ee01187190e2e188434481070006002c32484cd03d60512008c0230e321a2408387170006002c008803b03d60514773844d1e1100ee00184428023000c005801100ca00ec43593d90ede0dfa01dc00b0006019404f40118336000c00881b70076017c04f895101de0dd420183f500461c64001809f036e1c5c2a5931b042217cc31180408077000c0db816f001600a401187190d12041c38b819b0a6601e403484ab0102022c25081eb292a00ec1cd838d0701004601187170336000c02c80850806067c0808035013e254411e80110c8e0372042c0590006008c043800b0aba09e40b7818f031a1c6407780f1013e090c11e8117010a1c5c0cd853300f200ec06883670266022429880ab2a823bfa044c6c70e9e4a0ca59844b0b160824081816b0ffe200447f880b082e2744738860519a5021e00182cb0069020e0d180d080b3008c38c8689020e1c5c001800b00b202063c585e102890166005884f0046000c38b808102de4ebc28b82cb0c921c640cd853300f200ec6bd85df01f601844ab805880c30fac08d80d480b3066c272854c807731140a383c11b321392011c19b04b2000c00589050046086c33a803f036e09e42f0801f01e203bc01d8069109e027405681450d7e0e1c1c28389078e0b141ba81e12b1237ca01dc0230436000c00f89050cea017c04f837506d2100c1e389f30546188402080ad0d021252011c0030046125c0ce937a8047008c0408059033600ec005853300f205bc030801f01060e7a030c53308b217b403089568107020c1d489570f41020e5438e0f177901861d581ba8077066c001802300c200ea02cc00300160b2c02c40618102021485184970862475437b92128077002c12c801f0102000c0d6803b00ba01660ab80348077002c435845b0a6601e4165816f00760d9c3d787c9151631cc5e08235197d00ee3d787c9188e2a2c5e08cbf075e255a011c023033600de3d787c916d5008e005802902de14cc03c8b870336292c4e08b67003e0ea44ab400381e2002c12e82570112008c0cd8003007602b41fa40038336002c23280230e2e1ba4001818d012a1b7410340238336002c232800301de05bc435802304ba095c04380890a6601e408c81410e0e06b4384900320c60dd43068037011e0bf4206888511124a8c3ee80a504ce51c4030865703a9015e0ef80a8800721ac0cd808301ca05bc01180590e12015c04e800b04ba095c23280890a6601e408c871701a6039c07a800302722d8c541878b08060f1c0708775021a0c6c10b86a2800701e4005853304ae0974011816f01ce03d40778089088a08ac00192d5054625f420183cd01a203542be81ee81eb094465b866f197d039e03c800b0a66095c12e80230e1205bc08c83f107e6039c4ab81df0bc616c2073c16f01120fac00f820702e615a45b7818681a7039407a82ef0336015c240800b04ae119404380890a661c5c073864700864de4069820728ee1e34a59813901a2040c3b8834e81cf039c01140f58336008c005825701120dcc3b380e78eea203a072c02300b21c24240800b0336025612e8257011214cc03c83750476))) (q (ReplayFast.packedGroup 6 0x240a981ab223e000412e825710d605bc319815125ca0cb400a805500023a8c85e802d00fe1f9c3f29297117a4ad48d780710da2001c00b8619021e103a00ac0791a7a01c475186d10501001600a8001025601e4002845704ba2d1c0b7812505fa095c004805502a6005c197801f0019005e01891d500f2000400382810cb218649d04015800204ac03c800508ae09745a3816f024a0bf400480550436054c335803100fe1f9c3f292bb002e46bc2168154800b0014095807900021dac6d6825704ba05bc0c581250636067c0064011a1224ad2006c19b0105001609580790022086c1148223000e001400a800d00920c44023809d02a6066c1b983750626010c00dc5f12acd0056000801d04ba00441148007044608bc10d812b02b205bc0cd8373003601e438d804321a21b4445a918f00da00541a189c8803b00441148007025601e400e40118062004200ec0d724b604f200dc31702490046000800900aa01fc3f292f3003a01e40ae80170022490c06b91c3069608fc0cd837280230004004805500fe1f9400b815925e600743f392bb04ba05bc00d80110249006e854801b21b100762878639083d006e000825711b1005e97988bd0c7a04da008c2fd062e0552004c00123c6002c7c6800901da41c402780112192005c895815d2406489412e905905fa0c6c18b922d000e559411480af0cb1005e00890c90016002400080e32725004600480ed20e221ac0058f8d23c600040af8159005a4894901912b04ae4f640a88349245e46ec31d822305da4c542d6400990d6002c7c691e30002406c015800904ae480c0a9801121920564895914927b205448dd922f065a088c02940118016054c00492030002097412b8f8d203600ac0b7886b23c64dac92d9339000e44ac11486191fce014408a4009801606aa000c00b02de0094004801d0eba067400d801103360344000805d10e604e400b898904d604d412d83c907b60352000c025001200743ae801b0022066c131842f0002041c04e891502ce0a240f44001801210bc012851f04c6006c008801d031a00042e98879033a07ac0cd84730a363514079847d0e2a17ec04d86c30d12071ca7b87270a8a156200ec01b002200940f5819b0012096406882eb0e2e1c6407986490d12557c08380c1026a04e41318d4500120094aaf80c10f1a03dc6aa85df02ce075a00dc011004a07ac0cd80090002011400d805d10e603e40d2824f064a0dac40a8f1b007d006e008802503d6066c00480450036096417587170e3203cc32486890926041c173401b81f2004601281eb0022006c3569386803700443c580250012007405387150d12041c00d82f11311006e0128009002200743ae80010cc2081c053801f033603cc00d8121047e21cc1658b47089e3ce40ba80250012004400e875d00021984103801f01e60484053819b003608fc0d895570bce2d1c2278f8b0f4600a443982cb0a660ea4011829b141606bc227814d090e3e2c453824d18b500a62278f6e80471ecc02c82a5059a0d5c81c401d85d6008a008c02500120674008806f003900460088689020e1e2c01281eb00121acc1948815018603b4473803a804f0c642014011804a00240ce878b03d6066c43581e3071600442ae8cf700390046004819d273a01ba004c0090022125c25880ef0012004424b84b101b625bc05f8027039e00a4143801f00ce065c01280090022125c05f8027039e12fc01482870bc217dc00085d302de09841b4929904c612bc1d287b104d20de4661402980121742013c00900c6004200ac00b01e5002600480118022054a004c19b004e00940048263002a1c3c000800b041a08fc033816f0a6601040b2818d005204ac2a784e507e656341f54029804a005400086610016083411f80090e1e01042ef80c3004e098c022814b0a621d7c5298333005204cc0684029899e13943d9872d1935009e00480150e1e0004005820d047e007c0d380408013005438780010016083411f824500ce05bc33085d3004a0174435820f0336009c00f86ad10fe1a6c1bd803f00360dbc0e282e907aa030c05d93d90a02052c081800900ae04d40fb82cd17a1002602e819b0012019c0f68203055600a457b8acb014209ec227901a8053066c05b81351aea167c0fb80b5102d009e012819b10d6002c106816f0a66009c068813903de00a409a80d5029616849ec85b906821d4c623402780ba066c43580150e1e0004005820d047e09141b3823902a2009c076825f007d009e02e80f3159e033c08f8026802b009438a801500ba031c00b40298a6603a417d40158e2a00a40cd801480530dac0534015804a098c00580bd000201140b785d3002a03543c983330e8a294c0618531025622a429984e8802b009413184e501f201ca000c19b00160054076804b041a0dd40008369017a12641fa818d00fa1224a754001804a002c025819b020a000433a80290e1e186ca0f867306821914020801f0dae1dbc199404b802a009400086750c8612ac4589388802b00940f5819b0002012c321938913a60fd401280010cea190c9c4861b0e2a187c0828517001607ac00a86e1094208446c581610a35012e012800b033605bc00086750052019c1068375009618fc387935b040e0c0419983f509ca0fcc25e80608097009408280010ec219d201ac01f07e9) (q (ReplayFast.packedGroup 6 0xf4c001819b19fa16c40fb876529f224b46478b8f192e30aa006c0050f66002c0048d1b0f720054096400b8f7e001600a80010582002c0cd8001001e003406a8005040e0da42fb85eb0cbe1a4a002c0110006066c00680d5000a32dc086801f001600040078cc7001232b45dc88291012498c6ba80bb01e605bc0b3886b26c603fc40688a310ae0ed43c581ed0ace13b4088830b09962d8c01e81cd29c619ac1f289610e22172c353869b0d2602441a580190929001600880090006066c09a853d002e001465a8cbf0b3e21fc2888c46800b14f40048135001e1ba400085810ea609b440c8275115626d4209863500aa0624002400d8f4e00441dc80010f2200340cd8139158e094a008c00902de0004007819b15160f8443587a701aa0d7454182030b02082c29e87532872206454082750d32040c3ef825d0d8e132c1a682b70e2d003e0cd816f05f200440cd801500362d4c118800f002200240cd8135003a004c56383e1197d004e00e8003001204d400d8231001e00440cd8acd102e202c7648cab10522edc00f801301a9007600d8231001e0044004819b07720ed406a801f002e128a00dc0150462003c0088009033621ac65d810d0516330c2df8ac70a720ddc51140158016000412b8dbc8027066c3f540118f9200241e980030a86167c3d98013002212bcab68d24802700041b285e10ba100463d983ab0012066c6928135158e0e4c68c400f81be0002004c00f00220024435800102fa095c0ef400f801e066c43583b6801f0044007819900220024435800106ba077a008c00910d6001c128819b000205f458182570f4e2bec06a8537003e2b845658403076a1c9c051400f90d6066c22d400982de066c43580a88007066c435800f000600240038af88013003c00a819b10d6000c57d80110012084c06a40038006066c004825880070054008800f0336002406a85a106d6000400d8cc7026a14f400b8511197e311c12e80130e76000c191401b801e066c097800980020d6c0044017826a14f4086850d06ee5632004c19b10d602b4004801f0022003c00b801b088a007457c8acb16060ed42de875303a100761b586ad0012003c0cd868f06d61a84008800f0336000408685370416249c2868c4718e608242128367059d006e004801f0022003c0cd886b15f62ee465b80b1198d005e1b586ad001e066c435818305150046007819b02de21ac518801100122a0400a8a8304162a2a00ac35b000100460b7819b1152003e008816f06d61ab400783ea8027032c0004011801e1f240b7819b0f61003e3e4800f06d61ab4004800106b6066c0cc83d11d9a2024931954f16a9003e0f3800106ca0eac0cd80d102720034aa78ac7102e202c272825d13b6037a004c36b000209740e1883d0007000c6e2400785820002002c00b03560024002800700163d2c0078f810002097412b853310d605bc0cd801100263cf418d84030019004e435816f033600440098015021a2e4454140158b6232da009cf8106ce04d428782511f4604341a58a2d146200843df8027147100467b981251e7a284c0ba813507e609440878957145d003e7a58f810002095c435819b06e600043b381831f4606fc3ba866b1f35001e0008005000e000c7c040078002095c002800f001200442329149002a03ac0038021002603cc793886b033601ac319837501fa463c019802722fa11ec1e54007802a001c0cd8375004e0fd2009c01d2815001e0008465002a001c00b839d22923d947b9825d04ae21ac076939302a23cb479e832d03f6004c41640179ee63c9c0cd826f006a013200ac00108ca45247b28f7304ae086c1228007002a3c9c435958511bd0056000866b08ca04ac12e82570a6621ac0b7819b2726054408c8f3d06ce1ebc22d8175057e0472009c6190cb9004600280090022001c000825d04ae21ac0b7815127b218cc0058349037a4b947cd8f3d039206a412780390842016a008c00104ae0014007886b02a218cc1a2833f050a0d9c0198294801f00040bc81770166354a002c079035621ac00b8015000a002400780130336006c1b9832d0046441401280310021008e1b9832d06ea000412e825700f20d140118031002200841118e830039004602a80110001008e1ba80011cba0074010803707ea0e6432f8206803b27246ad401b8002015410d8245000e559403f87e525e6006c9ec81bd0839006e000807f0fce4aec8889105005e06d40b685e5226a120413393f5226d004e0cd8005002a005c8a491111c2201e400081b9047e097412b800900aa0dd41b983430026001c114802f006e0fd41cc83152269004e1ee89c902e1003e000825700aa01e4079819b03d6008c0079149047e06e400e8e131c2244441ba820700360fd41899538801f01540008257004601e40cd80f3001e19ac32f866506ea081c17783f50132008418c802527b218cc03583450e4a004c8c74025a222088c882400f80aa000412b8023033605bc12e8533001e0762011c19b000205441b991111fae086c1228031000e01fc41188de803b360c4e98258801f007488891050062088c007401d80f207ac0cd800104ae18cc12c801f13a6007401b800f048a559200ec21b03e20082007c32d00f2066c02a8001006e01fc1b387e5001e22f404692b5233e1bdc8e4401780f2054a00ac00500f2) (ReplayFast.packedGroup 2 0x1c001800b001200141e98001001e05bc43587b3156a2a9400f835d0a8e15a455482fb00ea0b5c1668a1b00ee29345308205079d000e002800900061ecc006801f0022553c3dc881717ba4f4467c4011801e0004006835d003e00143d983ab0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40701 : (runProg 6 (evenMask 217) (s40701,get4 s40701 0) p40701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h34 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R Z6973 u88 88),(R u1 Z3 1)⟩,⟨Z960,Z4656,(R Z7680 u88 88),Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5531 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6224,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3632,Z7165,(R u72 Z173 72)⟩,⟨Z1121,Z5141,Z1121,Z1121⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R Z6460 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3881,(R Z7320 u88 88),Z455⟩,⟨Z1316,Z5266,Z1316,Z1316⟩,⟨(R Z2187 u98 98),Z5809,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u64 Z2854 64),Z6656,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4362,(R Z7539 u104 104),(R Z693 u16 16)⟩,⟨(R u29 Z1481 29),Z5388,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2320 109),(R Z6056 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z6831 u28 28) u104 104),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R Z7009 u104 104),(R u65 Z30 65)⟩,⟨Z993,Z4714,(R Z7719 u28 28),Z993⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z5558 u127 127),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2553 113),Z6276,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3708,Z7212,Z267⟩,⟨Z1155,Z5174,Z1155,Z1155⟩,⟨(R u103 Z2015 103),Z5711,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2768,(R Z6500 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R Z506 u76 76),Z4170,(R Z7346 u28 28),(R Z506 u76 76)⟩,⟨Z1354,Z5303,Z1354,Z1354⟩,⟨Z2224,(R Z5856 u127 127),Z2224,Z2224⟩,⟨(R u113 Z2928 113),Z6696,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4426,(R Z7571 u88 88),(R u80 Z755 80)⟩,⟨(R u93 Z1498 93),(R Z5430 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6092,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,(R Z6860 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,(R Z7057 u28 28),(R u65 Z63 65)⟩,⟨Z1025,Z5075,(R Z7800 u104 104),Z1025⟩,⟨Z1824,Z5603,Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6379,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3773,(R Z7242 u28 28),(R Z321 u8 8)⟩,⟨(R Z1196 u88 88),Z5201,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5738,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2784,Z6578,Z2784,Z2784⟩⟩,⟨⟨Z551,Z4246,Z7390,Z551⟩,⟨Z1390,Z5331,Z1390,Z1390⟩,⟨(R u60 Z2254 60),Z5976,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2991,Z6758,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4510 u127 127),Z7600,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5463 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),Z6142,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3278 64),Z6903,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R Z7107 u28 28) u88 88),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z5114 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5643,Z1853,Z1853⟩,⟨Z2661,Z6422,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z342 103),Z3830,Z7276,(R u103 Z342 103)⟩,⟨(R Z1226 u8 8),Z5236,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2133,Z5772,Z2133,Z2133⟩,⟨(R u103 Z2823 103),(R Z6614 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4298,(R Z7507 u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1411,Z5366,Z1411,Z1411⟩,⟨(R (R Z2294 u76 76) u124 124),Z6012,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3045,(R Z6806 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z924,(R Z4552 u127 127),(R (R Z7641 u28 28) u88 88),Z924⟩,⟨(R u29 Z1569 29),Z5495,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2495 49),(R Z6187 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3337,(R Z6948 u28 28),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3451,(R Z6977 u88 88),(R u1 Z13 1)⟩,⟨Z969,(R Z4670 u127 127),(R Z7700 u28 28),Z969⟩,⟨(R u34 Z1730 34),Z5538,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨Z2522,Z6242,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z186 72),Z3641,(R Z7177 u28 28),(R u72 Z186 72)⟩,⟨Z1138,Z5146,Z1138,Z1138⟩,⟨(R u34 Z1936 34),(R Z5692 u127 127),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2734,(R Z6468 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z470 12),Z3886,Z7328,(R u12 Z470 12)⟩,⟨(R Z1330 u28 28),Z5272,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2198,(R Z5816 u127 127),Z2198,Z2198⟩,⟨(R u64 Z2858 64),Z6664,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4378,(R Z7543 u104 104),(R u80 Z708 80)⟩,⟨(R u93 Z1486 93),Z5401,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6068,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6835 u28 28),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3496,(R Z7014 u104 104),Z35⟩,⟨Z1001,(R Z4730 u127 127),(R Z7771 u104 104),Z1001⟩,⟨Z1799,Z5573,Z1799,Z1799⟩,⟨Z2575,Z6352,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z276 72),Z3718,(R Z7219 u104 104),(R u72 Z276 72)⟩,⟨Z1165,(R Z5182 u127 127),Z1165,Z1165⟩,⟨(R u103 Z2021 103),(R Z5716 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2772,(R Z6506 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R Z511 u76 76),(R Z4188 u127 127),(R Z7351 u28 28),(R Z511 u76 76)⟩,⟨Z1358,(R Z5309 u127 127),Z1358,Z1358⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨(R u60 Z2947 60),Z6726,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4450,(R Z7575 u88 88),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1502 29),Z5438,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6106,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3266 64),Z6866,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R Z7083 u88 88),(R u65 Z69 65)⟩,⟨Z1035,Z5083,(R Z7805 u104 104),Z1035⟩,⟨Z1828,Z5608,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6386,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3795,(R Z7257 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1200,Z5208,Z1200,Z1200⟩,⟨(R Z2056 u8 8),Z5743,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2796,Z6586,Z2796,Z2796⟩⟩,⟨⟨Z557,Z4256,(R Z7493 u104 104),Z557⟩,⟨Z1394,Z5343,Z1394,Z1394⟩,⟨(R u60 Z2259 60),(R Z5984 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2995 u124 124),Z6770,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4518,(R Z7608 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5472 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6150,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6911,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R (R Z7120 u28 28) u104 104),(R u65 Z118 65)⟩,⟨Z1096,Z5120,Z1096,Z1096⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5652 u127 127),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2670,Z6430,Z2670,Z2670⟩⟩,⟨⟨(R u103 Z346 103),Z3859,Z7285,(R u103 Z346 103)⟩,⟨(R u29 Z1260 29),Z5247,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u34 Z2151 34),(R Z5778 u127 127),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2840,(R Z6622 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4312 u127 127),(R Z7513 u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1444,Z5371,Z1444,Z1444⟩,⟨(R u45 Z2302 45),Z6020,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u124 124),Z6812,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z928,Z4582,(R Z7655 u88 88),Z928⟩,⟨(R u93 Z1590 93),(R Z5502 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z6202 u104 104),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3353,Z6953,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R (R Z6984 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z983,(R Z4692 u127 127),(R (R Z7707 u28 28) u104 104),Z983⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5544,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z6262 u104 104),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z7202,(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z5152,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,Z5698,Z1948,Z1948⟩,⟨Z2750,(R Z6476 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z478,Z4136,(R (R Z7335 u88 88) u104 104),Z478⟩,⟨Z1342,Z5279,Z1342,Z1342⟩,⟨Z2210,Z5843,Z2210,Z2210⟩,⟨(R (R Z2887 u104 104) u128 128),Z6676,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z741,Z4396,Z7550,Z741⟩,⟨(R u93 Z1490 93),Z5408,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6076,Z2329,Z2329⟩,⟨Z3158,Z6850,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3505,Z7025,(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1013 u28 28),Z5062,Z7776,(R Z1013 u28 28)⟩,⟨(R u103 Z1810 103),(R Z5580 u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2579 49),(R Z6360 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3735,(R (R Z7230 u88 88) u104 104),(R u72 Z286 72)⟩,⟨Z1172,Z5188,Z1172,Z1172⟩,⟨(R (R u103 Z2026 103) u104 104),Z5721,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2776,(R Z6514 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z516 12),Z4202,(R Z7370 u104 104),(R u12 Z516 12)⟩,⟨Z1375,Z5317,Z1375,Z1375⟩,⟨Z2241,(R Z5907 u88 88),Z2241,Z2241⟩,⟨(R u60 Z2961 60),Z6743,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4466 u127 127),(R Z7581 u28 28),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1506 29),(R Z5453 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6120,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6884,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3560,Z7088,(R u1 Z90 1)⟩,⟨(R Z1040 u88 88),Z5092,(R Z7810 u104 104),(R Z1040 u88 88)⟩,⟨(R u34 Z1832 34),Z5618,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2617 113),(R Z6402 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3813,(R Z7266 u104 104),(R u72 Z331 72)⟩,⟨Z1206,Z5217,Z1206,Z1206⟩,⟨(R u45 Z2096 45),(R Z5749 u127 127),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2809,Z6594,Z2809,Z2809⟩⟩,⟨⟨(R Z561 u76 76),Z4276,Z7497,(R Z561 u76 76)⟩,⟨Z1401,(R Z5351 u127 127),Z1401,Z1401⟩,⟨Z2269,Z5996,Z2269,Z2269⟩,⟨(R u60 Z3000 60),Z6774,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z900,Z4530,Z7625,Z900⟩,⟨(R u29 Z1555 29),Z5477,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2452 64),Z6160,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3318,(R Z6920 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R Z7137 u104 104),(R u65 Z128 65)⟩,⟨Z1108,(R Z5126 u127 127),Z1108,Z1108⟩,⟨(R (R Z1870 u98 98) u104 104),Z5661,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2677,Z6438,Z2677,Z2677⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3868,(R Z7309 u28 28),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1286 93),Z5254,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2166,(R Z5785 u127 127),Z2166,Z2166⟩,⟨Z2846,Z6634,Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4326,(R Z7517 u28 28),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5376,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2312 45),Z6034,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3054 60),(R Z6820 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z932,Z4594,(R (R Z7663 u88 88) u104 104),Z932⟩,⟨(R u64 Z1615 64),Z5510,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2509 113),Z6208,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,Z6957,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R Z6990 u28 28),(R u65 Z26 65)⟩,⟨Z988,Z4702,(R Z7713 u28 28),Z988⟩,⟨(R (R Z1786 u33 33) u39 39),Z5553,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6268,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z244,Z3690,(R Z7207 u104 104),Z244⟩,⟨(R Z1147 u88 88),Z5160,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5704 u127 127),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2760,(R Z6484 u88 88),Z2760,Z2760⟩⟩,⟨⟨Z502,Z4149,(R Z7339 u88 88),Z502⟩,⟨Z1348,(R Z5297 u127 127),Z1348,Z1348⟩,⟨Z2219,(R Z5849 u127 127),Z2219,Z2219⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6684,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4414,Z7562,(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5414 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6084,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3205 u128 128),(R Z6856 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R Z7042 u28 28),(R u1 Z43 1)⟩,⟨Z1018,Z5071,Z7785,Z1018⟩,⟨(R u34 Z1820 34),(R Z5597 u127 127),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2589 49),(R Z6372 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z298,Z3759,(R Z7235 u88 88),Z298⟩,⟨Z1190,Z5194,Z1190,Z1190⟩,⟨Z2041,Z5733,Z2041,Z2041⟩,⟨Z2780,(R Z6524 u28 28),Z2780,Z2780⟩⟩,⟨⟨Z524,Z4212,Z7377,Z524⟩,⟨(R Z1384 u28 28),Z5323,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u12 Z2246 12),Z5962,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2979,(R Z6753 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z819 80),Z4493,(R Z7585 u28 28),(R u80 Z819 80)⟩,⟨(R u29 Z1510 29),Z5458,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),Z6134,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3274 64),(R Z6890 u28 28),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3568,Z7093,(R u1 Z100 1)⟩,⟨(R u29 Z1057 29),(R Z5101 u127 127),Z7844,(R u29 Z1057 29)⟩,⟨Z1836,Z5633,Z1836,Z1836⟩,⟨Z2647,Z6414,Z2647,Z2647⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3820,(R Z7270 u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1214,Z5225,Z1214,Z1214⟩,⟨(R u109 Z2116 109),Z5759,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2816 103),(R Z6606 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z567 12),Z4288,(R Z7503 u88 88),(R u12 Z567 12)⟩,⟨Z1407,Z5359,Z1407,Z1407⟩,⟨(R Z2290 u76 76),Z6004,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3012,(R Z6798 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z920,Z4545,(R (R Z7637 u28 28) u88 88),Z920⟩,⟨(R u29 Z1565 29),Z5490,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6179,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3325,Z6925,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R Z7145 u104 104),Z141⟩,⟨Z1117,Z5133,Z1117,Z1117⟩,⟨(R u109 Z1905 109),Z5667,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,(R (R Z6450 u28 28) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),Z3876,Z7314,(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),Z5261,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u98 98),(R Z5801 u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2850,Z6644,Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,Z7533,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5381 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6048,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3060 60),(R Z6824 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z941,Z4616,(R Z7673 u88 88),Z941⟩,⟨(R u80 Z1644 80),Z5519,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2513 113),Z6216,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3384,Z6964,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R (R Z6974 u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z962,Z4658,(R (R Z7697 u28 28) u104 104),Z962⟩,⟨(R u34 Z1723 34),Z5532,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2518 113),Z6226,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3633,Z7174,(R u72 Z174 72)⟩,⟨Z1127,Z5142,Z1127,Z1127⟩,⟨(R u34 Z1925 34),Z5675,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2719 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3882,(R Z7321 u28 28),Z459⟩,⟨Z1327,(R Z5267 u127 127),Z1327,Z1327⟩,⟨(R Z2188 u98 98),(R Z5810 u127 127),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u64 Z2855 64),Z6658,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4364,(R Z7540 u104 104),(R Z694 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5389 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R Z6058 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z6832 u28 28),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R Z7010 u104 104),(R u65 Z31 65)⟩,⟨Z995,Z4716,(R Z7725 u28 28),Z995⟩,⟨(R u103 Z1796 103),Z5566,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),Z6278,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3710,Z7213,(R Z268 u8 8)⟩,⟨Z1156,Z5176,Z1156,Z1156⟩,⟨(R u103 Z2016 103),Z5712,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2769,(R (R Z6502 u28 28) u104 104),Z2769,Z2769⟩⟩,⟨⟨(R Z507 u76 76),Z4172,(R Z7347 u28 28),(R Z507 u76 76)⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨Z2225,Z5858,Z2225,Z2225⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4434,(R Z7572 u88 88),(R u80 Z756 80)⟩,⟨(R u93 Z1499 93),Z5432,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6094,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3216 64),(R Z6861 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R Z7060 u104 104),(R u65 Z64 65)⟩,⟨Z1029,Z5077,(R Z7801 u104 104),Z1029⟩,⟨Z1825,Z5604,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6380,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3774,(R Z7243 u28 28),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1197 u88 88),Z5203,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5739,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2785,Z6580,Z2785,Z2785⟩⟩,⟨⟨Z554,(R Z4250 u127 127),(R Z7489 u88 88),Z554⟩,⟨Z1391,Z5335,Z1391,Z1391⟩,⟨(R u12 Z2255 12),Z5978,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2992,Z6761,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4512 u127 127),(R Z7605 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5464,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6144,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3279 64),(R Z6905 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3577,(R (R Z7110 u88 88) u104 104),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z5116,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5645,Z1854,Z1854⟩,⟨Z2664,Z6424,Z2664,Z2664⟩⟩,⟨⟨Z343,Z3854,Z7279,Z343⟩,⟨(R Z1227 u8 8),Z5237,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2136,(R Z5773 u127 127),Z2136,Z2136⟩,⟨(R u103 Z2829 103),(R Z6616 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4306,(R Z7508 u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨Z1412,Z5367,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6014,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6807 u28 28),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z925,Z4553,(R (R Z7652 u88 88) u104 104),Z925⟩,⟨(R u93 Z1580 93),(R Z5498 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),(R Z6190 u28 28),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3341,Z6950,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3452,(R Z6979 u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨Z970,(R Z4672 u127 127),(R Z7701 u28 28),Z970⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5540,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2523 49),(R Z6246 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3642,(R Z7180 u104 104),(R Z191 u76 76)⟩,⟨Z1139,(R Z5147 u127 127),Z1139,Z1139⟩,⟨(R u34 Z1937 34),Z5693,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2736,(R Z6470 u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u12 Z471 12),Z4126,Z7330,(R u12 Z471 12)⟩,⟨(R Z1333 u28 28),Z5273,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2199,Z5838,Z2199,Z2199⟩,⟨Z2859,Z6666,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z709 80),Z4384,(R Z7544 u104 104),(R u80 Z709 80)⟩,⟨(R u93 Z1487 93),Z5403,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R Z6070 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6837 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7016,(R u1 Z36 1)⟩,⟨Z1002,(R Z4732 u127 127),(R Z7772 u104 104),Z1002⟩,⟨Z1800,(R Z5576 u127 127),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z6354 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3719,Z7224,(R u72 Z277 72)⟩,⟨Z1167,Z5183,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z5718,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2773,(R Z6507 u28 28),Z2773,Z2773⟩⟩,⟨⟨Z512,Z4190,(R Z7362 u104 104),Z512⟩,⟨Z1359,(R Z5312 u127 127),Z1359,Z1359⟩,⟨Z2236,(R Z5865 u127 127),Z2236,Z2236⟩,⟨(R u60 Z2950 60),Z6739,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u80 Z806 80),Z4452,(R Z7576 u88 88),(R u80 Z806 80)⟩,⟨(R u29 Z1503 29),Z5441,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6114,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3267 64),Z6869,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3546,(R Z7084 u28 28),(R Z87 u98 98)⟩,⟨(R Z1036 u88 88),Z5084,(R Z7806 u104 104),(R Z1036 u88 88)⟩,⟨(R u34 Z1829 34),Z5610,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2614 113),Z6390,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3799,Z7259,(R u72 Z328 72)⟩,⟨Z1202,Z5211,Z1202,Z1202⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨Z2802,Z6588,Z2802,Z2802⟩⟩,⟨⟨Z558,Z4258,Z7494,Z558⟩,⟨Z1395,Z5345,Z1395,Z1395⟩,⟨(R u12 Z2260 12),(R Z5986 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2996 u124 124),(R Z6771 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4520,(R Z7610 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5474,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z6152,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6912,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R Z7121 u28 28),(R u65 Z125 65)⟩,⟨Z1101,Z5121,Z1101,Z1101⟩,⟨(R (R Z1867 u98 98) u104 104),Z5653,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2673,Z6432,Z2673,Z2673⟩⟩,⟨⟨(R u72 Z380 72),Z3860,Z7290,(R u72 Z380 72)⟩,⟨(R u29 Z1261 29),Z5248,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u34 Z2156 34),Z5781,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2841,(R Z6624 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4314,(R (R Z7514 u28 28) u104 104),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1450,(R Z5372 u127 127),Z1450,Z1450⟩,⟨(R u45 Z2303 45),Z6022,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6813,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z929,Z4584,(R (R Z7660 u88 88) u104 104),Z929⟩,⟨(R u93 Z1591 93),Z5504,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R Z6204 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z6954,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R Z6985 u28 28),(R u65 Z23 65)⟩,⟨Z984,Z4694,(R (R Z7708 u28 28) u104 104),Z984⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R Z6264 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,(R Z7203 u88 88),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z5155,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1960,Z5700,Z1960,Z1960⟩,⟨Z2753,(R Z6478 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z491,Z4138,(R Z7336 u88 88),Z491⟩,⟨Z1344,Z5280,Z1344,Z1344⟩,⟨Z2212,Z5845,Z2212,Z2212⟩,⟨(R (R Z2889 u88 88) u104 104),Z6678,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z742,Z4402,Z7553,Z742⟩,⟨(R u93 Z1491 93),Z5410,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3169 64),Z6851,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7028,(R u1 Z40 1)⟩,⟨(R Z1014 u28 28),Z5063,Z7777,(R Z1014 u28 28)⟩,⟨Z1815,(R Z5583 u127 127),Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z6366,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3739,(R Z7231 u88 88),(R u72 Z287 72)⟩,⟨Z1174,(R Z5189 u127 127),Z1174,Z1174⟩,⟨(R (R u103 Z2027 103) u104 104),Z5723,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2777,(R Z6516 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z518 12),Z4206,(R Z7371 u104 104),(R u12 Z518 12)⟩,⟨Z1380,Z5318,Z1380,Z1380⟩,⟨Z2242,Z5954,Z2242,Z2242⟩,⟨(R u60 Z2962 60),Z6748,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4468 u127 127),(R Z7582 u28 28),(R u80 Z813 80)⟩,⟨(R u29 Z1507 29),Z5454,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),(R Z6122 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6885,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,Z7089,(R u1 Z91 1)⟩,⟨(R Z1041 u88 88),Z5093,Z7825,(R Z1041 u88 88)⟩,⟨(R u34 Z1833 34),Z5620,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2628,(R Z6404 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z332 72),Z3816,(R Z7267 u104 104),(R u72 Z332 72)⟩,⟨Z1208,Z5218,Z1208,Z1208⟩,⟨(R Z2107 u33 33),(R Z5752 u127 127),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2810 u39 39),Z6596,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z562 u76 76),Z4277,Z7498,(R Z562 u76 76)⟩,⟨Z1403,Z5353,Z1403,Z1403⟩,⟨Z2270,(R Z5998 u104 104),Z2270,Z2270⟩,⟨(R u60 Z3005 60),(R Z6794 u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z906,Z4534,(R (R Z7634 u28 28) u88 88),Z906⟩,⟨(R u29 Z1556 29),Z5479,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),Z6162,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,(R Z6921 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7138,(R u65 Z129 65)⟩,⟨Z1111,Z5127,Z1111,Z1111⟩,⟨Z1871,(R Z5662 u127 127),Z1871,Z1871⟩,⟨(R Z2678 u124 124),Z6440,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3873,Z7311,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1287 93),(R Z5257 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,(R Z5788 u127 127),Z2174,Z2174⟩,⟨Z2847,Z6636,Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4328,(R Z7520 u28 28),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5377,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2313 109),Z6036,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3055 60),(R (R Z6821 u88 88) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z933,Z4602,(R (R Z7664 u88 88) u104 104),Z933⟩,⟨(R u64 Z1621 64),Z5512,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2510 113),Z6210,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,(R Z6959 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R Z7001 u104 104),(R u65 Z27 65)⟩,⟨Z989,Z4704,(R Z7714 u28 28),Z989⟩,⟨(R (R Z1787 u33 33) u39 39),Z5554,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2549 113),Z6270,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3691,Z7208,Z247⟩,⟨Z1148,(R Z5164 u127 127),Z1148,Z1148⟩,⟨(R Z1974 u104 104),(R Z5707 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2762,(R Z6486 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z503,Z4152,(R Z7341 u88 88),Z503⟩,⟨Z1349,Z5298,Z1349,Z1349⟩,⟨Z2220,(R Z5852 u127 127),Z2220,Z2220⟩,⟨(R u49 Z2895 49),Z6690,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4418 u127 127),(R (R Z7567 u28 28) u88 88),(R Z748 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5417 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6086,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),(R Z6857 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3528,Z7054,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1019,(R Z5072 u127 127),Z7789,Z1019⟩,⟨(R u34 Z1821 34),Z5598,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2590 49),Z6374,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3763,(R Z7239 u28 28),Z300⟩,⟨Z1192,Z5197,Z1192,Z1192⟩,⟨Z2042,Z5734,Z2042,Z2042⟩,⟨Z2781,(R Z6527 u28 28),Z2781,Z2781⟩⟩,⟨⟨Z528,Z4216,Z7378,Z528⟩,⟨(R Z1385 u28 28),Z5325,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2249 12),Z5964,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2982,Z6755,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4494,(R Z7597 u104 104),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1527 93),Z5459,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6136,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z6893 u104 104),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R Z7095 u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z5106,Z7846,(R u93 Z1070 93)⟩,⟨Z1837,(R Z5637 u127 127),Z1837,Z1837⟩,⟨(R u60 Z2648 60),Z6416,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3821,Z7272,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1216,Z5230,Z1216,Z1216⟩,⟨(R u109 Z2121 109),(R Z5760 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,(R Z6608 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z569 12),Z4292,(R (R Z7504 u88 88) u104 104),(R u12 Z569 12)⟩,⟨Z1408,(R Z5362 u127 127),Z1408,Z1408⟩,⟨(R (R Z2291 u76 76) u124 124),Z6006,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3018,Z6799,Z3018,Z3018⟩⟩,⟨⟨Z921,Z4546,(R (R Z7638 u28 28) u88 88),Z921⟩,⟨(R u29 Z1566 29),Z5492,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z6182,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,Z6926,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3617,(R Z7146 u104 104),(R u12 Z149 12)⟩,⟨Z1118,(R Z5137 u127 127),Z1118,Z1118⟩,⟨(R u109 Z1906 109),Z5668,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R (R Z6451 u28 28) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7315,(R u65 Z441 65)⟩,⟨Z1304,Z5262,Z1304,Z1304⟩,⟨(R Z2184 u98 98),Z5803,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 Z2851 64),Z6645,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z671,Z4346,Z7534,Z671⟩,⟨(R u29 Z1470 29),Z5383,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6825 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z957,(R Z4618 u127 127),(R Z7674 u88 88),Z957⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5520 u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2514 113),Z6218,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3385,Z6965,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3436,(R Z6975 u88 88),(R u1 Z8 1)⟩,⟨Z967,Z4666,(R Z7698 u28 28),Z967⟩,⟨(R u34 Z1724 34),Z5535,(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨(R u113 Z2519 113),Z6238,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3635,Z7175,(R u72 Z179 72)⟩,⟨Z1128,Z5143,Z1128,Z1128⟩,⟨(R u34 Z1931 34),(R Z5679 u127 127),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2720 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3883,(R Z7324 u104 104),(R u12 Z460 12)⟩,⟨(R Z1328 u28 28),Z5270,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2189,Z5812,Z2189,Z2189⟩,⟨Z2856,Z6660,Z2856,Z2856⟩⟩,⟨⟨(R Z695 u16 16),(R Z4366 u127 127),(R Z7541 u104 104),(R Z695 u16 16)⟩,⟨(R u93 Z1484 93),Z5398,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z6060 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6833 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7011 u104 104),(R u65 Z32 65)⟩,⟨Z996,(R Z4718 u127 127),(R Z7769 u104 104),Z996⟩,⟨(R u103 Z1797 103),Z5567,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),Z6288,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3715,(R Z7215 u88 88),(R Z270 u8 8)⟩,⟨Z1158,(R Z5177 u127 127),Z1158,Z1158⟩,⟨(R u103 Z2019 103),Z5713,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2770,(R (R Z6503 u28 28) u104 104),Z2770,Z2770⟩⟩,⟨⟨(R Z508 u76 76),Z4182,(R Z7348 u28 28),(R Z508 u76 76)⟩,⟨Z1356,(R Z5306 u127 127),Z1356,Z1356⟩,⟨Z2230,(R Z5859 u127 127),Z2230,Z2230⟩,⟨Z2942,Z6722,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z757 80),Z4442,(R Z7573 u88 88),(R u80 Z757 80)⟩,⟨Z1500,Z5434,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6096,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z6863,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,Z7064,(R u65 Z66 65)⟩,⟨Z1030,Z5079,(R Z7803 u104 104),Z1030⟩,⟨Z1826,Z5606,Z1826,Z1826⟩,⟨(R u113 Z2605 113),Z6382,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3793,(R Z7244 u28 28),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1198 u88 88),Z5204,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5741,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2786,Z6582,Z2786,Z2786⟩⟩,⟨⟨Z555,(R Z4252 u127 127),(R Z7490 u28 28),Z555⟩,⟨Z1392,(R Z5339 u127 127),Z1392,Z1392⟩,⟨(R u12 Z2257 12),Z5980,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2993 u124 124),(R Z6767 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4513,(R Z7606 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z5468,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6146,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3280 64),(R Z6906 u28 28),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R Z7112 u88 88),(R u65 Z116 65)⟩,⟨Z1091,Z5117,Z1091,Z1091⟩,⟨Z1864,(R Z5646 u127 127),Z1864,Z1864⟩,⟨Z2666,Z6426,Z2666,Z2666⟩⟩,⟨⟨(R u103 Z344 103),Z3856,Z7280,(R u103 Z344 103)⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨(R u34 Z2138 34),Z5775,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u103 Z2832 103),(R Z6618 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4308,(R Z7509 u88 88),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1440,Z5368,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6016,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6810 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z926,Z4556,(R Z7653 u88 88),Z926⟩,⟨(R u93 Z1581 93),Z5499,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2499 49),(R Z6192 u28 28),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3351,(R Z6951 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R Z6980 u88 88),(R u65 Z19 65)⟩,⟨Z979,Z4686,(R (R Z7705 u28 28) u104 104),Z979⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5541 u127 127),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R Z6251 u28 28),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z194,Z3644,Z7181,Z194⟩,⟨Z1140,Z5148,Z1140,Z1140⟩,⟨Z1940,Z5694,Z1940,Z1940⟩,⟨Z2748,(R Z6472 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z472 12),Z4130,(R (R Z7332 u28 28) u88 88),(R u12 Z472 12)⟩,⟨Z1335,Z5275,Z1335,Z1335⟩,⟨Z2206,Z5839,Z2206,Z2206⟩,⟨(R u64 Z2860 64),Z6668,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z722,Z4386,Z7546,Z722⟩,⟨(R u93 Z1488 93),Z5404,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z6072 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6848 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7017,(R u1 Z37 1)⟩,⟨Z1005,Z5057,(R Z7773 u104 104),Z1005⟩,⟨(R u103 Z1808 103),Z5577,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),(R Z6356 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3724,Z7225,(R u72 Z284 72)⟩,⟨Z1169,Z5185,Z1169,Z1169⟩,⟨(R (R u103 Z2024 103) u104 104),Z5719,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2774,(R Z6510 u28 28),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z513 12),Z4194,Z7364,(R u12 Z513 12)⟩,⟨Z1360,Z5313,Z1360,Z1360⟩,⟨Z2237,(R Z5868 u127 127),Z2237,Z2237⟩,⟨(R u60 Z2958 60),(R Z6740 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z807 80),Z4454,(R Z7579 u28 28),(R u80 Z807 80)⟩,⟨(R u29 Z1504 29),(R Z5442 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6116,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3268 64),Z6872,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z7086,Z88⟩,⟨(R Z1037 u88 88),(R Z5087 u127 127),(R Z7808 u104 104),(R Z1037 u88 88)⟩,⟨(R u34 Z1830 34),Z5615,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2615 113),Z6394,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3800,Z7262,(R u72 Z329 72)⟩,⟨Z1203,Z5212,Z1203,Z1203⟩,⟨(R u45 Z2084 45),(R Z5746 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2805,Z6590,Z2805,Z2805⟩⟩,⟨⟨(R Z559 u76 76),Z4270,Z7495,(R Z559 u76 76)⟩,⟨Z1396,Z5347,Z1396,Z1396⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5988 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z2998 u124 124),Z6772,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z883,Z4526,Z7612,Z883⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6154,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u64 Z3284 64),Z6914,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R Z7122 u28 28),(R u65 Z126 65)⟩,⟨Z1106,Z5122,Z1106,Z1106⟩,⟨(R Z1868 u98 98),Z5657,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2675 u124 124),Z6434,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3861,Z7307,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1278,Z5249,Z1278,Z1278⟩,⟨Z2159,(R Z5782 u127 127),Z2159,Z2159⟩,⟨Z2843,Z6631,Z2843,Z2843⟩⟩,⟨⟨Z618,Z4316,(R Z7515 u28 28),Z618⟩,⟨(R Z1460 u76 76),Z5373,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2304 45),Z6024,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3051 u127 127),Z6815,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z930,(R Z4586 u127 127),(R (R Z7661 u88 88) u104 104),Z930⟩,⟨(R u93 Z1593 93),(R Z5505 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6206,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z6955,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R Z6986 u28 28),(R u65 Z24 65)⟩,⟨Z985,Z4696,(R (R Z7710 u28 28) u104 104),Z985⟩,⟨Z1773,(R Z5550 u127 127),Z1773,Z1773⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6266,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R Z7204 u28 28),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),(R Z5156 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5701 u127 127),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2754,(R Z6480 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z492,Z4146,(R Z7337 u88 88),Z492⟩,⟨Z1345,(R Z5284 u127 127),Z1345,Z1345⟩,⟨Z2214,(R Z5846 u127 127),Z2214,Z2214⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6680,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4404,Z7555,(R Z745 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5411 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6080,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z6853,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,Z7029,(R u1 Z41 1)⟩,⟨(R Z1015 u28 28),Z5067,Z7782,(R Z1015 u28 28)⟩,⟨Z1818,(R Z5586 u127 127),Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6368,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3756,(R Z7232 u88 88),(R u72 Z288 72)⟩,⟨Z1186,(R Z5192 u127 127),Z1186,Z1186⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5724 u127 127),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2778,(R Z6518 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z519 12),Z4209,(R Z7372 u104 104),(R u12 Z519 12)⟩,⟨(R Z1381 u28 28),Z5320,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2244,Z5956,Z2244,Z2244⟩,⟨Z2965,Z6751,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4470,(R Z7583 u28 28),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1508 29),Z5455,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R Z6124 u88 88),Z2382,Z2382⟩,⟨(R u64 Z3272 64),Z6887,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,Z7091,(R u1 Z92 1)⟩,⟨Z1042,Z5097,Z7833,Z1042⟩,⟨(R u34 Z1834 34),(R Z5624 u127 127),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u60 Z2645 60),(R Z6406 u28 28),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3817,(R Z7268 u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1210,(R Z5221 u127 127),Z1210,Z1210⟩,⟨(R u109 Z2110 109),Z5754,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2811 u39 39),(R Z6602 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z563 u76 76),Z4278,Z7499,(R Z563 u76 76)⟩,⟨Z1404,Z5357,Z1404,Z1404⟩,⟨Z2273,(R Z6000 u104 104),Z2273,Z2273⟩,⟨(R u60 Z3006 60),(R Z6795 u28 28),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z907,Z4536,(R (R (R Z7635 u28 28) u88 88) u104 104),Z907⟩,⟨(R u29 Z1557 29),(R Z5480 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2468 80),Z6170,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3320,Z6923,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7139,(R u65 Z130 65)⟩,⟨Z1114,Z5128,Z1114,Z1114⟩,⟨(R u45 Z1879 45),Z5665,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2679 u124 124),Z6442,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z406,Z3874,(R Z7312 u104 104),Z406⟩,⟨(R u93 Z1292 93),Z5258,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z5797,Z2175,Z2175⟩,⟨(R u64 Z2848 64),Z6638,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4332,(R Z7531 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5378,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),Z6038,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6822 u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z934,Z4604,(R Z7667 u88 88),Z934⟩,⟨(R (R Z1627 u16 16) u28 28),Z5516,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2511 113),Z6212,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3378,(R Z6960 u28 28),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z7003,(R u65 Z28 65)⟩,⟨Z990,(R Z4706 u127 127),(R Z7716 u28 28),Z990⟩,⟨(R (R Z1788 u33 33) u39 39),Z5555,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2550 113),Z6272,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z255,Z3696,Z7209,Z255⟩,⟨Z1151,Z5172,Z1151,Z1151⟩,⟨(R Z1975 u98 98),Z5708,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2763,(R Z6488 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z504,Z4156,(R Z7344 u28 28),Z504⟩,⟨Z1351,Z5299,Z1351,Z1351⟩,⟨Z2222,Z5853,Z2222,Z2222⟩,⟨(R u113 Z2921 113),Z6692,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4420 u127 127),(R Z7569 u88 88),(R Z749 u16 16)⟩,⟨(R u93 Z1496 93),Z5422,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6088,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),(R Z6858 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3530,Z7055,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1023,Z5073,(R Z7797 u104 104),Z1023⟩,⟨(R u34 Z1822 34),Z5601,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2591 49),Z6377,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z3765,(R (R Z7240 u28 28) u104 104),Z314⟩,⟨Z1193,Z5198,Z1193,Z1193⟩,⟨Z2044,Z5736,Z2044,Z2044⟩,⟨Z2782,(R Z6570 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z531,Z4236,Z7381,Z531⟩,⟨Z1388,(R Z5326 u127 127),Z1388,Z1388⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5966,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2989,(R Z6756 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4496,Z7598,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1528 93),Z5460,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),(R Z6138 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6894,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R Z7096 u28 28),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z5110,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z5638,Z1838,Z1838⟩,⟨Z2651,(R Z6418 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z340,Z3824,Z7273,Z340⟩,⟨Z1219,Z5231,Z1219,Z1219⟩,⟨(R u109 Z2122 109),Z5769,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2819 103),(R Z6610 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z574 12),Z4294,(R Z7505 u88 88),(R u12 Z574 12)⟩,⟨Z1409,Z5363,Z1409,Z1409⟩,⟨(R (R Z2292 u76 76) u124 124),Z6008,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3025,Z6801,Z3025,Z3025⟩⟩,⟨⟨Z922,Z4548,(R (R Z7639 u28 28) u88 88),Z922⟩,⟨(R u29 Z1567 29),(R Z5493 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),Z6184,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,Z6946,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3618,(R Z7147 u104 104),(R u12 Z161 12)⟩,⟨Z1119,Z5138,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5670,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),(R (R Z6452 u28 28) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7316,(R u65 Z446 65)⟩,⟨Z1307,Z5263,Z1307,Z1307⟩,⟨Z2185,(R Z5806 u127 127),Z2185,Z2185⟩,⟨Z2852,Z6648,Z2852,Z2852⟩⟩,⟨⟨Z688,Z4350,Z7536,Z688⟩,⟨(R u29 Z1473 29),Z5385,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6052,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6826 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z958,(R Z4620 u127 127),(R Z7675 u88 88),Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5523,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6220,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3390,Z6966,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R Z6976 u88 88),(R u1 Z10 1)⟩,⟨Z968,Z4668,(R Z7699 u28 28),Z968⟩,⟨(R u34 Z1725 34),Z5537,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2521 113),Z6240,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3639,(R Z7176 u88 88),(R u72 Z180 72)⟩,⟨Z1131,Z5144,Z1131,Z1131⟩,⟨(R u34 Z1935 34),Z5688,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2731,(R Z6466 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z466,Z3885,Z7327,Z466⟩,⟨(R Z1329 u28 28),Z5271,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2197,(R Z5813 u127 127),Z2197,Z2197⟩,⟨(R u64 Z2857 64),Z6662,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z696,(R Z4368 u127 127),(R Z7542 u104 104),Z696⟩,⟨(R u93 Z1485 93),Z5399,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6066,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6834 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R Z7013 u104 104),(R u65 Z34 65)⟩,⟨Z999,(R Z4720 u127 127),(R Z7770 u104 104),Z999⟩,⟨(R u103 Z1798 103),(R Z5571 u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2574 u98 98),Z6350,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u72 Z275 72),Z3716,(R Z7216 u28 28),(R u72 Z275 72)⟩,⟨Z1160,Z5178,Z1160,Z1160⟩,⟨(R u103 Z2020 103),Z5715,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2771,(R (R Z6504 u28 28) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z509 u76 76),(R Z4186 u127 127),(R Z7349 u28 28),(R Z509 u76 76)⟩,⟨Z1357,Z5308,Z1357,Z1357⟩,⟨Z2234,(R Z5862 u127 127),Z2234,Z2234⟩,⟨Z2946,(R Z6723 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z776,Z4446,(R Z7574 u88 88),Z776⟩,⟨(R u29 Z1501 29),Z5436,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6102,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6864,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,Z7082,(R u65 Z67 65)⟩,⟨Z1031,Z5081,(R Z7804 u104 104),Z1031⟩,⟨Z1827,(R Z5607 u127 127),Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z6384,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3794,(R Z7245 u28 28),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z1199 u88 88),(R Z5207 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5742 u127 127),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2787,Z6584,Z2787,Z2787⟩⟩,⟨⟨Z556,Z4254,Z7492,Z556⟩,⟨Z1393,Z5342,Z1393,Z1393⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5982 u88 88),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z2994 u124 124),(R Z6768 u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4514,(R Z7607 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5471,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),Z6148,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z6909 u104 104),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R Z7119 u28 28),(R u65 Z117 65)⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5649 u127 127),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2667,Z6428,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z345 103),Z3858,Z7281,(R u103 Z345 103)⟩,⟨(R u29 Z1255 29),(R Z5246 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u34 Z2150 34),Z5777,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R Z2835 u127 127),(R Z6620 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4310 u127 127),(R Z7510 u88 88),(R (R u12 Z589 12) u28 28)⟩,⟨Z1441,Z5369,Z1441,Z1441⟩,⟨(R u45 Z2300 45),Z6018,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6811,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z927,Z4565,(R Z7654 u88 88),Z927⟩,⟨(R u93 Z1582 93),Z5501,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2501 49),Z6198,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3352,Z6952,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R Z6983 u28 28),(R u65 Z21 65)⟩,⟨Z980,(R Z4690 u127 127),(R (R Z7706 u28 28) u104 104),Z980⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5542,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2526 49),Z6258,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,Z7182,(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z5150,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u34 Z1943 34),(R Z5697 u127 127),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2749,(R Z6474 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z475 12),Z4134,(R Z7334 u88 88),(R u12 Z475 12)⟩,⟨Z1336,(R Z5276 u127 127),Z1336,Z1336⟩,⟨Z2209,(R Z5842 u127 127),Z2209,Z2209⟩,⟨Z2867,Z6674,Z2867,Z2867⟩⟩,⟨⟨Z724,Z4388,Z7548,Z724⟩,⟨(R u93 Z1489 93),(R Z5407 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6074,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6849,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7022,(R u1 Z38 1)⟩,⟨Z1008,Z5060,(R Z7774 u104 104),Z1008⟩,⟨(R u103 Z1809 103),Z5579,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),(R Z6358 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3733,(R (R Z7227 u28 28) u88 88),(R u72 Z285 72)⟩,⟨Z1170,(R Z5186 u127 127),Z1170,Z1170⟩,⟨(R (R u103 Z2025 103) u104 104),Z5720,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2775,(R Z6512 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z515 12),Z4198,Z7365,(R u12 Z515 12)⟩,⟨Z1374,Z5316,Z1374,Z1374⟩,⟨Z2238,(R Z5871 u127 127),Z2238,Z2238⟩,⟨(R u60 Z2959 60),Z6741,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4462,(R (R Z7580 u28 28) u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1505 29),Z5449,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6118,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6876,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3550,(R Z7087 u104 104),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z5091,(R Z7809 u104 104),(R Z1038 u88 88)⟩,⟨(R u34 Z1831 34),(R Z5616 u127 127),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2616 113),Z6396,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3811,(R Z7265 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1205,Z5213,Z1205,Z1205⟩,⟨(R u45 Z2095 45),Z5748,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2808 u39 39),Z6592,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z560 u76 76),Z4273,Z7496,(R Z560 u76 76)⟩,⟨Z1400,Z5350,Z1400,Z1400⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5994,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2999,Z6773,Z2999,Z2999⟩⟩,⟨⟨Z894,Z4528,Z7613,Z894⟩,⟨(R u29 Z1554 29),Z5476,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6156,Z2435,Z2435⟩,⟨Z3317,Z6918,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R Z7126 u28 28),(R u65 Z127 65)⟩,⟨Z1107,Z5125,Z1107,Z1107⟩,⟨(R Z1869 u104 104),Z5658,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2676 u124 124),Z6436,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3866,(R Z7308 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1281 93),Z5253,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2165,Z5784,Z2165,Z2165⟩,⟨Z2844,Z6632,Z2844,Z2844⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4318,(R Z7516 u28 28),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5375,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2307 45),Z6030,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z6818 u28 28) u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z931,(R Z4588 u127 127),(R (R Z7662 u88 88) u104 104),Z931⟩,⟨Z1606,(R Z5508 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6207,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,Z6956,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R Z6987 u28 28),(R u65 Z25 65)⟩,⟨Z986,Z4701,(R Z7712 u28 28),Z986⟩,⟨Z1774,Z5552,Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z6267,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3689,Z7206,(R u65 Z239 65)⟩,⟨Z1146,Z5158,Z1146,Z1146⟩,⟨(R (R Z1972 u98 98) u104 104),Z5703,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2757,(R Z6482 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z495,Z4148,(R Z7338 u88 88),Z495⟩,⟨Z1347,Z5293,Z1347,Z1347⟩,⟨Z2217,Z5848,Z2217,Z2217⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6682,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4408,Z7559,(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),Z5413,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6082,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3202,Z6854,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3512,Z7039,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1017,Z5068,Z7784,Z1017⟩,⟨(R u34 Z1819 34),Z5593,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2588 49),(R Z6370 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3758,(R Z7233 u88 88),(R u72 Z289 72)⟩,⟨Z1187,Z5193,Z1187,Z1187⟩,⟨(R u103 Z2029 103),Z5732,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2779,(R Z6520 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z522 12),Z4210,(R Z7373 u104 104),(R u12 Z522 12)⟩,⟨(R Z1383 u28 28),Z5322,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u60 Z2245 60),Z5958,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2978,(R Z6752 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4474,(R Z7584 u28 28),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1509 29),Z5457,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R Z6128 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3273 64),Z6888,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,Z7092,(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z5100,Z7835,(R u29 Z1044 29)⟩,⟨Z1835,Z5632,Z1835,Z1835⟩,⟨(R u60 Z2646 60),(R Z6408 u28 28),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u72 Z334 72),Z3818,(R Z7269 u104 104),(R u72 Z334 72)⟩,⟨Z1212,Z5224,Z1212,Z1212⟩,⟨(R u109 Z2115 109),Z5757,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2812 u39 39),(R Z6604 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z564,Z4280,(R (R Z7501 u28 28) u88 88),Z564⟩,⟨Z1406,Z5358,Z1406,Z1406⟩,⟨Z2279,Z6002,Z2279,Z2279⟩,⟨(R u60 Z3009 60),Z6797,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z908,Z4538,(R (R Z7636 u28 28) u88 88),Z908⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2474 80),Z6178,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3321,(R Z6924 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7140,Z139⟩,⟨Z1116,Z5131,Z1116,Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5666,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2680 u124 124),Z6444,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,Z7313,(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z5259,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z5798,Z2178,Z2178⟩,⟨(R u64 Z2849 64),Z6640,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,Z7532,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5380,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6046,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6823 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z936,Z4608,(R Z7668 u88 88),Z936⟩,⟨(R u80 Z1638 80),Z5517,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),Z6214,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,(R Z6963 u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,Z7004,(R u65 Z29 65)⟩,⟨Z992,(R Z4708 u127 127),(R Z7718 u28 28),Z992⟩,⟨(R Z1789 u33 33),Z5557,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2552 113),Z6274,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z256,Z3706,Z7210,Z256⟩,⟨Z1154,Z5173,Z1154,Z1154⟩,⟨(R (R Z1976 u98 98) u104 104),Z5710,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2764,(R Z6498 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z505,Z4162,(R (R Z7345 u28 28) u104 104),Z505⟩,⟨Z1353,(R Z5302 u127 127),Z1353,Z1353⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z6694,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z750,Z4422,(R (R Z7570 u88 88) u104 104),Z750⟩,⟨(R u93 Z1497 93),Z5426,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6090,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3208 u128 128),(R Z6859 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R Z7056 u88 88),(R u65 Z62 65)⟩,⟨Z1024,Z5074,(R Z7798 u104 104),Z1024⟩,⟨Z1823,Z5602,Z1823,Z1823⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z317,Z3767,(R Z7241 u28 28),Z317⟩,⟨(R Z1195 u88 88),Z5199,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2051 u39 39),(R Z5737 u127 127),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2783,(R Z6572 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z550,Z4238,Z7388,Z550⟩,⟨Z1389,Z5330,Z1389,Z1389⟩,⟨Z2253,Z5974,Z2253,Z2253⟩,⟨Z2990,Z6757,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4506,Z7599,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5462,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R Z6140 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6895,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R Z7099 u104 104),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z5111,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z5642 u127 127),Z1852,Z1852⟩,⟨Z2660,(R Z6420 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z341 103),Z3825,Z7275,(R u103 Z341 103)⟩,⟨(R Z1224 u8 8),(R Z5234 u127 127),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2128 109),Z5770,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2820,(R Z6612 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z580 12),Z4296,(R Z7506 u88 88),(R u12 Z580 12)⟩,⟨Z1410,Z5364,Z1410,Z1410⟩,⟨(R (R Z2293 u76 76) u124 124),Z6010,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3041,Z6803,Z3041,Z3041⟩⟩,⟨⟨Z923,(R Z4550 u127 127),(R (R Z7640 u28 28) u88 88),Z923⟩,⟨(R u29 Z1568 29),Z5494,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2494 49),(R Z6186 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3333,(R Z6947 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3620,(R Z7148 u104 104),(R Z164 u8 8)⟩,⟨Z1120,Z5139,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5671 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),(R Z6458 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7318,(R u65 Z447 65)⟩,⟨Z1315,Z5264,Z1315,Z1315⟩,⟨(R Z2186 u98 98),Z5807,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2853,Z6654,Z2853,Z2853⟩⟩,⟨⟨(R Z692 u16 16),Z4352,Z7537,(R Z692 u16 16)⟩,⟨(R u29 Z1477 29),Z5386,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R Z6054 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3066 60),(R Z6830 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z959,Z4654,(R Z7678 u88 88),Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5527,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6222,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,(R (R Z6971 u28 28) u88 88),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40701 ok40701)
