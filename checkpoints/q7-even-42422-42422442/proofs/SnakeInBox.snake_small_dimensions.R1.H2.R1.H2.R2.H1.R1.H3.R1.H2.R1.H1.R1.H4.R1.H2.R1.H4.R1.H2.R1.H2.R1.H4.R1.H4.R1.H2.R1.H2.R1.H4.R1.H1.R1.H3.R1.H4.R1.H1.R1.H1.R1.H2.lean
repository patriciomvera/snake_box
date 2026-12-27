import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s22595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274977320) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 1130531060959739942) (lf 1417261) (lf 1417261)) (node (lf 123159866687688) (lf 1044925280483409956) (lf 123159866687688) (lf 123159866687688)) (lf 3326211)) (node (node (lf 13490004101) (lf 12080283700) (lf 13490004101) (lf 13490004101)) (node (lf 1098981675319574676) (lf 138004682096720) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7315693637) (lf 1153052359644790852) (lf 7315693637) (lf 7315693637)) (lf 3342697)) (node (node (lf 98966046916740) (lf 9298240000213807661152) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575607) (lf 140746615734280) (lf 12953575607) (lf 12953575607)) (lf 68727060930637) (lf 963877534855512118)) (node (node (lf 125906229469349) (lf 1130531059349127182) (lf 125906229469349) (lf 125906229469349)) (node (lf 127556839309448) (lf 1153003977911222292) (lf 127556839309448) (lf 127556839309448)) (lf 68727329415253) (lf 1144000075715477532))) (node (node (node (lf 1335443) (lf 98967589650476) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 129752774836272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 794701) (lf 972868784883286054) (lf 794701) (lf 794701)) (lf 3490079)) (node (node (lf 9887797121270128132100) (lf 8855401025763917086774) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1107989974220062870) (lf 1130534364192292972) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7449944167) (lf 1044953867785797712) (lf 7449944167) (lf 7449944167)) (lf 3383707)) (node (node (lf 7896026205551422750854) (lf 137997836664840) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 581699) (lf 7969669056758351577100) (lf 581699) (lf 581699)) (lf 139104127393965) (lf 112163272949836)) (node (node (lf 127005875314855) (lf 1044920335634071572) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713499443340) (lf 1044916484390387732) (lf 112713499443340) (lf 112713499443340)) (lf 140204310421687) (lf 810734799982854174))) (node (node (node (lf 11074084997) (lf 1135001672419541036) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260750) (lf 1130531062973005892) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 17114587295) (lf 129749620408368) (lf 17114587295) (lf 17114587295)) (lf 3211569)) (node (node (lf 11745222795) (lf 8855355999663247949896) (lf 11745222795) (lf 11745222795)) (node (lf 1564851) (lf 7969660047360073564168) (lf 1564851) (lf 1564851)) (node (lf 1108016365787996326) (lf 9076870070726705397868) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 774711505823563816)) (node (node (lf 1286173) (lf 698139315498287116) (lf 1286173) (lf 1286173)) (node (lf 12027736550504451858498) (lf 972854491232206860) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16175194287) (lf 711654508668895260)) (node (node (lf 57727649128487) (lf 1062934734277804054) (lf 57727649128487) (lf 57727649128487)) (node (lf 1513271053890756684) (lf 8560172038198548529174) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 2072701) (lf 774711500521963560))) (node (node (node (lf 4764852231) (lf 8264961099116549947444) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 129752774836294) (lf 12282405043) (lf 12282405043)) (node (lf 1876163) (lf 1044942872669372484) (lf 1876163) (lf 1876163)) (lf 3293511)) (node (node (lf 10134659219) (lf 9371954907919625748556) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 747672310303211528) (lf 16980123837) (lf 16980123837)) (lf 1080992019110461608) (lf 864785697394393132)) (node (node (lf 1843393) (lf 1044920335097200652) (lf 1843393) (lf 1843393)) (node (lf 48933703852101) (lf 882783596988366862) (lf 48933703852101) (lf 48933703852101)) (lf 62129722499121) (lf 7896017197248293535772)) (node (node (lf 128104447402121) (lf 1062939682415673380) (lf 128104447402121) (lf 128104447402121)) (node (lf 1540295949653041174) (lf 8560036937906308562980) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 141304359002353) (lf 8265006128515753967656)))) (node (node (node (node (lf 1106053) (lf 8855401018067335692328) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 1130534359494672422) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034163400) (lf 1107975676206120996) (lf 15034163400) (lf 15034163400)) (lf 3211529)) (node (node (lf 1006739467) (lf 123157382692916) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 17181139024) (lf 1499191) (lf 1499191)) (node (lf 6778560549) (lf 129749620490310) (lf 6778560549) (lf 6778560549)) (lf 3162479)) (node (node (lf 5838659603) (lf 1130480481410842632) (lf 5838659603) (lf 5838659603)) (node (lf 12819292335) (lf 1098953083654373384) (lf 12819292335) (lf 12819292335)) (lf 110016382146554406048989228) (lf 1080969474624847936)) (node (node (lf 8412526040113757855906) (lf 140754333843470) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772262603) (lf 747678907372978196) (lf 15772262603) (lf 15772262603)) (lf 13724936101521842143284) (lf 9371954881531346681884))) (node (node (node (lf 872488965) (lf 105564659515436) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 134150821412912) (lf 26941189316623) (lf 26941189316623)) (node (lf 1024085) (lf 8781623047872106397734) (lf 1024085) (lf 1024085)) (lf 3260709)) (node (node (lf 11610988677) (lf 109964048269376) (lf 11610988677) (lf 11610988677)) (node (lf 532535) (lf 140754334613612) (lf 532535) (lf 532535)) (node (lf 7986864231) (lf 1108004263508508752) (lf 7986864231) (lf 7986864231)) (lf 774708756574732316)) (node (node (lf 188425) (lf 1130522262853320712) (lf 188425) (lf 188425)) (node (lf 1613893) (lf 7969732107153134878732) (lf 1613893) (lf 1613893)) (lf 9298240007368015970476) (lf 13691805772)) (node (node (lf 127005875298439) (lf 1130534358286712852) (lf 127005875298439) (lf 127005875298439)) (node (lf 16040681615) (lf 9002983966861419020308) (lf 16040681615) (lf 16040681615)) (lf 140204310192311) (lf 109961766567966))) (node (node (node (lf 13221601413) (lf 9298167914032467279916) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 1130534361507938372) (lf 35737416622125) (lf 35737416622125)) (node (lf 17248821471) (lf 129749620490288) (lf 17248821471) (lf 17248821471)) (lf 3473723)) (node (node (lf 11745353871) (lf 123158724870216) (lf 11745353871) (lf 11745353871)) (node (lf 1466539) (lf 7231799291609604079624) (lf 1466539) (lf 1466539)) (lf 108807456308923179341512744) (lf 864783498371137576)) (node (node (lf 157234323775510) (lf 738675560435449868) (lf 157234323775510) (lf 157234323775510)) (node (lf 12027736550504384708614) (lf 140746884251660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17114718439) (lf 7084306414808068325404)) (node (node (lf 3288670245) (lf 1130538756467507222) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 972859988790345750) (lf 14430134419) (lf 14430134419)) (lf 1153060609606910140) (lf 7379481348182792060968))) (node (node (node (lf 9597689991) (lf 8265006135112823734324) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 134150821412934) (lf 16308953267) (lf 16308953267)) (node (lf 1892547) (lf 1044942872669454404) (lf 1892547) (lf 1892547)) (lf 3244369)) (node (node (lf 1220629) (lf 1135024762163740756) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 74772159791112) (lf 12684992669) (lf 12684992669)) (lf 1080992018976014504) (lf 94568939421740)) (node (node (lf 1351843) (lf 1071941932861472780) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 78070694854670) (lf 48933166948361) (lf 48933166948361)) (lf 141303419363561) (lf 864776895999770652)) (node (node (lf 1044928033423917192) (lf 140754334023716) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804250415255) (lf 972867685371478052) (lf 135804250415255) (lf 135804250415255)) (lf 141304224686305) (lf 900812290088566824)))) (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 138001863180336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1826971) (lf 9076861023945032040484) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 13624270987) (lf 138550545711156) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 140754334449752) (lf 65424633159703) (lf 65424633159703)) (node (lf 15638241445) (lf 1062968266563715142) (lf 15638241445) (lf 15638241445)) (lf 3195253)) (node (node (lf 118209782145171) (lf 738675560167014408) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325167) (lf 1153049057083326472) (lf 17114325167) (lf 17114325167)) (lf 139104127639725) (lf 918844288233209928)) (node (node (lf 1368103) (lf 85222083657748) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 882786895523250196) (lf 1679437) (lf 1679437)) (lf 1135041812513980596) (lf 92369580261406))) (node (node (node (lf 1409392645) (lf 109962706092076) (lf 1409392645) (lf 1409392645)) (node (lf 34637770711055) (lf 17181925424) (lf 34637770711055) (lf 34637770711055)) (node (lf 1024029) (lf 107756837699632) (lf 1024029) (lf 1024029)) (lf 3211559)) (node (node (lf 13758734477) (lf 1080969471202066496) (lf 13758734477) (lf 13758734477)) (node (lf 532521) (lf 140754334695542) (lf 532521) (lf 532521)) (node (lf 7986798631) (lf 1099008059235991632) (lf 7986798631) (lf 7986798631)) (lf 107212853379100)) (node (node (lf 5972860937) (lf 1130533257969762312) (lf 5972860937) (lf 5972860937)) (node (lf 97926681115941660810297348) (lf 972854491231944716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826572574767) (lf 15033720928)) (node (node (lf 8486322024707295297670) (lf 1130494776001740822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15973564558) (lf 1153011674626949142) (lf 15973564558) (lf 15973564558)) (lf 1144050111280234678) (lf 8265105202209998159902))) (node (node (node (lf 7231862348606289805445) (lf 8264952088618760306734) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446959) (lf 140750642962500) (lf 62126769446959) (lf 62126769446959)) (node (lf 942181) (lf 1071975465952673840) (lf 942181) (lf 942181)) (lf 3178821)) (node (node (lf 11745222791) (lf 1080976068271833164) (lf 11745222791) (lf 11745222791)) (node (lf 2056363) (lf 1153003977105915912) (lf 2056363) (lf 2056363)) (lf 132506789404873) (lf 918826688060915747)) (node (node (lf 12819095695) (lf 137998104920076) (lf 12819095695) (lf 12819095695)) (node (lf 57729259987013) (lf 9076861010750892507148) (lf 57729259987013) (lf 57729259987013)) (lf 1974385) (lf 9297915703657241051164)) (node (node (lf 7046766629) (lf 90170355744804) (lf 7046766629) (lf 7046766629)) (node (lf 48933972254741) (lf 1153049058022850582) (lf 48933972254741) (lf 48933972254741)) (lf 210015244632126) (lf 7527082322370501181480))) (node (node (node (lf 11208351879) (lf 918833285667848244) (lf 11208351879) (lf 11208351879)) (node (lf 7852171285) (lf 17181139014) (lf 7852171285) (lf 7852171285)) (node (lf 1925283) (lf 8560262135479863541828) (lf 1925283) (lf 1925283)) (lf 3375457)) (node (node (lf 5704491029) (lf 16912449620) (lf 5704491029) (lf 5704491029)) (node (lf 4362592303) (lf 882780298453483528) (lf 4362592303) (lf 4362592303)) (lf 15906726091) (lf 864786796906020910)) (node (node (lf 1351717) (lf 1130538755796418572) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 140747018469390) (lf 57729796874249) (lf 57729796874249)) (lf 140753663541480) (lf 918820091528314908)) (node (node (lf 1400875) (lf 1130511269750145062) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 882795692287361060) (lf 1777753) (lf 1777753)) (lf 1157564759124345024) (lf 918826688598081576)))) (node (node (node (node (lf 1597575) (lf 7527082324569524437036) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 16844980272) (lf 130303739076749) (lf 130303739076749)) (node (lf 2056395) (lf 882796791798988838) (lf 2056395) (lf 2056395)) (lf 3244303)) (node (node (lf 42333143932939) (lf 8265060179407863906358) (lf 42333143932939) (lf 42333143932939)) (node (lf 855784546461073558) (lf 1130534363923857512) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16443547845) (lf 1108015258624950342) (lf 16443547845) (lf 16443547845)) (lf 3187075)) (node (node (lf 963857191810515078) (lf 137997836484616) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17248559295) (lf 1152999579327774732) (lf 17248559295) (lf 17248559295)) (lf 139104396091565) (lf 13423108168)) (node (node (lf 100617059377319) (lf 137998641971220) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 81369229738004) (lf 59928551661581) (lf 59928551661581)) (lf 2023543) (lf 94568603549726))) (node (node (node (lf 4630683653) (lf 112161729380396) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 138001863278660) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827031) (lf 140750642249776) (lf 1827031) (lf 1827031)) (lf 3375405)) (node (node (lf 7527046286980775231620) (lf 117660629778496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1548467) (lf 666607514862911496) (lf 1548467) (lf 1548467)) (node (lf 15638257831) (lf 8707908156658962727000) (lf 15638257831) (lf 15638257831)) (lf 900827138461597726)) (node (node (lf 1286299) (lf 1130538755527983112) (lf 1286299) (lf 1286299)) (node (lf 918844288368394372) (lf 1153029266142167052) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175194347) (lf 16913031292)) (node (node (lf 22542605918217) (lf 85222218055702) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 972859988790083606) (lf 62127843418185) (lf 62127843418185)) (lf 2072827) (lf 139648580960286))) (node (node (node (lf 2617319431) (lf 8265060175009817395246) (lf 2617319431) (lf 2617319431)) (node (lf 11215908654132681343016) (lf 118757658394694) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 106994141370981130044981282) (lf 140753461166128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661)) (node (node (lf 1171593) (lf 117661435084876) (lf 1171593) (lf 1171593)) (node (lf 4094074925) (lf 8560027915313891016712) (lf 4094074925) (lf 4094074925)) (lf 132506789388457) (lf 107213658685480)) (node (node (lf 1843359) (lf 137998105100300) (lf 1843359) (lf 1843359)) (node (lf 44535120453641) (lf 882783596853985294) (lf 44535120453641) (lf 44535120453641)) (lf 62129856913457) (lf 94568469331996)) (node (node (lf 57727649128457) (lf 90170356006948) (lf 57727649128457) (lf 57727649128457)) (node (lf 65426915254343) (lf 1153055655092715542) (lf 65426915254343) (lf 65426915254343)) (lf 9445881521099734106302) (lf 819747496795750440))) (node (node (node (lf 9740205152082650513412) (lf 9298077846437966217268) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322573461) (lf 127553751547984) (lf 134702322573461) (lf 134702322573461)) (node (lf 7315726437) (lf 8707908145663846449220) (lf 7315726437) (lf 7315726437)) (lf 3178857)) (node (node (lf 99516339626117) (lf 9371954913417183887446) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309023) (lf 1153029265873731592) (lf 4228309023) (lf 4228309023)) (lf 9224444023324234301610) (lf 864790095440904244)) (node (node (lf 88255274414894044026257412) (lf 1130511268139532302) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 9076861011850404134926) (lf 128106595131529) (lf 128106595131529)) (lf 16443662547) (lf 1008892084881096732)) (node (node (lf 15772000427) (lf 137999850012710) (lf 15772000427) (lf 15772000427)) (node (lf 6510288981) (lf 972867685371658276) (lf 6510288981) (lf 6510288981)) (lf 3162371) (lf 9371864816135868874792))))) (node (node (node (node (node (lf 90117) (lf 1134999473396285480) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 1062940781927301158) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034163414) (lf 1062939679261327396) (lf 15034163414) (lf 15034163414)) (lf 3350935)) (node (node (lf 110512261111941) (lf 1135006070466052148) (lf 110512261111941) (lf 110512261111941)) (node (lf 1098977826827436180) (lf 134150821412944) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7315693605) (lf 1153056757691367492) (lf 7315693605) (lf 7315693605)) (lf 3195245)) (node (node (lf 810733704834072708) (lf 138553498501216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575599) (lf 972852292208951304) (lf 12953575599) (lf 12953575599)) (lf 68727060930605) (lf 12215148598)) (node (node (lf 125905424130181) (lf 1062934733740933134) (lf 125905424130181) (lf 125905424130181)) (node (lf 127557845983368) (lf 738671708118220820) (lf 127557845983368) (lf 127557845983368)) (lf 68727329169461) (lf 8265105201110486532124))) (node (node (node (lf 1597587) (lf 9297969755648862617644) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 138004547862576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1024097) (lf 140748629000230) (lf 1024097) (lf 1024097)) (lf 3178789)) (node (node (lf 10537246859) (lf 117659958689846) (lf 10537246859) (lf 10537246859)) (node (lf 9076653868811560468630) (lf 1130537662727225452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986815079) (lf 1062968266563715152) (lf 7986815079) (lf 7986815079)) (lf 3473791)) (node (node (lf 1543675913) (lf 85221278613512) (lf 1543675913) (lf 1543675913)) (node (lf 1614019) (lf 1153003977374351372) (lf 1614019) (lf 1614019)) (lf 9298240007368016167116) (lf 963882483530252364)) (node (node (lf 127004935774343) (lf 1130531059751780372) (lf 127004935774343) (lf 127004935774343)) (node (lf 129756131049612) (lf 1107966880113098772) (lf 129756131049612) (lf 129756131049612)) (lf 135805995245751) (lf 8264961087021922041886))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 1062957274601717828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843297) (lf 17180442672) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 1171595) (lf 112163608428616) (lf 1171595) (lf 1171595)) (node (lf 1564843) (lf 1153002877594271752) (lf 1564843) (lf 1564843)) (node (lf 1908841) (lf 9076897092324469669996) (lf 1908841) (lf 1908841)) (lf 878296496611885096)) (node (node (lf 10537312397) (lf 1130484879725854732) (lf 10537312397) (lf 10537312397)) (node (lf 12027664485213765386246) (lf 1044912086343876620) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 17114718443) (lf 86871887822876)) (node (node (lf 2751782921) (lf 1130533258909286422) (lf 2751782921) (lf 2751782921)) (node (lf 1513271053890756680) (lf 1153029266813255702) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 141304224719085) (lf 8855211866882985787432))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 138004547862598) (lf 12148170899) (lf 12148170899)) (node (lf 1876131) (lf 1062957271447289924) (lf 1876131) (lf 1876131)) (lf 3342663)) (node (node (lf 14161191059) (lf 131955086458956) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 8560036922513145774088) (lf 12685058221) (lf 12685058221)) (lf 8855486620552901755048) (lf 900814494413422636)) (node (node (lf 123158188507292) (lf 1130531059214909452) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729796874309) (lf 882783597659455502) (lf 57729796874309) (lf 57729796874309)) (lf 62129454063665) (lf 8264952078723155656732)) (node (node (lf 128104447385737) (lf 1071946881670430756) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311441748119) (lf 1153012775078117412) (lf 119311441748119) (lf 119311441748119)) (lf 141304359002337) (lf 8855301938875533361192)))) (node (node (node (node (lf 1138821) (lf 123156577386536) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 1130538757541249062) (lf 33538124849165) (lf 33538124849165)) (node (lf 1827027) (lf 140748494864420) (lf 1827027) (lf 1827027)) (lf 3227913)) (node (node (lf 9597722763) (lf 9371954894725486215220) (lf 9597722763) (lf 9597722763)) (node (lf 3691307031) (lf 17181925456) (lf 3691307031) (lf 3691307031)) (node (lf 15906709733) (lf 130849266335814) (lf 15906709733) (lf 15906709733)) (lf 3285391)) (node (node (lf 3691241495) (lf 698136016694919176) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 140746615816200) (lf 12819292319) (lf 12819292319)) (lf 139104396091627) (lf 12886237248)) (node (node (lf 8412490009117514285188) (lf 738675560972320788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 81369229557780) (lf 13758980235) (lf 13758980235)) (lf 139104664576181) (lf 131951865233436))) (node (node (node (lf 1409359877) (lf 7527172396562072010796) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 135250333057072) (lf 61026184060967) (lf 61026184060967)) (node (lf 696349) (lf 1153049059096592422) (lf 696349) (lf 696349)) (lf 3309861)) (node (node (lf 13758472325) (lf 918839882737614912) (lf 13758472325) (lf 13758472325)) (node (lf 450601) (lf 1130538762373087342) (lf 450601) (lf 450601)) (node (lf 7449927751) (lf 140751984590928) (lf 7449927751) (lf 7449927751)) (lf 864780749122306076)) (node (node (lf 5972877321) (lf 1044920334828765192) (lf 5972877321) (lf 5972877321)) (node (lf 46734412161093) (lf 1153011673955860492) (lf 46734412161093) (lf 46734412161093)) (lf 9298226494919463764140) (lf 1135019269370642508)) (node (node (lf 8486322024707362447522) (lf 1130537656821645332) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16040845455) (lf 9076861015148939018260) (lf 16040845455) (lf 16040845455)) (lf 135805189939383) (lf 8265060166213724373022))) (node (node (node (lf 11074183301) (lf 131952938975276) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688749) (lf 1098986071620747332) (lf 62125695688749) (lf 62125695688749)) (node (lf 17248821465) (lf 17180524592) (lf 17248821465) (lf 17248821465)) (lf 3350935)) (node (node (lf 1302671) (lf 131954818023496) (lf 1302671) (lf 1302671)) (node (lf 1466523) (lf 675614715594063880) (lf 1466523) (lf 1466523)) (lf 13282128667113555558440) (lf 900812289282998307)) (node (node (lf 157234323775502) (lf 747682759690207244) (lf 157234323775502) (lf 157234323775502)) (node (lf 1646665) (lf 8707836057283482812428) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 7527028272577902870556)) (node (node (lf 26940786647049) (lf 140747891458070) (lf 26940786647049) (lf 26940786647049)) (node (lf 16309182611) (lf 1044917583902015510) (lf 16309182611) (lf 16309182611)) (lf 1139548161054703804) (lf 783718699776720936))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 138005084799046) (lf 1482805) (lf 1482805)) (node (lf 1892515) (lf 1062957271447371844) (lf 1892515) (lf 1892515)) (lf 3342673)) (node (node (lf 1946329107) (lf 1144031961552699476) (lf 1946329107) (lf 1946329107)) (node (lf 16980091053) (lf 972852292208689160) (lf 16980091053) (lf 16980091053)) (lf 1925227) (lf 1080958479508570156)) (node (node (lf 1368227) (lf 1130534357749841932) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 972855590743752718) (lf 57729259970569) (lf 57729259970569)) (lf 141303419347177) (lf 105563585773596)) (node (node (lf 1044928033423917192) (lf 91269867372582) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1108007568621101266) (lf 1044925280483147812) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 141304224686273) (lf 8855337967672552390696)))) (node (node (node (node (lf 1138823) (lf 9372080988917983051816) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 10402447408) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728715) (lf 972868784883105830) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 7453250302387237781643) (lf 8265006136212335362102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 1062977065811017832) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443613413) (lf 140751984590918) (lf 16443613413) (lf 16443613413)) (lf 3277173)) (node (node (lf 118209782210711) (lf 747682759421771784) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325151) (lf 9076861008551869251592) (lf 17114325151) (lf 17114325151)) (lf 139104396091621) (lf 109964249694280)) (node (node (lf 88859811120685952419553314) (lf 882790749048438804) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928820162629) (lf 882786896194338836) (lf 59928820162629) (lf 59928820162629)) (lf 138554908754100) (lf 6420241643651337650206))) (node (node (node (lf 2483134469) (lf 918828887621337132) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 107762541969476) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101321431) (lf 107757508788272) (lf 15101321431) (lf 15101321431)) (lf 3227943)) (node (node (lf 95118293049477) (lf 12885590080) (lf 95118293049477) (lf 95118293049477)) (node (lf 499755) (lf 5460866824533992112136) (lf 499755) (lf 499755)) (node (lf 6912794663) (lf 1108015258624950352) (lf 6912794663) (lf 6912794663)) (lf 10940022812)) (node (node (lf 729109) (lf 1071941932593037320) (lf 729109) (lf 729109)) (node (lf 97926681115943859833552900) (lf 140746883989516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 110621361578709332567834670) (lf 15033172035)) (node (node (lf 1384489) (lf 85222217875478) (lf 1384489) (lf 1384489)) (node (lf 130856783528078) (lf 7231871356900223533078) (lf 130856783528078) (lf 130856783528078)) (lf 1112522164304265398) (lf 117658348077086))) (node (node (node (lf 1105927) (lf 98967723868206) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 140754334285892) (lf 35737416605737) (lf 35737416605737)) (node (lf 827427) (lf 140751984590896) (lf 827427) (lf 827427)) (lf 3195205)) (node (node (lf 11745353871) (lf 13690896460) (lf 11745353871) (lf 11745353871)) (node (lf 9224227824150015983770) (lf 6125057697579801018376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 132506789404841) (lf 918826693899681832)) (node (node (lf 1302685) (lf 882790748511567884) (lf 1302685) (lf 1302685)) (node (lf 40136939708425) (lf 1153003977508569102) (lf 40136939708425) (lf 40136939708425)) (lf 62129856946257) (lf 6641602571436743295004)) (node (node (lf 57727112224777) (lf 882795697320525860) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327403610133) (lf 9076861016248450646038) (lf 64327403610133) (lf 64327403610133)) (lf 1720444884563640382) (lf 810740297540993064))) (node (node (node (lf 11208417415) (lf 8265060178308352278580) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 17181925446) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 8707836088069808390212) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 5704687637) (lf 17046683732) (lf 5704687637) (lf 5704687637)) (node (lf 4362592287) (lf 882780299124572168) (lf 4362592287) (lf 4362592287)) (lf 15906726059) (lf 1080959579020197934)) (node (node (lf 88253503491431971867082756) (lf 738675560569667598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745161) (lf 8707836058382994440206) (lf 57730333745161) (lf 57730333745161)) (lf 140753663525096) (lf 112160655638556)) (node (node (lf 3154485291) (lf 91269867552806) (lf 3154485291) (lf 3154485291)) (node (lf 5973401685) (lf 7969876235535350530084) (lf 5973401685) (lf 5973401685)) (lf 1157564759124213952) (lf 8855355982071061905448)))) (node (node (node (node (lf 1204363) (lf 810742496564248620) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 118757658394672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663131) (lf 7969876236634862157862) (lf 1663131) (lf 1663131)) (lf 3424537)) (node (node (lf 42334217805837) (lf 12214501430) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220161190) (lf 1130537662458789992) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16443547813) (lf 140753326932038) (lf 16443547813) (lf 16443547813)) (lf 3219847)) (node (node (lf 963870386419851410) (lf 882790748243132424) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17248559293) (lf 5534689831825006821388) (lf 17248559293) (lf 17248559293)) (lf 132507057627309) (lf 13423370312)) (node (node (lf 96218610196615) (lf 85222083919892) (lf 96218610196615) (lf 96218610196615)) (node (lf 130305886871749) (lf 972858889278636052) (lf 130305886871749) (lf 130305886871749)) (lf 69826975260727) (lf 7084333437505344225310))) (node (node (node (lf 4630814725) (lf 963864884029325356) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 972885282054144068) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 17114587351) (lf 5369282608) (lf 17114587351) (lf 17114587351)) (lf 3391789)) (node (node (lf 1171471) (lf 123158187999296) (lf 1171471) (lf 1171471)) (node (lf 1548459) (lf 7231790284410349322248) (lf 1548459) (lf 1548459)) (node (lf 16577847527) (lf 1153049062452035672) (lf 16577847527) (lf 16577847527)) (lf 10940039198)) (node (node (lf 1302683) (lf 140747891343368) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 972854491232124940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140203907735783) (lf 17046986878)) (node (node (lf 57727112241189) (lf 137998776188950) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078755400) (lf 140747555078166) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 2089211) (lf 6641602578033813061672))) (node (node (node (lf 4764803079) (lf 11677630510) (lf 4764803079) (lf 4764803079)) (node (lf 11216124826914795126824) (lf 138003205521478) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1892581) (lf 140753998102576) (lf 1892581) (lf 1892581)) (lf 3162439)) (node (node (lf 1155209) (lf 8855446073854818779212) (lf 1155209) (lf 1155209)) (node (lf 12953559221) (lf 747672308155727880) (lf 12953559221) (lf 12953559221)) (lf 128108474212521) (lf 1080956280485314600)) (node (node (lf 15101075615) (lf 85221547048972) (lf 15101075615) (lf 15101075615)) (node (lf 57730333745223) (lf 78070694674446) (lf 57730333745223) (lf 57730333745223)) (lf 62129856716849) (lf 95667980976156)) (node (node (lf 7046766601) (lf 137999715794980) (lf 7046766601) (lf 7046766601)) (node (lf 48934106488855) (lf 1153056754604359702) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099733975230) (lf 7896026211044618059816))) (node (node (node (lf 11342520455) (lf 963869282075836468) (lf 11342520455) (lf 11342520455)) (node (lf 134702322458773) (lf 138004279394384) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852597349) (lf 1153049061109858372) (lf 7852597349) (lf 7852597349)) (lf 3211625)) (node (node (lf 810733704834072708) (lf 131955757547606) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228243487) (lf 74772159971336) (lf 4228243487) (lf 4228243487)) (lf 1941613) (lf 12080930868)) (node (node (lf 99517413531813) (lf 85221681184782) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906121) (lf 1153052356020912142) (lf 128107668906121) (lf 128107668906121)) (lf 16443662515) (lf 1080949679992766492)) (node (node (lf 11745452171) (lf 972868789379727398) (lf 11745452171) (lf 11745452171)) (node (lf 5973385289) (lf 1062939679261245476) (lf 5973385289) (lf 5973385289)) (lf 3187075) (lf 963862685006069800))))) (node (node (node (node (node (lf 90119) (lf 1144006672785244200) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 1130533259983028262) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564376776) (lf 1071946878650286116) (lf 14564376776) (lf 14564376776)) (lf 3449251)) (node (node (lf 13490266249) (lf 1144013269855010868) (lf 13490266249) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 138005084799056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852564549) (lf 118753162035270) (lf 7852564549) (lf 7852564549)) (lf 3244397)) (node (node (lf 98966516703364) (lf 139653010145376) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953575583) (lf 1044909887320621064) (lf 12953575583) (lf 12953575583)) (lf 62129722466349) (lf 13087719478)) (node (node (lf 99517413499013) (lf 1071941932995690510) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044953874296242312) (lf 7969732111551181389844) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 13724936101522781798452) (lf 117658213859356))) (node (node (node (lf 7158066364012550996100) (lf 100067101294636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 130852286480432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 794653) (lf 972868784883367974) (lf 794653) (lf 794653)) (lf 3195173)) (node (node (lf 11610988683) (lf 9371909859828724056118) (lf 11610988683) (lf 11610988683)) (node (lf 4362526773) (lf 1108015261108060268) (lf 4362526773) (lf 4362526773)) (node (lf 7047274567) (lf 1071975465952673872) (lf 7047274567) (lf 7047274567)) (lf 3506559)) (node (node (lf 188437) (lf 137997836746760) (lf 188437) (lf 188437)) (node (lf 1663171) (lf 738667309400621068) (lf 1663171) (lf 1663171)) (lf 9298240007368016167084) (lf 1008918479804039244)) (node (node (lf 100617059360903) (lf 1062934734143586324) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062962225558880396) (lf 140747421122580) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140204310323415) (lf 864777995511398430))) (node (node (node (lf 10000375941) (lf 8855446056262632734764) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 1130533261996294212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 193520556769360) (lf 118753162035248) (lf 193520556769360) (lf 193520556769360)) (lf 3309873)) (node (node (lf 11745222791) (lf 13422461000) (lf 11745222791) (lf 11745222791)) (node (lf 1564827) (lf 6124994647185017716744) (lf 1564827) (lf 1564827)) (lf 13282160193960349040712) (lf 783718705078321192)) (node (node (lf 846763051944411276) (lf 698140415009931276) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12027736542807803314182) (lf 1062926485121794060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 140203773485231) (lf 6420223628153316507676)) (node (node (lf 7046766631) (lf 1071941933532561430) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078755400) (lf 82468741365782) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1153060609606975724) (lf 94569274638376))) (node (node (node (lf 4764917767) (lf 9297978767246163886132) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 130852286480454) (lf 16308936883) (lf 16308936883)) (node (lf 1925351) (lf 140750642266180) (lf 1925351) (lf 1925351)) (lf 3178833)) (node (node (lf 14161207443) (lf 138552156323916) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 1153012773199069192) (lf 12685058205) (lf 12685058205)) (lf 1049465172316979368) (lf 918828892922937388)) (node (node (lf 303139) (lf 1062934733606715404) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 7969876223440722624526) (lf 44535120437257) (lf 44535120437257)) (lf 132507192107241) (lf 98966515908636)) (node (node (lf 92919873962120) (lf 1130537657895387172) (lf 92919873962120) (lf 92919873962120)) (node (lf 135804653084887) (lf 90164651491364) (lf 135804653084887) (lf 135804653084887)) (lf 141304359002305) (lf 105564391079976)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 140754334040102) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827019) (lf 8707836070477622345764) (lf 1827019) (lf 1827019)) (lf 3293449)) (node (node (lf 11476770955) (lf 131953475846196) (lf 11476770955) (lf 11476770955)) (node (lf 7986405415) (lf 1130533263338471512) (lf 7986405415) (lf 7986405415)) (node (lf 16443580645) (lf 17180524614) (lf 16443580645) (lf 16443580645)) (lf 3342703)) (node (node (lf 5838725143) (lf 698139315229851656) (lf 5838725143) (lf 5838725143)) (node (lf 17114325175) (lf 8560262102494514708488) (lf 17114325175) (lf 17114325175)) (lf 132507057873101) (lf 1135012670153392192)) (node (node (lf 8412526037914533249156) (lf 1130493676355878932) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925323) (lf 972858889278455828) (lf 1925323) (lf 1925323)) (lf 139104664461493) (lf 138548935098396))) (node (node (node (lf 2483101701) (lf 900814489111822380) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 138005219033136) (lf 61026184060943) (lf 61026184060943)) (node (lf 1024077) (lf 9076861025044543668262) (lf 1024077) (lf 1024077)) (lf 3326245)) (node (node (lf 11611119757) (lf 112163071557696) (lf 11611119757) (lf 11611119757)) (node (lf 532533) (lf 140754334629998) (lf 532533) (lf 532533)) (node (lf 7449927719) (lf 1062977062656868432) (lf 7449927719) (lf 7449927719)) (lf 900827138327379996)) (node (node (lf 729111) (lf 1130531058946473992) (lf 729111) (lf 729111)) (node (lf 97926090784102505085681668) (lf 76970511958028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9298240007367613317292) (lf 688195)) (node (node (lf 8486285992611741450374) (lf 140754333892628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15973728458) (lf 1153051256911921172) (lf 15973728458) (lf 15973728458)) (lf 1144050111280365782) (lf 10603888670))) (node (node (node (lf 13221666949) (lf 138550008840236) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 1130537660042870852) (lf 35737416622121) (lf 35737416622121)) (node (lf 140752589668568) (lf 1044953867785797680) (lf 140752589668568) (lf 140752589668568)) (lf 3375425)) (node (node (lf 1433743) (lf 138551887888456) (lf 1433743) (lf 1433743)) (node (lf 2056371) (lf 675614716265152520) (lf 2056371) (lf 2056371)) (lf 13282160193960348811304) (lf 900812295390167080)) (node (node (lf 10671546511) (lf 1130494775330652172) (lf 10671546511) (lf 10671546511)) (node (lf 44535120453701) (lf 1153040261258608652) (lf 44535120453701) (lf 44535120453701)) (lf 17114718383) (lf 756690504942682140)) (node (node (lf 57727649128485) (lf 140754333909014) (lf 57727649128485) (lf 57727649128485)) (node (lf 1089988771729391762) (lf 140747555340310) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2089087) (lf 95668786282536))) (node (node (node (lf 11208302727) (lf 7527172400960118521908) (lf 11208302727) (lf 11208302727)) (node (lf 3557072917) (lf 135250333057094) (lf 3557072917) (lf 3557072917)) (node (lf 1990891) (lf 1098986069003206724) (lf 1990891) (lf 1990891)) (lf 3424599)) (node (node (lf 46731190509587) (lf 15033172052) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980091037) (lf 1044909887320358920) (lf 16980091037) (lf 16980091037)) (lf 7449976939) (lf 11544059948)) (node (node (lf 1400995) (lf 1130537656284774412) (lf 1400995) (lf 1400995)) (node (lf 57730333810761) (lf 140747018387470) (lf 57730333810761) (lf 57730333810761)) (lf 132507124990184) (lf 7527172387765978988572)) (node (node (lf 127554691580040) (lf 137999849750566) (lf 127554691580040) (lf 127554691580040)) (node (lf 999917878962176150) (lf 140748494602276) (lf 999917878962176150) (lf 999917878962176150)) (lf 141304224555201) (lf 109962437656616)))) (node (node (node (node (lf 1204359) (lf 95669054717996) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 16844898352) (lf 130303739125901) (lf 130303739125901)) (node (lf 2056403) (lf 1044926379994775590) (lf 2056403) (lf 2056403)) (lf 3293453)) (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 1130533264412213352) (lf 105015642742935) (lf 105015642742935)) (node (lf 15906676933) (lf 1062977062656868422) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 118209782145159) (lf 1130494775062216712) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581121) (lf 1153051256106614792) (lf 1581121) (lf 1581121)) (lf 132507057823949) (lf 963880284506996808)) (node (node (lf 88859811084653856798556166) (lf 1130511268542185492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 7969876226739257507860) (lf 44535388872717) (lf 44535388872717)) (lf 134706416615604) (lf 7084324430306089467934))) (node (node (node (lf 4630618117) (lf 8265060173910305767468) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 138001863196740) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843423) (lf 972885277557686320) (lf 1843423) (lf 1843423)) (lf 3309863)) (node (node (lf 112710479093893) (lf 1135012667535818816) (lf 112710479093893) (lf 112710479093893)) (node (lf 1414164371881738282) (lf 5534653800828964536328) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16040927463) (lf 140753326932048) (lf 16040927463) (lf 16040927463)) (lf 10469531676)) (node (node (lf 729097) (lf 1130534357481406472) (lf 729097) (lf 729097)) (node (lf 112713432342661) (lf 882782498147827724) (lf 112713432342661) (lf 112713432342661)) (lf 13503521126143666995246) (lf 15033983072)) (node (node (lf 26940786663461) (lf 137998776008726) (lf 26940786663461) (lf 26940786663461)) (node (lf 15973728398) (lf 747680006213517334) (lf 15973728398) (lf 15973728398)) (lf 1144050110474928310) (lf 123155906297886))) (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446957) (lf 10402529350) (lf 62126769446957) (lf 62126769446957)) (node (lf 876647) (lf 140753058463792) (lf 876647) (lf 876647)) (lf 3227973)) (node (node (lf 9597722761) (lf 1135019264605585484) (lf 9597722761) (lf 9597722761)) (node (lf 4362575917) (lf 738665108900970504) (lf 4362575917) (lf 4362575917)) (lf 128108608430249) (lf 918841537642201128)) (node (node (lf 15100797085) (lf 1130511268005314572) (lf 15100797085) (lf 15100797085)) (node (lf 48933703852103) (lf 738668409583337486) (lf 48933703852103) (lf 48933703852103)) (lf 62129856946225) (lf 7379472334386467536924)) (node (node (lf 3288670217) (lf 90170355925028) (lf 3288670217) (lf 3288670217)) (node (lf 64327135043605) (lf 1153051257046138902) (lf 64327135043605) (lf 64327135043605)) (lf 141304358953199) (lf 98967321215016))) (node (node (node (lf 747680011046158471) (lf 8855355988668131672116) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 99517816152213) (lf 118757658394704) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929278100447367282850) (lf 8781623064364780814404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162467)) (node (node (lf 46732801187861) (lf 8855446079352376918102) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523358271) (lf 7969876220142187741192) (lf 8523358271) (lf 8523358271)) (lf 16040943819) (lf 11678277678)) (node (node (lf 88255274378863047984037892) (lf 747682759824424974) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 1153040261392826382) (lf 128107668906181) (lf 128107668906181)) (lf 1990771) (lf 9298077833243826683932)) (node (node (lf 11745468587) (lf 137999849930790) (lf 11745468587) (lf 11745468587)) (node (lf 6510288983) (lf 1153029267752779812) (lf 6510288983) (lf 6510288983)) (lf 1157564758318907584) (lf 112161460944936)))) (node (node (node (node (lf 1335435) (lf 8264952087519248678956) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 127553751547952) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1126021966727823514) (lf 1153029267886997542) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3359007)) (node (node (lf 9887652997285959254020) (lf 1135007169977679926) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107989974220161174) (lf 1130538761970434152) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15369543845) (lf 140753461166150) (lf 15369543845) (lf 15369543845)) (lf 3416479)) (node (node (lf 963870385950048390) (lf 1130511267736879112) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441922748) (lf 666609716033650700) (lf 140750441922748) (lf 140750441922748)) (lf 139104127590605) (lf 1144024269602144328)) (node (node (lf 127005338443943) (lf 137998642053140) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886822541) (lf 1044916484390305812) (lf 130305886822541) (lf 130305886822541)) (lf 65428660084791) (lf 8855220868584682405918))) (node (node (node (lf 9463472261) (lf 1080958476085788716) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 1130522266879852612) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2089183) (lf 118753161953328) (lf 2089183) (lf 2089183)) (lf 3457327)) (node (node (lf 9961448981879698046982) (lf 131954281152576) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548443) (lf 666607516339306504) (lf 1548443) (lf 1548443)) (node (lf 16040911015) (lf 9076861052532334362712) (lf 16040911015) (lf 16040911015)) (lf 13087522846)) (node (node (lf 1269907) (lf 140754333794312) (lf 1269907) (lf 1269907)) (node (lf 1026930679425286276) (lf 1062926485121712140) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194343) (lf 17047249022)) (node (node (lf 3288670247) (lf 1130522263792844822) (lf 3288670247) (lf 3288670247)) (node (lf 1513262256791060552) (lf 882787995034877974) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 2056435) (lf 7379472340983537303592))) (node (node (node (lf 1543626759) (lf 8265105211006091182126) (lf 1543626759) (lf 1543626759)) (node (lf 11216124835161333661736) (lf 127553751547974) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1925349) (lf 107757508804676) (lf 1925349) (lf 1925349)) (lf 3211591)) (node (node (lf 9530605704) (lf 123158993305676) (lf 9530605704) (lf 9530605704)) (node (lf 12953559213) (lf 7231871349203642138632) (lf 12953559213) (lf 12953559213)) (lf 132506789159081) (lf 11275624488)) (node (node (lf 1581213) (lf 137998105182220) (lf 1581213) (lf 1581213)) (node (lf 48933166964745) (lf 972855590743572494) (lf 48933166964745) (lf 48933166964745)) (lf 62129722695761) (lf 7084360458003596869660)) (node (node (lf 92919941079177) (lf 1044925283906158628) (lf 92919941079177) (lf 92919941079177)) (node (lf 65426780905495) (lf 747687701318516772) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099197104318) (lf 8264961092519480180776))) (node (node (node (lf 13490004103) (lf 1008905279020630068) (lf 13490004103) (lf 13490004103)) (node (lf 846776247694688404) (lf 129752774836304) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7047258181) (lf 9076861041537218084932) (lf 7047258181) (lf 7047258181)) (lf 3228009)) (node (node (lf 85771907383428) (lf 139652339056726) (lf 85771907383428) (lf 85771907383428)) (node (lf 8523341871) (lf 972852292208869384) (lf 8523341871) (lf 8523341871)) (lf 68727060930667) (lf 864791194952532022)) (node (node (lf 95119098552453) (lf 137998239318030) (lf 95119098552453) (lf 95119098552453)) (node (lf 127557845983428) (lf 675621311187435540) (lf 127557845983428) (lf 127557845983428)) (lf 16577880275) (lf 10469670940)) (node (node (lf 15772016811) (lf 1130522264866586662) (lf 15772016811) (lf 15772016811)) (node (lf 6510288969) (lf 140748494782500) (lf 6510288969) (lf 6510288969)) (lf 3195139) (lf 1008898681950863400))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265105207707556298792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 1071947981182058534) (lf 59926672416805) (lf 59926672416805)) (node (lf 123159866687688) (lf 1098968476817162276) (lf 123159866687688) (lf 123159866687688)) (lf 3178761)) (node (node (lf 900812293645844612) (lf 8265105214304626065460) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098981675319459988) (lf 138005219033168) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7852564517) (lf 127550328799302) (lf 7852564517) (lf 7852564517)) (lf 3309933)) (node (node (lf 1237015) (lf 698134917183275016) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 1062924286098538504) (lf 17114341567) (lf 17114341567)) (lf 68726792233005) (lf 900827140743299136)) (node (node (lf 125906229502117) (lf 1130534357884059662) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679563) (lf 7231871355800711905300) (lf 1679563) (lf 1679563)) (lf 13724936101522781667380) (lf 123155772080156))) (node (node (node (lf 1089541) (lf 7527136367765052981292) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 138004682096688) (lf 1433647) (lf 1433647)) (node (lf 696397) (lf 140748629082150) (lf 696397) (lf 696397)) (lf 3227941)) (node (node (lf 13758472331) (lf 123157516910646) (lf 13758472331) (lf 13758472331)) (node (lf 450613) (lf 1130538762238869612) (lf 450613) (lf 450613)) (node (lf 7047274535) (lf 1098997064119550032) (lf 7047274535) (lf 7047274535)) (lf 756694358065217564)) (node (node (lf 5972877333) (lf 972862740790706184) (lf 5972877333) (lf 5972877333)) (node (lf 1728707) (lf 738667310071709708) (lf 1728707) (lf 1728707)) (lf 8855504637150434525356) (lf 1080976073842098252)) (node (node (lf 127005875364007) (lf 1130533258775068692) (lf 127005875364007) (lf 127005875364007)) (node (lf 129756131000460) (lf 8560262109091584475156) (lf 129756131000460) (lf 129756131000460)) (lf 140204310323383) (lf 8855301933377975222302))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (node (lf 26941189365801) (lf 1071964473856475204) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101321433) (lf 127550328799280) (lf 15101321433) (lf 15101321433)) (lf 3359035)) (node (node (lf 1171591) (lf 117661166649416) (lf 1171591) (lf 1171591)) (node (lf 2056383) (lf 675614714117668872) (lf 2056383) (lf 2056383)) (lf 13282160193960349040680) (lf 810740302842593320)) (node (node (lf 1302559) (lf 1130485979237498892) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 1098955282677628940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943791) (lf 6641584557038233780252)) (node (node (lf 57727112241161) (lf 1130534358420930582) (lf 57727112241161) (lf 57727112241161)) (node (lf 16309215443) (lf 140747555258390) (lf 16309215443) (lf 16309215443)) (lf 1153060609606975676) (lf 9297933724652820332584))) (node (node (node (lf 4765048839) (lf 864790090139303988) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 138004682096710) (lf 12282388627) (lf 12282388627)) (node (lf 1990887) (lf 972885277557784644) (lf 1990887) (lf 1990887)) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 14362001492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 882780298319101960) (lf 16980091061) (lf 16980091061)) (lf 1080992019110232232) (lf 918841537910636588)) (node (node (lf 319523) (lf 1130533258238197772) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 1153029266276384782) (lf 57730333745221) (lf 57730333745221)) (lf 141303419363565) (lf 100066027552796)) (node (node (lf 127554691580068) (lf 140748495478820) (lf 127554691580068) (lf 127554691580068)) (node (lf 122610110881943) (lf 90165322580004) (lf 122610110881943) (lf 122610110881943)) (lf 141304358904001) (lf 7527172394363048755240)))) (node (node (node (node (lf 1335429) (lf 9298239969427482083368) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 107762541953072) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 2056415) (lf 1153049058962374692) (lf 2056415) (lf 2056415)) (lf 3326217)) (node (node (lf 11476787339) (lf 9298239976024551850036) (lf 11476787339) (lf 11476787339)) (node (lf 7986405399) (lf 1130538760896692312) (lf 7986405399) (lf 7986405399)) (node (lf 15638241477) (lf 1044953867785797702) (lf 15638241477) (lf 15638241477)) (lf 3482023)) (node (node (lf 5838921751) (lf 1130484879457419272) (lf 5838921751) (lf 5838921751)) (node (lf 12819226783) (lf 1153040260990173192) (lf 12819226783) (lf 12819226783)) (lf 139104127639757) (lf 918844280247222307)) (node (node (lf 8412526040113556504708) (lf 747682760227078164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663115) (lf 140747420860436) (lf 1663115) (lf 1663115)) (lf 138554908754148) (lf 139648446742556))) (node (node (node (lf 4630585349) (lf 8855337969871575646252) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 17181138992) (lf 25841409253391) (lf 25841409253391)) (node (lf 630813) (lf 1153052357631524902) (lf 630813) (lf 630813)) (lf 3162407)) (node (node (lf 13758603405) (lf 963875879145603136) (lf 13758603405) (lf 13758603405)) (node (lf 434217) (lf 140754334679156) (lf 434217) (lf 434217)) (node (lf 7986798663) (lf 140753058463824) (lf 7986798663) (lf 7986798663)) (lf 918841536836894748)) (node (node (lf 172041) (lf 1062934733338279944) (lf 172041) (lf 172041)) (node (lf 97926681079912863791333380) (lf 76971183046668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 14362894422)) (node (node (lf 8486322021408760414342) (lf 747682760361295894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14899822734) (lf 738672807629848598) (lf 14899822734) (lf 14899822734)) (lf 1144050111280365750) (lf 1134993975838146590))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688745) (lf 1130538759554515012) (lf 62125695688745) (lf 62125695688745)) (node (lf 843877) (lf 1062968266563715120) (lf 843877) (lf 843877)) (lf 3408193)) (node (node (lf 11745222795) (lf 139651399532616) (lf 11745222795) (lf 11745222795)) (node (lf 1400987) (lf 7969669054559328321544) (lf 1400987) (lf 1400987)) (lf 13282160193960214593576) (lf 900827139132686376)) (node (node (lf 12819095703) (lf 85221546786828) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1153049057351761932) (lf 48933166964805) (lf 48933166964805)) (lf 9372026984762366017710) (lf 92369446043676)) (node (node (lf 2751766537) (lf 747687708499165220) (lf 2751766537) (lf 2751766537)) (node (lf 64327403610181) (lf 1153040261929697302) (lf 64327403610181) (lf 64327403610181)) (lf 210015244697662) (lf 7379508369780556333096))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (node (lf 7852171301) (lf 138005219033158) (lf 7852171301) (lf 7852171301)) (node (lf 1925315) (lf 140750642348100) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 3557007381) (lf 16107044948) (lf 3557007381) (lf 3557007381)) (node (lf 1564735) (lf 140746615554056) (lf 1564735) (lf 1564735)) (lf 16040960235) (lf 819750800632234030)) (node (node (lf 1466531) (lf 1107970729880502284) (lf 1466531) (lf 1466531)) (node (lf 48933703852041) (lf 972855590743834638) (lf 48933703852041) (lf 48933703852041)) (lf 140753663541484) (lf 109961632350236)) (node (node (lf 127554691563656) (lf 882796796832153638) (lf 127554691563656) (lf 127554691563656)) (node (lf 1108007568553951382) (lf 882795691616272420) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1157564759124345056) (lf 9298059825442386935848)))) (node (node (node (node (lf 1335431) (lf 7379508371979579588652) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 10402529328) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728667) (lf 140748628820006) (lf 1728667) (lf 1728667)) (lf 3162383)) (node (node (lf 24740957888523) (lf 109963377180726) (lf 24740957888523) (lf 24740957888523)) (node (lf 135801968320663) (lf 1071984265065775208) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906676901) (lf 140753058463814) (lf 15906676901) (lf 15906676901)) (lf 3449251)) (node (node (lf 819742003734659206) (lf 85221278351368) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702576) (lf 7969633027961332547596) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 139104396091597) (lf 1080973874818842696)) (node (node (lf 88859811120682653817520134) (lf 85222083837972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 8560172037099036901396) (lf 59928820162573) (lf 59928820162573)) (lf 138554908639412) (lf 8855211861385427648542))) (node (node (node (lf 2483200005) (lf 8855355984270085161004) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 107762542051396) (lf 131403384971431) (lf 131403384971431)) (node (lf 17114603743) (lf 1044942872669356080) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 112711552966797) (lf 1144019866924777536) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564861) (lf 5534689829625983565832) (lf 1564861) (lf 1564861)) (node (lf 16577798375) (lf 140753863868496) (lf 16577798375) (lf 16577798375)) (lf 1135014318951071772)) (node (node (lf 1261056275651919880) (lf 1098963530357309448) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1026932878649893058) (lf 7969876222341210996748) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 140203907735787) (lf 16912769148)) (node (node (lf 2751782949) (lf 1130511268676403222) (lf 2751782949) (lf 2751782949)) (node (lf 130856783528078) (lf 747680006884605974) (lf 130856783528078) (lf 130856783528078)) (lf 9372058511608756486326) (lf 9371954882630858309662))) (node (node (node (lf 1543577607) (lf 109962840309806) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446953) (lf 16844980294) (lf 62126769446953) (lf 62126769446953)) (node (lf 843811) (lf 1108015258624950320) (lf 843811) (lf 843811)) (lf 3293509)) (node (node (lf 1171597) (lf 8265105227498765598796) (lf 1171597) (lf 1171597)) (node (lf 4362575901) (lf 738665111048454152) (lf 4362575901) (lf 4362575901)) (lf 132506789388489) (lf 92369916166184)) (node (node (lf 1581215) (lf 85221546967052) (lf 1581215) (lf 1581215)) (node (lf 57729796874311) (lf 1153012773601722382) (lf 57729796874311) (lf 57729796874311)) (lf 62129856913489) (lf 7527046286976412385308)) (node (node (lf 7046832169) (lf 137999715713060) (lf 7046832169) (lf 7046832169)) (node (lf 1761367) (lf 1153052356557783062) (lf 1761367) (lf 1761367)) (lf 9445881521099734106334) (lf 7379517376979811090472))) (node (node (node (lf 1122313) (lf 112162266251316) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 138003205521488) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876069) (lf 1153040265016705092) (lf 1876069) (lf 1876069)) (lf 3195235)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309039) (lf 8560172030501967134728) (lf 4228309039) (lf 4228309039)) (lf 16040943787) (lf 819754099167117364)) (node (node (lf 88255274414891845003001860) (lf 137998239137806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502109321) (lf 1153049057485979662) (lf 119310502109321) (lf 119310502109321)) (lf 16577896691) (lf 963856087936303132)) (node (node (lf 11611234443) (lf 91269867634726) (lf 11611234443) (lf 11611234443)) (node (lf 5973401673) (lf 90165322760228) (lf 5973401673) (lf 5973401673)) (lf 1157563658807279808) (lf 9298077839840896450600)))) (node (node (node (node (lf 1597579) (lf 8855247897879028072492) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 138004279394352) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 794709) (lf 91264834388006) (lf 794709) (lf 794709)) (lf 3440927)) (node (node (lf 9887797112474035109892) (lf 8265105215404137693238) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1107986125593821334) (lf 140754334580840) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892455) (lf 140753998102598) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 963870386419851398) (lf 85221278531592) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 565315) (lf 7969660049559096819724) (lf 565315) (lf 565315)) (lf 139104127590573) (lf 112161125466188)) (node (node (lf 100616656707719) (lf 972862741596012564) (lf 100616656707719) (lf 100616656707719)) (node (lf 129756131049668) (lf 140747421040660) (lf 129756131049668) (lf 129756131049668)) (lf 69826975031351) (lf 9371729702649489375262))) (node (node (node (lf 10000343173) (lf 11543412780) (lf 10000343173) (lf 10000343173)) (node (lf 1071952929991475342) (lf 1044942876092203076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1826975) (lf 127550328717360) (lf 1826975) (lf 1826975)) (lf 3178801)) (node (node (lf 1215997189164187654) (lf 138551351017536) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 2056381) (lf 666607517010395144) (lf 2056381) (lf 2056381)) (node (lf 16577781927) (lf 9076861061328427384936) (lf 16577781927) (lf 16577781927)) (lf 1144003926154002462)) (node (node (lf 1269899) (lf 1130481581190922252) (lf 1269899) (lf 1269899)) (node (lf 1026932878448541828) (lf 140746884169740) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114734831) (lf 7084261378811794538524)) (node (node (lf 26940786663433) (lf 1130531059885998102) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513271052884082760) (lf 882787995705966614) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2056427) (lf 7527046293573482151976))) (node (node (node (lf 2617368583) (lf 123156980039726) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 138004279394374) (lf 3691421747) (lf 3691421747)) (node (lf 1990885) (lf 972885277557702724) (lf 1990885) (lf 1990885)) (lf 3227975)) (node (node (lf 1204243) (lf 9298167931624653324364) (lf 1204243) (lf 1204243)) (node (lf 12953559197) (lf 747672309632122888) (lf 12953559197) (lf 12953559197)) (lf 1080992019110461640) (lf 13087604776)) (node (node (lf 1843357) (lf 972862741059141644) (lf 1843357) (lf 1843357)) (node (lf 57729259986953) (lf 140747018207246) (lf 57729259986953) (lf 57729259986953)) (lf 62129722695729) (lf 7527082315773431414812)) (node (node (lf 128104447402149) (lf 1130531060825522212) (lf 128104447402149) (lf 128104447402149)) (node (lf 1540279456911376406) (lf 747687703466000420) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 9408965512754617893054) (lf 100066832859176))) (node (node (node (lf 11342520453) (lf 1080962874132299828) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675319574692) (lf 138004547862608) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7047258149) (lf 1153051260133146692) (lf 7047258149) (lf 7047258149)) (lf 3309929)) (node (node (lf 98966516703378) (lf 131956428636256) (lf 98966516703378) (lf 98966516703378)) (node (lf 8523341855) (lf 1044909887320539144) (lf 8523341855) (lf 8523341855)) (lf 68726792478797) (lf 900827140072210486)) (node (node (lf 99517145063557) (lf 137998239399950) (lf 99517145063557) (lf 99517145063557)) (node (lf 118760746287240) (lf 7969669061156398088212) (lf 118760746287240) (lf 118760746287240)) (lf 9224480056519836713138) (lf 1134992876326518812)) (node (node (lf 8633859947400709554314) (lf 1044926383417786406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709622509769) (lf 972867685371740196) (lf 123709622509769) (lf 123709622509769)) (lf 3219847) (lf 1080956277062533160))))))
set_option maxRecDepth 524288 in
private def p22595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3645f38b55037a08a43eb87c91ad20c24164823a865f194c5f8803509720c84272848b18060e6419786550d2a184c5f38209014202246edc0d916a935066a0862e9b7336e46024653897207841bc86529bb30a2c0cb4dd7873a0cfa682c323009234126eacdb11b4a14ca6e9c387076514ce0b385329b9f13b42844dbf88d211ac0124d7b86420a446bd8dc11b4b36943304d5d88960dfa6aac4af068934161ce833a8b9b0f54603458589560d120d8cc01036216142e642a580b20a340cb862f0d32181c152807893b7016c1a249d9889e34f22e6cbf71b0e113c2e641b18b0a06c2348c16b035d194e24784e48c8b123c6dd45b3803602e22c2c1d517cd15160b380590a6712c46aa43e5863e00bc19841b1980206c45ef8bf71ba60a966de8d8684b30f5c144811c8363361c60084b902d614cc5fb805b0642122c6de80790c12183c306869b0c9619bc32986910cc61914682828903622f9c6e58d3317e20cbc1c88dbf044e0a244ed89d907ca301c12c8d5d1815096623685750a4e148c10085c104b20a942c243e58aee15142d98327064a0f9420e4d0597ee016c6de80790c121a6c32983211b7e36f425c816b0916276c6e781b10e0a225c1ba8bf10662151460383d5170604a46828bae8a8b15dc6e685b30b5e15141f283110bb936ee1918dba9ba712cc69e4dd19b1a148a682c3e91a09373e14b8da69b9b15dc2e1858e9b9715ac6054dc9891e0cf26e3c1fd05a535266a486529b8b00bc6c54dc382ce12c414881968a67300c5fb8d870a6630026ddc04d1b7537060b384b3032d14ce6de85331b7f30246dac4af1a7914ce6da8bdf00b636f403c860f0c961a342998da68b9b36f469e4533897205ac14b83e9036216c411385cd17ce302c2ea8c0509da155425585329b6b016c6de8db500f136f6013802f17e20c8c2478dbb86ea0cf26dcc569181536de11481949abb0c842d98d5d07ae301425583469b6b183c32586630d2536ce0a180451a3536c619084af07b20d1a669c0090032334a6d7c009002a03f26d6cbff1b57302c6d4c44b08111976336865c9b4f04a45d74da58cde18d26d1c44b18153686236854e9afb35f403c4d9f88f2132a1f3c3e707c610726cecd970995366e2658d99868a365e69686789afb00ac5c180e11afa009c6cac14301f9364e11581949b23170c6c7c5251b1b11b42c74d8b863e12141e783309b13183c32586630689361e09a8bfe9b0b1754605434386420d0a2a2c5af0a8a11d26c1c3d10661360624c8d349aff0c8c669428785220a1a6bec02d00522c9a6bdc4af07ba0d1a6bcc66f0c190a860358086853f0a7c16082a09aef12342724d1f82ca347a143c167050d35d60b3828d038a065c6a184cc817b059c1148195017a35ce31986198d2a18626b8c00d0012045a6b7c00902310a1e2538063032d0a0e14382b90505047e21c83ea8237047c00a811a8b2f0ac44354593870e0eba296c59708be164a294c52d08ba14a26b6c4a5099535ae277854e9ad30c2414c4d6781c204626b2c45b08ba153a347c68f04691a0632586809ac71a6432d834482eb0594019820d02e9358607081008b6b16ec2dc85f28b6316c423385b49abf0c0c6774d5d897617542d74d5b8646127419f4d598b5e16b414b83ec9aaf05b40fb80249a7b016c69e4d55851a065a6a9c01708e91a4e259834586420d12345c32100ce0d1a314c6290d161a4a6a8c26105a5353e02680fc9a9b05ac25e84749a9719d4303462580f218946a4c69b0c11351e33e86438d2a190a6a2c1951a8719d433c4d418d3218fa69fcd2d0cc934f6190834500f2196c34c86069a770dc41ab89209a7307d411d4d3784da26aa69ac32306ee010c19e4d3386ea137a698c4b509c134be18f832e9a5b1a6432d4d2b88360e82694c28d0fad349e0b281749a4316f46904d25863e11f41b1832e9a4733ac3134d218af2107268fc26d08fe00dc0bb4d1d88fa0d9c2654d1b81c203f268cc4410626177234bc5bb087616a42ed42f985f2042c0a445c9860e17721f0c3e10c0a187a082c5b90b8e17242bb849308e903fe07f800d020917fe00385ff0bf9186e34b861a9a2f0c442ef4d15891e0cda689c49103be138a688c55909421332687c47f02e9176618685d89a1b12342704d0b84d20b4a684c2610535341e026810099f304e467c4d0581c204722efc5bb0bbd261e1918169009e0092344c6990d1126164c389850839340e67f867a9a031274027833a8caf19bc32b4cff8d36189267ec0e1009618b613d81008c07180c3164093827e024a67dc271110133e620e82bf028933de1c383a099eb12fc0d74cf382d606c2678c0e1022d33be0fa824099db1954675c6950c251a1634a868499d30b9c34ec5b90b9119b634d86528c771a7431d46058c0a19b2673c6570cde18aa2ecc5bb0bb13396329869b0cf5338e277852499c307d411e44e9896e137a273c45b0b5d0a8e273845b09d1091615182c90489337e0b6816f05a533760fa822099b705ec171821a99b30c94193841c99af098466ac1f505c60b4a669c49906791a8e31186758d3218ba2fdc5fb0cea1162347c5d10d4618f6347863c99a303840124ccf8c9a1876350861c8ce71a94310c6730c411a7e350869e999b0b8c10e4ccb88b219e434c867499930c5c663c69f0d421932662c38d0759) (ReplayFast.packedGroup 6 0x17e400346018c02001a5d7c5c30926363a2c2c0610b092e0e0338dc082eb120c0ba469380ce1a4a5aac1d11a3d17262dd85c88d2f0c8c68a45dd8972344a073c13d01cd15fe2de857e83ff05b40ff45d78b76175a2edc5bb0bb5172e2dd85dc835b05ac0d641ab82d606aa0a2c1390289063e0b4818e831b05a40c6418982d206220c5c16903150ce61918338867f0c8c19f44f98b7e13e22e3c5b90b8d17162dc85c4879b0c9c1e644778b72172a19dc32306750cde191833688bf01cc67a4341887a117a19ec30d0d2d0cbe2dd8d18854b0c8c680422585920b0c14d4031854a2fdc01880611bb5087e25283211b3a0d020d8c3671b05065e135814101fd047610f82bb044900c619e8bff065e0a9408e803117ce07040d88baf00d62fdc252833d17fe0d6c6a28c05007e03840cb86990cf2132c2668d9f1a3a2d5460584770aa2300c5f88c070b8613bc19185250202361460441b1867a06c231bc4951a0918be1848cd6867b2f9c6db811d032200c45fb84a5054a18bc1a5835117e20c8c0218d871806125419e411d823a0d2c0188bf706b636b208ecbdf0c6e0a945c1806d17ee18bc5ff812d175e038408e86610cde19fc5f380e1054a00fc01884a503ae34745aa8d6d099a367c5f88c0708ee15446018323181636446d98d0718130b8c6ab821a8c5f18bc5f3465b84d6040231bcbe702662ffc317cdb70062075c6d1803117ee12941908d6d0cf21a6432d834707ae100a22cc64b0c6d09660eb8458832f059c190862f0cb6065c12c8346823b0a94036803106b6129419083471b620f5c60482970239361e0188bdf038a0a94261855f03ce131c6e58679175e1a643178d869b6f0a94018847708fa36da6a2c1c102ce34441158d449baf0e1c1d14dcd8872164a6e5c04306ee0a826e4c4ef1989360e01c8d1d19ca360a67ac16b052e33d26cbcd9709912b5e20983ee854b00c456b81db054936e61c383ac854b2b5c01882a506be2fda6c1c31f08fa360a593c321164d369e071841c86630c7c1984d9382ce065a6c3c167094e37626c2c0491b0935f617382d2854b0a945fb4cfb894a3622152cad700b60a9467d864b0c1e35f26c2c323006212946b68d9f08ee375c6014d178926373267dc66300623006252834496ab11ec6b64b2787b60d1a346c1671b251a062538d868cef11f42508559099117362528d988aeb33946b644eb8c1e1a04264445f8a9a345a22cc55f099100c65fb85cd1b922b5c0368bdf096601ac5d78053064230045f381bd1bc618dc325866308b22ffc01884b7164d11662e6806b025a2eba018c5cd1b922b5c0358baf17ce30040188bf10c8a377a018c5cd1b922b5c0368bdf00d62ebc5fb84b300a60c840de8de30c6e192c3318b270b9a014c5fb8dc915ae01ac5d7806d17be06f46f186370c961a34331806916aa08a42598c010062122c6018459180a361422f832119f616b222cc4ed0aaa14d2018c5cd1b922b5c0298bf700d62ebc0368bdf037a378c31b864b0d1a18c434d867700d22d5411484b302ce005c00c832100620d2c60084df09d615d42bb8c07090a116460585690ad6369a275c55108ea13ac29a8db89b931734004801917ee00c41a58c0106a637245f846838d361a0a6a0c38708390ed60f0808687630ec420683b48c2f1a6430b46a1841212041cc8dce8ca7350412d45cd97ee194c2e68bdf17fe30045f381bd0966019c19086a1096e30241ec85330c6e192c33183488d4317345ef8bff00620d7456b834f17e23004247834b17ce06f4259806702ce137c6e58b550452065431786990c7e1a826e5c03117fe0d7406c8ad69b7b00fc0434dbb8a6a18dc325868c9b57053408c4cfb87ae0d22593cc0907ba0d22350c5511802372c12d8c0304122c9a329c031069636aa2e6c6530b9a2ffa329c03118020d741a78ad70ca62fc22e6c031069630046dd86a1091e12345f88c0706a62b5c0f082a1007e2e0c14185cd19f536ee5d78c0100620d2c0948ad703c23782350cc01097200c41a584e503c22b5c1a98bf1025e36ec5c146478d42191c15a42a5975e04a456b403180620a946004b2781b62c9a6dbcd3517e1369e60284ed1805361e0b381bf1b6d184e21a844c8c1b15dc2d645cd891e12342e68bf0854b0a940358baf036201b4035837b00f62f7c5d7828b0c250a965fb8ad7054a361a2fec3db0bf90a9602980091b4e01cc5ef812f170612cc0e181671b7a01e4152860d181219bc1f486351b82346c201828902aa046a6f3c48b09de15942934de5889e0d122fec321038612cc2fe8de3851637026f0c087007e377e0928b829bab019c6ea432f82662e0a0d8c12d17fd06be16e821a806306c456b8031180102f6191833c80632fdc05e832f06f62ffc0968baf01b62c9c06c8be716aa00c4044806102d612e40d781ad052e089c60486191b610cbe043803f007a2e0c5938125175e03645f38b55065e00c65ef81bd00610cbe25c832f08ee139205ec1e117be02f45f345fd9b4a0d1a05ec1b3017a2ebc06d85fd164d02f6259806706420a2c6e0863701b603643258b2716aa198c04480bd021a0d1a30cc0bf0c32197a6eec4b709c11f5e209840d07d517f66ed80318966019c0b38321045202240ca80bd0c6218dc0a3869b0c9617f4331834707ae359c08c8b8301be00c4003461397be)) (q (ReplayFast.packedGroup 6 0x31f46c0864519862eac13880369b2f131c6168c57037a00ec70d81771a4e2eac13582051b2e2d4232dcd05197e315c2638c2d037a087c64c806701b22de46ba863119fe385463e8e191822386c01d8bab02ee00fc070865a9c3700e413681769c330dec02081e3054138566828cbf18ae131c61681bd043e36043228dcb19862eac0f18271182200de01b81769c23018c1458d929a0b341464c4d7798fa36046614d059c4e087c6bb8c7d1b02330c23d84c7185a129c62b81bd1a0a132a6bbc4c7185a019c2538c57037a11f41a88d9a898f087c62b8d77197e075c2638377193231f423e8e18898f386c0ee8c11098e087c1378cc31b0231f462b8d77197e075c7078cb306c6133433d866d180e3852263cd77197e386c0ee8c1108fe131c7088baa898f386c0ee8c1118ae35dc65f81d708fe2d5467f867b1966158c26384a51931386e70f806d1b7a2eac70d827104da330c60880411c47126c0c64e1b80da315c6bb8cbf03ae021c021804118fa38946084d779c3e01b410f8c57154e2a941bd81e11c3612e46de8c111aee2eac0e48cc304e61f5270fc21f1c46387c65f837b03c212e46bb4e1f843e388c6c08c7d04d601b462b81d708fa3894608804103ba387a712c47d18ae00ec0bb8cff1c1e19ec26683631965388e1358cc31c46304414184871c2332640368c1118ae072471281e1197e3844713c357196538462528d6d0cf619e467f8d2d1c21380e701867a9c4b087c6de837b1932386465f4e23998601b462b8aa7154a01040ee8e1b197e075c23d8e1f9932021c70cc4a5043e0d2c1bb8d6d196631f433c85751a5a2d4406a8b7900c20d126a3c25b1a8e13326efc041010d36161718cdc9a0b19e433a8d011bbd087e10f8c11197a326470c8cbf06b6036c68281b303ba30b46ef8bff97fe315a682cd05043e30440208b511b0a06341718e1e9b0b32f464c8e19197e0d6c2528d85043e3044020849d093631f466180351b1619446968b2705422f4a70fcd0519ba32f464c8e19197e0d6c6c2821f1822010462b8e21185a387c6ef4e2180da021a70fc1c104521f2270ccc99197a38641aa8cb29c33377c659821f1822078c02084911b0a326406d8e189c37078c020806d1c1938660308c5716a2022430c8cc1096a138c2a88df3017a31f2682cd851932087c6088041197a315c06c80db16f232cc5a8806106aa341465f81e31c2f12440c54d05894a158c1a28df30cbe31f43088d050549361664c8d85010a01f41a5821f1822010462b8aa7154a0df47068c2d037a2ffc6efc0d916f136161a58c5706f232fc6598563094a03645bc8061068a192433f8dde99db33fc33d84c8843f03646598c571c2e2f4c0e48b7919da32f46c28c9906aa2ffc6168e1906f2087a70ccc57039201ac021808703c2087e1fa8cbf08fe087a6c2cd8500c232626c2ce191b0a386c65f4d85997a315c1b685631b0a0f0a70ec67f0999386e0218c029c33315c1a583791932335c65f4e17825a32f2676cc7d0076122465e8c5701b2036c5bc8cb316a20d841028395011233b270ac0db16a1384e01d84891c2609b432c860302ed384e1e883309c2305dc00083449ab312d46ac4e0f8ac632ca706c4b90922382e34881ad031a18bc0c54e0985860882703c49d0315381621c8dd29c0733fc0bb4d15894e3452700c4a7038e06526ffc4b300ce08ac5f84dfd8a3615b22bac47d0aea301a679c239097a33ca6fdc23917dd346668c8c069bf309ac07f4b2780ca2c9a0a3c14702c537de1c885229beb0c0418e4df3806a0e5468ec3bf0cce19943368d2d1a3937c624a8def873a0cfa30cc0610b0a08b430c4ded84c209f26f5c4bf0359363e6c783449bd3104420d83ae9bcb129423e8d9a9bc711942914de189ee023604681fe9bbf075c2664ddb87220cfa6ecc481011200d41048ced814233b46974dc18886058a6dbc4b5091615942704db1872634926d6c4cf077d368e1c3839e9b3f0c341694d9d892a0cfa68acd010ac634526cbc14301fd36461a285571b2d363e69f83be9b0f11ec2654c07806a301a6c2c6110cfa13326c1c485066135ee6c98da5068d35d611481949ae7010c247833a97ef02241148bf69ab70a2c6054d598ad2137a6a2c4b70c19350e2278d2e899f184432a44cd899e113c2664d33892a375a4ebc9d513ae1072122c3090489347e1ca8d2e9a3b37946974d1999ca33d268acd4319e9344e67a847d007219ec33683309a1f18740a44d0587220efa680c05f0452129c0ca4cf588fa132266bc4a50ac60d1469f83c298171a4c604cda51705301e1ca8d2490c30aa44304bff80c22ffa5f8cbf10d25301624a833a8817102c20983ae9807123c05e4bff8d2612cc1148bf097ef02fc6b9819497e3198c22c819497bb2f745f581bd17c12f760e281d717b92fbe25e81ac97cf2f9c5fc834d17e52f9e1b0835517dd2f7e21a85928d4312fc6ac469b894e35d212cc47904b11a662538d448bfb019c2fe4695809e356a340c0550d0119be2aa86a08cd3019c6bd466182ca343a325c48f1a6505e60b2817882e705940b9417782ca05da196c31f06590cce18f8332868f0c841a3419582ce06520c9c16703250d2619083488c03192c300460f8c96183a324c66f0cc1185633786148c231a5433445f98d361842003c699000d0ad632482b4800f) (q (ReplayFast.packedGroup 6 0x62a661c5ed0d3932fe2338da0997b0bb434e4cb38a8203341d94c99871e030c0494bb585d610dc2f1830d0d3a176c2e5851117692b7e1758ade985b02a46164c7d8972137a62bc5310ba130b60528024982305ec0f24bff84c20a025fbc49501792f4e2cc8107053d06ae25e81aa976b12ec0824adf8bd22b7a5d5c17b16a22de62e1821c96a305ec13f4b1380e2009256fc5190d392b2e28d80b104412b1617f85cf0ce6052a553c2c904392a96161821c8c7b01346024585820e166414e42f7833208ea0c4c4910311018e17b806300ce0194562406385ee2b7c0318aca85ef015c02c805b17690ad6244865a8423072432d409f80de334201bc63d056a00dc589809f004e00b40178c1118fa124405e409f813e326401b8b1319660d6417b8e2900f1027e2c2809f193200dc5898cb306b20ea41d582f7056a08447148aa7154a18243038cff1a5a1a4c1a28c2d089e05ac03881df18ae304432d802d02ee2d44136808b1756011466c841d01c6009231ec2b50c7a0dd4727419589660652340c5950b1e09846be463d806e2c4c63e802f056a084426d834b05ee38a404f8585154a0eac1d48c9900f234f4304844f096633fc61681df182205dc721826b198634842ca462d8c4a196a17bc0371ca22c4a15ac0371626394464c8cbf094a00dc589835f05ee009c0178c7d00562eac0148b51068a00dc5898cbf06be1294324867f056a304424e8cbf1c52361c31642f7806e2c4c65f835f094a362417b463980e233ca17bce291bb50b6623f802d0c12181c67f86750cc205dc70082d903e608d215ac037162632fc64c835f094a18e212fc02d0c4a397211ac4a700b238046c9825f05ee08d431e82b48c8f12d42b484e08c7300b431c4211806e2c4c1088bf71931084664c8037162608445d5802b0b0a027c0cb8c2d096618e67148d3c845f0f546c142118b0a084404f8197185a08bc07084b3006e2c4c02c8e29013e05346d58cf104630f5c1448d7a845f161404f8197185a2f4c7148d5a8423027c0378d76832f01c46fd409f9afe08bc108803716262de402a819718fa00bc03c86090bf238dc0a0814316a2022404f8395196508be108803716262de402a819718fa00bc03c860919fe38dc117804b182212246fc8176845f00dc5898e370252346c5e94211832e31f401b8e2b1625065e71b8d8f185a00dc5898b7900aa065c6bf8e3f197a191465f8bff182200b470a847f005a129c02a86090c0e33fc33a866102ee1a047008d9304be0b6411782310c8e18e41084bff9b1e30b471b804d1afe2de424e80bd19320d2c5ff4d7f9b1e30b401b81c3162518b66c88cc2832f365c65f8e37009a18b46bf8cc308f6363c61680371626071c5bc80890052015405e8339093a0e4460881970c1238567248078832f00dc58980290bf233fc04f819702ed18b66c78c2d006e2c4c6cb8cbf094e2de40e3834b1ca6181c33a80551b2635e433f8d8f185a129c01b8b13038e38dc026828b17a6132c070847f08f630443168cc29b2f00dc58980291c6e01346c78c2d0c8a32f464c84b306ba34f40dc8e151821363e01b8b131c4a00dc5898c5703aa365c608802d1b1e32fc5bc80551c66182467f8135025e32f45d5864518fa36cc244865b16a1365e01b8b131b1e32fc5538aa503be35dc6cb804b1c69383e025849b04f606326c7cc99006e2c4c62b81d916f2387c63e8e0f1b1d387e252803716260d7c62b81d91c3d363e01b8b1300aa13ac60884a506be1a541c88d8f1965397623f865a9cb715040d64e598c86096a275c4a506be00b423f84ea9caf07fc1694d779aee2f4a72ac46d08ba1652676c47f09421564676865a9ca700a402a80789ca3016c64c4e4f9c7e32f2726c49d009e02f2660c67f1af201e2275c4eb00f116162c28cbf006e2c4c6608e4986e232ca706c3911a5d376e01b8079162533066608c989b2309ec19f80b1031d33066608585197e128471480371626016c1a28d3d0cbe009c016802f0c22304463e849d1966155c6ed83be9a0b12846c84585993234146608c9918ae38a42c28dff185916167248c7d198232642558037162616147148aa7154a01c47068c11005a34f2706c04f1c19392e0268d7e9c93330464c84ab006e2c4c7148e1f805e34f2706c1df1c191a36256868c8b0b2de401b8b130b0a00bc0158c7d1756191470f4585806e2c4c66080551c5238cc3038d2d193234142c24e4384de390a723c48d09bd38ce01b8b1300f2326401b8b1306ba0d4c7194e45891234ba721c48702ed39061a983449c7f00dc09a8b129a3f122468f4e3d895600a469e4e3b871213e271cc261053938de5d58037025e2c4a71ac12f175538ce0978c7d197a19145d54e318092300a717cd4b032938b62558d3c9c570d946594e29806e2c4c0ea8c569c4f19241a24e2582522f4a70fc135197938560d9803716262a9c5528d7717a6365c0e18c2c9b2f01cc7064d77806e04a45894d05806e2c4c5fbc3591965131e2b183570991087e02f8bf6806f131c61680370966326201bc21f006d196e01982051a4d087e10f865b1822121c2448d768cb7341465f8c57098e30b40de821f03c638645e9829f05161f7a01bcd05197e315c2638c2d037a196c5e9829f051638443188cff006e30440f187de806f341465f8c57098e30b40de821f1b2e) (ReplayFast.packedGroup 6 0x12c325498b83960ad431586571316347c53e498b86ca29f24b9c043009a24bc325c12f1349026619d82bd059e088404c898b12e60204021803f08360e94325820914760e6441588331506267c1b0899a950704e452cc0f10ead28ee021820914762a4c41583fb106525ce4c582bd059e088419d8d63013225cc325498f811202824b9c92704120af4167822108360e8c4918561072e20dc4c7897306522a0c1c2497382721d5c48d804d12e624324c7c82b06aa247a4c5c2bd059e088419d8d630132192c10480270836262c1d189230ac20e5c41b898f1c7e246c52c882b123e0d5c4958a838ad224ea52cc48306ea24ac48f81cd094a131c6818174931f08241cb85610902263c1a580ea931f20ac1a6891e9317192c20d8043074a262c021803f13260824549865a9317106c02183a5007e0104104839914a2262c4cd8561106e01fc3df81b5131e12f472d4a5182721d5c4b9c0f11065196e09c8757007e010415e82cb04fa387a325c41b120e010c02083a514062a4c41c40eb9b5a34ba04cc09912ae026419d81d501d60d644ad40eb804e016c03c86090cda33fc3258949090603aa325c027027a04fc4c3895309022a4c69740eb9406349c4a4409981d62944075841b0746026419d82bd059e088452a820900ee196c415864b0701196e1b88a5c8c97013409c87571066191e078899681d7106c1d1809904120cec15e82cf044204e40758757085620ca075c05b072e2a4c53c804f0abe07642758030813308246b1833b004e0af41678221083604e4165864702e2059424181cb0cb6188c4b983a30c960c8402d862d06a60d6451b8a83009a0a144cd82730ea6206404c80eb000d192e4b984b5004e2964325856914e129660e584830cb6189c67582090c5a00140508a51872e2952325c2bd04120b3c1108a510836192c1d28a33073220e2528ca6902e20af41658a5906d228cc0268285132e09cc1e9881a92e7072c241865b0c4e33ac104802712e60284002862d069612346ac8a8906b229c24b9c1cb0906009c1cb8a9312e60d2c316805b14a925ce1c886968c8f082419d82bd059e088420d813d027e25cc3238a51130e012c1d28839073237ea528c07703c9279e6a480788c8f25cc10480771ac60af416782210c8e29844f385690f86158401846479ac60af41678221083604f409f898709220e9410481d50c8d25ce1048d6306760af41678221083604f409f81d51c4a25cc4c38491074a191e3df8647073229424b9c19712e5389619d81df03aa38943058611006227542b0839706b20efa4b9c9730112075410480271c4a18242fc80a1073238aa6ecc3991bb11a1e34386571a5d38fe71f804f0086244271fc91b0082274a71bc12f132d38ae4e9804d025e262a712c0270836104420b8e2500f2016c4eb4e25825e262c02689d306a6275270fc0ef1031385625c81ac9bf704bc4c94d63883610441d64a03940638544b24a03840a08244f04985930a08b41148a06930b106c208841712ea08ac4c2433b857a0b3c110841b067628844a78a030746274410686e5072e285a501c94f14420af41678221083604f409f8169130e1b9c01283a5141e06cc1cc8481006a284c50187111a5e021432c89170c1e3892501c35106a628740f189168dcf04f409f86e68677280c15e82cf0442387c20d83a3067606cc6b1894b036a07044a48e1712c1358e09e813f04121b945498397130e27dc0da8030867704f409f8dfb04121b9454983970646261c4fb8a55004a00c4259806708c605d419d86230696358a6fdc13d027e256c2b08e2b1292081c3728a9306460094239846308d611c436086eb067602146fd4e2b92ae256c09e813f02d2261c012895315260d3436a87270e2238a604284dd0701389e6a580788dcf062c0b4846100491b9609e813f0dca1b9c0124a9395260e5c1c989529527256c1cc8a3694c329840da81cb122529864e781bf1221280e15e82cf0442387c09e813f14062a4c012816913c206d47138a4314c212cc4b2816913c20814360803308c638a419d834b1a7a02144974e2988360e8a713c2bd059e08840b489e112ca081420d8329074a38a43724a93857a0b3c1108e1f12ca106c19183a514862a4c71589e09527280c53084b30646290c01a8461031606cc7138a9303c624bc719c3531a79389e0d98a0314c2019c259832314860d4423e8e27096619fc2638a7c9c3f106c09e813f02d600941918461074a387c4b28a4314c200d471989e1031606cc0ee81df125e2a4c1b58e35894a34f2719c323148638ae10286e71c530e5453e4e2580b601e270fc41b06460e9470f841b06460e9410386e71c4a254c1c9895a92bf04d44af4e258646389270fc4610646387c10486e71c4b0e641cb8a369c3f04f409c894903160774483812f01fa250270ac207129137ee26e81e902d200940c184749bf3143428a84749bb716fc27a841c9b5705b40b5823a848709ec1214da186460c941cf4d978a26142c23a4d938b16163423a4d9188ce116c2ca4d8f828a392c1d343b78d3e187417f8d21029614bc05d83b695af10e456b83b6860b0c1418985f49b1331a45828353190d360e06383b09aff0bb42e342438936063a11fc243058608fa6bec517073d35ee248818e9aef0f240734d5b8a62348617f85d099e70e3c0494cd1892e)))) (q (q (ReplayFast.packedGroup 6 0xd5c48f42038406040a12fc25f06d60dc451b425f92460d8c48d420386e20d7c52a41038106080c0ec810312b6158c1a341038106080c0ec8103098604f409f802904be261c1e883810ac629d452a8a89094a016c22580790c0e34b409083d7080d097e0418203074a0764261841b0822105c4eb825f19da016402a8a6513e625ec0f7819689d728cc11a89d287a300a40ec84c3083604f409f898707420e041e884cb9c6a28ca1e8c02909962954252805b07a1132e0b4813d027204fc1ca8d190e221f9c3b684a5004a05fc025886d01de265a1a3c13d027e255c1a384a500b6261c4a9802f07a3330467a43a58052262a1a3c94912ae08d602d84ea840708d449984a101061564101891b120e248c0eb8d188677022430c4235813224ec2b382031236241c26180830836248c1d08563072a0e04460420b839a3972101c90701060264167813d057a04fc4c3821b122208140e68ced126613bc10185671275080e24a8323027a04fc29389230ac620bc37581b1866a0092081c083027a04fc0818135120e246c4c38911039a397467f867b027e04f44c38911039a080a081c1030105048602d8346820711f409e813903ae048426581b10cf619b467f8135120e243401a82b51b16244449b804b04f6040a101c4cd0ac6248a090c4a5026a247a05ec4ef1a99026e5368a711a2e29a2041c083074a026c50e8083017a080c0b4816b13a227ac23f81d1094e132c33c81211425080e04d8a1d010602f410183f1027a04fc012832306fa0c8c507809b143a020c05e894f0836285c1d083950e21080e0218041007e283c4e8899103a2384a05ec36d142d020e04d8a1d017a020c0ed89170082080a041c09b143a02f4041820b122e0dc450b420b8086283c1b18a168107026c50e80bd0666009c4a7841b0272082c0218041007e283c4e88991142e0e8460383950cb2180c0bb80ef0e96020c3b6420b8136287405e8027129e245c105823500f10cce23e847f141e013c4e842d9830a086a11ac60919fe19b411a8a0f180e285a11ac04f009a27445aa89908417016c509420383a2274205ec0bd143506ee09e813901f902f604d8a1d129e0264167813d057a04fc199802502d205ac2318471043627444f5803308fe129c0dd833b05b202f4264867b0cf219fc67f86751af2349c0bb820b040634d448b8a131c7a394c11a40bd88c602f216cc0990136287409f813d066600942318471057a0b3c0b4821b02d627ac25389d103760cec16c80bd869602f216cca17143a155c0b489d102d627ac0dd894f00660f4448b805900f2037405d82d887a328740b489d102d627ac0dd837703ce1b3219dca17129e106c50783a106c634642a885268667285c4a7841b0646283c1d083950e5105e660386550c220e541b183be8137253c04c841b027a04fc199809b004a0c8c5078a1707420e540bc894f0646283c1ca8a2f143604e4357844b084a1c920bcc323141e11bc2458a2f0ad6148c2e18a29079e1c8204dc09b14360af41678169043611c419980990916106c19d83a102f2149a19dc3750179026e4a7816913a200cc15e82cf043611c419980990916026c0d9833b069613742938d2b06f2284c48b805b0242181c03c433b82d20af4167821b08e2122c0bc8527017a34aa04dca1301360d5450b409b8676245c4a7816913a205ac4f582bd059e086c0db841b02721b0435386cd01360de41d086d2824305ac4f58067096605a44e8813d027619d46968b27068e26cc1eb8121051206dc5c1433b929e05a44e8803302d627ac19983d1013206e402c833b069601e43038d2d0d26284a1e8c13d027e36fa199c333036602641e8848b02f213821e8c41b082212d41d643a5826a245a199c3a50666245c09a8a1a86670ccc50783a5143600fc4c883d1129e285c695839500fe1fc21d2c333141e009c4a783a5093e284c719891706f6285c6958395069a01fc3f343a58666283c04c894f059e0af41d2803f0096245c10d875712e628923abc48b0836159427783a10a4d0e961998a0f004e0264245894f027226441d2856509de1d5c1a5837b1426285c695891700a2016c1ca852700f206140be86090fa21d2c33680f506590e961998a0f129e28941d28041122e25ce50b83651c7a284a1d2c3330132122c028837b09be05e404c43338132122c0278043009a274448b81cf06660dd41d2817909bd1d5e245856509bd0e964c889170276127c25c89eb1426016409189b3074a0f5c6b882891706196e31a864906910e9609e813b02310cee24584e302f315ac5174099867602640bc8a0f009e010c4e88917039e0e92325c4b909c90e9619d80991442253c0bc8a0f0666013c4e8820d0086245c01381750c4e18ac6758d79074a287450b839706e202840028078874b0dd420d83a30d2d0cce026899100860e9448b41798132253c510833b02f2083419989d0874b04c450d417981320cec0bc83338082012c48b812f132105e620d8329074a02644a78a210732120419d8027057a0b3c1108179122e27441cc8481039e05d431586571a5e0d9450b417993a204e43ab8027007e2644077813902f218ac32b8a590665026604c833b0c9624bc02082bd059e08844b98a4312ca280c01f89a514fa106c1d283950cb5262e0ec8e348c97026419d89731486009c4b2898b13c2) (q (ReplayFast.packedGroup 6 0x8ac69e8a129057020c037872982522712334c08300a628744b089ff152e00a439441bb810637a4038876d0376287452e896113fe0a1e014820283771db4041805300121d5414386351af201e4014802b03762502143c7551bd220ac3b68907013213bc041806f00e2014c00b8019057a0a1c2528d3d068a1b34014865f092a253c4ad86690c22158c25d882d020a37dc1df42878eaa37a44838099010601bc03889f313720a1c53684bb105a29c2483c0c5010519a64b08945129625bc1af86689057020c6f4806f10561d5e01487569057020c6f480710132159c5388907143a20ac10189fe9217104416282cb082e15fc2e185da920f12941af87551a7921b623e8d2e905b13bc2ea85670a9d1db63b6835f10570d6453c476d94ba0dc452a4755813206cc3aa870f01da18643b681d5025226ca3b6c0ed03661d543878619010601cc3b646d38da627aa3b6c1c303aa27aa387c0470e1d1d560768755122e07244884755839e07544e841b994c227ac4e881b9122d1c966c982808e2312e4270470f892e08640c546e5857a14a429384930b8d191e06d80828c4b00fc07e45ff891200ec3128d268133106c20883af0132035c4b240998dca24bc2ff8983012a026403786468dcb17fc4c180950dc91b9e05d83ae8dcb01a404c46e3899e34ba262c4c519ca301a361c35719ad194e1ac8e3c8c8f04a44e04619810617fc063890a8c1f08ac329868c8bff02ec6f445fd8916138a1e8c35d0bf90ad601d848907a20ad2292c4a7043d0f4e3de832b0f810f466738d2e868f082c72c8626820704f409f832300860092041c08301db106c208809781b20eba041c0971246295402d83d30106256c08185ff083610441d683af01da080c4fb819707a206cc392803081db020c08185ff01320d2c04d40978132020c08185ff0916106c167813d057a104409f8097072203b41e983ad075e15946f3821b130e0d1c1e88525072a28cc10189ee8a4b255c4a582038966080a1e9c13d027e18644c386cc8407075469e40ed812e0e4404181030bfe026420d82cf027a0af4208813f120e0e5448d8987043603b204bc0990106040c2ff848b083604f4208813f012e241c48f82031222261c1d0891b006a0d346b184ef0aca148c1d7893b0b8624dc2428d2f0ca234b4349891307a3077c0cb432d819a0372101c2bd059e05c410d80970106026408185ff027a04e4101890d1ac6379c6a78d2a8407106c20883ad057a0b3c0b8821b120e020c1028099020617fc245813d027e13bc2b284b51bce149469587110646080c1ba8335124e009437483d31276170c49b420383ca138a04dc48b0405025e04c8083020617fc245809706960d6404d8a6504071594101409b8836104429783ac812f020c08185ff012e255c0ea805b027a04fc04d8949130e1b344a981b180f2182433689d91a5d026e02d80990916020c16782bd02e200b410d80790c12181c305866d1a5a1844722895308a625a42b28de70e221a4c4a540978106040c2ff809908360b3c15e8029013605c40e583d10436025c1d08a331bce38f45234097812e020c04d81cb057a0b3c0b8821b0362183c372804d14a20cb44cb460f86460af416781710436020c04c81030bfe122c09e813f0c1e00940b584710dc61374292832d039600a44f98a7100b2170c316848714d1183e15e82cf02e2086c0418139009a0cd43aa882d0c8e0cb60e5802900b61c920d8c13d027e1b043df86c30f7a06c4695409b8106040c2ff809908360b3c15e8411082e026c10d89d703aa016c014848b1c7a01e44f186070aca379c696876c8137025c01480830132040c2ff841b027a04fc4c383a1065a28cc30781b303be27cc02c80790c12181c33686751a5e14cc242809a8c1f04fc09e8169027207543df874b0daa00940258185132e03bc3e8432d8052020c02d86e70cc6183c19646e780b604fc09e89870052020c08185ff03aa01e4304866d0e1e077c373470f81ba106c2088693068a113c1d68d2f032e27ba373c693068a350c4f744538ab60efa04bc70f0c0e34b433a86090106081410080290132040c2ff848b03aa1b9c04b8e3d08a6278c2b28de70edb34ac3888693139d1c4619184b5027a04fc0b58025066a137a229c201083604f4208813f130e0e84076cde70759025e33682050402106c09e8139027e27544c383a11466379c18f8d2f14ca114c242868d14d227cc1d281df132e1d2c04b80ec8dcf020c08186e70bfd1c3e04182050402040c2ff870f0dcf016c02c89f313aa077c373804b1c6d1c3e0418029065917fe20d813d027204fc4b0892b14f2297401483590642016c4b9882b040a27740b4898707420e0451f876d0e1e1c4404b8025009626840768609065b075403c40ed8cda17fc076832c905725844958a7914ba25cc1ac841b027a04e409f893313ba05a44c383a107021db44158711004a012c0c289a101de21b2499c05b06b200a4499497380b60d64014813d027e0e5451f898713ba24ce0e5872593b218b21e8c3650e4a0f42417c1df09c11d5e09489448e5301e46a5868c8e4b339c68f46eb825e2682369c94b140e27cc19d89748d9b00a401789528d4f348c0504619805a00a44a443d183960ad21d2c04b04850d1e1a5834706a6080c52e4347869628fc101c4b509bd040e08182031246) (ReplayFast.packedGroup 6 0x5a40b7827e8b0b0bfc30e869f0b09289613e849b050128862cc83ee92470984491494b84fe125c4a54a1d84fe0a040258a1b81c603f250bc51708ed284e00d80fc8227044c4f0438d83a23052048c41901220e3472b4a0f95a6074457149f78a8627da304c2c904ee0872220c2e3023a09ec0a2432f8b7218241978441097626124c9c9931175281e552831c934b0b8c0c289a494070aac45349ff897a153a4fdc43d0b96176c2a185a093ef15246c949758b32041c4ba49f38a5e34824f7c4b903dd25264a4847492e70bfc4b98d2093d70d4457d49e395ca2bbc0e08b1093c3098414c49dd93ae075c49649d98ad20ec24e2c2e31389275e48c81db143d2756035811693a727b40e1891893a310e41d649cf8592086a4a0c439128127160c3848d04fd270607e827c937312dc2d749b3829a024a4d7cbcf02522c3a4d2c03d043526864d0814a8bab061c2ea49a18ce6348205bc0b71315267e1fd88ec933702dc6eb43ed88160fb23eec2b105521f724cbc5a90bbd264e158880a8ba714bc2e9498b82f604724a0c94107d9261e66c8d92930b3364082498389f6170c107817104fd25ee28b869c81170b04164808a92eb173c4b9c673029116162e78585029125be0b7894492d316fc0fc82d292cb02dc0a24961827a098c66a495f8b1e0a024adc0f701f200924abc2a9114d09d617182c904ea086a4a9c3cd0839227e16482bb04fd1e8e44f810d0f45253e132857e929709fc140804b031520d6281883492930e3427c494584c600922d0c5a70b41250620983ac926f0e241c581fe92670994169492f85a6337c0fc847492570c941d6457d8afa11d2047c08f03fd249e0c2811c8b43168423a492386160b4a2ffc17b0bfe09f248fc18103dd246e29c853d08e918b60bd81ee8397072c3164917869a1732489c34d1be5090e1ab82428aeb0d5c2ba44c7894a131a488c3631a3124361b18d1492170d446f2490785fa315a322c3870c8920b602d8e4090570b8c5a8423583a608d202fc05f1ae91db621a8dd2832b019c0ca475786d23712117c039045d1d560358d668e53070468046eb89320cca372c04f1c0d1b4e1708cc28d9b0de46b945cf85fe173a334c1991ad1198621b830d0bb5191669983a08117098c04543e187c2052230cc10d0291182e1c3852107450bde18482f68c13110418985da8bff0b2415c817b0439022e11e824101162c4a2eac2e3154e09fa265c2e302f62a9c5a843db809a2fda1cec39b08390cce026833e836304f409f81b08663124c6e8424380ce3412076c66d10d9009e07680270bfe1862101c009007a020a068c0670485026e06d81e4813300ec2448d26804f026401380d10696026a068c5ff0eaa0cc4101808314aa0ccc029801700320264013848b12ae00a403c86070cea37a403889f30d1a29942778565096a148c068847486670e44041805304060cc401387550132255c01480790c0e182c33a8611073a12d46f4807100de27cc4dc8a710666370c536439d88a62992101c027040600a401585ff0d9a2504322895e840717fc101425f8032354a101c099004e122c0418019002e097c2778565096a11d410180d181a213bc15e890b0baa0412101c0830132009c265825f1bd201bc038848b09de159402d875500f2181c69683310a46016c10183431a5626bc1ed837513f5097e02d875500f2181c33a80830662097c1ce80731a7a12ac39444cb804e026404dc09b1ac50e7636989850329097e04180710406097a068c41b082203442a74331804e1d5404c8a13066218243308a250bfe020c1ce84ca8cc302643048a1306621d54716460980521d5c4a745ff88361044275c0d7075d132e6da8a2a873b12d451783338836104441680d181a20eba198c359142d09ce066823a84bf38b4503424389662fc20ddc4891c35009e03b80990376009c1a5863704be009c0dd8099069618dc51f836514f106c60b480470049009e01381bb048628fc0178755013204e409f8a5d00b609cc4ee8219008e02e41c881b084e7016c13980450dd509ce1218a3f091200bc3aa8139027e01e42ff8609040219b470680b88487026402ac495009237ba013c1bb0eaa02646b184ef066601540008027005e00b40158669094a0cc42b18273073a13ac4c982190486292c20bcd991b0d09ce09c813f04e50cc604c8139027e1db4139c0b9043236744e9405580aa20ac52a405584e61d54198860900f2016c02a80d712f50cc63aa8099083604e42088417027e19b467f84cb066234941c880b904020864330882b13ad132e6f8809886631d542654273813213bc05480ab008e0114024875504e6182403c805b1c6d09ce3aa809919fe0cc44c984eb13a6154423f81770a4e09cc2498a4a866333fc336875508fa0cc4415899713aa03cc0bb43338eaa026409c813f1426016c252875700f218246bc866d19fe19fc483890d017201240228333141e2644264822f0aa228a45d786e4921b0e441ce8a171a4a283a483c7550132080410c866113a11d5e09c813f0ead20ae3aa8e348edb0e7451b4669883604e42088417027e275c3348a328eaf009c017802d141e2744334c39d043202e20ddc755010637a403881bb0eda19a44a589f31c7a281a334c755010637a403881bb0eda19a40378757094e020c029875500f2181c33a8e011056))) (q (ReplayFast.packedGroup 6 0x4fc05681ad0ad607ac2208d1883d704fc0ae8a28835b023c09f815d079a110c2b685190be504fe047813f088617ac6a580d70357305406e413f8762035c09f856b0a1904fe0478dfd0ee902ae24685d4811f0f34221808f0ace15a42a0853d0a7202ac17385eb027e346466b81ab07520eac193816b17e22b6c20f86d68357163409c82e70b72110c06e80af067e06ac0f581ef1b26261c13b8439175e0e0446a41ab828606b456d8d16827f02ac2f58443182a02ac2f5808f0a7214f42b3844301ba335c0d540ab811e0f3422180ab027e159c06b850d9bae1dd21c7c6a107d502ae1e68443015604fe0ae85f28157023c06e80ab0ad207bc0bf891f03d60f3422185f30a8237842b382db063204fc05c85931b42104468f413f803e04fc68f40ab88860f3405585f28357058c21f8593071e0eba07cc19715b61c7a055c15d011e15a4055819715b61d42055c08f0a8203746f0831902ae0b6c2b389dd014e02ac2c98da1081e104421c82d3128a09840d5811b00e9024650980b8811f0ec406180c70196023c048844301ae058c172814501f22c9c286856b0b86144c1c18c57125610e446acb511a2a1c6a286cd490762031c06182e501ae051446a856d1a32123413d86eb06fe14340f284e4964f023c514c443079a17ca46ac46908d6256a286c0f901ee05ac3908024811f2b8c51484fb004e0ec406180c7019a17ac16d80d702ba0c6466f87750a1a33dc0478323126625146fc804d009e23541414a29876228a4589c0d71bad2b6613f8e4b04f928a62f589dd82ba1dd226bcb271626304a048c4d701220ec406180c701960f342218ae309f6009c2b585f305ce145c2e18a290812100c0b189dd0872340a26bc0910ad6110c2f584d68e3f05743a844d78812100c1c089d1070e33b2048c3cd088615b404885f31a8610242018d1909a2135c21c858b1256331423a8421083e1c7a048c3b101ae0b6c2b683b1018e033422180830632102420184d109ae10e44e8892b01210e3e1c780b88e4b075c0ea81c915b106b6173816b035606b413080190e49004e00980090171352e4ec85190ad9352628b8dd71293035c1d84091929202426a1c3870a2e0e7c6eb856d1a8638c24eec56d0b8627741414d43870e15b41ba839e975f10241c08695175e09f2699c2f30c3134ae0398d669a032fc42724ced892a1a5419f8d0119d925260b789489a3f24cc48d4949859209944a44d178842107c3f84d159a2a2bd468b8b0c9a330b9c23b42c185820adc13f4cc380b21a6a628c1691a310c9e2f98c51064e330a4eec6950701275e4ee89d695c7103c20c83ac924704ec49149dd83aa277256dcae315b5345668a8c7106a6323a68cc16d0439345e1a88afc9a2b0d7c1b58c5e9a0b125c2954b45840e08145a24d0399b2256a5e4c129179134062498d8d0a5533ce246849104fd22d6211841f116933b60268282999f333c5154ce785ae0b543ac4ce3884a108420f87708c130b8c30447218842107c3904cd7801e0044663c2e71987364c23b4ae383ae07540de8ae292a7098c4a945138a26145c19f4953859a09944a94c5785ca25bc140827f02d2256a628c1390b6a10720f5c16902d607aa5f8c16917e130a605580248ea3108c21287508eeb108c21284210ee92d461fa83fd118d24be171892e8eff108c212841f0efd0f361e68b50982b032c0b14bf182d607925f0cc8519420d7c5814baf8dd609fa2f3c495066d0f360658443079a179c0b14b8d8b7609846cf4a0f971a076c0e28a0e971b2e340db81cf141d2e365f081c315b12d5624c858e95b72d5460a81db15b52d560e181c515d90fe61fc83fd11890f361e68b518a7e0ec24a2ccdf128a0b4a593c22d045230a2589c23318a12356233845b0b1d0f3617281390bc214fc21e85bb01ae031c061892b11aa0e1c20e814501ee256c4e8847307992b4e598820d17d123562118421083e2352553caeb025e2e32091cbb915d6048c5c64aa587ea0fe4473495f944a257a3dbc2f505e61eda54bc2fb0c312a4e0d3854b047d1e8e30e861911ed09ce0cc82728217042c3d14a838806314a2beccd90afa10724b2c2e912c929e60e38c168ef303bc3bc4a759b22171a424c03f109125d61198c16920329d444440e381c6341a424c01502012116184819905fe19a44ba829a906b338c2778a788a9b153446f88490a0a24022a6c54d0a0220d22a6c54d1089177e17582d28a87125c291430f861a10f418785430bbd0cbe18985bb0276337c34e8511065d0c3e21e84750b4215242ef40d3861e034c6d54a7d82d205ac0f34a7988b6153a2b9c4dd0ae529d615688ba932f0c344cb4a718a2e375a536c1990489299610d849714c929a613382d294cb01040c6477981e61de2530c49102392976181831c8b1312342c84587844208740238e2288a316242288586841f0b541074a5988fe05da52ac2e7129611da528cd1b147d292e140804b04fd291e01f81e494070bfc0a4499f85fe052a46dc99f11911f864ab88ba8fbb280c40547b18fba224c15587e08a9b141c46d43b3870e15341d943ed89221234141410f88720fb2085c10f02161ec2521c1fb19e528fe13e8a25031528ee2df8dc6946f151c2a58474926716f44994691848208ec25e869089cf15dc273858e94670f2420e4a2f998e28ae16a83169453) (q (ReplayFast.packedGroup 6 0x26640c18a35005e36c20c1c4190d2a36cc1d1418182b6034403182d108320604191804f11aa06840d18129137604bc4cc8d1b01c233c46d98d071366315a0c0c28b01d6056c0d98417092e060c0c08a4514462a8c468867b0cda08bc09489a71ac2270a20bc28b01d6056c06881b30b7e16e450a8a6b146a158c6c3802f122219ec4ac866d1a4a0e443808a6281d7034403181df14be06cc03181df01a2056c24f88d5012e05a40758417146a16fc2de84a30942113c24b84750702299c38b856714e5113e01b8aa3099a19ec336875702522a3448f89c2882f0344145856314290a2e068806303be297a075c0eb0ac2157450f40eb946a113c017839301d5056e06880971241034604b80d105162474492806303be025c068892d08fa056c25289190366158c26389110cf619e4484866d1a5a1c7c20b84971261105e25285bf0b72300438f8001126221b410c852a8517018c2df84190b7a103c191849d1a9a0eb20adc06303be025c068892d06960a2a068c06303be025c20b80d100c6077c20b8a1f0b7e16f40ad8323093a353454c85cd0cbe184453d86950722114a2e6c15b11aa127c4ed415b80c6077c20b805b148200bc2e6806303be056a2e6c05b0c0e34b42e68d551539173602d885507ae0d0a295c3910a55105e03181b30b7e16f41af8417064612746a685cd099a155c50c8d111501155e2b18557144d105e02d81b31216105a48fc3e910a9105e20b8a4d025e04a44ca8cfd136d0a5e2de85bb097e0a5c2db441783660d7c252805b082d21562de85bb097e16b2397c56312491c0610c852a87a3181c696868707ae16c2113c5bd0b7616b42d783d7051226f20adc097036601e4068c34b07a1018e031809703d9018e0318097057e103c16382cd082a034426984b709aa0a6c113815b07d61c0418e8715912e0aa4454415b82b616ec44b88cf118e167c558415b8b7216ec2f785f102b6046a113ce4d044d08c63808a76844f24a438086ff14e503460b484910462018c04b85bf0b7a235423a80d1146a00bc113870586ca295a113c1b30b7a16ec38285ad07d2089a382c9f500b229bc713854481a321541a9891f01a20b34163829b0e2a1c1426e871a8e0b16ec382873d081e10542cf89c70e5d1c1616682c70e09271e1f58701141903460d98a2d14161c6c26e80d11bfe2aaa48fc85506a606cc2de85bb0b5a16bc1eb83e90512247c4decc090d0d21560d985bd0b7627c42598855149e16b42d783d707d20a244948b831b4a048242ac9f1058e0b342cc828d0e0b0a6c3824231937a018c04b892d10aa2354118891c90ab245448c82d1058e0b3425b84b5053624e411e8855126908c61948921122a16f42dd89c7127208c449489c987d216b2118c4b300ce06cc2de85bb0b5a08c42d749c7924224540d9828d181624841a68924937b025c26181ec8b9b0d7c02d85cc936b126c4d8c5bd0b72163a48fc13513f9089e09a8a5a81a316fc2dd854f044e0342452c3991a5d228609489be8ea30d7c1b58a3487a3393441e428b86a2393448e4063859a0b1c14c80970366103c20a81ed13720a2c24f84d3096a0fbc03189391416272453783d1151e1c04558406380c60b1c16682990ea20b44163823d142a27d45338855851a26f23a8c2d1058e08f42dd87511362282414783dd10aa229429888a08ea314cc14686350c921d444e38855045626d237fca5306a624f2145c169059a0b1c14c809703da12444dc85bf0b7a235423a81ed05160b341638299123e1bfc4ee8715127229bc1a98a4e93bb24544fa835313e1247e16682c7053213743808a0d15621c5614687048e0316e42dd844b0bdd0a2e16682c7053206cc207841507de0a2c4d889f513fa282c1ec828f0e010a2e494828b123e2722145c28b0e091bfe207841507de0b3416382990b761bfc38a871d0b3e282c14589c8925327744948a5b06a628f24eec9dd123a0d7451a49dd869e0da449049b98b7a16ec4dc49bd845621524c3c98706ae0d8c51a498794ae0d4451c40978832103c04b491f937a37544dd490d93f2019c52b48d58b7e16f40b48323093a11d2468c2591b0e2a8a253c4a5094e27d241eca5f14820d4c49646e388fa11ec52643c58726120437183c4813312cc0da805f0d4602623e3c20716511dd623e83511ad91d4603283dd06911c7e1a6839309020d140008d2e8c6701ac6de461581b62d22307c55b0c1d08460198205131e18cc30a844f0c560842319c05f131e33ac31946298c521c7a350c12d15a118a631483550d411c7e6328c9306c21a8236bc1b7182d1b0e144867517051a2e02c81bf00f11a1e259868a8cdf0e6401a86870cdd1a86637834f191918a63148c7688a300ec1e7826f08a2390a314c34d195517ce41e850711a117566518cb1079e31aa160c2db05820c7229ec03104de32da29cc2dd140d144e0ae80fc8a1b14143e344518c521142220c2551455022e1328a3701150f3617085eb12f50eae2878e3a864f107c2118802859f01843614277838224320f5c0cf148506b6167802709f60af411041ab88720eba09fc2e3175503e61a68d1c811f0f34221808f05c604fc2b3853d0a72314407c80ad02ba03741d483ab064d03e604780f9088617ac0d580b119c503e61e684430be6023c09f856901f202c43ba40f98c5a03e406e413f811e) (ReplayFast.packedGroup 6 0x25dc0cb83cf838a27b2190c0950aa22b8c011806900c60a0612182811302065c0de8a008503129423e84c48487018448942318832103c19041678b7e16e42a14095845e16fc2dc8095148212441188ae3030613ec04a8a410922018c2df82d10b7a0afc0b484b508ea00440c5822100c6065c4f88023142206fc06a891c812b008c0eb8a10804701a403180231472059c4ca8e0f0502290425286e3012a25543878a450aba132433c8d2d0486035c4bc424380c2300204ac0231422025414080630046059c4ca8e0f009601a41218201041233445224281804608bc2df85b909220a04118ca450462148a121ca4d14720b4415f8a41094a158c6c3867d0c86097418a8a5304861fac57187bd0ace0882121c37d089616d20b3c023045e16fc2dc8167148a125c2918ae30ace294a0b3c023147208bc03480630b7e16f42dc85bb02d213ec1408a41094a11e42ae84c90cf2090c36787ef0fce1fac28387bd0ada0f3c2278d4d149e059c4f843cf80d2018c2dc849b030e0f74526424380460a04034837d0486116c1e78a4f07aa089c4f843d5923e04944db43cf80460a045208479094a01a451c855d099219e411780630832103c2dc85bb02ce2b8c4f88321832e0eba121c2810046290423c84a500d228e42ae84c90cf208bc03185bf0b7a16e42dd8243149e2b8c0b389f10dbe35320b3cd2d0cea0c840b38b830d0e16742cf85fb102613fc3fc424380460a045208479147216fc2de8169079e11d425f84bb13e2090c52443cf80c61b7a140c06900c605a424882810b7e16f43678475067712d457142818922008c51c80630b7e16f40b480a30ac22842118ca5302b715a457140a3899a2032011c22f00c6028c01183930fe9008e0ad84910146008c117806900c605a44d885bf0b7a16e454287ed07aa1fd440186d90a0211d426887fe82b7028c0118039045e01a403185b902b6126c11884a505022a141ea88030fe2140468942819b62339419d423194f62a6c1c983d50fe1056e0518481004600e4117832100d2018c2df85bd0b7216ec0b4815b046229ec1c987f70daa1b443fc8d2f0fe613f423a86510aa6127c33a8a990bf6353425d8a01153a166c5c1423182b6028c117806304620e4c2ae87f284631294051802300d216f42dc8a190abe0a020adc0a30902008c01c80690b7a16e42a8815b094a1324689867b07aa19b46d8823082b715440518481004600e4117806900c616f40b48a7b07261f9c36a8d2f070219540208685031608046e7891b1531028e011822f00d216fc2de85b902b629fc24b85230aa2028c53d84a50503344c1ea82318b1e2a120adc023045e01a403189b502b61284140848507aa1fa436c84a3152a0f3c11844a380c616fc2de85b902d21c3c24b896308ea134429144a181d2018c15f8095072a05143f880f10e95056e01189b500d215d43ba815b05010f966a68ae2867712942ae8cf48503018c551870f12d908c6034806309461c3c498805b005e279c1f24023850208bc03480230676249402d802f046225742508a7b19821dd2250c063094229fc1cc87f4894312442df85b90146148a118c0631c1e2a14242822f00d205a43878a7f1432128424887ed06fe0fc42df85bd151608c4266c4d10dbe11d2250c3210b7229ec1c084a50abe1fa436587ef0fce13242c084ff19950cee0118281143208bc19d80631c1e012c03482d1057e128453d8e1701b60882250ca7f150a121425288d10cf619b425080db12b9128601a88a48677018c2df85b90e1e125c291895d14320cec540856715150cee034833b01b225fa051c56b1515008e03182811c1e08bc2df85b909420e4c1ca80a30922008c1e785230aca2b8a1e7c49100d2018c2df85bd02d22a8c51183cf08ea12e425a8a05098f37fc55043cf8d9e1b641bd83cf1519008e02580631c2e124403485bf0b7a05a4251870f126200bc7168aa1096a11d401180ad01f9128e24880690b7e16e44848967005e148c2b28e2d12d5028e1ca83930146128c26389631212016c48b8774898f018c3878931025236cc4e144a380c618cc26340a387260e5402583810946028c68d84c781b6251c032890b12c5028e1ca80631c1e012c0518461031602b406c8963127e018448544a38096018c0c6849701b6259a051c2d1083201f462b80a301b2024a250c063045e1fd2140c22f133a12842de85b90b1e267403480630b7e16f415f85b9059a05a44d5828107ba06340088041008e11d448783811286194c25a89a88943018c15f85b9059a125c24d8a25134e26ac1c987f10fee160c3e844538d1214d2227cd2d0b7e16f43678475097e1a4c4f843dd8fde1fa42c187ce851f166420782c7059a10544df83ef053a0f7414787da882f070c2a2439f941a06fc518428b84561f22034c34b00d20a2c152839f082e0d641a98a38882f24941a6891c873f01a41a5828b054a24843828a3485170d2c726822f80c610641d0870f073d077e3a8892106a22472075cd3b124a0d7c52b406981d601a40c1c40f08320eba0c0ca5f14820d3453d40eb8696018c6ef40d186ca29ea031c0eb01a2018c0ef80971242297c1b88a5681d703ac0688a5682b7339411740eb82b603440758129137604bc67e899881d7060427d80eb02b6034403181df0366297c50a88d10cf619b409489bb025e))))) (q (q (q (ReplayFast.packedGroup 6 0x32941a68c74829b0534191836b15ea2bf41a68b0286d70c8c1b5835906ca317a1b5c32318ce0d4c642433b886a24aa190c6a31c850ad6033822b1b761a3212ec0d916c100160a6832307e218a462e8367190e078c0f08031183e30ec01d848904ba322c11584ad056a15442b58c8909da00142298622856b0c8c62e8367190e0a961a5846908c2137a12ec32318ba0d9c64383f10c520d2c2308d58829b0534191825c850f036c06c8b3b04222daa140c36b13d509de06c89d884bb0974578835515e509761b0834f15f505361b4814c84870dfc121837c848f112c6374175864a10fc0ba4243810a1382117c53f0759071e2dd843719b105d606583ae82cf10ac389414d86460dbc1ae8c5c8283036c5a08031040a311207cc45b08ca149a05fc05f08aa1422051c28d0456064a04ec34b091613a204ac0f301de1d3203cc7d301e21d1a034cbf10d91018e1028033072e05d4691898e80b30e5415a403783a207246234005840e07246934003882a103c2de85bf00c601a400183230dca127446a8005006e29dc34a8a1900b229ec0eb80791a9a12fc52b8a811bfa2a1c1f5855901f101e64fc81d714ae24346ea8699150e12ec5404059845e000a01bc059000a00dc53d405980060dd47264037800a26d4542847b0986001400188d5093e12740348a571a6a24944eb805b1b35008e0eb83ce800b025c01b8921006e008c03180030dca080446a849d064601a42df85bd00b212e46a689d714c6297c50a8a670aae1c3c4ac8d111a8e00a433d867d0cfe08b42fc86431af225f412e807902520c5409a8005137629cc52d809d089605340a0816280b300dc03180030dca080446a809514be28544fa84b503aa01643078a66812b00dc011800311aa127c034806314c61c3c4ac8a1513ea00a42b180bf00b21a6c1158a6f0976299a01bc5bf00060c8c2de849d07ca000c46a8037012a2464397855b125a12d449a4095806e008c0348063012a158c2ad80a3154228240b3870f050e091a051c00311aa01a403184b5152a2804387828712c50256011800311aa127c031806914461c3c4a880290146025469e40a3896a071a01bc02300062354031803704ee028c5118a1f0e1e12d44a881c7944e274c32940a380d2000c46a803704ee008c24f8063014612d425d8a9514021c3c0df81c71a79028e05181d50485028e0118003093a018c37280690b7e16f40b481bf1bfe2a8454c80a3054a146c3f54277867624b201bc069006e09dc48c8915126a07046ff42778986000c46a84c10046018c03485bb00b60254121827700f200a4123870f098e288a13bc6070d860f42123c9511bfe25aa121c02300c62814504870f0ca6253201bc4c30046000c46a806300d212ec121805b012a00dc502870f038e01e46bc8e1c806f000c02d88d50976008c0348037048e1a6c516424780b601a4123868a806f130c0348063038e1c3c34d8036848f01a467d41c780d200a40e342438006235425d8069122a24e4033869a845f0cec46a41c792c62534661897082cf289c0df8a0881f30f64404409580ee275a011c06300061b9434a841909f602c41d14003804601dc04a822f000601a40318a3501f2297c1c0816714c61c3c4ac8a15072a07643f34167800628d407c8a5f012a008c03b8381045e01a4031839303b61f9a07cc023000628d40178095045e01a403181690922059c5318481072634bc32a868501f208041218a67038e154469842438aa6373a07cc003146a02540b38a630726008c0178069090234bc32886750922018c2df85bd02d2385c0088475096e12e4537841713e9008e04a822f000605a40118491146a03e40b38a6307262b8c0e3c5bf0b7a12d423a87270ad229ca0b3c003045e059c2b58a7281f3000c50a8095045e15442b0816714c5008e0018921012a000c51a8a5f0046298c0348063142a03e44ac81c713ea09dc06a897c838f2b8c031823081f3157423e866f1bb203e4533819712f9008e0018a35012a08bc03480630e1e059c0118959142a15441008035072a301c32a866d19d619ec4c7897d01f2065c53381d70ced03e64fa84a70382244205fc1bf00b238bc34540958006295a011c5bf0b723412001c0230006025453d81d7143102565718003012a15a454540958b7e12d420c840f0b76071a001c095004608bc03480630b7e10642de840f0b7605a457180bf092212d423a80111c2e03e400181c78a9e060e06683ae80070b4415f85510ad208840c183931462000c4c48197073e035449e41839446060c0cb8a05037e035449840f98b7e16e42b28522817f025403180bf07260e5407c8a950e1e258a07ccae3012a02fc1ca83d4817f2b8c04a8023045e01a403180bf02ce03e454a8183143e1584460838101aa0a044b140f9845e02fc0b38ae3012a01a40318183032e071c60386510caa34b43088693077e157450240bf95c6018c12180bf0e1e258c19081c7127d02fe121855115c60254011806900c60f7454a8a1f12c6000c4c08197140206fc06a892c8007120403083bf01f2199c33280030d0619b469686170e3e02fc22a82470a110f76571824307ab106420783af038f008c031819707aa071c4f681d901aa24520e3c023038e070406a891887ab25440e0894c8643106420786e684872b8c04a8023064215441218063143e) (q (ReplayFast.packedGroup 6 0xc4f48a7308fe073c016835f1ada225c1538e0280bf014c02f89b91561017e002838f00a600ec00185bf0b7a0afc166833104fe21bc43186fb051a283425c847514e6123c37f405394e6001402f816b0076000c4f485bf05a216f415f82cd00a62a7c25c8475091a123c2458cf3155e1bfc5548a31043a09bc103881680a700ec49e8297094a000c4f4847f007624f41af8053039e00b46b68135025e19ec33c8a91135a33fc69680e102ee048413583d7023210040aa80fe80bf0a2400189e9007624f40e7802d058e16ec1668a0d05360a645398b830c6233fc7218135155e2a4412c83e902ee351423f8a9e80a7000c4f4803b127a073c01682c70b760b34029828900be01bc5068299022a29cc5c1863119fe390c5578d4504b2296454f406f80a6000c4f4803b127a073c01685bf0b7a067c0d48a7304be01bc54f835f1c6901be00189e9007624f40e782bf059a12342478cf3155e1bfc13787ce80bf0b1c166829b00e60a72029c03b127a014c039829680a729cc50684b300a62ac400189e9007624f40e7802d0b7a16ec09a8a9100be2abc72186230cea065470889cd00de0fa44c485b7046612ec556405f8b7216ec2734053941a014c00189e9007624f40e7802d051a14cc3188cff1c862abc539805f18150a5e09489cc80bf334c37f403b80be00ec1c78297000627a451881c9057e0b34198827f07b207843ea43d98b7a0b1c2dd82cd05360a6425b89c8866316f42dc8330871f000c4f485bd0b7209ac1378589155d0a5e01d800313d228c40e485bd0b720a5c198c48d0b1d0a5e4dc8ab100060afc166827f0faa0784506828d10c500ee01d8259800627a42dc826b04de14b4557403b953e017c53984a5000627a423f8a31039216e414b8d8114a600ec1a881770c5633fc32b867b1a5e132412c83910aa20cc45544297953e29cc00182bf059a09fc43783571515017e02f8a0d0b7a103c2dd8415071e2a4453984a3094e0a5c55883d9118d129e548812d1399128e002816b0b7e16f41ad834f153e294c25c848f08e9017e5188a9100be18d43248a730d260d54545405f800627a40e48a730966017c06c898889430b1c1668599053634a20d8c1f505ee0c241698669004e01bc27d81b104390d1e16482bb04f907360e68205068d127600280a7185102563ea82ad0fc901e604a807887bb094c12b88368677001424b80bc836300140d8808282eb00346b74011802205d45a08393166d05d61cb839918cd00466518b4b072a31ca002c0050676004439a817502c60f743904453861a172a227c3011c71090e1838242888f2d7c4ba8c58885b0c0c67043af815a086a1c6c5e50b910c9617f861886472fac0e78aec854b2f740e481b707190a1e066823e802300441918cf7000a2522117c0d50761071e106820518910046008873502ba113a0b3c2d108a5007e1ab837115e1004619d8005838e1cd40af800500220a94143800500220a9435b84290d61004600f86af08620044395401f885a10bc00886b680330b44001821a8023071c39a8167088e001400c8011003e16e456f8cd90172020a0e3c1750d7a08bc0e3852f064a348417f86a50c42052c05d83af08721084250446f98de32341a98b0a845f0014117873c88d30b6c6fa436b840e2caa0e3c425000a0a941ee84230d6d00162348005038e1cd421e836a88d300142dd843d19b212746d0446185e611020e3c005086e0c941d7801901ae020c0e34453800608720c1cc6f191a0d446574005830610d421c84030009060e234846f0a9e0c940c141df83be20f21b5c36b0b72114a121c2e10bca0c72002c46908c20c8c12180050e35128630c8722893b13ec0134481825e2dfa1b5c36b089d11ee1af8af288f30c540b1445584a628aa229c42308421caa117c325087a08ba227c42508421aba1f8c0031c150406080814487bb0c9419180af07410f56057814487a30bb40a2439f85b62ffa1b5c13919b10c86130830105310a9619283231af90a1e218873882cf0a1c0b38435067615a4226418d83c60632143c16708d2118419184df09c202141bf4277886e178c226416786460df4002816702c21c1a0b3c005064a10d419d83af0a5e02ec0b3813902aa071c35c871d05e626820b3c0050d5a00140b3414d98822f941068b2c813b0c0c69c4005800a02741a5846908c20a1c26f8005029a0a9404e8277050d001604e814d06960064008834f06c2001404342b5987e0d9c61842a5864618a2143c323050e31841b68c5c850f0d6c1aa8c68813b053419183f103660a1c1cf81e107ba027460d82a50c5215441cf85690ad60dac15a8c72854b0a1c19182a5073d0276191828707e205341cf81e307a207840d9834b08d20d3401d8c2500ce113c65183d5013a391c6548321194d0f56143834d089e328c19183d5073d113e143814d07e20c8c1cf81e1069a30940f183d107ba105c06c8b6e856b13b415a4321864214ca20bc20701310ad625582b4850f05341918c5f07e20a1c61081e1082d0a1e1918c5f089e2fe41f881b3029a321461e80db050e0e5459d444f8646317c1f8814d03c6105e647836319090fc60a6834b0032004404343e586a230d21eecc45069a30d21eac56b0c510f461918be700610f3e06d811c877f08145a5439f873e319c1a88ca0873f0d5c1a68c7086d7) (ReplayFast.packedGroup 6 0x1c13a805303620bac16342df855a09d436342d186220b4a166c0d704350afe17483ae853b005c360800f05621b8214cc0330d4e349a14bc46b08c629f45f8808509bd0a4628c8c50851705ac60b8bbb18b6111c14886ee8513171434e82e70b2909fe298897282270c2c0894147862a051a13ac2e30511008609d80208373028c32640218b760c4c66f4017802e2fc40428718802f003c3768bf101b2036c53e816b02da05bc0dc870b002e05640a7823b00420a6c145402188d6118c1a584df02d605a437a824900421cc41fe8be916622d7410684d70aca313a010c3e9080d005e0838bf1002e03640b5816d004205bc08c811705ee09fc14d85990b520a5c35d82750e7509fe18686bb04fe092437a427f8e760bbc13f42759406188435285d3076106e60dc870b02d60a7c14541b997e203640b5816d02de166414e82f7053209d42d482ef06161c2c39d86bb03721bd214ec70b05170aa4381427f999e280a0dcc249145e173a029c28b0dee0ab437e400f80a6003c15b81b8845b05ac0b486d717d9014e00783010e060a9c37d401d8a5e111c116822b16ad003e00e827f0042003c0ae80fb08c611cc2dc859100a61bea13fc01d057e06e6007802102de05a4289827c803b003c0b6801702de007414e82e104fe0b4c013808309f602e423b83cd059a0b440b58169037207a436e42cd88d6118c2708e47010a2fc214ec29d05a20b3416f86a908561ba2166c29d059a0b460b6801702de191c16942cd86360a7416680db02d20b441b58b3305a305a4106820917d90a7614e8bf10dba0b6c168429d863a05b40b7831b05a605a40b581b905390b3601382cd19bd0b4615786fa859b0b7c163c6b308621cda14ec16b02d2079436e429785e60bd435f428f851e0a5c5cc836517210a5e1a9835917250a3e55e8abb069a2afa145c2a705521be2144c00f004205bc0b489c084ff04e42dc82ed19bd09d6235816b08e605bc14c829f061a16b2138cd0f0c9909062fa869c846316a41a041878a16061c2e5840d0d3a0aec27c4187856e1a72067c1550bb102f62d2823080e306646844047808e104420d84eb0359011e138830303ea0b6c66f8cd500e2011c18182db04ea01c410c828303ea24cc24980d70117090405e823a808f33340c38047011501c6138862f060633540fa82db19b6086c0c28071032a033c348407185b607d410d830304e2361424b893319be05cc6af8071085909d60fa827105b60c0c13f8275035a0b4a13fc30304e201144b08d9483b71c9419181d103b62b52138c30305b60c740b08419081e16e42dd8cb30bdd07f60fe83aa84db01ec06e410f821e0ec4083852f12e5096604b85da847b14844cd423383ea33bc11d8cdd0676086a118c43b0bad089e17385c6842f10dc2ed80970b95084e109821705a5047e205811e843b0d5c1dd8d3f1801028610480a0812f12ec34e84ef012d02d619a80b50741028e17f861d0d3e267c2e880bb0a5e1db202ac4a9037a028a024c04900aa077e19f809f893211da002c005013d022e002808a839f001449741a9800a331a0cac00512dd06360028944830300144ad4177800a0c3a0b9c005146d059e00289f682cb001448d415b800a27ea0aac0050b4102f600280bc824300146cb4105800a364a075c005185903860028bb481a300146ab4097800a041202fc00508e900960028024804701040c640078046025c00380d901d5008e04b805f000e130c00182d1058e079c11d80230242130c0ad822902a9008e003805f00461f3204bc05f000e130c00181e7000e017c01187ec80df036c0a2405f800e130c001809703de08c4571405d80860ce201dc03b00ba2064280881e80bb141c2818874807721e44118505111d001e00380970b7200ec2dd805d00be13642f881610bdd017600280030b7e16f402e8475097201bc0f282a280df134c02f405d88d6340202cc48b0a45014e001805313ca09c44c6405384de34da016c06d03c236f2003c003057e0b340168059000e09f406d800313be287c1688419057e103c2dc841512c6086c67c8205104610c43a9400780b200b4001805303ce01b453e89df143e0724002803f0006277c0b282d10832036406d89810126258c53d8063011200940198205152a037c0708173137e188c313805d19d6001c4c7831f072218f45204059805a000c4ef8a1f039205dc52081670006277c06d896300b229ea029c02d0006277c50f81c900de290406880530f9e09b44d1803f1092021a029c06f148203440168003057e0b3413e803f010e01b40298a5e80df000c4ef8a1f03920afc166817715b201ba0bbc00313be09bc1368a9b1c96268a068c32902cd00b600189df143e072415f82cd125a07bc016827f153609bc3e780d100df287c00189df00de1eec1038205030100b600189df125a00b40f78a1f0392297c0bb805b00a606545208489025e072c4d1896303522a746d9828e8353117c45040538006277c50f81c905a20b1c50084a1153a089c25d8053153105de0bb81de81a303445204195800616f415f85b9059a392c24c827d0b2106064b18637152905de2de85b916a9059e4c3818082b7287c50c8357142905564bf835712f9048650089f506ae27e2037c00305a20afc10d863702cd017e0ad82a280a708f4145403b80be2a7c029803b127a))) (q (ReplayFast.packedGroup 6 0x2cc0e34297852e1d84079877688f70984186882b0136169c0d08d0888eb02b40bd8cdb068e07dc0ad807b033e3042239c44f052205d40398d67147d11c603e80dc85c317ac1708df488d70bd43dc4411861204e40668231001e1042231ccbd01f2106a169c5b902720bb4184826105a607ec51d81a7034a026c0ad8bfe812b0254157859688bf03340074447819a15041d843b79aca3562189c69f0c3a10e41db8a030b9e104c18942f78136253a00bc497002d08460fa82f680e30c2403841d9836a084208fc3b103b212ec08f442d85e20bd4179879e88430aa444b431f88720c7a20dc2e70136171a20cc52f01760ec220acb71184e08a462544118b7217d465e8d7f0926149c23684f30d01103e17882dd849228aa12fc0f110cd071e0ad83d0822b0b7413081c712d2034408a825f1c7106f6020803f068e26920c0c18103aa06f21e4c4bb079107666f481d8865f0094166832e83b310e41d8840b079106fe0ec81bf1855101e212878e880313bc25a85650a9d0ff60998abe87b7108420f88d287b3122c53042678876265a10bc48f1a6107161e381c483a3155465241118222099a0e2c5a3042d06de0db81c503a22f8a0dbc1b7181d05de553813502ed0f3e22d8de28793376c2a743af896a0ec20dec1bd15c90eae0978ba4871f088424b821a871b10644e840f590a6216c07a875a86d70dcc1b38af2817b152405e434185c617fa19dc425083e1da219cc8f308561e3a19ac04318090cc609e8a32865f07e411042d18b7607d4168431f88160fba0d7c31f035e225218fc1af063d0c8e0bd8ccc863f0ab4431425f8b56168c12f431b83ea086a18cc3a107b60e8a187c4d506f90c166c4828108f63172080c3c90201088e0fc822285ff2394466832b11e10a0e1a38b7905050be60bd8cdb023a170c44f414985fe06840a442cd8a3e144401242cb954a2a0a163c1b9062d0b162de8d0a83bb077430042a59bae2fdc67b429781de03c443d428b9946179c6334275883e23a2134c42f11b101a6175806884670bd41288cc9120d08b61308844830f0f1c4a740eb8b76172c16282b701d61074278869c818714dc0c340b582720e1c21c8dcd016a107406180c7079200720eec1dd083e1cb2024c2ed00920f4402686eb067e125417c41dd83ba1cca109c1b908c107760af86b508561cb2087c10f0176052c56286210b321a944f987d713a1071e16d8d508387369c68341b18a1e00920d7c2a7055221aa0d4cb45038d062e44488ed0b06240a0c0caef0386305a0bbc133157105ce21a8db882df0774166400f801e08ca0b6c00f059505ae00781b0819f003c0674097801e025a034c00f00d105a6007849c800b003c0024167801e06a20b2c00f0af9056e007818082ab003c0bb4151801e05ca0a7c00f02cd04860078164820b003c0ad4103801e0552075c00f04d10386007810281a7003c090409b801e041202fc00f01d5014e00780e0804b003c02f401d801e009200bc2130315003e235846302d6005c0b482a503660074270856b002e05b40b482b1055e1c2c37d8ccd001d007600b816b02d200740de81c917c500860938131158d0076116801781360c3c14b801d0dba005c238846b02da11cc0b781630276034c0d782c700a60bac13a80210616053c0a8854f0b5e0a2a163c30f058d06be14b830f02c60c140d785f6860b04ec14b86dd002e05b40b78053060a09d20d7c6dd002e05ac0b481e703ca15ac1e7409b8dba05ac0b4809b035d0c3e36e801702da05a415f42978dba005c1878053052d007636e80170402007217ec2fd0d1d06be0b68169035e003a187c15f058d0b1616284110b950a660448298836f06dc61541498d3e187418781488627041c510430f97a6173a149c29505260b4a133c2671aed0c1e1ac8d3c85f30bb423b42df891a122c2e242cd80823882138c2f304e21102165c13d01d606b201bc037006108ce18481f5047606942dc82eb046603ac09e8a6884670bac2dc830903ea06b46858232847b345c193841f084a0bcc3a682ed047a1f041658a170ffe1104326861d0296186405d8dcd0ff50b2e179841f084a1d34193823d0f820b2c28b85c30ffe1104326861d0d3e052c17c861901761f643fd833d100a34842978e048597107c212874d053b02bc6eb41c7838e2cba109c00304250a061b1828084e70c2413941878bc2061a148c3011a1100b61bd802c8047124401142698b7226120e5c2cb12a500ce01981ca8157122c055425985d60cba0adc30d02b506c617083070361085e134857e8363179412c838c813b17844bd40698bc6085a029c2eb0521007614e847108d605ac0b6816f02d2014c03482dd18a2086c27d8027013a06c428c82750a9e0c6437a80d7003a2dec1148c2e83630b740b68169043602b4163409d82da05bc2dd830705a501a614e806918a20bac17482c680d3014c14e816d02d201a404e82b7043606c406d82cd04a209345f886da859b1bcc12b8bf10d89027627d802702da05bc04e82758b72177a0d8c519013b05a40b682bf058d01a6029829d013a01a43868431015a1aaa034c6f10a321c2412780db00d1027614e816d02d2086c17582e90e1a10c4355405380a60a740b5816d02d21c2c16e82cd0139014e14e816902da0afc02982b105bd014e0b4816d057e0c540b78bf1010a) (q (ReplayFast.packedGroup 6 0x34220b6c0cb00320b9c0b883db07ae046c22183d5015e2a9420180e905f6043430c8b211772187c30e83e10c361814338813707be111401481d506b236d20b5c04907b5006600c816b084a05743c2416b82da00640b5815d07b607ce1e6877e82d705c40b583db087205740a580bb0b25052e17d814b0c42109420f86a50f02356c3bd416b82ba10e40b5877e8387107c478416d8196023e20f87ac80330f6c0e18019011e108c13a408f85ce05b450b858d0b1629c40478121045d03de1738a170a2e0f54057840301ee0e8c6c7838b071202cc0b384d10705070e00c80cb03850276173809c838737040e1829d0b7a0e3428a812083e3109420f874083cf108c20f87ae83870b940e140b581620472056c425083e1dea00cc0cb02e2370422181e700320f6c02485f7117223ec12882ca803302b417283db07aa006405a41e783ce107c47341e783ce0b941ed83d5016a0a742dd88350719079e17285b903860f6a0edc1db04a209243cb41db8f4e092c3ca41a3879a0f6a0d0c5b905da070a0b8c41f10b505b6173897a82af04bc0948b8082ab2b440928ac2828f107c433413f888610241fc8c528277241c3c5412384a2093440641158a42061a065c0cb07b5044e211841f11050446212841f0ef902de28d80b681fb03f41b5849c81fb0d841b6836f15ed03465828be106b62bea059c08100fa0072005c00b009202cc0ab80d08043048c0108b7d02562ae2068c0d11325034e054892681a3034c068800b016609643f0817b02760bac2dc82610616248c4b4882b0136068408982251a8a079a068c00b0166034c3f0815302760c2c23d81470be902ce00580d3016603f406881110fb90346175817b063a0b0429c82c30b16336c06882cc81fb002c059811101a61f740ae82eb02f60be414180a9022a098c07e411585f205ec415813f0b1616340fc802501a3036c4f78c10816704443d8800b01a604540b1817b015a0f440598cbd1afe03dc15f85110136034403d8154822b04540b141558346304208ac00b01a602b417c4033890e00ca088c17104861ed4069800b05d605b40ae846903e207cc2c685c30bd608c42dc878703b6061470781111016217c12788fe82230c0447f890511da055407888f71322044408a41db8016047406d842b03b61ff20f9c261073e292c68d80fd0642113c00a8dea83e30984174813f095220aa0b6c5b9001e18bc062816c82e305c40b141478a32051c191417181a6002c23a8992828f07e41618519131605ec0548341113e346c04d81a113c1034e0fe8900818703340a8823e809302c4305400b83fe002c0248517053a1e1a037c64d08a9012642381fd0092054c0b8404991761f840b18049028e002c42f82d30a820a1a024c04902c6002c0a38d7f197a162c069899305ce068426981e703da0e94037404982e2002c0a380c30f6e0b74327863b1326012412481f3028e098416a800b03e238a446d8409186a3114627839311b907c61738982828f002c0a383cd048a07c41538241114d09160ae8147848209141568241028d091643088688483002c17089008463098467984e10e2212dc148400b801605743c381ff885623b20aac3250ce605520f5c53103d60bf20fec15d02e107c6439842f0ec505c60b888dc8017002c45d41eb817637320e1c0b507a906962dc813905da02bc1ea843d070e070c1d04147854e224a005c00b11fd032606481a48017002c0a388dd0197032c0d2c43f0b25002e0058478830f0b9c1204155920a241c42f414f8b16061a085c43d019a0eca080c1fd0049002e423800b0202054c3da82ed02a61edc220864d0c3a0f542dc8619029e02d40858a0311f1053e17683d50b7202d417681530f6e1104326861d0c321a7c05783d505aa23e40f885cf1a42280c4cf85990a5e041c05d81eb048a29b40d2880702b60abc4434101828e04040a987aa8203002c0a388e105ea0b5418a8461055208cc326889910b2187430c841111ad002e0058956816b02bc1c380b50631002e0a7846304620bb418984630b5210ec05781390b72002c5c68937083a0f1c080400b88c616a4133843b05da0c4c057830d027216e400582c5020319140aa400b827224dc27b841d03fe002c080446385e611843d1864c8627051c46e420f8a3a059a0b8c42f0f0d051e0a3842f0f0e053e0a987b4828f0c543f088ff108e051c0b883150bea0ab41798391085e1104326861d0c32053c2088786829f0c24443878305ce09840a74171862a17d415682f3072205c442382d5085e1104326861d0c3207c421c83130f1232f46e4846283e3131442e417190a2207444582d50465053e09c8a3b08c5051e47f8147108e0bb409c82ad05e6141412a84410c9a193c30e863b0c3222245c681f1041e05c447b8267029e227a262c8f9046623d2045c2c904ca022a260c0c7003912fe2e1894a897714c41288c5883ef07dc64c410382061982256c58b01a512a60fc809a894f0ffc1bf44a38c12161a250c2eb0a3e123423b449d98d232841b48b0489330b5c11942e982f6068460881e701b612dc1128cda85a330e459983951895033e09c82e905a1030e2f080c30836116c067449389261d7c0798770892703bc0788870819f14ec0674091808a024223fc79d04aa1e4a23dc2eb04c225a423d41c7855a1d92059c00b0012) (ReplayFast.packedGroup 6 0x10b20dfc749037e1d120e1c2b10e7d069e0d382b11019069e0d387e2837f0ac43a784991021069e15888bc834b068c1ab8b0c834703440b6836d06aa2bfa0b6c37106de05b2068c0d117c20dcc1ae8c868343061c3f2417f82ea0a8200fc17f060a0a0400f419d8d2a0a1424a8332833710140438d831bd2102c1e4831e831b27146ee418b85620aac44a418785620aa43ef417f860a05fc1b2834d15fd05fe57b835918c105c61758511044503ce44680f30ef505ae0ac815a803b00744204019803204d40998ab680ef01dc237835906ca31920adc00b02b5058e00585f682b70454214810482a734c41d840b58572273a058c0b1074e393405a414586ca0512001c0030ef1002e001800a8297000c0c54147800608720a2c003078904fe001854c8273000c167413780060ef208ac0031205044e00188de8223000c46e410b80060f0a082c00311d903ae001887c81d3000c3b140e380060f02067c0030775032e00188fe8193000c46440c797262e841a88b98818b16f42df80248187124441740c1856e382205bc49103c6138a057c1dd0cd502b605b864c80e710d420e401d8be6140c280883280070444056801d0226031c1ed8153015e02b400e807305ea000c20f87a110fe110432681a10c3a34cc43d400387b6000c07580ad003a107c40d407380e6033a057c15d015a00740a340ad82ba0302001c0cb015a07c405680030192057415680e8815b05c42118425018e02bc06180ad018a0f6c0398dcd0176052a062c41f0eed02b6086827f015902be05780c38186031c0ae800307b603140718105055a042c0d0888e82170f6c1288233056607aa082c2ad083e21ea071c15d018a0f6c07181a11169038e20f88ae818b0314156810d083e25cc298887e818b01cc54b841f0c421a9409b40c38006057403980c3055a033a061c073083e22da057c40700e7031c08580c30006038c06284430bee10941ed807305521d940578645020a108c43240e3800610941ed8073034a1d92061c073018a000c4354073855a01cc062833a80e7030c1ed813905da02bc1ea83db04d633dc07180728187045406280c2822b0ab421480c51165042e08583da818b090c21280c502ba10a43be40c5884a0312080c25f01ef03bc079876881d702c429082eb19b9033e20f88848193107c3d040c7818e007420f8880818f108c21280c1034603160ae878c81870ab445f40c1883e0ab445940b78c3a1a7c4cf84191a41029e04784c0814b0b242514075818a01d204ec3f911b500a605480288127031c6e6408f814a07da046c0eb0bad022e0d4803080e301c456982090f8d01c660683bf189d01be3268460808f076c23f401d80de01c42dd8003062225841ed8047019e0b8c0fa80b1012600a4110838f01160072023c00300de110c023808c80e30f6c03782e3000607d456584230886000c03783db0386011c08a406f87b6108c038806f083e23cc04e88f080df029c04780710006044417280f7083e0bcc478883f142e09e4154889b061208b42c2806f0479029e053816a811b02340b1408f811a023a053c15d03e601c61ed807101822a94221808d0006024c053816305ca0f540ad80c5015e02dc062826c8183000c0498443011a029c0b182e507aa056c0628dcc816f110c2388409027e0a8c65d81d7083e2002053c071016e000a049c1fb01820e2c05380928117031404540718006042c0c3808d0006110c2fa85ef05b60c0c0ae80cd0186066c5498273033201c44f0860d0192346c5ff40c3819a05fc2d881450186119c236818c8187030c0a8819d020105160a283b1046e05446f489328337098416d8a550b16066c2d681a7064205d4528419b84c20b6c239418d8136099450e82f6830f000c0668dcc82ff116c22e820e828b08fc11d854b0a8e0b240a2407580f6066c03a40fd81fa34520b6c359191d055e4f181bf14f231520aac15702a9051625f81668277135426d8024819305fc5238346816f0b6c52e408d87b60324001402983ea0b8c16c401989022b3a001c019005205c4065800280e716ec21e8d4080070f6c1fa82db07ae02dc17d810d0c32188435283e10b320514180826103aa113c148827d02ea01cc0018119003604f40c68261083e109416d808d079a090c0ae813b0f0102363bf89650119051605b841f08460f6c1eb811b028a0f34478414585f6186431086a5083e108c08683f507ae110c2018bcf11e21794477890711e502de0ae81f0811b05144af846d011900a6014801902e2032c05b40f785ca0f5205bc3db01ee22d40c382b1064e05b405b877e830f079c07bc3db009205ac17880f70c32107c30e864d081e20fa07bc1f107b60f5c22180f682d7107c4594029805205ac45a877f0846107c15882a9100611d444e416b82d600a600c8171019600a40f3816d85f6186430e864d083e108c45a840f108100a606584430052058a09bc8b1120e22da074c41f0f4900a60fc801907ae05c406581fd02da0bec1eb84430bea100c552818705ce0f6c086861907aa02bc2878bcf0c3e187407481d5169a106c14a87550c3618143388137030200a424f83df060e11120b6c0cb02e200641eb81f902da07f622185f503b60b2a0fcc0cb0886058c065801902e2023c0b683db05ce0f5c552830d07aa075617d83d7021a0f842cc8e391a56)))) (q (q (ReplayFast.packedGroup 6 0x15c019405f80160014054804f05d605f410d807f02be014444f80fe809f017c0058005015205841758075009e013410d83470129017e0058161012a001400482eb00be385400580a902c22b7c0c2821b016a03440c6822480eb007c002800b02c206f404a405f815200a466e81f514ca0cb2029c3b9001d00160058adf0296017c00280dd00ea0214029807b08b6023a03dc00b086a014c226805f000a037403a808502962b7c175807b08ee147c047c15306f901ee0d682eb0b72170c08e80c1014a126c711858b039d014e02f800501ba01d4042808f0166002c0ac815f15be0bac22583ff0d3a171c20583b10a22025c03d82cd083615ec07f8e2301ce086c08d81f500a627fc112407b80162b7c0b0805f000a037403a8085034e023c02f800501ba01d403e82eb0016112c2e38d91032a102c0598adf02be05840ac808506f60ec4297854b097a152403d80bd0fca02b421582510f9502f615880a7885622ca03dc78b037e06dc0e1827b01ce041c4b9878e80eb00140058adf05d601d40a381dd0b8d01d6005815f00ea01240d04075801601d4007805f000a03740a5816102be2b7c0538daf00f6068c0ea80f111de200412b88b2814f002c21a805f000a037403a80a7089a0be404340a7801601240b0808d055a10ac0c3408d9102109c43b40758016112c007814b0092057c56f807501fe023203ac05f000a002c20281ab08260bac22585c70d3a147c28880dd086a023c0af8adf0836162c05e83b102a2025c03a83ef00f605ec68d819504f90236063849301de0ee40c1400581b2052c00f80d90296002c053844b000a129c03b40058016029c2258435011a12dc0aa85d709721194233800501b203340ac816102be2b7c202813b030206fc3f280ad02461f32053c0a7001610d406c805f02962b7c226837f05f20a8a053c155001610d404683ad082612dc002804901b2052c0af82eb014e0dfc1f5800f01fe36440f4847709260a5c27d83b907ee321458183530515029e046800b05d6112c53a407780ee003a046c05f07b200140aa800b01b2029c066814b086a2b7c175832f09be0f2c1bf844b011a066c005804902be06863b984270ef9066e0058161009210ac0c388f30976216a0aac0d9014e017c0d6814b001610d417585b90752007c20e83d9096a0f2c1974005800a002c06c816105d61a7428f851100162b7c0f5888d0836069c0bd862d09aa04aa002c00b01b2017c0a5844b000a05520c5c125025a04a456041558016057c56f801f06fe0a8c0f482f901dd0016005844b01b2017c0a58161011e2b7c002801f06fe0f6427482a309be0be425c829f035d051e250818a80eb0a840cd405f80160bac02f869d0296035c06d81f10016003c03a84a103cd017e06d805f0016147c0a581f101ae01d60ef800e80bf017c288814b0016057c06d80d7034a03fa02fc219042a052c0d080db01ae017c17585c700ea0bac6c8826304f901d6005815905d6171c21a844d0a222b7c166841b00ea0ffc0fb40758af215ec07384fb004e002c0b082eb0b72101408d81b903ad017e00580d701b60bac2e3808f15be017c0a3851105d6171c0d2800b02b2147c56f8d910762007c27080751ad6014c08d815480eb084408d8074834b069420d41a1829606820f3c44b01f90686005851f03ce07e4007840501b6035c0d041f9801607c606d8d5c83cf07c40f34147828e07de0ee801e83e707ac44641f181b6129a0f5c2ad117907a6147800e83cf003c06d80d703bf112c0d041dd875e391a0ebc29303d202520dcc51f0a22002c56f815308160ec409d857b01ce046c029845f080106961d884b5003d068607e818b9ab20ec20a5c0490296147c19f414d960604b4566414b85d601240ef41478166129a07bc5030a0220e2076c4951a69000606781470cce000407640eb87e622ca04ec14d013a2c941038b3c813b08141048bfa80070274204852d01fe052c0018ba881a3062c0d040c987060344007401f8702007c00740b18656003e00788c30192057c217876e801f003c418816b0f5202c446781a501d622a2007c0c902be1dbc05888cf034a22a416b800f10ae08cc4658adf03b9003e0d288a901ee0334466800f084106960b080c8816303240d281b9019202c40af876f080a10c413b88cc837310bc46140f788522312058c0c90162058445440b1862a03240b588c50f5202c441880eb119e10a446685e3067a1c52058c0c902be02c43b7852103b903ae17980c905aa03ac3f68253058d03ae0648391062a230c156871510de08b442b81b9081d03a607b8b1e818f075c0634003800603ac07441d783ae2e741a68b9683af0d5c1b18b90834b057c3b741a383460ad40eb41a383ae0d3c1ad8c3682db052c0b6815f0ec905b6218889081a303440d1816d034a2bf20eec431119904ae0f78c7d03c901ce1c38072822b0454095850d0fed04ae28185010f7d045647187c30a0e203a080c1610016045207bc0f70262049c55a40f7963604ac55940f3820203dc3ae40ef911a03bc07941d583aa2e445ce8367173507560ea8ba7069e2e5a0eac35b03a9027e19b85e7013d01de03b846f15f20d3458041d7989a0f9461e41d586a22e52075c0f101d506c628e81b0830f10bc45540ad8f220754056818700a62042056c2d7015a0c5a0eac2ef00d2) (q (ReplayFast.packedGroup 6 0x5ca091c17d02f502c606c8122815302a405880a903062bd404d8afc830702a405a80c718bd01560dd86a300a906062b18561197102f60c0808f017906060c080ad00ce31820c0cc69013e321a05ec173017a033462e417d82fa02b40338c3082fb30ec04f8c3280a7014c626417b987a311404d8c3482e705cc6338c5f016631c20b9c173190a0294650417381360314647415b8062026c5fc408b8116056a051c0a302b5048e091815a80d301a40ad407380e6056a0b8c4a702b505b6123815a82cb2f7c0ad416384ee056a0b0c61302b5057e369815a82bb10cc0ad415587fe056a0a9c43502b505362f4815a829710dc0ad41458bc6056a09fc44d02b504d6224815a81f303e400283ce8207056c22984ef0205046e0b0815a822705cc0ad4105895600a207dc15f02b503de4d781350d4103d6225815a8197056c22580c880070a8c00184de817f01b45f7404b83ca07b40258d7a805300a407440b1818602b40338af081570a8c00184e8811b06c468c408b86f20dec22680db081a0e8202fc1e10c95014e0298067019a311a029cc33011e30da01dc3d30f7d007600e80f500ce02b4631401d994631cc04d8c908017002c00e8c95013632b200ec0c5014a3222005cc7918c602cc635400389b21234245849100a6000c005848f1b4600742e28031196a14f4103808d099607cc448850110ed00762e282c10a7232d429e803a8017000c0298c4a8007000c225805f0006123424580b100a6124424784d909b600c46d1800b003a022c07d8207011b20e442585011099022e0aa8ca2803b368c058808d003a036c045401d907200740b2408d98d6328c04f8c888017002c06d83d88017014c24784db0151000e05f84d902c6002c029848f0916123426c84db1b46000c09f85d50209000e0ae800b0156000a02fc11302c2017c0298491091e122c24684d90bea17c42e081b3006231ac65884510299017e26d8da90922014c018848d09b6123c065848b1b46023402f8ca704de319c17f816d015603da02fc05f11e21404469408d8916123c0898da300a6032c24684d909b6346423b84a10bda0aec0d78273011a046c02f8153055a220208dc1d11889044e26c800b0bdd04461cc8101841a20e2065c4d90196122c2468101111a34640b085f08203136c26c848d0916123c2488053022200c46d1826f11c631b41cc810101b62d1a088c44b0195007602f801c817f136c20440a98152319c57980bf18b902a6088800f01523212088cafb013e2c0a080cb09001e329a058c5e30b89014e26c84db00a604044718111016223ba088c05309b2136c08088e3091e044c08d811101b6052a088c0db0221046e248848b07b201c442541118196044408d411389b6123c02984d90196044c0f0844b02a1044e02984d909b6040447180cb0922123c24581e501b6112c0a2811282cb036c008411b8196112c08d88ee8227318c63f80ad089631ca088c0b5018605442258c5e8203122c08040538916014c080c48f1b45014e26d8053022204040af84310ee5040608084db00a6123c24581650016368c089416589b6014c248848f091612340b88da311ca00142e288390896059403841718916123c6d184db00a622b412a8839000a23920b2c44b01b603ea0acc2ad10f5028e05188ea82ab04d45834153917a20a428288ac82a3054404d80b515f1054658080c718c9053e215843111e105362258ca28297052c63b8cab018e2c3a0a5c14b18de030c57c414b80ce003c5854147856e34220a2c397167104de1f68ded09ca0adc0f08d0882572d6c5ac806716b903ee07d8c35188a031c57540878ac2021a077c4ab0ab603ba08dc05f0235048e4ec8612823702c457a410b966a2d0c0668b40820f12b411340fd8d4606ea07dc0fb0186019c57340fb95d2003c61940ef81de03a2073c0610052039a00dc4b3003503be69f80ee805334fc078401784c20b8c0d681f50052361418480170435014602885a3036103d6644809f18d503ce2478d5880e3022c03880ad013903c61a5813681df0d2c08540eb869634ba074c34b0689039e1a58342819f0d2c067400f86d2003a066c367001d031e1b2800e818b0d8c00740c386de003a060c35f001d02fe1ae800e817b0d6c00740b586b2003a059c357001d02b61aa800e81530d4c00740a586a2003a04fc34f001d026e1a6800e812f0dc4007408f86da003a000c357000102362b483b6810f00bc0a2407b8972030a03ac0c502c901a63d988fb1172210c47e821304d21e12033c361001d011e0ed80470f35017e1fd800e80af081c241822904b6190431f86830cea02fa028c14f0361013e09981351b662afa00cc18b0031006e033865a802b006c07d400d801a00540434049829a04d45e440338972007a010c0fd070a003a002c00501520084027807f001610d40be811d0b86113428f817102be2b7c095803306ea07ba019c051003e03fc26a809a8043008400580050152013c17585c70896017c03f804902b205f408e81710636086c1618069013e015c05a819d02c2023415680eb1171008600580050152013c17585c70896017c026807f009205640be811d02e20c6c10d82c300d2027c02b817500420d2c05a819d02c2057c56f803301de03cc12880f480af0e0c09d8401038a35c44a04033958203a45d48b7f170a) (ReplayFast.packedGroup 6 0x3545a9401f8ac62eea009c02b1776007c5688bc700b62f0c04380ef17aa2f5c6db84dd0026011a015c02b06ee0dd41c88ad1178e016c029402b86ee2b440208b8100562f1c1ba8bd1094a2f3434a8bb103a60c1a020cbcd178e0dd45e8804d00820e445e3805b06ea014e5e884a500522f32020c695067e2ec424a82350aba2f5201fccf700e6024c09e81688017010401f811b00fe002c068809500c6051c6f6401b80362e0a027c1431435012e0d981130096368c6db804e8097012c07a816501b2044c02581b3019215a410b404b83660584025811300a601646db804f01da3934507405996260592029c16502c2012c0298dd71b4603541ba815680a70584089804b036636dc027837702ad013e0b28cf701aa007a025c1b302ca065c089404782a6372402c801e808b0f1c2024023880a003a00cc08f1672026c59f4015996a326c04d8c7e802700540028de7002615a425a807900a6058200ac0051bce004c2b4869d056e0ae42e284b500f201740af803309ca0a242bb869700ee078414d81ae802712d400180051bce057c00980851a1a346404a4013896a000c0118155002a01140094015896a000c698848f02e1004e02584b50006008c0aa816b02c603ec0028de702be14bc0f2801301ba08e407f818b02ee011c4b983388027055407d80d7002a00640098199023d004e0098d710b66045a025c4b50006008c0aa816b02ba03ec0028de70b7234640b382e71a1a13d40f283310096037400980911bda045c00c404b8c7237b43758170804712d400180051bce008c68c816705ce33a468684f5010a012c07a8135039609f4375837e809733a407a80458d2a0dfa011c4b5000600146f3804f02d60114011849100f606240c7804b02e901160028de7096a02c40014015808a005405c40b1809e05ac0b1815f012a06bc04281e5033227fc0cf815301f603fc72a801908ee046415e80e51bb502a6179846a813f12e41ec84e480f3041c6744071991a325c0628c648087027c0214067979a03145e8404381ea01c201bc183178d00ce0ae8155027d005e1cd85e68017002c6e580f50039002e00f816b015205fc1f180f5013e05fc00689d5054218cc02080d901f6010c01b8079067a0574101803d0762376c0198447002e2a4c20d8529022a002a019c3b1008200c4019803d017e019c65f854f1aca03e4144800b01a60452033c55100ce32ba054c2a1007a33da04fc0f5013e026c0628c9680e305b40388cae8087010c0b9401d8162007405480b5162102c66578c8d01822c2a054c0b30039027e0b6809d98ca02cc63d4033806605f404d80c5187d023e1cb810080e302946464067969210540e64063805a05bc25c813680bb053416f4053880a013e027805d00a6046c0f980f500c62bbc2b08b0a80c703ec07f80f500c615841d5406381f603fc07a812f171d014e08d805280bb017407d80fe80bb03d40278b15025e2eb2029c0f50ae60252027c08502360252024c56302f1010e02180b3018a2e42021cb9d01362e5a01dc377004100ce0bd8c46803b325c04b8b00801f007400780218086017406d82a4803b003c064848f066e003c064811301e60582008c32d0801003e008800f016202a406d80d9162e04ac5b28b6f072a33dc471856116ea032c5b940118022003c05480d916d2027c5b14011815202b4033825d001f003c01081870042007400780530162063467b80cb03020042010c0b10042000a008c01111c5008605d83ae803b02ec01983af0066003c6228c67016202a400e80b7006200846424033803a003c62280a9032202ec65081c1021500860a08098801f02ec01080dd001e019c061803302662aea019cdb3025a2b22007c0dd001e36cc024400f87fa003c0988b9280430084019803b00e2023c04f804f00c600c2047c133172501c60998b8a80c7078c02082a11732049c5e2404f8076007402781b5004200cc099801d174612c410f80db1639013e05880aa807700cc010813300e100ce010812d00662efc04f8bc4806700fc031402180ce02b4010803f025a018c5de4021815a019c0998b90803b02ec00e8021006600ec03380fb009e04cc5c3404f807e346c0968bb2807700cc07d8133171200fc68d812d176d00ce0198c19001e2b82019c06701862b72010c0b1007600cc010403b8076023c03380b1013a013c0998b96813b00fc036812d1782018e07d8d1a807700ec03180fb026601c4096803f013a033468d8bca813b00fc68d8bbe80e32e4c0668ba080c702c4027c4b9000500ee06e804f009100ce0198002803b02c405e80a90246056c01d8c1b0bba12e40f0806d17e6138c2fe811b007a0f641d3801d002201c40ca882707ba018a01dc15b0152048c05e80b1013630842ee84b903c201b427185fd023600f41ec83a70022027401d415b8152048c05e80b118ce30942ee84b903c201b40ad84e30bfa046c01e81a907b20e9c008803b80760f74413419596822cdc04d8b3a80db01b41da40b1817a02c4054418d81b602a2029c053018a30d20c3ccbb18ee03146554185896a000a0bac1750031060e5e1809b179905f66198c37016630c20b9c173174105ee61d80a5186505ce5cc80a51725032e065848b0ad604d46e48527000a148a085c0db021632846228b6f0a4a3092065c0f5017a0cd406540bd817a))) (q (ReplayFast.packedGroup 5 0xc1bb837b010201f404280db010600846578c6f16e22d24252802380460e441cc8cb5004a198c0744025995e312c22c86030e52082c6138031092e0fc425e857101f1008e044803508fa312c07586550cb233ac301898f0142082c1008cb519a200c2010c065002a006c63d8b4f006a0e5404480e7002603c4084801f88ae02ba00dc4a502720b44009401596ee2d7c58c804916cd002e001837706f632346218c65192e012406d8b3e80071014006801b0652008404d807107d2002c001806d1845000e00683e90016008400d809b065201c470c8bfd01f6327c0018551188606d400f8c9d0aca00541c9805701b22db2005c00b0019007e04d800d1c322ff40da8d1b00aa2e7a001c09b18860ca4038800d00060a8c0c2849f097206cc03f8c9d1846346c115828d032603f45cf401b8042006c01d809c8037003403580070036038400f86cc80370034010801b01b2319461c8b6700c2009407186651a5a008c1eb83e9069212bc64140258aa2156c0c28c808037003470c83910d9a319461c8bf5080a0f5c1f48c830392002c0368c1d051a006a010c021007631ba010c00d191a312c01080a5195e386401880db1692006464680a5195e0ca4102839901320054613848b00bd00860068c8d014a32bc70c80310912185462581c9040a0a6400cc0d916e100360118021004a000407d801900e2310c6468c65001e036c06c8b3f16da0e540928b9f005a1894611800d03b2078c5fe4019801e0084012804301b6036401483b10aca0e9c00a802b03c205bc04f8019169231bc0888030805715bc25a802b0922078c272402b802a0e9c08e801916e2309c0188c4b082e31ba00cc09b00322fd2014c02501b2008400780430156061456b40218042009601284c3003900960128b1100522c2c34b815080530094588800f12762c2c0038151003f123c00f40258252000200fc11300e60614022812080032f340008bc3003e00942478bc7015a02d45e78d3515a1009600f8bd101662f1a00fc001178600ac0b0401380c200a2000c001065200da000c0130722000419489cb139a007c568802f178e00e45eb84b502a6368c1c380730916372401280750af22f6c5ec84af090a20b432e80ea8073016c00983910209007e009808b0003004c01c801f000100e61948cf6803f007c5e840018026000401e8bd108fa019c4e589cd0722033c333866d01d600e45c0804f00e500060338bd115a2000401783911a4a133c0674001800203da009c161000300040098ad1012e031c5e886971785004e0008bc7006e02cc3668bd0800300ac5e1801306f62f445e3801f00020e545918bbb0272) (q (ReplayFast.packedGroup 4 0x10a40014001800a000407d878a800b00040a780590a2e001a001c0fb0f190006000800b01f6053c214878c8003000402c851d00060aa4002814b02c6051408181551145001615482ad056215440058003000a03ec6738059023605ac03480a9001a0c5c326842b038e1d3c3a1878f0ece0524028400d82d6095412887990f8a213c4108825045a2052001c00b01f60014006800308561d62006c0fb02d610ac3a1400b801a002c002816b0f5a000c41f400d801a002e00588f0801b004c0068011028a01642e1800f01ea04d4179810f00b2143c2dc84fb004e000400a839d078e012c40280850276032200ac5b9002a0f1c01f40158002012c046830f1009004e0088145000a003441d80a300dd0046000803311cd003e0058159000205540078163055a220a007c00102aa01641c38dcd13a2036406b8011019100360b587ac801710c4004c0fb0ef9001e21588ee800704341384001801e03d400080770006003c07a80010039000e71886971bae38c460180090106003c07a8405002e001c1f3800c80030584000801900160184001837b000232bc252837718de2a24040807d010a036c0118b488003036c000800b00060ddc0aa837b00fa05ac06c8119002a037c030801b18f62d3c01a83950112004c00f80f080030364005800100ca) (ReplayFast.packedGroup 1 0xc00080fb0341000e000842b085e234a000c0030002046c053400381f6046c3b5800180b2000428b80050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22595 : (runProg 6 (evenMask 217) (s22595,get4 s22595 0) p22595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h46 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z6428,Z1095,Z1095⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7540 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3327⟩,⟨⟨(R u72 Z180 72),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1356 u92 92),(R Z6616 u104 104),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2528 49),(R Z7765 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3800⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5864,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1580 93),(R (R Z6855 u64 64) u99 99),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2748,Z4492⟩,⟨⟨Z924,Z6148,Z924,Z924⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z7187 u64 64),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z2952,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5440 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u88 88),(R Z6474 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z7598 u99 99),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3465⟩,⟨⟨(R Z270 u8 8),Z5694,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1411 u92 92),Z6676,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2576 49),(R Z7797 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3881⟩,⟨⟨Z564,(R Z5996 u99 99),Z564,Z564⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6925,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2780,(R Z4596 u106 106)⟩,⟨⟨Z971,Z6210,Z971,Z971⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7266 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3038,(R Z5240 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5492 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),Z6548,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2424 109),(R (R Z7655 u88 88) u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3546⟩,⟨⟨(R u72 Z329 72),Z5757,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1489 93),Z6757,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2626 u99 99),Z7844,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z4254⟩,⟨⟨Z671,Z6034,Z671,Z671⟩,⟨(R Z1786 u39 39),(R Z7009 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u103 Z2823 103),(R Z5066 u106 106)⟩,⟨⟨Z996,Z6274,Z996,Z996⟩,⟨(R (R Z2054 u8 8) u39 39),Z7356,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3158,(R Z5320 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5593,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R Z6582 u99 99),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2509 113),(R Z7735 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3649⟩,⟨⟨(R u65 Z434 65),Z5810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1530 93),(R Z6810 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2676 u124 124),Z4326⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6078,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1829,(R Z7128 u99 99),Z1829,Z1829⟩,Z2856,Z5121⟩,⟨⟨Z1025,Z6382,Z1025,Z1025⟩,⟨(R (R Z2212 u41 41) u47 47),Z7495,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,Z3292,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5404,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,Z6436,Z1111,Z1111⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7544 u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3352⟩,⟨⟨(R u1 Z195 1),(R (R Z5644 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,(R (R Z6626 u64 64) u104 104),Z1360,Z1360⟩,⟨(R u49 Z2532 49),(R (R Z7771 u99 99) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3818⟩,⟨⟨(R u12 Z516 12),Z5956,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1590 93),(R Z6860 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2757,Z4538⟩,⟨⟨Z931,(R Z6168 u64 64),Z931,Z931⟩,⟨(R u109 Z1905 109),(R Z7219 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2972 u60 60),Z5186⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5461 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,(R Z6482 u88 88),Z1154,Z1154⟩,⟨(R u46 (R u45 Z2335 45) 46),Z7614,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,Z3493⟩,⟨⟨(R u72 Z285 72),(R (R Z5714 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z6688 u64 64),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2586 49),(R Z7801 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4130⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z6004,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1712,Z6952,Z1712,Z1712⟩,Z2784,(R (R Z4612 u60 60) u124 124)⟩,⟨⟨Z982,Z6220,Z982,Z982⟩,⟨(R u103 Z2019 103),Z7275,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3044,(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5501,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,Z6556,Z1203,Z1203⟩,⟨(R u80 Z2471 80),(R (R Z7662 u88 88) u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3594⟩,⟨⟨(R u72 Z334 72),(R (R Z5780 u60 60) u124 124),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1493 93),Z6769,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2651,Z4270⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6046,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1791 u39 39),(R (R Z7015 u64 64) u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u103 Z2830 103),Z5077⟩,⟨⟨(R u28 Z1000 28),Z6288,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u109 Z2122 109),(R Z7370 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3208 u110 110),Z5330⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5603,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R Z6590 u99 99),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2513 113),(R Z7742 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3691⟩,⟨⟨Z459,(R Z5841 u106 106),Z459,Z459⟩,⟨(R u93 Z1534 93),(R (R Z6821 u88 88) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2680 u124 124),(R Z4342 u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6086,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R (R Z7137 u99 99) u104 104),Z1833,Z1833⟩,Z2871,(R Z5141 u106 106)⟩,⟨⟨(R Z1038 u88 88),(R Z6400 u64 64),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2225,(R Z7505 u88 88),Z2225,Z2225⟩,Z3304,(R Z5375 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5416 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,(R Z6456 u88 88),Z1119,Z1119⟩,⟨(R u109 Z2321 109),Z7559,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨(R u65 Z233 65),(R (R Z5650 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,(R Z6652 u64 64),Z1380,Z1380⟩,⟨(R u113 Z2552 113),(R Z7777 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3843⟩,⟨⟨Z554,Z5974,Z554,Z554⟩,⟨(R u93 Z1594 93),(R Z6873 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2769,Z4556⟩,⟨⟨Z936,(R Z6186 u88 88),Z936,Z936⟩,⟨Z1924,(R Z7248 u99 99),Z1924,Z1924⟩,(R Z2994 u124 124),(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5470 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1165,(R (R Z6492 u64 64) u88 88),Z1165,Z1165⟩,⟨(R u46 (R u45 Z2339 45) 46),(R (R Z7643 u88 88) u99 99),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,Z3500⟩,⟨⟨(R u72 Z289 72),(R Z5734 u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z6712 u64 64),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2590 49),(R Z7809 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u12 Z580 12),Z6012,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1736,(R Z6975 u88 88),Z1736,Z1736⟩,Z2796,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨Z988,Z6244,Z988,Z988⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z7319 u64 64),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,(R Z3048 u124 124),Z5298⟩⟩,⟨⟨⟨Z87,Z5516,Z87,Z87⟩,⟨Z1210,(R Z6566 u64 64),Z1210,Z1210⟩,⟨(R u49 Z2492 49),(R Z7669 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3632⟩,⟨⟨(R u103 Z345 103),(R Z5798 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1497 93),(R Z6778 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2660,Z4277⟩,⟨⟨(R u80 Z758 80),(R Z6056 u88 88),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1821,Z7029,Z1821,Z1821⟩,Z2840,Z5086⟩,⟨⟨(R u28 Z1004 28),(R Z6354 u88 88),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2151,(R Z7387 u64 64),Z2151,Z2151⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),Z5343⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5618 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1323 28),(R (R Z6598 u64 64) u99 99),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u113 Z2517 113),Z7748,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3758⟩,⟨⟨(R u12 Z472 12),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1555 29),(R Z6839 u99 99),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2713 113),Z4378⟩,⟨⟨Z883,Z6096,Z883,Z883⟩,⟨Z1837,(R (R Z7151 u64 64) u104 104),Z1837,Z1837⟩,(R (R Z2891 u88 88) u104 104),(R Z5158 u106 106)⟩,⟨⟨Z1042,Z6412,Z1042,Z1042⟩,⟨Z2242,(R Z7523 u104 104),Z2242,Z2242⟩,(R Z3312 u124 124),(R Z5383 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R (R Z6464 u88 88) u104 104),Z1140,Z1140⟩,⟨(R u109 Z2325 109),(R Z7589 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨Z256,Z5675,Z256,Z256⟩,⟨(R Z1407 u92 92),Z6660,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2556 113),(R Z7789 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3866⟩,⟨⟨(R Z560 u76 76),(R Z5984 u88 88),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u80 Z1642 80),(R Z6900 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2775,(R (R Z4578 u60 60) u124 124)⟩,⟨⟨Z967,(R Z6200 u99 99),Z967,Z967⟩,⟨Z1943,(R (R Z7257 u99 99) u104 104),Z1943,Z1943⟩,Z2999,(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5478 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R Z6540 u104 104),Z1193,Z1193⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7651 u64 64) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3527⟩,⟨⟨Z298,(R (R Z5740 u60 60) u124 124),Z298,Z298⟩,⟨(R u93 Z1485 93),(R Z6752 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2605 113),Z7818,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4216⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6024,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1760 u106 106),(R Z7000 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u103 Z2816 103),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨Z992,(R Z6258 u99 99),Z992,Z992⟩,⟨Z2042,(R Z7336 u88 88),Z2042,Z2042⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5554,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1222 u8 8),(R Z6574 u99 99),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u49 Z2505 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3641⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5804 u60 60) u124 124),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1505 29),Z6800,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2667,(R Z4288 u106 106)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z6068 u99 99),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1825,(R Z7108 u88 88),Z1825,Z1825⟩,Z2847,(R (R Z5099 u60 60) u124 124)⟩,⟨⟨Z1008,(R Z6370 u104 104),Z1008,Z1008⟩,⟨Z2197,(R Z7396 u64 64),Z2197,Z2197⟩,Z3259,(R Z5356 u106 106)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5623,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1343,(R Z6606 u104 104),Z1343,Z1343⟩,⟨(R u49 Z2523 49),Z7754,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3793⟩,⟨⟨Z502,Z5856,Z502,Z502⟩,⟨(R u29 Z1565 29),(R Z6847 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2731,Z4426⟩,⟨⟨Z908,Z6132,Z908,Z908⟩,⟨Z1860,Z7165,Z1860,Z1860⟩,(R u113 Z2927 113),(R Z5173 u106 106)⟩,⟨⟨(R u93 Z1077 93),(R Z6420 u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u12 Z2255 12),(R Z7532 u99 99),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3317,Z5389⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5401 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,Z6430,Z1101,Z1101⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7541 u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3328⟩,⟨⟨Z183,(R Z5636 u106 106),Z183,Z183⟩,⟨(R Z1357 u92 92),(R Z6618 u104 104),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2529 49),(R Z7768 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3811⟩,⟨⟨(R Z510 u106 106),(R (R Z5866 u60 60) u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1581 93),(R Z6856 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2749,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z925,Z6150,Z925,Z925⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z7207 u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,Z2965,Z5178⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5441,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R Z6476 u88 88),Z1146,Z1146⟩,⟨(R u46 (R u45 Z2332 45) 46),(R (R Z7604 u64 64) u99 99),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3488⟩,⟨⟨(R u72 Z275 72),(R (R Z5695 u60 60) u124 124),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1412,Z6680,Z1412,Z1412⟩,⟨(R u49 Z2577 49),(R Z7798 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3884⟩,⟨⟨(R u12 Z567 12),(R Z5998 u104 104),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6931 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2781,Z4600⟩,⟨⟨Z972,Z6212,Z972,Z972⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7270 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3041,Z5253⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5496 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),Z6550,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2435,(R (R (R Z7659 u64 64) u88 88) u99 99),Z2435,Z2435⟩,Z3547⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5758 u60 60) u124 124),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1490 93),(R Z6763 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2628,Z7846,Z2628,Z2628⟩,Z4256⟩,⟨⟨(R u80 Z708 80),Z6036,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1787 u39 39),(R Z7010 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u103 Z2827 103),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u28 Z997 28),Z6276,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z7361 u64 64),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3195,Z5323⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5595 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R Z6584 u99 99),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2510 113),(R Z7736 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3651⟩,⟨⟨(R u65 Z441 65),(R (R Z5811 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1531 93),Z6812,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2677,Z4330⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6080,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1830,(R Z7129 u104 104),Z1830,Z1830⟩,Z2859,Z5122⟩,⟨⟨Z1031,Z6386,Z1031,Z1031⟩,⟨Z2219,(R Z7500 u64 64),Z2219,Z2219⟩,Z3293,Z5369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5409 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,Z6444,Z1112,Z1112⟩,⟨(R u109 Z2318 109),(R (R Z7545 u64 64) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3353⟩,⟨⟨(R u65 Z221 65),Z5646,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1368 28),(R (R Z6628 u64 64) u104 104),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u113 Z2549 113),(R (R Z7772 u99 99) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3823⟩,⟨⟨(R u12 Z518 12),Z5958,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1591 93),(R (R Z6862 u64 64) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2762,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z932,Z6178,Z932,Z932⟩,⟨(R u109 Z1906 109),(R (R Z7230 u88 88) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2979,(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,(R Z6486 u88 88),Z1155,Z1155⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z7622 u64 64),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3495⟩,⟨⟨(R u72 Z286 72),(R Z5718 u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z6696,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2587 49),(R (R Z7802 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4146⟩,⟨⟨(R u12 Z574 12),Z6006,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1723,(R Z6958 u64 64),Z1723,Z1723⟩,Z2785,Z4616⟩,⟨⟨Z984,Z6224,Z984,Z984⟩,⟨(R u103 Z2023 103),Z7285,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z3045,Z5280⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5503 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1205,Z6558,Z1205,Z1205⟩,⟨(R u80 Z2480 80),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3613⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z5783 u60 60) u124 124),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1494 93),(R Z6770 u99 99),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2652 u60 60),Z4273⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6050,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1818,Z7017,Z1818,Z1818⟩,(R u103 Z2832 103),Z5079⟩,⟨⟨Z1001,(R Z6290 u64 64),Z1001,Z1001⟩,⟨(R u109 Z2128 109),(R Z7371 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3209 u110 110),(R Z5333 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5605 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R Z6592 u99 99),Z1307,Z1307⟩,⟨(R u113 Z2514 113),(R Z7743 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3696⟩,⟨⟨(R u12 Z460 12),(R Z5842 u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1535 93),(R Z6822 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2681,Z4354⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6088,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R Z7138 u99 99),Z1834,Z1834⟩,Z2877,(R (R Z5145 u60 60) u124 124)⟩,⟨⟨(R Z1039 u92 92),(R Z6402 u88 88),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2236 u99 99),(R Z7506 u88 88),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3305,Z5378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5417,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z6458 u88 88) u99 99),Z1128,Z1128⟩,⟨(R u109 Z2322 109),(R Z7571 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨Z244,Z5658,Z244,Z244⟩,⟨Z1400,Z6654,Z1400,Z1400⟩,⟨(R u113 Z2553 113),(R (R Z7781 u64 64) u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3847⟩,⟨⟨Z557,Z5978,Z557,Z557⟩,⟨(R u93 Z1595 93),Z6876,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2771,(R Z4564 u106 106)⟩,⟨⟨Z958,Z6194,Z958,Z958⟩,⟨Z1936,(R Z7249 u104 104),Z1936,Z1936⟩,(R (R Z2995 u106 106) u124 124),Z5208⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5474 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R Z6534 u99 99),Z1167,Z1167⟩,⟨(R u109 Z2409 109),(R (R Z7644 u88 88) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3501⟩,⟨⟨Z290,(R (R (R Z5735 u60 60) u106 106) u124 124),Z290,Z290⟩,⟨(R u29 Z1470 29),Z6714,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2591 49),(R Z7810 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z6014,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1737,(R (R Z6981 u64 64) u88 88),Z1737,Z1737⟩,Z2809,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨Z989,(R Z6246 u88 88),Z989,Z989⟩,⟨(R (R u103 Z2027 103) u104 104),Z7322,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z3049 u124 124),(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5518 u60 60) u124 124),Z88,Z88⟩,⟨Z1212,(R Z6568 u64 64),Z1212,Z1212⟩,⟨(R u49 Z2494 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3633⟩,⟨⟨(R u103 Z346 103),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1499 93),Z6793,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2661,Z4278⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z6062,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1822,(R Z7067 u64 64),Z1822,Z1822⟩,Z2843,Z5089⟩,⟨⟨Z1005,Z6362,Z1005,Z1005⟩,⟨Z2152,Z7390,Z2152,Z2152⟩,(R (R Z3237 u47 47) u61 61),(R Z5345 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R (R Z6600 u64 64) u99 99),Z1327,Z1327⟩,⟨(R u113 Z2519 113),Z7749,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩,⟨⟨(R u12 Z475 12),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1556 29),(R Z6840 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2714 113),Z4406⟩,⟨⟨Z904,Z6114,Z904,Z904⟩,⟨Z1838,Z7153,Z1838,Z1838⟩,(R (R Z2892 u88 88) u104 104),(R (R Z5162 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R Z6414 u99 99),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u12 Z2246 12),Z7524,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z3313 u124 124),Z5386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5436 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),(R Z6466 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2326 109),Z7590,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3434⟩,⟨⟨Z267,(R (R (R Z5690 u60 60) u106 106) u124 124),Z267,Z267⟩,⟨(R Z1408 u92 92),Z6664,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2557 113),(R (R Z7790 u64 64) u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3868⟩,⟨⟨(R Z561 u76 76),Z5990,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u80 Z1648 80),Z6901,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2776,(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z968,(R Z6202 u104 104),Z968,Z968⟩,⟨Z1956,(R Z7258 u99 99),Z1956,Z1956⟩,Z3012,Z5224⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5488 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),Z6542,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2420 109),(R (R (R Z7652 u88 88) u99 99) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3528⟩,⟨⟨Z300,(R (R Z5744 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1486 93),Z6754,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2612 113),(R Z7822 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6026 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1761,(R Z7002 u99 99),Z1761,Z1761⟩,Z2818,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨Z993,(R Z6260 u99 99),Z993,Z993⟩,⟨(R Z2051 u39 39),(R (R Z7342 u64 64) u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u109 (R u93 Z3147 93) 109),Z5314⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1224 u8 8),(R Z6576 u99 99),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u113 Z2506 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3642⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5807,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1527 93),(R Z6806 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2670,Z4298⟩,⟨⟨(R u80 Z813 80),(R Z6070 u104 104),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1826,(R (R Z7110 u88 88) u104 104),Z1826,Z1826⟩,Z2850,(R (R Z5112 u60 60) u124 124)⟩,⟨⟨(R u28 Z1009 28),(R Z6372 u104 104),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2198,(R Z7397 u64 64),Z2198,Z2198⟩,Z3260,Z5357⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5632 u106 106),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1353,(R Z6608 u104 104),Z1353,Z1353⟩,⟨(R u49 Z2524 49),(R Z7758 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3794⟩,⟨⟨(R Z506 u76 76),(R (R Z5857 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1567 29),(R (R Z6848 u99 99) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2734,(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z920,(R Z6134 u99 99),Z920,Z920⟩,⟨Z1864,(R Z7169 u64 64),Z1864,Z1864⟩,(R u113 Z2928 113),(R Z5174 u106 106)⟩,⟨⟨(R u93 Z1082 93),Z6422,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u12 Z2257 12),(R Z7534 u99 99),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3318,(R Z5397 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5402 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,Z6432,Z1107,Z1107⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z7542 u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3333⟩,⟨⟨(R u72 Z186 72),(R Z5637 u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1358,(R Z6620 u104 104),Z1358,Z1358⟩,⟨(R u49 Z2530 49),(R (R Z7769 u99 99) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3813⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5867 u60 60) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1582 93),(R Z6857 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2750,(R (R Z4504 u60 60) u124 124)⟩,⟨⟨Z926,Z6154,Z926,Z926⟩,⟨(R Z1870 u104 104),Z7208,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2968 u60 60),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5451 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1147 u88 88),(R Z6478 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z7605 u104 104),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3489⟩,⟨⟨(R u72 Z276 72),Z5697,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1414 28),Z6682,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2578 49),(R Z7799 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3885⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z6000 u104 104),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6950 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2782,Z4604⟩,⟨⟨Z979,Z6214,Z979,Z979⟩,⟨(R Z1975 u110 110),(R (R Z7271 u64 64) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3042,(R Z5261 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5499,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,Z6552,Z1200,Z1200⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7660 u88 88) u104 104),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3550⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1491 93),Z6766,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2649 u60 60),Z4258⟩,⟨⟨(R Z722 u110 110),Z6038,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1788 u39 39),(R Z7011 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2828,Z5074⟩,⟨⟨(R u28 Z998 28),Z6278,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z2056 u8 8),(R (R Z7362 u99 99) u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R Z3205 u110 110),(R (R Z5324 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5596,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R Z6586 u99 99),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2511 113),(R (R Z7740 u64 64) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3689⟩,⟨⟨(R u65 Z447 65),(R (R Z5814 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1532 93),(R Z6817 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2678 u124 124),Z4334⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6082,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1831,Z7130,Z1831,Z1831⟩,Z2867,(R (R Z5124 u60 60) u124 124)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z6392,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2221,(R (R Z7503 u88 88) u99 99),Z2221,Z2221⟩,Z3294,(R (R Z5370 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5412 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z6448 u64 64),Z1114,Z1114⟩,⟨(R u109 Z2319 109),Z7547,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357⟩,⟨⟨(R u65 Z226 65),(R (R Z5647 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1369 28),Z6636,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u113 Z2550 113),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3825⟩,⟨⟨(R u12 Z519 12),Z5962,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1592 93),Z6863,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2763,Z4546⟩,⟨⟨Z933,Z6180,Z933,Z933⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7231 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2990,(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5466 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,(R Z6488 u88 88),Z1158,Z1158⟩,⟨(R u46 (R u45 Z2337 45) 46),Z7625,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,Z3496⟩,⟨⟨(R u72 Z287 72),(R (R Z5722 u60 60) u124 124),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z6700 u64 64),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2588 49),(R Z7803 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4152⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z6008,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1734,(R (R Z6973 u88 88) u99 99),Z1734,Z1734⟩,Z2786,(R (R (R Z4663 u60 60) u106 106) u124 124)⟩,⟨⟨Z985,(R Z6232 u64 64),Z985,Z985⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z7286 u64 64),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,(R Z3046 u124 124),(R (R (R Z5295 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5506 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,Z6560,Z1206,Z1206⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z7667 u88 88),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3614⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5786 u60 60) u124 124),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1495 93),(R Z6771 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2653 u60 60),Z4274⟩,⟨⟨(R u80 Z755 80),Z6052,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1819,(R Z7021 u64 64),Z1819,Z1819⟩,(R u103 Z2833 103),(R Z5081 u106 106)⟩,⟨⟨Z1002,(R Z6292 u64 64),Z1002,Z1002⟩,⟨(R Z2133 u106 106),(R (R Z7376 u64 64) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3211,(R (R Z5337 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5608,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1321 28),(R Z6594 u99 99),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u113 Z2515 113),(R Z7745 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩,⟨⟨Z466,(R (R (R Z5844 u60 60) u106 106) u124 124),Z466,Z466⟩,⟨(R u93 Z1536 93),(R Z6823 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2682 49),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6092,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1835,(R (R Z7144 u64 64) u99 99),Z1835,Z1835⟩,(R (R Z2889 u88 88) u104 104),Z5148⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z6404 u88 88),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2237 u99 99),(R (R Z7511 u64 64) u88 88),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3306,(R (R Z5379 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5428 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,(R (R Z6460 u88 88) u99 99),Z1131,Z1131⟩,⟨(R u109 Z2323 109),(R Z7572 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩,⟨⟨Z247,(R (R Z5660 u60 60) u124 124),Z247,Z247⟩,⟨Z1403,Z6656,Z1403,Z1403⟩,⟨(R u113 Z2554 113),(R Z7782 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3854⟩,⟨⟨Z558,Z5980,Z558,Z558⟩,⟨Z1606,(R Z6877 u64 64),Z1606,Z1606⟩,Z2772,Z4568⟩,⟨⟨Z959,Z6196,Z959,Z959⟩,⟨Z1937,Z7250,Z1937,Z1937⟩,(R (R Z2996 u106 106) u124 124),Z5211⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5476,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,(R Z6536 u99 99),Z1172,Z1172⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7645 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3505⟩,⟨⟨Z291,(R Z5736 u106 106),Z291,Z291⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6715,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2602 113),(R (R Z7811 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z6016,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1751,(R Z6993 u104 104),Z1751,Z1751⟩,(R Z2810 u39 39),(R (R Z4700 u60 60) u124 124)⟩,⟨⟨Z990,(R Z6248 u88 88),Z990,Z990⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z7323 u99 99),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,(R Z3050 u124 124),(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5529 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1216,(R (R Z6570 u99 99) u104 104),Z1216,Z1216⟩,⟨(R u49 Z2495 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3635⟩,⟨⟨(R u72 Z380 72),(R Z5800 u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1502 29),(R Z6794 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2664,Z4280⟩,⟨⟨(R u80 Z807 80),Z6064,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1823,(R Z7087 u104 104),Z1823,Z1823⟩,Z2844,Z5092⟩,⟨⟨(R u28 Z1006 28),(R Z6366 u99 99),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2156,(R Z7391 u64 64),Z2156,Z2156⟩,Z3242,(R (R Z5349 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5621,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1341,(R Z6602 u104 104),Z1341,Z1341⟩,⟨(R u113 Z2521 113),Z7750,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3765⟩,⟨⟨Z478,Z5853,Z478,Z478⟩,⟨(R u29 Z1557 29),Z6841,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2719 113),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z906,Z6118,Z906,Z906⟩,⟨Z1858,(R Z7157 u64 64),Z1858,Z1858⟩,Z2893,Z5163⟩,⟨⟨(R u93 Z1070 93),(R Z6416 u99 99),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u12 Z2249 12),(R Z7530 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3315 u124 124),(R (R Z5387 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5438,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),(R Z6470 u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7596 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3460⟩,⟨⟨(R Z268 u8 8),(R Z5691 u106 106),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1409 u92 92),Z6668,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2558 113),(R (R Z7793 u64 64) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3875⟩,⟨⟨(R Z562 u76 76),Z5992,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6909 u104 104),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2777,Z4588⟩,⟨⟨Z969,(R Z6204 u104 104),Z969,Z969⟩,⟨Z1969,(R Z7259 u99 99),Z1969,Z1969⟩,Z3015,Z5231⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5490 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),Z6544,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7653 u88 88) u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3540⟩,⟨⟨(R Z321 u8 8),(R (R Z5747 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1487 93),(R Z6755 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2614 113),Z7825,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6028 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1762 u106 106),(R Z7004 u99 99),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u103 Z2819 103),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨(R u28 Z994 28),Z6268,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7353 u99 99),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u109 (R u93 Z3150 93) 109),Z5317⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5572,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1227 u8 8),(R Z6578 u99 99),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u113 Z2507 113),(R (R Z7733 u99 99) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3644⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5808 u60 60) u124 124),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1528 93),Z6808,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2673,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z6072 u104 104),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1827,(R Z7111 u88 88),Z1827,Z1827⟩,Z2852,Z5116⟩,⟨⟨Z1018,Z6378,Z1018,Z1018⟩,⟨Z2209,(R Z7489 u88 88),Z2209,Z2209⟩,Z3261,Z5358⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5633 u106 106),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1354 u92 92),(R Z6610 u104 104),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2525 49),Z7761,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3795⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5861 u60 60) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1568 29),(R Z6849 u99 99),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2736,Z4470⟩,⟨⟨Z921,(R Z6136 u99 99),Z921,Z921⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z7176 u88 88),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,(R u113 Z2933 113),(R (R (R Z5175 u60 60) u106 106) u124 124)⟩,⟨⟨(R u93 Z1083 93),Z6424,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u12 Z2260 12),(R (R Z7538 u64 64) u99 99),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3319,(R Z5398 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5403,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z6434,Z1108,Z1108⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7543 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3351⟩,⟨⟨(R Z191 u76 76),Z5638,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1359 u92 92),(R Z6624 u104 104),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2531 49),(R (R Z7770 u99 99) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3816⟩,⟨⟨Z512,Z5954,Z512,Z512⟩,⟨(R u93 Z1583 93),(R Z6858 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2754,Z4516⟩,⟨⟨Z927,Z6156,Z927,Z927⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7217,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2969 u60 60),(R (R Z5184 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,Z5455,Z35,Z35⟩,⟨Z1148,(R Z6480 u88 88),Z1148,Z1148⟩,⟨(R u46 (R u45 Z2334 45) 46),(R (R Z7611 u64 64) u104 104),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3491⟩,⟨⟨(R u72 Z277 72),(R (R Z5699 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z6684,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2579 49),(R Z7800 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4126⟩,⟨⟨(R u12 Z569 12),Z6002,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6951 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2783,Z4608⟩,⟨⟨Z980,Z6216,Z980,Z980⟩,⟨(R (R Z1976 u104 104) u110 110),Z7272,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3043,Z5264⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5500 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1202,Z6554,Z1202,Z1202⟩,⟨(R u80 Z2468 80),(R (R Z7661 u88 88) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3589⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5776 u60 60) u124 124),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1492 93),(R Z6767 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2650 u60 60),Z4262⟩,⟨⟨Z724,Z6040,Z724,Z724⟩,⟨Z1789,(R Z7013 u104 104),Z1789,Z1789⟩,(R u103 Z2829 103),Z5075⟩,⟨⟨Z999,Z6280,Z999,Z999⟩,⟨(R u109 Z2121 109),(R (R Z7369 u64 64) u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3207 u110 110),Z5325⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5601 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R Z6588 u99 99),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2512 113),(R Z7741 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3690⟩,⟨⟨Z455,(R (R (R Z5840 u60 60) u106 106) u124 124),Z455,Z455⟩,⟨(R u93 Z1533 93),(R Z6819 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2679 u124 124),Z4336⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6084,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1832,(R Z7136 u64 64),Z1832,Z1832⟩,Z2868,(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z6398 u64 64),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2222,(R (R Z7504 u88 88) u104 104),Z2222,Z2222⟩,Z3299,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5413,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,(R Z6454 u88 88),Z1117,Z1117⟩,⟨(R u109 Z2320 109),(R Z7556 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩,⟨⟨(R u65 Z232 65),Z5648,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1370 28),Z6648,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u113 Z2551 113),(R Z7776 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3830⟩,⟨⟨(R u12 Z522 12),Z5964,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1593 93),(R Z6868 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2768,Z4553⟩,⟨⟨Z934,Z6182,Z934,Z934⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7237 u64 64) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2993 u106 106) u124 124),(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5469,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,(R (R Z6490 u64 64) u88 88),Z1160,Z1160⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z7629 u64 64),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3498⟩,⟨⟨(R u72 Z288 72),(R Z5732 u106 106),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z6708 u64 64),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2589 49),(R (R Z7807 u64 64) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4156⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z6010,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1735,(R (R Z6974 u88 88) u104 104),Z1735,Z1735⟩,Z2787,(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z986,Z6242,Z986,Z986⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z7312 u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,(R Z3047 u124 124),(R Z5296 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5507 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1208,Z6564,Z1208,Z1208⟩,⟨(R u49 Z2490 49),(R Z7668 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3615⟩,⟨⟨(R u103 Z342 103),(R (R Z5787 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1496 93),Z6772,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2654 u60 60),Z4276⟩,⟨⟨(R u80 Z756 80),(R Z6054 u88 88),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1820,(R Z7026 u64 64),Z1820,Z1820⟩,Z2835,(R (R Z5085 u60 60) u124 124)⟩,⟨⟨(R u28 Z1003 28),Z6350,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2150,(R Z7382 u64 64),Z2150,Z2150⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),Z5342⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5614 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z1322 28),(R Z6596 u99 99),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u113 Z2516 113),(R (R Z7747 u64 64) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩,⟨⟨(R u12 Z471 12),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1553,(R (R Z6828 u64 64) u88 88),Z1553,Z1553⟩,(R u113 Z2708 113),Z4374⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6094,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1836,(R Z7145 u104 104),Z1836,Z1836⟩,(R (R Z2890 u88 88) u104 104),(R (R Z5154 u60 60) u124 124)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z6410,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2241 u99 99),(R Z7522 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R Z3311 u124 124),Z5380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,(R (R Z6462 u88 88) u104 104),Z1139,Z1139⟩,⟨(R u109 Z2324 109),(R (R Z7577 u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩,⟨⟨Z255,(R (R Z5669 u60 60) u124 124),Z255,Z255⟩,⟨Z1406,Z6658,Z1406,Z1406⟩,⟨(R u113 Z2555 113),(R (R Z7786 u64 64) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3861⟩,⟨⟨(R Z559 u76 76),(R Z5982 u88 88),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6894,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2774,Z4576⟩,⟨⟨Z960,(R Z6198 u99 99),Z960,Z960⟩,⟨Z1940,Z7251,Z1940,Z1940⟩,(R (R Z2998 u106 106) u124 124),Z5218⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5477,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1187,(R Z6538 u104 104),Z1187,Z1187⟩,⟨(R u109 Z2411 109),(R Z7646 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3506⟩,⟨⟨Z293,(R Z5737 u106 106),Z293,Z293⟩,⟨(R u93 Z1484 93),Z6748,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2603 113),(R (R Z7816 u64 64) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4184⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z6018,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1759 u106 106),Z6994,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2815,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u28 Z991 28),Z6256,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z7324 u104 104),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z3051,Z5306⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5548 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1219,(R (R Z6572 u99 99) u104 104),Z1219,Z1219⟩,⟨(R u49 Z2498 49),(R Z7680 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3639⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5802,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1503 29),(R Z6798 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2666,(R Z4286 u106 106)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z6066 u99 99),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1824,(R Z7106 u64 64),Z1824,Z1824⟩,Z2846,Z5093⟩,⟨⟨(R u28 Z1007 28),(R Z6368 u99 99),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2189,(R Z7394 u64 64),Z2189,Z2189⟩,Z3258,Z5353⟩⟩,⟨⟨⟨Z141,(R (R Z5622 u60 60) u124 124),Z141,Z141⟩,⟨Z1342,(R Z6604 u104 104),Z1342,Z1342⟩,⟨Z2522,(R Z7753 u64 64),Z2522,Z2522⟩,Z3767⟩,⟨⟨Z491,(R (R Z5854 u60 60) u124 124),Z491,Z491⟩,⟨(R u29 Z1564 29),Z6842,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2720 113),Z4422⟩,⟨⟨Z907,(R Z6124 u88 88),Z907,Z907⟩,⟨Z1859,(R Z7162 u64 64),Z1859,Z1859⟩,(R u113 Z2921 113),(R Z5172 u106 106)⟩,⟨⟨(R u93 Z1076 93),(R Z6418 u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u12 Z2251 12),(R (R Z7531 u99 99) u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z3316 u124 124),Z5388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5439,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),(R Z6472 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R (R Z7597 u99 99) u104 104),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3463⟩,⟨⟨(R Z269 u8 8),Z5693,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1410 u92 92),(R Z6672 u64 64),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2575,(R (R Z7796 u64 64) u99 99),Z2575,Z2575⟩,Z3880⟩,⟨⟨(R Z563 u76 76),(R Z5994 u99 99),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6910,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2778,(R Z4594 u106 106)⟩,⟨⟨Z970,Z6206,Z970,Z970⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z7264 u64 64) u99 99),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3018,Z5234⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5491 u60 60) u106 106) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),Z6546,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7654 u88 88) u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3545⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5750 u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1488 93),(R Z6756 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2616 113),Z7835,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4250⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6032,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1763 u106 106),(R (R Z7008 u64 64) u99 99),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u103 Z2821 103),Z5062⟩,⟨⟨Z995,Z6272,Z995,Z995⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z7354 u104 104),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u109 (R u93 Z3151 93) 109),Z5318⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5578 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R Z6580 u99 99),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u113 Z2508 113),(R Z7734 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3645⟩,⟨⟨Z406,Z5809,Z406,Z406⟩,⟨(R u93 Z1529 93),(R Z6809 u99 99),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2675 u124 124),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z6074,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1828,(R (R Z7117 u64 64) u88 88),Z1828,Z1828⟩,Z2853,Z5118⟩,⟨⟨Z1019,Z6380,Z1019,Z1019⟩,⟨(R (R Z2211 u41 41) u47 47),(R Z7493 u104 104),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,Z3263,(R (R Z5360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5634 u106 106),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1355 u92 92),(R Z6612 u104 104),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2526 49),(R Z7762 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3799⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5863 u60 60) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1569 29),(R Z6850 u99 99),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2742,Z4476⟩,⟨⟨Z923,(R Z6140 u104 104),Z923,Z923⟩,⟨(R (R Z1866 u99 99) u104 104),Z7181,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z2942,(R Z5176 u106 106)⟩,⟨⟨Z1091,Z6426,Z1091,Z1091⟩,⟨Z2273,(R Z7539 u104 104),Z2273,Z2273⟩,Z3320,(R Z5399 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22595 ok22595)
