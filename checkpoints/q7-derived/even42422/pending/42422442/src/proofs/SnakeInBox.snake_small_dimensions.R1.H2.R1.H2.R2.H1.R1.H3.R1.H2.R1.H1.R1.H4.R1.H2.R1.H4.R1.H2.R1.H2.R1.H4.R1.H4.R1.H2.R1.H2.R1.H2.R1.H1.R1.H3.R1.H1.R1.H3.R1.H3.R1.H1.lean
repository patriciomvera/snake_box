import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s36655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 1153002877057794068) (lf 57349)) (node (lf 29140078370853) (lf 86864103194652) (lf 9445831971600308535400) (lf 29140078370853)) (node (lf 15503794375) (lf 139651667968076) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 135250333057104) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605864921497911300) (lf 107212047613968) (lf 1107967979624726550) (lf 79791760605864921497911300)) (node (lf 130304812884109) (lf 918821190502776862) (lf 130304812884109) (lf 130304812884109)) (node (lf 122059348295822) (lf 137998105182220) (lf 122059348295822) (lf 122059348295822)) (node (lf 13503521126143666995246) (lf 6125057697579801018376) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1140973577) (lf 112155286634531) (lf 828753595465138214) (lf 1140973577)) (node (lf 103916265447589) (lf 864790088797028392) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 1130493676490096662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980628) (lf 666609715228344332) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026205551422750854) (lf 1135039060579942512) (lf 134148203872324) (lf 7896026205551422750854)) (node (lf 2056383) (lf 7822320302841473335342) (lf 2056383) (lf 2056383)) (node (lf 123709958095064) (lf 1107976778201088038) (lf 123709958095064) (lf 123709958095064)) (node (lf 70926084087873) (lf 9445408583757311688718) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1335435) (lf 3424599) (lf 8707908119275567382548) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 327708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 1130480481410842632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 1130534363923857512) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 7969741127546529169444) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 9297942726354516951070) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078755344) (lf 738675560569667598) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856946257) (lf 9445480638052814864392) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 1008900885470511148) (lf 1062940778772955174) (lf 79724190736521)) (node (lf 65424767508503) (lf 12885426216) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 1130534358420930582) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 6789140486433576091660) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5973155861) (lf 783705503087001616) (lf 1153055653616320580) (lf 5973155861)) (node (lf 16980123837) (lf 9298113875234985246772) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1130534360702631992) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 972855590743736334) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 8707601875600417259542) (lf 9463472261)) (node (lf 7046766631) (lf 918833285130780700) (lf 7046766631) (lf 7046766631)) (node (lf 118760746303624) (lf 137997836746760) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727060930637) (lf 1153059509691744372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552868493) (lf 131952334995484) (lf 90165322743844) (lf 112711552868493)) (node (lf 7583686673) (lf 8265060166213724373022) (lf 7583686673) (lf 7583686673)) (node (lf 134704738771155) (lf 1130533258372415502) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584161873) (lf 1152996279988027400) (lf 7584161873) (lf 7584161873))) (node (node (lf 3557007381) (lf 1080962877555081268) (lf 1153022668267094072) (lf 3557007381)) (node (lf 135802505322647) (lf 1080980466318344232) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241820749) (lf 972867689868099620) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 9076626823570268815372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 855771350710796430) (lf 9297933711458680799248) (lf 9445795924111591833670) (lf 855771350710796430)) (node (lf 9371810785588483047582) (lf 112163071557696) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315726437) (lf 134150821412932) (lf 7315726437) (lf 7315726437)) (node (lf 3162383) (lf 7969669061156398088212) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3342711) (lf 891795194289618966) (lf 4764917767)) (node (lf 15772000427) (lf 1080976068271767580) (lf 15772000427) (lf 15772000427)) (node (lf 59929625468997) (lf 1130481581190922252) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091565) (lf 8559955857719852957704) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 87420906365063) (lf 900806791725080606) (lf 1062939679261327396) (lf 87420906365063)) (node (lf 12282405043) (lf 864785690750451752) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 1130512368053829652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 8707836055084459556872) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 1144024269602144328) (lf 8707908139066776682552) (lf 5838921751)) (node (lf 11511056563710617616424) (lf 8855301941074556616748) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843423) (lf 91269867536422) (lf 1843423) (lf 1843423)) (node (lf 141304358953199) (lf 1071933684510752780) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 794653) (lf 7896125277042280857616) (lf 1108015258624950352) (lf 794653)) (node (lf 1630403) (lf 117661166649416) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611172) (lf 1098987171132375110) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3211559) (lf 747678907372978196) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 9002902902068126203924) (lf 548871)) (node (lf 88255274414894044026257412) (lf 864777994168942620) (lf 9076897092324469669996) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 131955623329876) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 1044953871208480856) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 783715955024183312) (lf 9076770944255903072278) (lf 900799099506311300)) (node (lf 1062952877763674252) (lf 10603528222) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978770662473870) (lf 1130531059214909452) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194343) (lf 738665111048454152) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 123156241842216) (lf 9076626837863919976486) (lf 5435957263)) (node (lf 134702591025301) (lf 12080021544) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 85222218039318) (lf 6510288983) (lf 6510288983)) (node (lf 9298262528114529304756) (lf 8707529812508821061644) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5972877333) (lf 79167521783824) (lf 1062968266563715140) (lf 5972877333)) (node (lf 1400987) (lf 8855355985369596788782) (lf 1400987) (lf 1400987)) (node (lf 140752589652184) (lf 138001057873976) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304358904001) (lf 7305649321597894688782) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 9003074038853966594068) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 918828887084204060) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 698140414741495816) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582792) (lf 1153059508886437992) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 24740957921293) (lf 10939072540) (lf 9002758795676143108132) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 98966650126366) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 1130504671069667342) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 7969822176946659196936) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731948680) (lf 11543273516) (lf 9002983976757023670310) (lf 9731948680)) (node (lf 93696104730989123407757334) (lf 963880277192015912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 1153006726825377814) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 7969732107153134878732) (lf 2056315) (lf 2056315))) (node (node (lf 5973155849) (lf 918813493921382416) (lf 1062958370958999622) (lf 5973155849)) (node (lf 8523341879) (lf 7896071254737473241142) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 108862053597252) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 1044913185855504398) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 6789149499130388987926) (lf 11074117765)) (node (lf 3825541157) (lf 1135006070465789980) (lf 3825541157) (lf 3825541157)) (node (lf 1679563) (lf 1130531058946473992) (lf 1679563) (lf 1679563)) (node (lf 110016824881924623630630956) (lf 5460875831733246869512) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7527046280383705464964) (lf 1597468) (lf 1071946878650187812) (lf 7527046280383705464964)) (node (lf 4362444817) (lf 116558836432926) (lf 4362444817) (lf 4362444817)) (node (lf 134704738771093) (lf 1107970730014720014) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363561) (lf 8707754990291166740488) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136283283) (lf 1008911880586788928) (lf 8707755016679445807160) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 1080981565829988392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 1062939682415673380) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 972854491232108556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140077751713934) (lf 95667175669776) (lf 1062968266563715152) (lf 8191210140077751713934)) (node (lf 8657575993) (lf 9371909865326282195008) (lf 8657575993) (lf 8657575993)) (node (lf 7852630117) (lf 140747891277892) (lf 7852630117) (lf 7852630117)) (node (lf 3326223) (lf 9076473705580984451092) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 1062931982679834646) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 14227767324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120960038027404) (lf 1130485979237498892) (lf 120960038027404) (lf 120960038027404)) (node (lf 130307497500845) (lf 9445399573259522048008) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671497359) (lf 1080971123556745246) (lf 1153011673150914596) (lf 10671497359)) (node (lf 16308920467) (lf 1080958476085461032) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881991) (lf 1130522263658627092) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329415221) (lf 8781695088973470040072) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488019) (lf 13691805772) (lf 9076861034940148318264) (lf 100615985488019)) (node (lf 12886417590) (lf 8855337969871575646252) (lf 12886417590) (lf 12886417590)) (node (lf 17114587351) (lf 91269867634726) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 8707836057283482812428) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 532497) (lf 9298077826646756917264) (lf 1153055653616320592) (lf 532497)) (node (lf 97926681115943860034904130) (lf 138551887888456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 1153030366660919366) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 828743700665794580) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1062930883168305172) (lf 1204357)) (node (lf 810742502000967812) (lf 94560953106460) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 138552827412566) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 1071975468972752984) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 109960827576452) (lf 878307490117713936) (lf 9003074039953478221846) (lf 109960827576452)) (node (lf 3154436111) (lf 7084324430306089467934) (lf 3154436111) (lf 3154436111)) (node (lf 53331750395921) (lf 1130534357749841932) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 9445471630853560107016) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 1597480) (lf 1044926379994939430) (lf 44531361882121)) (node (lf 9002857885867424759972) (lf 1008906378532012072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764553) (lf 137998776270870) (lf 119311441764553) (lf 119311441764553)) (node (lf 65428660084791) (lf 6124994649384040972300) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3825393673) (lf 954842291477118992) (lf 1062977062656868420) (lf 3825393673)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 138001057972280) (lf 827427) (lf 827427)) (node (lf 141304224555201) (lf 8707601871202370748430) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 9445831925420820168724) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1144008871808172060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 1130494775062216712) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1108015261108060268) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000833945388945089052676) (lf 95668450738204) (lf 7305739405685070168100) (lf 81000833945388945089052676)) (node (lf 4362461229) (lf 8855256897381701435422) (lf 4362461229) (lf 4362461229)) (node (lf 16309182611) (lf 1130512367651176462) (lf 16309182611) (lf 16309182611)) (node (lf 70926084186217) (lf 9076626821371245559816) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013707411) (lf 900815593925050414) (lf 9076861025044543668262) (lf 12013707411)) (node (lf 105015777091751) (lf 1135017065582231592) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 9445471633052583362572) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 1080943082922639376) (lf 1153030364848586822) (lf 1302683)) (node (lf 12953575583) (lf 7896125297933001785398) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 118757658394692) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 8707908115977032499214) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 9076545764274534137878) (lf 1006706695)) (node (lf 57728185999397) (lf 918839882200645660) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663115) (lf 1130534357481406472) (lf 1663115) (lf 1663115)) (node (lf 132507057873101) (lf 9445372551661757775880) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 107212987236382) (lf 7969885242734605287460) (lf 1171471)) (node (lf 7583834153) (lf 123155906297886) (lf 7583834153) (lf 7583834153)) (node (lf 1098997070630109332) (lf 1130493676355878932) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140753663541480) (lf 972852292208951304) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 116560313360530) (lf 13087801408) (lf 1044936275599687736) (lf 116560313360530)) (node (lf 1515577) (lf 1135039055815114792) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 1098968479434702884) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 1152998479011282956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509813789) (lf 7379562399781945344016) (lf 1153040260453302352) (lf 6509813789)) (node (lf 106115624304824) (lf 138551351017536) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 972886381565771846) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 7305649324896429572116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 8560181045397803286550) (lf 13355835527)) (node (lf 7315234829) (lf 1135039055815114780) (lf 7315234829) (lf 7315234829)) (node (lf 129757137707148) (lf 1130494775330652172) (lf 129757137707148) (lf 129757137707148)) (node (lf 8855504637150434525356) (lf 7305586267904576503816) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480967) (lf 1134996726899245086) (lf 9076770951952484466724) (lf 10671480967)) (node (lf 64325255864357) (lf 900815587817930792) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 1130533258775068692) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101522781798452) (lf 8781713103371979554824) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 118208171532423) (lf 14362894422) (lf 1062958370958917700) (lf 118208171532423)) (node (lf 1564861) (lf 116559775957036) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 1044926383417786406) (lf 17114587295) (lf 17114587295)) (node (lf 2105473) (lf 9003074034455920082956) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 117657408552976) (lf 9445777919608686968920) (lf 303139)) (node (lf 97926681115943859833552900) (lf 116561923440716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 127553751547984) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 9002839851673342902292) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1153002877057892372) (lf 1204359)) (node (lf 8412526040113556504708) (lf 109955994943516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 139654889193596) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960348811304) (lf 1153059507812696152) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11476770955) (lf 1080953530431176720) (lf 6789149506826970382372) (lf 11476770955)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 1153006726154289164) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 747672310303211528) (lf 17114718383) (lf 17114718383))) (node (node (lf 139273) (lf 810742501865848876) (lf 8781541983078813581350) (lf 139273)) (node (lf 9002857885867424645268) (lf 918839882200645672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374647496) (lf 1130531059885998102) (lf 119311374647496) (lf 119311374647496)) (node (lf 113039213249465437307715638) (lf 675616915288408076) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 466965) (lf 711647908646338576) (lf 1153049056546455620) (lf 466965)) (node (lf 4094009373) (lf 109963242962996) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 1130531062167699512) (lf 843811) (lf 843811)) (node (lf 1157564759124213952) (lf 828740402130911246) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 7305649325995941199894) (lf 4630618117)) (node (lf 22542605918217) (lf 954858784151683100) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 137997836648456) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1130537662861443182) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 112163272884252) (lf 8707691955289546227748) (lf 95117487743115)) (node (lf 3154452497) (lf 105563719991326) (lf 3154452497) (lf 3154452497)) (node (lf 48933972254741) (lf 1130522263255973902) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657969261) (lf 1044909887320522760) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161436819) (lf 1080959579020197934) (lf 1044936275599589432) (lf 14161436819)) (node (lf 135802102669479) (lf 1080976068271767592) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131)) (node (lf 70926889558125) (lf 828739302619283468) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663780156267462668) (lf 7527046280379342618640) (lf 9076843028238220197958) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 129752774836292) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 6789077440436839301140) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3162487) (lf 7969822184643240591382) (lf 1543626759)) (node (lf 7046766601) (lf 12885426204) (lf 7046766601) (lf 7046766601)) (node (lf 59928551710789) (lf 1130538755527983112) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 666607516205088776) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961448981879765196806) (lf 810737553727979550) (lf 9076689887159191650340) (lf 9961448981879765196806)) (node (lf 11216124835161132302352) (lf 139648580960286) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 65426915254343) (lf 1130504671472320532) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 1098953083654373384) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1153022668267192376) (lf 1237015)) (node (lf 3825655849) (lf 7084333445201925619756) (lf 3825655849) (lf 3825655849)) (node (lf 6510338135) (lf 1153011674963247140) (lf 6510338135) (lf 6510338135)) (node (lf 69826975227967) (lf 9445624755439914237964) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 4362330129) (lf 9371810759746200797200) (lf 1108013059601662032) (lf 4362330129)) (node (lf 140750441922744) (lf 112163608428616) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 1062958374113345606) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 8707601874500905631764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3408255) (lf 972859988790345750) (lf 1122313)) (node (lf 130303739125901) (lf 783713199668396062) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966907023) (lf 137998105083916) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 8707538817509052563464) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 107213926793256) (lf 9003056033251550101540) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 11677319208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571270) (lf 1130537656821645332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 9445804897225986129928) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963857191810515078) (lf 1135030264486920288) (lf 118753162035268) (lf 963857191810515078)) (node (lf 2056381) (lf 7379562416274619760686) (lf 2056381) (lf 2056381)) (node (lf 8657838161) (lf 1071947981182058534) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743041) (lf 5534689832924518449166) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1351843) (lf 131951059927056) (lf 9076861061328427384936) (lf 1351843)) (node (lf 12027736542807803314182) (lf 123158993305676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 130852286480464) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 972858889278619668) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 891794095449096212) (lf 90117)) (node (lf 88255274414894044227608610) (lf 774706000279355420) (lf 9445840978799563292776) (lf 88255274414894044227608610)) (node (lf 13490512007) (lf 8855401042256591503444) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 138005219033168) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 878288798419763216) (lf 1153003976569520150) (lf 110510650499207)) (node (lf 846771849111306380) (lf 963857187447570462) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130855441318030) (lf 972862741059141644) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503584177088541540398) (lf 6789140484234552836104) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1140973577) (lf 112163272884264) (lf 828753596270444582) (lf 1140973577)) (node (lf 103916265447573) (lf 900818886352863272) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 747682760361295894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 7305577262904345001996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 188437) (lf 16912769148) (lf 135247849717828) (lf 188437)) (node (lf 1466539) (lf 8855337970971087274030) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942040) (lf 1130538757541249062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002337) (lf 6125057700878335901710) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597579) (lf 3490135) (lf 8781695095570539806740) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 138546786926620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852101) (lf 698136016694919176) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957033582820) (lf 1099005862830047336) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 8560036937906308562980) (lf 1155085)) (node (lf 131403384938639) (lf 7527082316872943042590) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078722576) (lf 1130493675953225742) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584211053) (lf 828737102790721544) (lf 7584211053) (lf 7584211053))) (node (node (lf 79724123619464) (lf 1008913530458210348) (lf 1071947978161913894) (lf 79724123619464)) (node (lf 65424633159703) (lf 1135012667535654952) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 1130537656955863062) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 738667309266403340) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 466953) (lf 810727101253877776) (lf 1153056753127964740) (lf 466953)) (node (lf 12685058221) (lf 123157382692916) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1130537659237564472) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1044913185855406094) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 8781388851895389683734) (lf 10000343173)) (node (lf 31338833174537) (lf 954862082686615580) (lf 31338833174537) (lf 31338833174537)) (node (lf 127556839325832) (lf 972862740790706184) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930605) (lf 1153059509825962102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835717) (lf 131954482479132) (lf 972867685371641892) (lf 112711552835717)) (node (lf 4362444841) (lf 8855355976573503766558) (lf 4362444841) (lf 4362444841)) (node (lf 119311307530389) (lf 1071941932995690510) (lf 119311307530389) (lf 119311307530389)) (node (lf 8657969233) (lf 891787498379329544) (lf 8657969233) (lf 8657969233))) (node (node (lf 5704491029) (lf 12080930868) (lf 891813886658396216) (lf 5704491029)) (node (lf 135801968320663) (lf 14227767336) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1130522264732368932) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 9445561705045130936332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999886538786652302) (lf 9371720687753653223440) (lf 9445831952908610863174) (lf 999886538786652302)) (node (lf 1581121) (lf 9371864829330008408128) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 138005084799044) (lf 7852597349) (lf 7852597349)) (node (lf 3211535) (lf 8559964871516177481748) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 82468741349398) (lf 4765048839)) (node (lf 11745452171) (lf 13690830876) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 698139315498287116) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 8707529810309797806088) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387271) (lf 918841536971112478) (lf 1071946878650286116) (lf 96216999387271)) (node (lf 12148170899) (lf 900814488306286632) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 85222083919892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 9076770936559321677832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327059) (lf 1008918479804039244) (lf 9003056044246666379320) (lf 30238650327059)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114603743) (lf 137999849914406) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887647) (lf 1098955282677628940) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4362313745) (lf 8265060158517142978576) (lf 1153051255569743952) (lf 4362313745)) (node (lf 1663171) (lf 123158724870216) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1130537660177088582) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 8707610881700160389140) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 9445624759837960749076) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 963857187447488540) (lf 9445840982098098176110) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 138552693194836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 1130531064315183192) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 878297594512916496) (lf 8707908120375079010326) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 1144001175226744862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 1062934733606715404) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 8560027915313891016712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957263) (lf 131948911853603) (lf 891803990382641190) (lf 5435957263)) (node (lf 103915996881045) (lf 864791188308672552) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401673) (lf 137998776172566) (lf 5973401673) (lf 5973401673)) (node (lf 1135041811574325428) (lf 9002677717688710758412) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 188425) (lf 783705503086903312) (lf 1071975465952673860) (lf 188425)) (node (lf 2056363) (lf 9298077843139431333934) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 891813891691561016) (lf 843877) (lf 843877)) (node (lf 141304358772929) (lf 738668409583337486) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3514795) (lf 9076861015148939018260) (lf 1089541)) (node (lf 819750800901554310) (lf 1008900880973791260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 738675560167014408) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033566408) (lf 1071986464089030764) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 42333143965709) (lf 13086556188) (lf 9076545771971115532324) (lf 42333143965709)) (node (lf 1071961176664260750) (lf 7084369466302363254814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 85221681168398) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202577) (lf 8560117987306438590472) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9731932296) (lf 1135014320024813612) (lf 8707908129171172032550) (lf 9731932296)) (node (lf 101717107957927) (lf 1008916274136809512) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 1153059503383511062) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 8560027917512914272268) (lf 1024123) (lf 1024123))) (node (node (lf 10330573028832359645192) (lf 954842291477217296) (lf 1071965570347958342) (lf 10330573028832359645192)) (node (lf 8523341855) (lf 105565330604086) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 138001997414468) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1071934784022380558) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 747680006079299606) (lf 11074183301)) (node (lf 2751766537) (lf 963870381587218460) (lf 2751766537) (lf 2751766537)) (node (lf 15772262603) (lf 1062934733338279944) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 5534662808028219293704) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891648401546) (lf 138549404860444) (lf 1107975676206022692) (lf 918828891648401546)) (node (lf 7583834157) (lf 8855401012569777553438) (lf 7583834157) (lf 7583834157)) (node (lf 1098999269854716114) (lf 1153059502846640142) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 141303419347177) (lf 9002902895471056437256) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136283269) (lf 1008913531800387648) (lf 9002902921859335503928) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 14362001448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1130533259848810532) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131196) (lf 1044912086343778316) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 253981) (lf 7822230214356251344912) (lf 1071975465952673872) (lf 253981)) (node (lf 1056833) (lf 8855446067257749012544) (lf 1056833) (lf 1056833)) (node (lf 7315693637) (lf 140754333728836) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 9445408587055846572052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 1107967979624628246) (lf 13355786375)) (node (lf 1417261) (lf 14362001436) (lf 1417261) (lf 1417261)) (node (lf 129756131049612) (lf 738675560435449868) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104127393965) (lf 6124994647185017716744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745239183) (lf 10940039198) (lf 8560262117887677497380) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 1135001672419213352) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653084887) (lf 1044920335634071572) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727329300565) (lf 9003056017858387312648) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118208171532435) (lf 1135019269370642508) (lf 108857020432452) (lf 118208171532435)) (node (lf 12886417588) (lf 109962706092076) (lf 12886417588) (lf 12886417588)) (node (lf 14967038111) (lf 137999850012710) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 8707908114877520871436) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 794641) (lf 9371864802941729341456) (lf 1153056753127964752) (lf 794641)) (node (lf 97926090784102505085681668) (lf 139651399532616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 1153059506604736582) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 7969822183543728963604) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1071938082557263892) (lf 1335429)) (node (lf 1026919682631049378) (lf 95660598951964) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 139652339056726) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040680) (lf 1130534362850115672) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1138699) (lf 918841536031588368) (lf 9076861016248450646038) (lf 1138699)) (node (lf 7449468967) (lf 7527046288075924013086) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418129) (lf 1130537656284774412) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 6789149491433807593480) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 139277) (lf 138549404860456) (lf 1153012772662444070) (lf 139277)) (node (lf 9002857885867424759956) (lf 12214255656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 972862741730230294) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 6789077436038792790028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972877321) (lf 1008885487810871312) (lf 1071984262045827140) (lf 5972877321)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 972878684984377400) (lf 876647) (lf 876647)) (node (lf 141303419248833) (lf 8781388847497343172622) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 6125057705276382412822) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 810743593928343580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 828747552714588168) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1130538762238869612) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 98966985670684) (lf 828752496758816804) (lf 81000834017446539126980612)) (node (lf 3154485265) (lf 100066161770526) (lf 3154485265) (lf 3154485265)) (node (lf 8929188018558074372242) (lf 85221681266702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695761) (lf 891787497708224520) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 918829992434565166) (lf 891813885987291192) (lf 14161191059)) (node (lf 105015777091735) (lf 1144024264971190312) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056403) (lf 1130504672546062372) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 8560036924712169029644) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 9664004112) (lf 8560262136579375169606) (lf 1269907)) (node (lf 17114341567) (lf 112162400469046) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 138003205521476) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 9003074035555431710734) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3195253) (lf 9445480645749396258838) (lf 1543577607)) (node (lf 57727112224777) (lf 954868679756480540) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 1098963530357309448) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 5534689829625983565832) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81604190059559036492267526) (lf 774708756708950046) (lf 8560181053094384680996) (lf 81604190059559036492267526)) (node (lf 7583834129) (lf 131951999451166) (lf 7583834129) (lf 7583834129)) (node (lf 1098999269653364884) (lf 747682760227078164) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753663525096) (lf 1044909887320621064) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 954862087049461892) (lf 918844280247222307) (lf 1062950674377605176) (lf 954862087049461892)) (node (lf 35737953558581) (lf 16912449576) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353237) (lf 1130537657895387172) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 891789697402585100) (lf 2089087) (lf 2089087))) (node (node (lf 253969) (lf 7822284257551779889168) (lf 1062977062656868432) (lf 253969)) (node (lf 1153027620231151800) (lf 139650862661696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1130522267014070342) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 738671708118220820) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 8707754997987748134934) (lf 11208417415)) (node (lf 59926403915789) (lf 16912449564) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681671) (lf 828747552983023628) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368015970476) (lf 675614716265152520) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222791) (lf 1135014319085289502) (lf 9445705833427346587684) (lf 11745222791)) (node (lf 64325255864341) (lf 918829986595848232) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 1071941933398343700) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724936101522781667380) (lf 9003074032256896827400) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 118209782210711) (lf 15033720928) (lf 1098987168514752580) (lf 118209782210711)) (node (lf 1548467) (lf 123156845821996) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1130531060959739942) (lf 1843297) (lf 1843297)) (node (lf 70927023841393) (lf 9076861010750892507148) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 319523) (lf 9371909838938003128336) (lf 9076861052532334362712) (lf 319523)) (node (lf 1630279) (lf 9298113888429124780108) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 138004279394384) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 9076626827968315326484) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 8560262109091584475156) (lf 1335431)) (node (lf 1368103) (lf 112155286634524) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 85221547401228) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960214593576) (lf 1062977065811017832) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624254603) (lf 1080971122617221136) (lf 747687702660694052) (lf 13624254603)) (node (lf 131403384971431) (lf 7084333437505344225310) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755400) (lf 1153059502712422412) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9372026984762366017710) (lf 8560036922513145774088) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5435957257) (lf 864785697394393132) (lf 9445624769733565399078) (lf 5435957257)) (node (lf 1499191) (lf 954868679756480552) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 1062934734277804054) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310192311) (lf 9076473701182937939980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 729109) (lf 6420178585559972954128) (lf 1099008059235991620) (lf 729109)) (node (lf 8389107741) (lf 7822338320538517733428) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 1062950677531951160) (lf 942187) (lf 942187)) (node (lf 9482770506746634698944) (lf 8707691943194918322190) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 738672807629848598) (lf 2483200005)) (node (lf 57727112241189) (lf 1080959575597105180) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 891797947497889800) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 1108016360619688046) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112709673787531) (lf 116561319460892) (lf 9002839860469435924516) (lf 112709673787531)) (node (lf 7583686697) (lf 7896107270340352737310) (lf 7583686697) (lf 7583686697)) (node (lf 64327403610133) (lf 1044920335231418382) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194641) (lf 1062924286098440200) (lf 7584194641) (lf 7584194641))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 1062950674377506872) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 13690830888) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956932425629850) (lf 1130512369127571492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 68727329366077) (lf 8560117989505461846028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1302559) (lf 8264916043329066860560) (lf 9445777909713082318918) (lf 1302559)) (node (lf 12819226783) (lf 109964048269376) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 138004547862596) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 675621312529612820) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 8560117995003019984918) (lf 2617368583)) (node (lf 57728185999369) (lf 918844280247222300) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 1153006725885853704) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 7305577260705321746440) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365067) (lf 864780749256523806) (lf 9445624768634053771300) (lf 87420906365067)) (node (lf 11216124835160998084624) (lf 783720896249823272) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 48934106488855) (lf 85222083821588) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 1107960283043332104) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838659603) (lf 13423108168) (lf 8560262128882793775160) (lf 5838659603)) (node (lf 4362543157) (lf 7527055302971760164908) (lf 4362543157) (lf 4362543157)) (node (lf 8523604055) (lf 1153059504323035172) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634616894) (lf 972854491232206860) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6510092319) (lf 8855337954478412857360) (lf 1153049056546455632) (lf 6510092319)) (node (lf 140750441906360) (lf 9371864833728054919240) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 1130533262130511942) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 9002749779680795328532) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2751602697) (lf 3441023) (lf 1044917583902015510) (lf 2751602697)) (node (lf 103915460010125) (lf 819741997224230942) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040648847) (lf 891797947766325260) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574767) (lf 9002686722688942260232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9346855575561) (lf 109955994943523) (lf 9076843009546522525732) (lf 9346855575561)) (node (lf 101716973740197) (lf 1135002771930857512) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1153006726691160084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 639588118269378572) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963870386419851410) (lf 16107044899) (lf 127550328799300) (lf 963870386419851410)) (node (lf 1564851) (lf 8855301942174068244526) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 1130534359494672422) (lf 141302345490649) (lf 141302345490649)) (node (lf 70927023611969) (lf 666610815545278478) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1368227) (lf 9298239956233342550032) (lf 9445795942803289505896) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 131955086458956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 138004682096720) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1044916484390289428) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 8560181044298291658772) (lf 286725)) (node (lf 88255274378863047984037892) (lf 783713199668314140) (lf 9003083094431732973676) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 117661971955796) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 140747891277904) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499205) (lf 107212047712272) (lf 8560262110191096102934) (lf 110510650499205)) (node (lf 1062952877763674276) (lf 1008893184392364062) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528078) (lf 1130522263121756172) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194347) (lf 738665110243147784) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898505) (lf 116561319460904) (lf 8560118003799113007142) (lf 44531361898505)) (node (lf 101716973625493) (lf 954862082686615592) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1130494776001740822) (lf 1777753) (lf 1777753)) (node (lf 1135041812513849524) (lf 666609716033650700) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1543675913) (lf 16913031292) (lf 140746078945348) (lf 1543675913)) (node (lf 1466523) (lf 7822338317239982850094) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 1153059504457252902) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002305) (lf 6789140487533087719438) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335443) (lf 3440987) (lf 9003056024455457079316) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 139646432772124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 1130481580922486792) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 1130537662458789992) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957888523) (lf 89620801110044) (lf 8707610890496253411364) (lf 24740957888523)) (node (lf 855780147877691534) (lf 7822230222052832739358) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 101553901350691461164236816) (lf 747682759824424974) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 70926084202601) (lf 7305739390291907379208) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 79724123619464) (lf 1080971124496269356) (lf 1153012772662542374) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 918844280247222312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1107970730551590934) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 7305649320498383061004) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 729097) (lf 864770297587630096) (lf 972886377069412422) (lf 729097)) (node (lf 16980091061) (lf 131953475846196) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1153022670079524920) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 9445624756539425865742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 9076536757075279380502) (lf 11074084997)) (node (lf 57728185999399) (lf 1008905279020367900) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874296258696) (lf 1130522262853320712) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 5239505895649074839560) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 774698310208405636) (lf 1335324) (lf 1044925280483311652) (lf 774698310208405636)) (node (lf 3020234769) (lf 112160789856286) (lf 3020234769) (lf 3020234769)) (node (lf 134705007239381) (lf 1130534357884059662) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192107241) (lf 7969885227341442498568) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704687637) (lf 1135006073083625524) (lf 7969885253729721565240) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 1135023662652096552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 1044925283906158628) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653533) (lf 891789696731480076) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459926) (lf 7084333429808762830864) (lf 9445840960107865620550) (lf 999903581552459926)) (node (lf 532537) (lf 116561118134336) (lf 532537) (lf 532537)) (node (lf 7047258181) (lf 135250333057092) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 8707538824106122330132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 972859988790247446) (lf 9597689991)) (node (lf 15772016811) (lf 1135019264605519900) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 1130484879725854732) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 9002677715489687502856) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956871) (lf 1008895937332641822) (lf 1098968476817162276) (lf 9731956871)) (node (lf 16308936883) (lf 918828887084204072) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 137998642053140) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 9445705818034183798792) (lf 2007157) (lf 2007157))) (node (node (lf 47832446984211) (lf 1080976073842098252) (lf 9076843020541638803512) (lf 47832446984211)) (node (lf 105565532897460) (lf 7527172396562072010796) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321375) (lf 891803996086911014) (lf 15101321375) (lf 15101321375)) (node (lf 140204310388927) (lf 1152998479011381260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6509797393) (lf 8855355968876922372112) (lf 1108016358136594512) (lf 6509797393)) (node (lf 1728707) (lf 131954818023496) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1107994370387132486) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 9002758786880050085908) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 972858889278717972) (lf 1106053)) (node (lf 125906229502117) (lf 1080950779503951900) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 123159664394326) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1062968269717995608) (lf 1908841) (lf 1908841))) (node (node (lf 109960357789828) (lf 878300893047848976) (lf 8781695096670051434518) (lf 109960357789828)) (node (lf 1062952877763625100) (lf 6420241643651337650206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388905489) (lf 1130533258238197772) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114734831) (lf 8707601867903835865096) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140957193) (lf 131952334995496) (lf 91264834371622) (lf 1140957193)) (node (lf 134702322458773) (lf 900819985864507432) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 891797948437413910) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 9445399575458545303564) (lf 2023543) (lf 2023543))) (node (node (lf 466967) (lf 810727101253779472) (lf 1098997064119550020) (lf 466967)) (node (lf 2056347) (lf 9371900848231422787630) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 1130512370469748792) (lf 876645) (lf 876645)) (node (lf 141304224686305) (lf 7969732108252646506510) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 872488965) (lf 3162467) (lf 9445795896623801139220) (lf 872488965)) (node (lf 1035927981531652258) (lf 1080958476085461020) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 1130493675550572552) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1130534364192292972) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 94568939094044) (lf 9445480653445977653284) (lf 42334217707533)) (node (lf 1071961176664227982) (lf 7379517371482252951582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 137998239301646) (lf 14295916691) (lf 14295916691)) (node (lf 8657969263) (lf 8707691939896383438856) (lf 8657969263) (lf 8657969263))) (node (node (lf 1543675923) (lf 1144008874291871788) (lf 9003056034351061729318) (lf 1543675923)) (node (lf 101717107957911) (lf 1080973869248479272) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056415) (lf 747687708499165220) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 8707601870102859120652) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 963849490866176016) (lf 1098987168514834502) (lf 1269787)) (node (lf 12953575607) (lf 7896107283534492270646) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 10402529348) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 1152999578523009038) (lf 3350935) (lf 3350935)))) (node (node (node (lf 738671712145571973) (lf 3285391) (lf 7305658333195195957270) (lf 738671712145571973)) (node (lf 7046766629) (lf 12214255644) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1130533257969762312) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623227781164) (lf 639585919246123016) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 918828891447050372) (lf 138551552344092) (lf 1153011673150816292) (lf 918828891447050372)) (node (lf 7583670289) (lf 117658348077086) (lf 7583670289) (lf 7583670289)) (node (lf 990910679573217428) (lf 698140415546802196) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507124990184) (lf 9076689871766028861448) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 98966046916740) (lf 12886237248) (lf 9445624779629170049080) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 15033172008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1071946881670430756) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345000124) (lf 1062926485121695756) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080612369) (lf 98965710602256) (lf 1098997064119550032) (lf 2080612369)) (node (lf 141300197744825) (lf 123158187999296) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 108862053679174) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 6125057704176870785044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 1153003976569421846) (lf 10134610055)) (node (lf 3020201997) (lf 15033171996) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097464460) (lf 1130493675819008012) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 6789077433839769534472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671480971) (lf 10603749406) (lf 8707836070477622345764) (lf 10671480971)) (node (lf 1482805) (lf 819750793317302312) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1130531059751780372) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329169461) (lf 9076842994153359736840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 14228414548) (lf 972886377069330500) (lf 118209782145171)) (node (lf 516147) (lf 8855355984270085161004) (lf 516147) (lf 516147)) (node (lf 2089183) (lf 972868789379727398) (lf 2089183) (lf 2089183)) (node (lf 9445881521099197104318) (lf 9076842996352382992396) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 794689) (lf 116557896908816) (lf 8707908156658962727000) (lf 794689)) (node (lf 97926681079912863791333380) (lf 8265096220299510841420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 118757658394704) (lf 7986864231) (lf 7986864231)) (node (lf 3244337) (lf 8560117993903508357140) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1098959680724140052) (lf 1597573)) (node (lf 1026915284114751620) (lf 98959536488476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 138554572243056) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 1130537661385048152) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 954870333050617872) (lf 9445795897723312766998) (lf 1006739467)) (node (lf 7449468943) (lf 8264916051025648255006) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192777) (lf 1107970729880502284) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 747672309497905160) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 138551552344104) (lf 891803991053746214) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1135007169977434152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622493385) (lf 1130522263792844822) (lf 123709622493385) (lf 123709622493385)) (node (lf 13798732086116386390070) (lf 675616914483101708) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 5973155863) (lf 9663905808) (lf 1099005860212703300) (lf 5973155863)) (node (lf 4094074909) (lf 105565196386356) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 1130522266074546232) (lf 942183) (lf 942183)) (node (lf 1157564759124345056) (lf 9076536752677232869390) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 6789140491931134230550) (lf 1409392645)) (node (lf 2751782949) (lf 864786790262095900) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745161) (lf 1130504670667014152) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 1153059509154873452) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098442) (lf 105564055535644) (lf 7969822192339821985828) (lf 81000834017453136398098442)) (node (lf 7583686701) (lf 7896071241543333707806) (lf 7583686701) (lf 7583686701)) (node (lf 1744981) (lf 137998239399950) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 74772159954952) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013723795) (lf 954870335063883822) (lf 101160439021624) (lf 12013723795)) (node (lf 135802505339063) (lf 954875276826345512) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728667) (lf 90170355908644) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 9445480640251838119948) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 6420241635954756255760) (lf 8707908146763358076998) (lf 1269899)) (node (lf 12819292335) (lf 8855401025763917086774) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 127553751547972) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 9076861011850404134926) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 828744799372115990) (lf 2617319431)) (node (lf 3825541129) (lf 963875879145439260) (lf 3825541129) (lf 3825541129)) (node (lf 1679437) (lf 1130537656016338952) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 6051198663690790535176) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961376916589078724614) (lf 878296495940796446) (lf 8707755005684329529380) (lf 9961376916589078724614)) (node (lf 11215908652483279650832) (lf 9298239963929923944478) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1098999269854716052) (lf 1130494775867523092) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1990771) (lf 1062924286098538504) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 918844286085726280) (lf 1098979471933440056) (lf 954862087049461892)) (node (lf 3825655861) (lf 17046683688) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 1107975678689460260) (lf 16980353229) (lf 16980353229)) (node (lf 70927023792239) (lf 8560181039900245147660) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 532511) (lf 8855301925681393827856) (lf 1071984262045827152) (lf 532511)) (node (lf 1153027620231151800) (lf 7822338331533634011208) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 1044943975603830854) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 7969732111551181389844) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 9076689879462610255894) (lf 13355901063)) (node (lf 95119232770189) (lf 17046683676) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624729743) (lf 1130504670935449612) (lf 13624729743) (lf 13624729743)) (node (lf 9298226494919463764140) (lf 7969669054559328321544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745353871) (lf 94560953106467) (lf 8707908128071660404772) (lf 11745353871)) (node (lf 64324987297813) (lf 954858784151683112) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1130534358286712852) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724904574675183108148) (lf 9076861008551869251592) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782145159) (lf 15033983072) (lf 1107994367903711300) (lf 118209782145159)) (node (lf 1548459) (lf 138550008840236) (lf 1548459) (lf 1548459)) (node (lf 70925010280529) (lf 1062940781927301158) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023841377) (lf 9445795892225754628108) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 352291) (lf 8855446040869469945872) (lf 8781713156148537688168) (lf 352291)) (node (lf 12027736550504451858498) (lf 9371900864724097204300) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 129752774836304) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 891794094777991188) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 8707836061681529323540) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 116553870016540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745223) (lf 16844980251) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 1130533264412213352) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 10939924496) (lf 7305658340891777351716) (lf 11476787339)) (node (lf 131403384971407) (lf 8855220868584682405918) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396644407632368042000) (lf 698139315632504846) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1974385) (lf 8707610875103090622472) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 918828892922937388) (lf 972868784883367974) (lf 5435957257)) (node (lf 31339772698647) (lf 1008911876090232872) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 1130533258909286422) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 9445408582657800060940) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 3825377289) (lf 86871082516496) (lf 1108015258624950340) (lf 3825377289)) (node (lf 12953559221) (lf 8855355988668131672116) (lf 12953559221) (lf 12953559221)) (node (lf 942115) (lf 1130533261190987832) (lf 942115) (lf 942115)) (node (lf 1157564758318907584) (lf 9002839848374808018958) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 7969732112650693017622) (lf 4630683653)) (node (lf 3825541159) (lf 11677319196) (lf 3825541159) (lf 3825541159)) (node (lf 128107668906121) (lf 1130512367248523272) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 1130538762373087342) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95117487743109) (lf 123156241842204) (lf 9076626836764408348708) (lf 95117487743109)) (node (lf 4362461201) (lf 109961766567966) (lf 4362461201) (lf 4362461201)) (node (lf 64327135043605) (lf 1130531059349127182) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153425) (lf 1098953083654275080) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1220629) (lf 918833290969448500) (lf 1098979471933341752) (lf 1220629)) (node (lf 100617327796375) (lf 1135019264605519912) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 90170356006948) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8707691942095406694412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2080563215) (lf 8855211853688846254096) (lf 9003074066341757288518) (lf 2080563215)) (node (lf 17114325167) (lf 7822338327135587500096) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 130852286480452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 7305586274501646270484) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3277175) (lf 8707691947592964833302) (lf 4764852231)) (node (lf 11745468587) (lf 13422362652) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1153059502443986952) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 666607517010395144) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387275) (lf 878307491057238046) (lf 972867685371740196) (lf 96216999387275)) (node (lf 1466419) (lf 810742494416699432) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 137998641954836) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1152996279988125704) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 13423370312) (lf 9002983986652628320312) (lf 3691241495)) (node (lf 3825639465) (lf 8855220876281263800364) (lf 3825639465) (lf 3825639465)) (node (lf 8523603999) (lf 828753601303609382) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186097745982) (lf 1044912086343876620) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 237585) (lf 109960827043856) (lf 1071986461069115472) (lf 237585)) (node (lf 565315) (lf 7896161336625625464904) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1071965573368102982) (lf 15906676901) (lf 15906676901)) (node (lf 3326245) (lf 6789149498030877360148) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899086345) (lf 3506559) (lf 1062931982679932950) (lf 4899086345)) (node (lf 130304812884133) (lf 864777994169024542) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845455) (lf 1130512367516958732) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541573222) (lf 9076473698983914684424) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1140973581) (lf 109962102112296) (lf 9445777891021384646692) (lf 1140973581)) (node (lf 101716973740181) (lf 1144009971319816232) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 1153059503249293332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 5534689831825006821388) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870385950048390) (lf 16107462768) (lf 129749620490308) (lf 963870385950048390)) (node (lf 1564843) (lf 105564793733166) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 1098969578946330662) (lf 141302345474265) (lf 141302345474265)) (node (lf 70926889525345) (lf 9002677718788222386190) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1400995) (lf 138548129792016) (lf 9076870068527682142312) (lf 1400995)) (node (lf 12027736550504384708614) (lf 9298239989218691383372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 134150821412944) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 1062930883168206868) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 8707754996888236507156) (lf 90119)) (node (lf 88255274414891845003001860) (lf 810734797835190300) (lf 9076870070726705397868) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 123159530176596) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 140754333728848) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 878296495001272336) (lf 8707836062781040951318) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 1080950779504033822) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783495310) (lf 1044920335097200652) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192090799) (lf 7305649318299359805448) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 139279) (lf 117660831105064) (lf 8707691956389057855526) (lf 139279)) (node (lf 134702591025317) (lf 1080962874132037672) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 1130504671606538262) (lf 5973401685) (lf 5973401685)) (node (lf 1103514964915290292) (lf 8559955859918876213260) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825393685) (lf 17046986878) (lf 1044953867785797700) (lf 3825393685)) (node (lf 2056371) (lf 7896125293534955274286) (lf 2056371) (lf 2056371)) (node (lf 140752589668568) (lf 101165472186424) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358904033) (lf 738668408778031118) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1597587) (lf 3490139) (lf 9445777882225291624468) (lf 1597587)) (node (lf 100617059360903) (lf 783720896249823260) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 698139315229851656) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 1130538761970434152) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42333143932939) (lf 107212987154460) (lf 8781397866791225835556) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 8264952079822667284510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 1130494775464869902) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 828737103596027912) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731948684) (lf 11544059948) (lf 8560262118987189125158) (lf 9731948684)) (node (lf 93696104703966975552176150) (lf 954873077803057192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 1130538756467507222) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 738667310071709708) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 729145) (lf 900799095143464976) (lf 1044943972181082182) (lf 729145)) (node (lf 16980091053) (lf 7527136373262611120182) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 1153059505665212472) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 972855590743834638) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 9445471638550141501462) (lf 10000375941)) (node (lf 57727112241161) (lf 12080021532) (lf 57727112241161) (lf 57727112241161)) (node (lf 127557845983368) (lf 1044920334828765192) (lf 127557845983368) (lf 127557845983368)) (node (lf 68726792233005) (lf 630578719991365640) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918813498284261508) (lf 548892) (lf 1062939679261229092) (lf 918813498284261508)) (node (lf 7583670313) (lf 9298077834343338311710) (lf 7583670313) (lf 7583670313)) (node (lf 121510599237781) (lf 1130537656418992142) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419363565) (lf 8560181037701221892104) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46732801187861) (lf 13087719478) (lf 8560181064089500958776) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1144030862041055272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 1130531060825522212) (lf 6241755165) (lf 6241755165)) (node (lf 141304224653501) (lf 76971183210508) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581552459918) (lf 8855220860888101011472) (lf 1044953867785797712) (lf 999903581552459918)) (node (lf 8657575993) (lf 117660629778496) (lf 8657575993) (lf 8657575993)) (node (lf 7047258149) (lf 138005219033156) (lf 7047258149) (lf 7047258149)) (node (lf 3293455) (lf 9002686729286012026900) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 1044917583901917206) (lf 10134560903)) (node (lf 15771984011) (lf 1080980466318344220) (lf 15771984011) (lf 15771984011)) (node (lf 129757137707210) (lf 698140415009931276) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104127590573) (lf 9076464691784659927048) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938927759) (lf 1008913529518686238) (lf 1107975676206120996) (lf 96217938927759)) (node (lf 12282388627) (lf 954857684640038952) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 972862741596012564) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329415253) (lf 8707908112678497615880) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832447049751) (lf 13690830883) (lf 9445777902016500924472) (lf 47832447049751)) (node (lf 12416630964) (lf 7822320301741961707564) (lf 12416630964) (lf 12416630964)) (node (lf 1827031) (lf 1130512369261789222) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106334) (lf 8560262104693537964044) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6510092317) (lf 112159850332176) (lf 1153052355081388112) (lf 6510092317)) (node (lf 46734412161093) (lf 9298239987019668127816) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 828743699860488212) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1044916484390387732) (lf 1138821)) (node (lf 125905692565637) (lf 10603446300) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 131955757547606) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 1130533263338471512) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 109960827576454) (lf 864780748316999696) (lf 9445777883324803252246) (lf 109960827576454)) (node (lf 1433647) (lf 6641602572536254922782) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1071941932861472780) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 9002749773083725561864) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140957193) (lf 1335336) (lf 972868784883269670) (lf 1140957193)) (node (lf 6936804533563976614036) (lf 963870381587218472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 85222218137622) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260727) (lf 6051207673089068548108) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 729111) (lf 900799095143366672) (lf 1153040260453302340) (lf 729111)) (node (lf 9224227824150015983770) (lf 131953073193006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 101165472284728) (lf 942181) (lf 942181)) (node (lf 141304224686273) (lf 8560027918612425900046) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 9076897043945958047764) (lf 1409359877)) (node (lf 1035923583015338118) (lf 11543085084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 747682759421771784) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1130537662727225452) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 107213926793244) (lf 828752495953510436) (lf 42334217805837)) (node (lf 3154485289) (lf 7527091324072197799966) (lf 3154485289) (lf 3154485289)) (node (lf 14430134419) (lf 891797947900542990) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 9002839845076273135624) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 9445777892120896274470) (lf 10134659219)) (node (lf 135802102669491) (lf 13422362664) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 1130494776941264932) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 9002749775282748817420) (lf 2072827) (lf 2072827))) (node (node (lf 237595) (lf 1008885487810969616) (lf 1107994367903793222) (lf 237595)) (node (lf 12953575599) (lf 109963377180726) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 16844980292) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 8560262105793049591822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3309935) (lf 747680006884605974) (lf 1105927)) (node (lf 31338833158153) (lf 900825483422728220) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925323) (lf 1071941932593037320) (lf 1925323) (lf 1925323)) (node (lf 139104396091627) (lf 8707502788712033533960) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828891648401540) (lf 89620801191966) (lf 891802891542118436) (lf 918828891648401540)) (node (lf 4362412049) (lf 9298122870339612098590) (lf 4362412049) (lf 4362412049)) (node (lf 9003002018649834406036) (lf 738675560972320788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663541484) (lf 9445624753240890982408) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 116558232961156) (lf 12885450816) (lf 972878680488017976) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 16107044904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 1130534359360454692) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 1098955282677530636) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362330141) (lf 100065222246416) (lf 1108004263508508752) (lf 4362330141)) (node (lf 141300197728441) (lf 131954281152576) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 138001997496390) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 6789140490831622602772) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 891795194960723990) (lf 11208351879)) (node (lf 7315234853) (lf 16107044892) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472097464460) (lf 747682759690207244) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167084) (lf 675614715459846152) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222795) (lf 13087522846) (lf 9002983975657512042532) (lf 11745222795)) (node (lf 31339638464533) (lf 864786790262095912) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 1062934734143586324) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936101522781798484) (lf 9445777875628221857800) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 100615985488007) (lf 1135023667417153620) (lf 1044943972181000260) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 112161729380396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826975) (lf 1130522264866586662) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 9445777877827245113356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092305) (lf 8855401004873196158992) (lf 9003056061838852423768) (lf 6510092305)) (node (lf 97926681115941660810297348) (lf 8855392030659290234956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 138003205521488) (lf 7449927751) (lf 7449927751)) (node (lf 3309873) (lf 8707691946493453205524) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1107966880113098772) (lf 1138823)) (node (lf 1026919682161262724) (lf 105557411561500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 139654083887216) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 1153040262265569368) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9597722763) (lf 963877532305375248) (lf 9445804904922567524374) (lf 9597722763)) (node (lf 61026049777679) (lf 8855211861385427648542) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 1130538755796418572) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 783720904101576748) (lf 8560181054193896308774) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 900825483422728232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687700) (lf 1044920335768289302) (lf 123159866687700) (lf 123159866687700)) (node (lf 13798700558169410289718) (lf 7305586270103599759372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 172041) (lf 1143993478645252112) (lf 1108013059601662020) (lf 172041)) (node (lf 8389107765) (lf 7527172400960118521908) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 1044936279022436408) (lf 843843) (lf 843843)) (node (lf 1157564759124345024) (lf 747675608838094862) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 738672806824542230) (lf 2483134469)) (node (lf 31338833174565) (lf 900815587817930780) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906183) (lf 85221278515208) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 1099009161364930670) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017453136398098436) (lf 107215269134364) (lf 8560118002699601379364) (lf 81000834017453136398098436)) (node (lf 4362461225) (lf 8855301933377975222302) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610181) (lf 972862741193359374) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084186193) (lf 972852292208853000) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14161207443) (lf 1008901984982138926) (lf 972878680487919672) (lf 14161207443)) (node (lf 101717107859607) (lf 1008918473160097832) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 137999715696676) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 828739301813977100) (lf 2072701) (lf 2072701))) (node (node (lf 1946329101) (lf 7084324422609508073488) (lf 9003056051943247773766) (lf 1946329101)) (node (lf 12819292319) (lf 117659958689846) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 138004279394372) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 6051207677487115059220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3309941) (lf 828744800177422358) (lf 4764803079)) (node (lf 7046897705) (lf 1080969471201902620) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921925) (lf 1107970729612066824) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639725) (lf 6789068426640514777096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448974183116652550) (lf 783715955963707422) (lf 8781541981979301953572) (lf 9961448974183116652550)) (node (lf 11216124825265393434640) (lf 138549069316126) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1761367) (lf 828747553519894548) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1071931485487497224) (lf 7986913395) (lf 7986913395))) (node (node (lf 116560313360516) (lf 918844288233209928) (lf 1107986671322398776) (lf 116560313360516)) (node (lf 4362543159) (lf 1144052852273938472) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232471756) (lf 1130538757407031332) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 69826975227999) (lf 8707754992490189996044) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 794655) (lf 105562780467216) (lf 1099005860212703312) (lf 794655)) (node (lf 140750441922748) (lf 8855355999663247949896) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 1130531063107223622) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 8560027921910960783380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 9445624760937472376854) (lf 13356032135)) (node (lf 130303739125925) (lf 774706000279437342) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681615) (lf 85221546950668) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 8559964864919107715080) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6420178585566483398790) (lf 94568939094056) (lf 8781695104366632828964) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 963865983540641832) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 1098963531162615828) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101521842143284) (lf 9445795890026731372552) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 819742003734659206) (lf 1135030262339436640) (lf 1153030364848504900) (lf 819742003734659206)) (node (lf 1548443) (lf 139649520484396) (lf 1548443) (lf 1548443)) (node (lf 6510288977) (lf 1130533259983028262) (lf 6510288977) (lf 6510288977)) (node (lf 70927023841345) (lf 9445804899425009385484) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 417827) (lf 123154966773776) (lf 9003074085033454960744) (lf 417827)) (node (lf 12027664485213765386246) (lf 117661435084876) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 138004547862608) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 81369229721620) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 9002983966861419020308) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 123151745089564) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166964745) (lf 698134917183275016) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 1071984265065775208) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 9664225296) (lf 747687703466000420) (lf 13624270987)) (node (lf 105015105872015) (lf 95668115193886) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226405969936) (lf 698140415144149006) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856946281) (lf 9002758780282980319240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 663569) (lf 918841537910636588) (lf 1044926379995037734) (lf 663569)) (node (lf 65424767508519) (lf 1080969471201902632) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 1071941933532561430) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 6125057699778824273932) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5972860937) (lf 774698303698042896) (lf 1153051255569743940) (lf 5972860937)) (node (lf 12953559213) (lf 116560312827956) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1071957876786708536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563658807279808) (lf 9076626824669780443150) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 8560027923010472411158) (lf 4630814725)) (node (lf 2751782921) (lf 864790088797028380) (lf 2751782921) (lf 2751782921)) (node (lf 127557845983430) (lf 85221278613512) (lf 127557845983430) (lf 127557845983430)) (node (lf 68726792478765) (lf 1153059509289091182) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112709673787525) (lf 123158389325852) (lf 891802890871013412) (lf 112709673787525)) (node (lf 7583834159) (lf 7896125284738862252062) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726248130400632852) (lf 1062934733740933134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8657969257) (lf 1107960283043233800) (lf 8657969257) (lf 8657969257))) (node (node (lf 46731190509587) (lf 1008905283517022260) (lf 1107986671322300472) (lf 46731190509587)) (node (lf 105015642742935) (lf 1144026463994478632) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 137999715794980) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 9002839847275296391180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014031999119) (lf 94567664025616) (lf 9076861042636729712710) (lf 105014031999119)) (node (lf 17114325151) (lf 7896125303430559924288) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 138004682096708) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 675621313334919188) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3309943) (lf 9076626829067826954262) (lf 2617434119)) (node (lf 11611234443) (lf 954875276826345500) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 698136016963354636) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091597) (lf 7969660047360073564168) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731956875) (lf 900806791724818462) (lf 1044925280483409956) (lf 9731956875)) (node (lf 3691421747) (lf 819749693805658152) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 891797948303196180) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 8560262102494514708488) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838725143) (lf 1135017070347386952) (lf 9076770962947600744504) (lf 5838725143)) (node (lf 4362543145) (lf 7084360466799689891884) (lf 4362543145) (lf 4362543145)) (node (lf 15101321431) (lf 1130504672680280102) (lf 15101321431) (lf 15101321431)) (node (lf 115457101795695841518534718) (lf 1062926485121794060) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 532509) (lf 7822338300747308433424) (lf 1099008059235991632) (lf 532509)) (node (lf 581699) (lf 116561655005256) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 747678906567671828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899282953) (lf 89619861569552) (lf 1071939182068891670) (lf 4899282953)) (node (lf 130303739076749) (lf 900806791724859422) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783528134) (lf 85221547048972) (lf 130856783528134) (lf 130856783528134)) (node (lf 110621361578709332567834670) (lf 9445408580458776805384) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44531361898509) (lf 109964249595944) (lf 9076861023945032040484) (lf 44531361898509)) (node (lf 134702322573461) (lf 819754091852234792) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076770979996205891734) (lf 738675561106538518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664330421) (lf 6051198665889813790732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851398) (lf 16107724912) (lf 130849266335812) (lf 963870386419851398)) (node (lf 1564827) (lf 7527172397661583638574) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 1130537658029604902) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889525313) (lf 6051207674188580175886) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1466531) (lf 139647641436176) (lf 9445804950002544263272) (lf 1466531)) (node (lf 14430052551) (lf 138552156323916) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 138005084799056) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 1098959680724041748) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p36655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee43fd88510fde4e1c84f875320764e4c19c819121654e4e2ff939183f608c23a9c5ff03f649e41a184f3216608cc390828f0ea64e44874876121c618bc35185ef0cfd4e4635c83c705b14e1e02b938d270d4e3e040938d806643029c3d38701014e2e36490e8a7130a4411052fd87be1c8c97e84d721c617bc1fd53878f721fec40992dea70b06a4859538387be17cc26c83faa7030efc2b8874ea6ff20f430b535ba6b61f9a9bec7fb10254dee1848152a6f320a43f2536f90224dbc30853778a56119a9bac6010ec24bf49b9c5b30d3513b627684e70a754dc69b68616a6df20a441e536da54e20d29b5c33b21cd4da60d290dca6cf0a4c11053658cde4d8e2d98700a6c30f742e784b707dd1a4e96582d88a031c7c34985bc89ff13fc2948500a6bf12e41f7535d81be049a9adc7fb107e184a9acc40d0c2e4d5e2e290c0a6ab17cc26f83faa6a720a43db535180ce02321a6c60700d6102a1a5c34b06f60d32986c04102424c329a7c5d70c4d4d3602c8095001500ee0f8803aa69705f40bd801101d202229a4c1f30522088406993478fc64d1642d87c4a68716e42d6934189e2102a99fc011001a05da99ec00d02f10c6621e808e862b0c641b98314a677152c2af8580a46f01dc91b53398ac21612925c56d0d1a1d9a0bfc3bd249505ee0bf801902f51c562f385c30dae184441a886510b21c5299bc1f90092084299ac35f17294cce2248480a66304bc0a6470b8dda29a2382c54b0a2a160233bc70b0b4a1c12339c6770b4619ca997c54f0f1a161204fc48708fe027c07b532d8bd2185a995c09701894ca636c8702a64f0ddc1b88565038d4c960768028865f0cd4197838ea64716ec0145321825e05e298fc5a1263b168c34d531b8a5a120298cc1a703363fa298bc7fb107d4c5630b93138f4620d2988c12f02a54c3e04b80f6a61b025c064530b8e621cbc3cc47258db21c1a390c7210b5a1c92984c1fb260f182411953058a9a4a1a928c3af24a14c0e0e981dd141d4bfe28f92fea60315842c092ff8a4611fa0e2c56f038916261be83d68b0f162428f85868feb218c3fa52fd8c021d8438f524d8776493297dc71f0e3a0d0c27d52f9867613ea968d2d110694bde0ee81e914b14bd62b28580941307a40e981dd14114bce0f592f183ba29b2977c097018d4bb60da80c6a5d712ac37152e990ce214a973c1fd04be00a295fc057257d4b9618f8222a5c70ebc1e847a38f46202c1fc52e1803616f296fc5f707f30f7c1fc52dd8a5e120296dc3df00c60fea42ac84d10a94b660fd86050b791eae3f287ab10220ff296bd2170f614b562b08480a5a71814034822ea5a31e8c40583f8a59f02043ebc7d7259b219c3d952cb90721fb642d87eca5931854963c221258b485c41a481b9052206a3f4c8650fd14b0e0898f62a5834a9c40a52bf87be0fe4040880b10ca1ec295ec433083230f295dc25d05494ae66d182ef19f14ade0328480a56b21bc40fc863103d4ace34c80f709014ac62de87330dbe14ea01ac1b7006a02da957c5f90c454ab60f8923504114aae1ee83eca5530f7c1fa52a790ca202a952c5270a7211a2951c31f161908160f88204a543019c044529f832e062c0d18fb8a53b019494dc06b09014a660de8998a52f01bc9475295a52630a40c18c26a527065c0c58ccca52317e4310528f80ee1202942c73325094a361ee85c5084a0fb2945d2450fb14a2612e838ea50f15842c052858db614ea01dc2ef0b8e00ec10352838b8a10a430b409d84ba027407b5281825e053a067c571077e1db2065c0cb001e033a93fc7310ad21c6c3b5474f836207121edc5630e621e2c1d9876c82af1cbc3a6874f0db2176c2de415182a200440ab43d983f201142ef8307042d02461ed837107b1023e048800d011d49f6033808e8f4f002c3d387a48f97218c3e5527b877a1dba93cc1fb066e08c293bc6a90bca186293ac5c7040949ce277840aa4bf175c31140098012000492f52718aa211b2937c2e1068d49b600f8178a4d7219441a52698152298c0568a2e998b04bc0be476f8e621dba3fbc84d0fed2126432884890af1eac42b4cc3998a330c29d5267a4c620da932c829100d498e43387d6a4c31b6439147dd85da0d923d6c7ad0fb902860da80a0a4bf171430b922d07dd49762a6925b889211a292cc6090461495e0fd8232a4ab04d40bb5253825e05da928c25d0555493e2a884cca49b15bc0d880f5038d492e398856d0d321db2924c1fb0c1608ca923c803248b216c3df524387420f5a422c85b1089490636c8700a47f1534234523d8a9e0e9491dc72f0e9d48e64338800a46f182c11848239056208a91ac80710521f6a919c39f244948c63988768a45f002400085c507da185c916c80110ce20da915c6310cdd1fc63f8886310dd487e12e82a68c57168438f46298c52168431548758732487a434c87510d148a61cf83d0a44f07f40ff838ea44b0974144522387c60f9429d5221894e138a90fc5490c861cfa90ec2e1243709741d1838e931f077c0f4898ea4331f5490bc8650fbd20b63d1882d0b3d4856097802890db06c40e344cf8952133a435c86d10d521d643b8874a4270e741e8521187460a123e8c59f106a219441647af8f5e1f427b0cf5f0d463d82054c0a916de02ac4df40a9815202bc4f3520f8896119a906c44f08fd) (ReplayFast.packedGroup 6 0xc0e206808c8467437c119830300e23e2c0358e8900ea40ec03b909f009e1b5421b81f30bfa08fc0818291271e1edc41487e5271208742fa85f10636439c87184ef0e421c8c34685a50c410c0e11990df219e4e549db8069213e0194033903b009e4f0c7c58107207606f414885f703e610f431481831fa619f4112831b06460d9c1b490e7060617ec31385a50e3e0ecc3c483d68cfb0f7c3f087e70fc6219c3fd885b1002204c3e283fb01a6135c001867d0a314ede1198e89276e427c86785f727924f1a9e5c3a3062d4f260368f8b009e08fc08193890fbe21943d8938ea71307cc11f9388a78f1d4c74453c58ac215fa9e0c6d90e391c662eb871921814ede74480730ea54e569ca8067276d4e569ca8e88a727175431886c50ce119f633e9392a6d7162c1fc43f787be0fda3dfc043011108ce3df80f904663a24043804102263c9a3dfc2331d12437c3df936aa77b07ec91b47ef89a22f7a3dfc5fd08764d3c314862721ca430434e85bf0baa0f74870808d0056010c0208fd31e4e12f423183ef100e200c414885b108e1efc138864b016618bc04a87eea76f40ec26ac18d21651346268852109a94dae86782331d12437c9db93c120764e5c84f93c5087a4374860936b010e010c9bec19b1fa54dae2fb806307be02140cd8fd3025e4dac1fd880d10ce20049be8f2700724d84872830926614df60318d3d02423e2c148937d06d24ef40bb53c5811a01040218f271fa606dc52e53c1a78210f49e1c18f21b94f06046804303063f4a9b5c4d709b24dac0be53bf8bae1b2495753bd82fa15ac1d881c6a6fb17dc0f9831b0676089487387e726fa4e0a9dbd0b3276e02349ddc043277306647e953b7887a4ed60d390dca7670fe49d8c0d7275b4d1440753a78bae4e962fd8622a73f0e0c15246878c4616f4132868705554b96400886700c64b929cec04101194e6e11082d90fd31fa43ef538d875a0d141b983d0a7174e2c8714233823208ca9c3c53109f119f6264867d21814e16181836aa6f313cc19d817aa6d30c241b542fd86060bf41c7534188921212392c1f30e4949ce317864a838b071498749478bfa0f8421b934090a716bc2d88028905f4de4408474989e605f238cc4bd21c9166e1f085fb086e49ca1a9c5ef07f108ce86f823306a64da41a985bf0bfe189c12a90b324f240ec86085cb21c2166c86784370da919f62e790e48b23015c9c143538b22162c41788530e9216342c585bf0e3220bc33e90dd0bfa0d4c9c247498b1620bc2c8874910a7427c02a88528e9320bc2fe81fb0e9216342c585bf0e3220bc9d2867d8bfa0f8421b840b0c4213bc278869d0d8a1b2c873903b21c643a4029938f0eaa1edc9c3867c905f20bc867485f8b164afa417c58b27391c6687085cb218108ce86f8947046519fe433882f0b3d166e9c690e70be6015c1ef85d50c461a7436286cb21c643a43aa8255047e42cc84f927903f608c4117903b06360a3c9aa84df102220a4427885f0cfe166c38c538d8bf6095411f90b3213e0ce49c8485790ae201a42cc86510b14e1e414884e928f0954859894726d308fc84f52fd832e3f4a972c80d25bd251e2ff92790ea7062c81d46d5832643721f6c01f019908ce86f8753046617f41f690e70daa42cc1a9909f03e601542fa8853a71e1edc41487e5275a08823f7d0e308f63e2a1a9d0e70baa34fc0fd82310c460cc436286cb06a51da60f980550e4b17d497243ed87da43743b4909f00aa4e3c3d98867100206a4859872521811da62fe81fb0daa1d2685986f1867208c236ac3ed274914061ee803307dd0fb62fe83e1086e102c27790e70baa34fc31086c50d96492c87190e90eaa2faa119c233213e4e1c8674233a1be17fc0fd87530baa34fc11990b30462188c19c83310d8a1b2c87383538ed2438c874875516a908ce9d290df0bfe07ec3a990cf00ae0f7c2ea938d01021ecc3dc87b710ce1fec414880110a6204c3f78947063608cc147936921820fbc1f684b508aa4e6c147831b1a7e34f428090e506a61c8c38f92fd09d60ef4874876d078e18c416a826b0ce10d4e2d986d50ce219b4135873705aa0d4c37845018db21404391870107ca0f8c27587490a754da634e86cb05b20f1c8744947a19e015c9c680810f66219c40083df27364e342ff81fb0baa34fc9b48233128e43041f784b50a02439425e8fd303224e9c81d45018db24e7c391871f0a0213ac1de876ca6d30d0c9b453af8bee4afa9d5d3630cd94e9e2798cc4a73f1b643a187008ea7437c8708753273e43749d5909f00aa4e9c859938f0f66219c40093b1275d4eb69d6829321c54ec686083dd00660fbc1f6936109721c9425a846321ca3f4c8738f2706120c8c023931120751c961ee8724a75f01540f987b710521f94111821d0be24eb4871472580660fbc9b084b90e4a43941848fd2a75b11ec1488f8aa7574e7c86e85fd274e42cc93c819320754ea60758128a74f4e7c9d2c1a921b94e8e23d8128a59b4b3440053a180664d82392c03307de4d8425a90e50bae1c929cfc437165d4da60c8903a8ea7438486f90cf0ea64da29ced38d257d4e6e87385f3257d4e660f985f704454e5e2ff92788ea7015c9c680810f721fec40983df270e427c3a990e726aa40ec2ff9279272b068c8595393896a0fbc860475380ae4e3404087b71052)) (q (ReplayFast.packedGroup 6 0x180c18d859d21c5088e11985eb044611ec87190c108524a0c9f388371fa6219c40083ef00024b1a111c2330bd61d4c14680671f16016c11190c1063610a494193e7106e3f4c433804324a6200404481bb07de03e400193488dab1d4c36a828c8f8b036c0144223a7e208cc3e282228fcf10a49f347c5885243022cec2930d524d6c10f44d58ea60a3403383e10816180c87182330bd63e2c02d82410d524d6c41243ef851a04bc3a98043046617141ee83ee838f15bc3a9828d00ce34f404380e9038d088e2f581f327ca088a146d03b0b3a1352143c28706ea0a323d2c523090916763a987c500d207ec81d823327f2439c2f387e721ba1fe411883e10c1648dc21c822f06364f54046808f08160a3c9c78fd30056010407c84d71f1604b48608f27012a0f7406b87c30f92219c3fd87a510c24d342ce87168ff31d4c3f390dd0f8a01a40fd903b00c201648678f8b0c1610e49ca47e7831e40ea3e2d03b213e1f9c7c5823300be1f1486085c5081a17ac0f9824105224f9411043ef87de4d8425a937b21c91f9e02f82310f8a4304119840d0b8a17ac23d92c921c5147634f861086df14741b787f9104d1f1602f8231046617ac0f982410f8a3e2c23d90e30d520a4c11087e70ff620fc42886810b1a184a3e2c23304821d4c02f823100d617ac0f993d105221f141105299820e4a629fbc6910da14d7e01e935ea593090496453f381d6049a9f4c43907c213bc1a652d18c6219b2935c51f243b148c24047df8bd21f7c935932c846308cc867882b27e208c411990cf0bd20f7c12092d0a1d30ed490e42318466433c118882b882643023fcc82b0ff108c684f82311fa64fcc9f48811105220f43a98233219e17a469f8d3d27e218449fd90e9270a0a8435490e2854301a40fd92d30c0a0a6c15093f6a70b0f3c9c253f3a16608cc86785e907be4fc49f953fd85da054a118d09f0466433c2f493c727d22044414883d213e08cc9f886110ea601a40fd82330d52438c3028231066e060c81d53fb8d7e08ca9f4c75327f2439c03481fb0466433c2f483df07f64d5426b903b066e08c4115860527d2438a9fcc0690de1202e3fd87e6890f095c24347df83e60f7c3ef880b04460fec18d84d702f94fde11893f586560e3a9f9c25725a14fc69ab8232a58f09040f9927705264b1a9f7c1b701614fb6300927aa59307cc14986a925914fae9628614a41b18c490653e9851e1d4c0bd817d0376004404380f901ce3e2c1a9880f268a0362989c5e926254f9e01e9283245a4d7a392c2450e4a4f969628616a4b307ec1a19258a7c7095c59753e1a6da18529efc5310a054f7619c8368a7b707ec19c860904594f66224847e8de307ec378535f87ba17149af53d789b22f82421c3df10854986304833924c14f3e9b9871ca6cf0f741f753078b86185a97ec1f304454b46968932ca4f71d8438e40fb81f6020286fc07303f60d0c9834e898bd20fe23a9ce89034a1d4a431c1fb279d03be07780289087136c1fd48258c16180c84f90e3104307cc9b347539d1208cc3a9842d21811d4e744875325f91386270851d1042218c4124753a4f64374744884309e21d4a421d0df216649ec744823304b2062c81d8075025e05f418d83370676427c87381f30bd6015411187e70ff620fc597823304b2210a9e7c337246d4f0e2f59388a71717142f286a90c294d660878080a62f170c996527ba19e3a24119860d088608cc870c42104b22cba378c6090de1437e0d18e88954309e41c749478e723052425d22d2659210e11985e726b11d963dc93170c291d2e98b87b88c9b1a6493d44878d6a1852119c233081a1d2c744848700d6437c9ea8fd321820f742fe864d279e02323a5c4870466437c860842b21ba062c81d871980ea251a33ec4c30a7511e623c853a89d70f8403a84f70815121e38c804f219e0f7c86f867d1d12019c03480652076427c7c581f30bee13ac2fc85fb21c6439c14b84df0646121a275c67d1d12210c86f8233219e430420890dd063203e420686270baa43849a790e50b4a18a438c80651f1601a484f80672076013c69f8d3d0522212c87186c921d21ce49c5831b06ce0da41ce874b09d60c8c87344eb86361c8c38f84eb0eca1a3c0e4815d15414e2e14880f90bee07cc11287c58fc6216c3e293ba90970a442fb81f307be4e2c425885110b61fec40787e30f920ff4112816701b1210e42190b2a71718bc351868090871c6433e8e8900ce4f0a33ec67d219d1eae4338842890f1eac1124483890614ac24347b78b9e12f437a4719a19e08cc38c87b721b91f0643287c08e330f7c119840d21be4f5c18c862927aa023434e8fd3002201048608f270c9a178c2ff85f90bf6427c87190e703e60a4c0c180632076049c0db8719044a1f843f388670ff6210c428880721c21b2c87486838eaa1a0a403c2710b96118c9394719863605dc0738a3c8c9b08cc20690df0c521a74313934f0b7e175487290e104e2118c38c88071052211c325864d0c5e1ce49c553d78cfa3a223f4c7e905ad4e6e0f9939aa7ab010c0464719a18216fc38c803d07e14f4e99093b8a7a303e407e8089279f010479353cd8f0e4f262b18584a78f066485953c3831a40ea9ddc1bd01b14ede1e282d88cfb19f41195395845e4e3e075808e8f6f104486046d5a7764d4233ec4152181) (q (ReplayFast.packedGroup 6 0x2c681f90371e1e3edc04a845d016120fe594816116191f263e4883e909f06f49a4481d8522088214bc297038e4df4a0893f0852f0a5c3e3c069011a0104093808e8017002c06b4297852e4f9c0e387c7081e507484d85f700ba023c07c81bd052203649a2880f0fc60ff40b082248f8f437499d93e7011e03e414b9039213a0a44341c1bd00b218a434e851b0ae6071c40e80d90f8e213c85f845b21aa175436286cb286650c486b90db0d0643629bdc69109054d269a480d8a6770a5c865d33b038d43262958584869b17ac2fb90d2852f4f9c0e3806b069a21d49ca840b0bc6506c02c808d011e010407c937b27a2025486482972196035c191934527a5432e87d84252195432687b84252191492e148924aa86717ec31354318bc6189a86ed0dd038d207606c84a10f922072a17c3b10381487681e90330aee48729b6c5e90d820fe49b68618a4eb49d481950c1a7ca430293ac05b207240fc1209274a85b0edc0e0542b8ac21b242c254298d921882045c0690115509e2fd93c0a84b07ec30293910052508e173813aa1cf439c85b82412131508625e8bd4816302c49a1541f8b164aaa46fc0d511be002aa0ed039081e40da005d3450015506e81f8425206d50662958580a79f206440140b1a48e02c286ed0dd00d621d49e790c3084a43aa30dc8350c33186c2c58618a82f1b0459654158aca070a7dbcf0f036e3edaa09c57721a150460358874a81f17e4241540d8ae20722a05cd391a7614eaa04c1bd207d501e2b781c2a80b06f4819540388ba4aaa9b5d36b255550062ea93ff8d8a18929fdc0671f154fc67c4840f1f0d4f9e033935100223e2a93fd27f21614f96869824121394f4e3f18224a71348b49cb52c5a58a4e5a99dd33b27114f4679584251e454f3e217842321894f1e9cb85c5007a20dc91c9366a183434c7c4909d218217ac9da9217106a4e5c85f53c38ac2146a9dcd3550ff14ed602d82910bd608829ccc4a3103620f29cbc5c50c294e56301840aa713434c21290bea6fb3e3c2128f86a6f7428c212909aa6cb01742bb935f8bd21b049abc3f926ab4b04251534780b60a44110934701b14d3636086af21ed4d2e417882aa6934d1c10e534388ba4a3299dc419081e431297dc05d24e9492692487f8a5d7170c30d50cf8bd21b0486752df8d821aec87a52d3825e3e2a964c5290a621202963d2590c5149fe12b90d2a4eb1fe42fb8291249149663c98090a4ab0edc929c56510d9492e06b934704414926409880b044148de3648628a43b1fe4407881909461a7431450e784ae08f485150e5a50e15843d250e38c0a08ba86ed0dd21a2103c86150dd8846105c85f50cf87f2203c40c84a30ae6146a860c6c121a542ce2a59338a13f1584999503b863605ea7e9c56f077e21b27c5c17902fa0edc793c56f10d921de305840a90eb17f42054867a50e158490e48658c124bea1fac07307e92176036934a90b717ac96444878b82121a426c5eb258d1c962f58724906718049e7482980a24f0a403c6a3100d1d7e02a93888e830f7c9aa472b83e249d2104c72b0e81080e0f88202840f07c410441b983e2081a0d7c1af03710fa61ee83e887d70f741f543f187ba0fc2112c1f3044908760f9821c87f70f7c1fd422183e6088210fc1f3043d1cb6396875e8eb71cb43ad47fd8e5621d239ec72b0e790ff61ef83fc8e7f1cac39f475d8e5a1d723fdc42926bd1f4e3fe87d28f931fec3e447b98ff61ee2408c82910211f1e41487c68fe721dc3f94831909a217240cc85b10311ef643387bc8f4321943d0459f9066167a3d4c8310b3d002e3d4800a8f431e840054d3f8e86176c9b24d3d8b6619ba1a9c05d06a52186287933a90a301d49a1482b80c64e621a6c3e10699164620f8590904f07ec96948258e664baa400c73124951fe603192de8077094401d476d875e48a209dc1b302751b8e39986e284d307f413447678e621d9a3b5c7310ed51d46398876c845f07ec117422d83f608b210cc1f90431085e0fc8216842707e4109421583f20852115c1fb045518de39a86368e9b1cbc3a6440b87c2102a175c1ff05d512ce1f284b2842307e410841c38362070a0e4c1b1039107060d881c08c9b1cbc3a844eb80e649621f7c56d0c990a7e30384ea853301cc9cb428d877249fa067c731019d08ce03b924884630e0c1be8346838f34fc11987531a7a0a3403381c7219e08c402e80631f16427c0fd83ef0ff2095c85983370456039c14f829924aa16741c747f98ea60a340338087008601047e98f270dab044c0db89948b3b0d9c1ce836887eb07ec0bd80e704550fbe1f7840d038e433c119859d09ae4d5c1fa459d8ea6071c867823100c6427c02e8f8b051a019c36a80e9264216740bd46d5838e433c1188063213e1d4c1468067010e0044021817d0b3b3f4c19b93c687df0fbc26b81c7219e08cc9f8882b07eb17a41ef937107e9135625484f887df0a340e390cf0462018c84f875300ce01747c5934b066e42cc1f780e927a50fbe3a9828d00ce1efc9dc41c78ea60a340e3886321660fbc3a9828d10c642cc30583e100ce102c27893b484471f043ff41c78ea6088c21c90dd07fe4df43a9828d00ce010c9908cc5076e071a1f7c4392769088e84f82330daa42cc12082330bd607cc1f08753051a019c11190dd27e213c420584d52696) (ReplayFast.packedGroup 6 0x1741fc85f321e240d6275818d2079212602080868c37024c02e81c701aa01a4058840d1092351c6a290b70c3640e40438127208218141179391076a0a6c81a84eb067a43ec1c785f307f2203c40c84a3093a1a7496f86c308aa0a0487e87470ce5410687b934d26aa0d4a81cc04303323f5a30dc09300ba035403480b1081a186c1fc85e30be64e4487d83432069186e02e80d500d2203c9a2861b0c0a08bc14780d983ae0362424c09300ba071c058840d0bd20fe495388351092171481bc6c10c2121260e3840d00ba42bc12b8848a06b063481f4fd1a49a05ea424d36d21891fde06a809307e602c4282843f10921fdc14c93f900d2071c2ff822f051e01742068577031e41149c1880f268a206406c90410945212608481c68fef035403480b101260fcc282843f0bfe08bc147840d031e1fdc27581a720691fde3fb81a721791fde02e9383101e069c0cd934520851a0636081c68c370fcc241458d8b5619b21b0c6c10c31024e058858d27ce186c3408d3b1a72071c36085c502160354034840d06c24fe486c85e70c2220dc41a92390f82146c79280410906181441382a127220a3c19b903900b206f4069809300064a3422a845b21aa0a0406643618d8218340858069081a49fc8588619078a20dc41c883b24721fb43fb851b05b23c9414782950082435c302925706360d840c6819905da40e49988fd08f9302641344681838e0354058860b08721b042e2810b00d2103434090b510c64fe481e822f21e20a3c2f38f830f921842340c6c1021601a42068257078a186441c87ed05b20a3c117458d81aa163434090d3214e0a649a4468181aa02c421d868110c649d2340c1a7216d163605880d5038e042c360903700d2103485393f921b2179c0e385052826128c9a4881510320cdc4248839272208ac3088605051e163434090d6a14f069c8585037838e1b0408580d500d202c4206860b045e0a3c2bb84a3102e205440c92390f8220e430c8257206e17143fd86110bce410c43193f9031e4112821cfcf1f064b4c81a5037a15e3e0c43190369f0701649dd461b8c36434c21e90d08c3710e421d90ea8377146c22e93f081ab071c08f80d51f06071c058861b1f1a06ec7c4840d087a3e3c3608f870bee09047dbcfb7272d40ee1d983d69f230ec41eb461b838e02c420680d51f0606ec7c4861b0aee4ee230dc6c10d761abc7c78f9128563e4a0ddc40d087210ec7c68f8f1f0e17ac12086c1272e20e440c811f2181035630d805d038e02c420681092076410c851843d2142426c2bb90a70946205c40a92390f824a9c1fc83f72706162c85584db2066019c850805d27ca06ec06a800326ce12e49698fcca7cb05ec990833b0f8d429e0e386bb0d5e4294a1590a6a087017420685e90d820fe4406880f24724d1440c84a30ae615dc850909b0b8a145c25a9367000600f406a8fcd03764ceca02503b838e042430d805d016210342fb87f9101e204c9a2880b27ca10f414880d92076410c0de903ca08701743fc8813101617dc148880f268a40ec06c88192182410635d86af208606f4a159040a08706f482153e58162103430d81c70ff2204c405880f268a17dc084805d05224bec06c903b0482502281dd03b01b12d262e58095007209c40599247255514262848b488f870a44085805b012a00e422e80d70f861f0491c87bd102a4aac059849f0b160b1c925461b816210340e381090c3642749f78577087601ac851909b0d82128c40b92390ff63f34969818f2065186e058861b087a10ec86893490162186c033843b087a43440cd93e4a863132c0a953e5a5a63f4230dc0b1038e186c206943108724f92793c3b11e4d186e058840d038e50dc30d824124e9186e30d9274a86f02c4206806728724b4c1209436a07706ec81d8224a873071c30d92d3286f066c7eb54358a964a1aa15c5f90baa1b1431153e5a7ca50aaa18d0eb0482186aa15c61b21a5507622d928ca8374a349f8d3cf093d4fbe84e843921414f9e8618439217d4f8625c83eaa7a700f4084809508ba4fba9e8c5d50c454df62a6857ea6e30ee41c75349831e40e29a1c5c10d66184299dc06726410cb6196817ca58b0c242655275831e40fa90ec5610e0943762a584cca19f4ed436092c4a18315dc251461ba76a1b0490b861a9fab0fe435393e09f6f20d4787d2a70ff13bfe2f483f90b8a4dc255dc5c50c2d23862a684668f8f1f1c7ea81a71f9d1f1e0cc819b2169088e06b822307d502c63e380b091bf023441fc041024d1a0e0a4813a8a3700e49a142978db24fb2058c51b016250447c48f8327ce3dfc14b87f9101e206404780f9038e063c41f8f8c8a3702c4a0893e70d0640cc0c790a1090649ac314942b0a351a0e34181c727ce0a5c058808f01f223843fc880f268a017446f4aad8b9e4d9a46fc1bd11bd23863fc880f1032023c07c921d107f18a428d869d107d1a0e0589411213a0a449f3808f01f240e40c7868321a1056e0b0815f155902c614b93e701623dfc7c18f8f0482056a058c1c727ce0a5c058927500b2023c07c90c1037a063c47090a3219e4282470c0590ff2203c9a288df8522036241fc573094502c614b93e7038e01ac047808d01f200ac02080430161056e41f942d14fd02c6a0380b100b206f455d88e102b6237c04a81831dfd29fe594815f14fd)))) (q (q (ReplayFast.packedGroup 6 0xa3c1da834926a21034043932d23c203e441c86c10fda4eda185c04500d210e430593bd26a208bc17083b50691088e7198e3123e642d487f80450c4a01ac9c491f9233a4784360850922624ef4111860b045e0b841da90e9042a177c90484b70fde45a412b8b43169e1344366830b0fed1fbe31291f3216a43fc111850922620c1443190f284471424898938923f218948f086c1233a1fbc03590b521fe01149b680f91c6638c4108821704d61684117828f04461b343708fb51f2a095c8b482a104f63e247b94f9585ae3e4e96586188a131894a09938923f21fbc7ca8f9284471894a09919d23e642d487f8045042e177c90484b7271247e42d0821123c21b049b687ef00d603e47198e3107fe142412b824122d244c443193bd045e3dfc849832b06620a3c12e8fb500b20e3c13d82231ee5504e312806b216a43fc9dcc04501194e2631290b521fe4d962ec843b0bfa189a867c0c108d51fbe312806b216a43fc181c045060518963f791f3237e18948fc841d26da03e40908fb526ca47823f7c7ef216a43fc0228f73219e085c1d19388a19f47cc8df862523f210742f490cf216a43fc02285df233a482401c93610ffe4a9c058935121254e263f79225051247cc8df862523f210742f490cf216a43fc02293e5226209049dc88ff1f6a019497391e10d824e2430c53e580d202329dcc24105222bc2312d1bf23e64f948f08e311c6642d487f94052262176486791bf26da03e48f9857727721a7435786250bf2481aa02c04500d2491a9f1c5d904291fbe86791bf216a43fc02291f3042208542ec85df233a482420884b727c60c143f753e3a3f24f8c8b450cfa37e4db404190b521fe01148f98e331c6210fc92385d92262085ca02919d081a42d487f91f307b20c14904902b0b9e00f48675389906a4a9c0589093025e4e22a04d263106e18529f3d263106e4cb287bc83d0c3142d685a90f6a75b14a42c050b5a33a4db48f99399275a42d47b981211f6a4f9ca02c1a722d14ff601f85d327760bbc9f7c8090f5a06e29f3d19d23e64784211806727ce44c44318299087e02329f3cf8d25f647e48df93b18876023285ad399007e174c13682050fb6499485a92ab08ba47829d6d1f300864e260cd902aa6db47cc87b9389237e4eb49d890ff26da00ac0218041233a40ac7b98411097209b493f53e5882e47829f0c5d323394eee25c9366a76301149b653ada73243fc02290f0a733093411a824923f244c414c9168a71347cc9b6802b008a010c020919d21fe40ac7b984b904da023c206843b24fe09348fc536da1e243da9b5c05b052217ac9cd535784f608427cac40d00ca10ec8ce91f923c209047ca5349808202229a2c5f928514b7e0228286a4ff174c102923526cd49d636091e0a1e743cc84952478bfe176487dd391045e085c8748214a1ef424c0c791f2a1e7062481550c186fa0a227c1cf832125042608490c0a1e3019c04350d9808a084286bc56709f1434693181b8a19f12e49729366a17b15bc3a750b5a3e6108c8f050b1884a4782853c35106960c745875043807e171c30a88372472498c955820508aa09ac986503788f6481a7cac5eb206e3e54820c121010d40de0208f959ee61b043494f93a3c246741208f8d1f693e3e01f9367037212d49fe4f8d8bd6433a7c4c039012a117428d9247016511c62f58247044111ae235852308e13e1e2fb8063052649227c2c03d27c13dfe30580eb045d212e2e2884b0a35210e15187c78c0a495a3e2c12f0f8a4c82370c2a321c51a4e9c4851a8cfb1c9c263c4b10dc204ea06ac4c70cf9024e049811f038d02c603088428127024c3498f7f0162063c7c640b1838e02c406a80930f8e3e243498f7f00c2103421e8f8f1f0e17a42e28f931f0a4fe47ca8741254e20d481b503d8542120a7c9c0930d2606347bf469381261f1c7c480d500d202c420681c709d63e542f98f931f1a10f47c78f870b8a40f4302822f27220a3c19b86c11f0a095c1e286930c2140f63e384829f2710347c98f8f053240f27c9c4eb1f2a13642bb85f300d23e4c3029391066e40f60d38f849f273e4c353935525511f1e06a8093016210e47c687c7031e3dfa3e3c06910c64b4c3e34223812a00e422e8222a0730eb41e95035807211745e5c49f102e205491c92a726d50d4e02e8353052a4ec241dc2e1061d20c6304822e901f184438b88311075142630c850927311fde14d838e84cb09942de47478a5214c4242461ba45a186206cc8370c21024e0e3810901aa03649fc87f70126017403480b1081a186c21e85ff053243c4117903d051e203a30dc0d501b24fe4049805d038e01a4058840d0c361d1c302882727220a3c19b935f21f640fc407cf83275a1d023a3c05d20824d342f493568c3702c406c809300ba071c1f980d5081a15e430d90fd219a17a42e286c126de0fe230dc5730906209c34c86910f2a1e7439783cf05420cf62978539090103660e381090fee024c0e383f301aa01a4058840d0c3610f42ff90b5045e03641e28483067a43cc2c380910d861a445e5433d8bfe08bc14d9391076a0a3c6a18d4100ba1b2481a90f10be60fe4407934510323e0c251849d207a1aec22a833d21da0e3c2ea86310e8e19b206cc0d500d2186c2ff822f051e1fdc058843d216a024c02e840d2072203c9a280d8a073) (ReplayFast.packedGroup 6 0x3bd471993b723f14f9e27484e50a7543ce71991f904463bd487993b7886647829bfc455255543ce71991f9288a43fc2e392070bca0c2c87993b726a64dfa879d0f3237e088c77a805300aa424c89881a310c645a29dbd3e70616088c77a93b701015116a229447a056088c0cb8ef4a88b01240fc93e721e646fc1f092071c6647e42f2830b04463bd4a238fb5012e01c4014812f2126014c9db808126a620f48f086a728894ede9db91e0a88f4f9c1118ef500a2481c71991f90bca0c2c354810301024d4c41e9445a72e46729f3c223288e3bd29dbc22302363bd2879d1e104463bd402b92071c6647e418590f31fa94cae185811d257d3f562f28fd49c67088c77a81191c653e0e2e993ba9c673e0c8df8e33233a481c7c191bf0bde088c77a830b00664afa7c1c2231dea3e0c029805521264f9c8984f839f06504c81551f384da0b5a7c1d1e104463bd48f994471f0547ce1118ef5084e46727c1d20723c21abc18582231dea02043d887b5242e1fb440c91f31f063dca8f9c49f08ba46727c1d207061620848988f8300e217f48f9822e88f311d423c48218be220828f9c047240e3e0c8f086af06160a3c16b826b01d64caa7c1d20704463bd47da829502064edc8b491f3242e1f04a22913105323e0a8f9d3b722d251341118ef50206014418587b10102467471991bf04463bd421591f30e324db2a26c2231dea00ac018802f21fe40aca25c5d928930c1410b53b784463bd49db944780664672a22c5f10ebd50f6178943ca887175c31053b7a40e0c2c14a82231dea040c02894430f6a1fb49db86af23c1510e1118ef5010206a40c891f321261c649cc544188aa50fe2e992aaa87b17440dc543b8ba6500aa1cc5ef005a044495f527f881a49fa965c22303463bd23ddc08125ae0882185c7bb259647e41118ef5047e0954125913122d243fc14c804b0616424aa1bc5fd285310dc313541384463bd40c2819f21261c648f9540f8d3a188a9f3c2231dea0a6438c9169035247ca9f0c5ff0c4d4e6671891bea713467421391e0a6db062c849535780e6491a9a3c33306d14b2e11182591de940f6305822e9c67088c77a8e31883647823ddc2231dea1eec12590fe909f088c0c58ef48f77088c77a884f22d21eec11f9130909f088c12a8ef48f77088c77a825923f2176414c821721260c14185c1852055088e7198e3104460c2c8b487bb0082213c9658439087a47e4126824121fe44c40348087024240f41809356a597213c3dd8041011a01ac0348065226208d412090ff23f21764a078626909f088c3dd884f237e01ac02090b188720232427c7bb0082088c42785e90bee47e4898843d27c9213e3dd80410446213c8fc843d063203e4090808d26a23ed40349093037a4d1c898484fa1e6213c034806522623ed49da9217106a4b2a427c7bb00820234879840d23c246743e1884f216220d2965d1e10f871b0420c86148f7747847b981172596424c8ce83dd007211749b693891f6a025402c87bb00d601a48df9131081e1f0a3ddd2cb21263dcc9ea808d2056011409690ff03e209b43d087bb01654e26965909300ca4f540c1902aa6db088c2068439087a46fc8fc80610d822f2a965cf7304464674965840d087a47848fc811708ba146c36093f0a62b206424f52cb9ee646749a8804521fe0a1c9cc826d23c211742358ae4a4974aac91686148c4b016c31250b19e1e44c2427c4250d821a4c7b98041272e20d4953806907f201748208fb48fc30194284c12101110c2e111830b226208f428491f90fc217dc2f891bf240e1c6423d90931f6a017c18e91e10522042c42747e1a1621f82904c03704da0812858d0b127c243fa858c50923f20c2c898823d06a2088c933909306960c7458947e1a16214248fc830b226208f41118719237e018c9258fb5103a1f84931919d24ce43fc965803f205606e4021812f05da0bc40a984c924114b2e01e82ef0371499e21e804526a1492e28491f904461c648df843d061644c411e926700c6019c044802b008a010487f8f7304da08143ea9217254e20ac18d924aa4cf4674111843d02423dcc23591e108ba103c5ec524b90ba135c1fe503780be0c7497e4509861644c411e82230bd614248df843924ea43cc3098835242e4ed481b8fb500be11ec849920709e20a4c10f831b10b943ce2e2919ca06f17ac9da82211f6a0a4c81b4625812a03f49254509a33a0c2c89880630bd608f42e2841326290c2e11180690a1247e412b830b081a10e48df91e1233a212c2e28f730c4a2122858c18d21250c2e28491f904ae0c2c03493d520562c2417982ef241243fc02287ef8bbe085a284c30b00d2088c7198e31087a50142ff93d521fe4d3c815824924120bd4584430b8446142418591f9087a17fc9a7430b84464674176806906a2095c2e287ef21fe011418591bf011a189404347ef8b8a00fc0dc926324ea20dc85886188a1301a41a892090a1243fc18a82490ba21fba85ad2670c313e2601f841327ce06e23fbc03f21a220da3f7c22300864f540438439087a46fc8fc86258bd2103499691e1233a20d442592a71ee604847da805d07f114267188e33280a47e412b80690a1218949c8450984460d4418591bf241238c4719940523f2170c12b80690a1208bc312c605240e1aa43668b4e8a130b8412b804506a2)) (q (ReplayFast.packedGroup 6 0x35841488caaa99f14bca66c3e10901530e0d981b5299d52e6a61837707120a24a5c85390a4e11b4a6994cd29b331bc11a824118d64f8c64354d7846a071aa69d4d3299b09c4a6654d58faa1e8e20687a2a9a7534c635826f299b52eca6654d3836606d40fc80292976240aa68d2d70101533e10a81f90b4e00a2a66c1b3036a247448f8028a997532c11a824b185d532e696823f18555326a64824d048234b2a64cd45046a35c2a61c1b3036a530c0148db906ee0e2414481f91a92322c13685390a4e11bca60891ca9870ddc1c48289191614e4293846f1b725324a618d48a993169c10a54c5a4721f7aa5cc5390366149c0da81fb0052169c23794b91916531410a8d48a98f17a495f54c59b72530e136891f298311746fa54b98a4e14e423794c12971502612694090e555306293853908de09bc48f94bba97631dc22d8c7ea97f093439594bda4c620dc30954b98b4e52e4138891f2977118c22f8daca973085463554b784de31aaa5ad303133a072c4ca4213860e084a328c6510cb616f2a59c5db099518d639a86350a7552c60fe81fb054952be0b58171005152b613182aa8cb30f8c233464f8cb2193c2de54ab8df21bf42de54a9876e15ac0b9874ea94f16b42d08706a94b0edc0b781c0a7bf159c9ef8488a9470ec41df879ca94345ec7698415234d4ad620784271d4912fe0728409090508262a186ed04124ad42538507097d527e1dc949d8ada1daa3f8c37529390be63f882f8855b01c428142a9855a0df4154549d81d61a44155549b8a9e158c3c18584a8f3153ca3c54998f26161aa47c54f291d525e2af8582845b18241165495895e04eaa49c409266552461d0923aa9030e843c883d690e701bc115486fa11606f47d8481f903e21ba3aec3ab0aba1d723e9c3b30f0a0f521ccc5dd04290e4e1cc83930dda1f4c4399480a8271e443a6923b0bb6504c338548f8f2248ea9b9c5ad26e552362a2873ea917089c1b354898a9e1e4499c53c98f164f22a43c073045552162ee82128a83152c2a0548381d60aaaa40c6470a8a0822a3fc44908cd0bde37682f6a8fb1a440758484a8f7157c2c254798f1a4ce240fc81f097d51b6228946ca8ef197432985bca8eb03ac152473d872e1bb439e543da87a2af2271c82309c5511e1d39446a8e715342c0546f817a51baa38c25d01d61a641de82aaa8df02e4014546d81be0282a35c7870b0d0bde1cb82f70e79511e2a79446a8d31814116546780de0aaaa32c691054d518e11380e30549511e3c69446a8c31e342c3545f8bba085aa2ec39f26d9516e3a18284a8b30e7c9655457880e16f2a2ac54f2671512e0378028a33b16948ce54478cc248eaa1ec1cb14b950461848676a76f0e8496551f9877647e29ccc713181d0bde3f882f6a7130c5c1c18284a6db0ecc3c583d694e3191c538532b8eaa3722965c3af07ad48561d782aaa427130429d51e18e261d6a294c529099515062af91e087270e4c2a080af028e06ba8fcc0e724a54786287858290fb17fc1164823904621f28dfc28304c219b28cec5b30cd945a61d683632425413626486769d2f012c1084e718bb2084a735d04d1ce2018c0308e6a9ce3413474b805f1ce14136029805500ae4132898c5d3241143fe2ec9093808a0852815c24924113ed621d94109f1f00fca1e923526c13bd603692149c6717dc110436f894e0dba718d209021e4b3a556c58b0441210e0378842909f00c408792cf289d088e2b5874e82030404719847b04450c2e2f585c70d821852111d1bf23c20c2c87f8e3302021b8489885f72712088c77a803126550c2e0808e3304463bd4185847b27310c2e7198101061611ec8df430b8616511a3efc4bd15590c2e18591f90096512c965430b84463bd418581a322d10c2e1118ef506160c140cb902a8617213c84994471c62088c77a8e3302021b8489880550616012c09782170b7e1f7a718c2231dea0404036936c8dc301bc370410184463bd47c791311c62040411c93b7009643fa7b9c5eb0c2d04067c7913104463bd47da805127124674019810101021ec490b881d25964e241118ef51f6a01448ce8033020202043d99263247238c47c791310b1617ac95591f908aa49d487f820504d648247b980470dba007c09480c8a5974b2c8b454138b661c1a9c4c22327123bd29dbce311f1e44c41118ef50472090c12390ff22d2512c8fc402f805e10ac9dd4e319c6240aa080c1011f6938c671891f91f1e44c41118ef5048e00bc7da805102064ed43f29353276e0202718c2231dea00bc7c791311f6a0144a2a90ff0472504c8df85f7020620743f293531c620202080c22302023bd2a2ac5d91c6617e41118ef5005e3e3c8988fb500a208fc0819413237e17dc3af8627289b1f942069353010149d6025944a9f1f49d48fc92cb22d20a64a2646dd8ba63e3a175c6dd05d5514e0238154a1d308bc8749390a4f301cc93c54518096177c1868216a89b213c8495275a89a088c77a8fb500a20964081919d006649d22acc9db07fe27ba270c559094e138293ac08126a620f493a8618a89f171c9045445810243de9a990f6a40f1fb416b47658bd2108401885c70ec943ce2e385e50d52502490440fb805a014407d4e33a88a43cc7b992071c6647e42f2830b23c21a9c349919c8ecb1d94040544d84464edc77a54458446) (q (ReplayFast.packedGroup 6 0x31fc360951f2a520fcc63585c70062549c3d987b526a648e440c883d0c2a17942f38c8f2a3613bc23d8c770946127c09293670a7e115c27089ee909f18340d8884f19df110ca1e484f8a72149c427846904261774a8e802d29e62f5412c815507c233bc318866d282e54bc3d992392a6a531c36086bf1b5a38143ef87431bf9531ea9089b0a82f18346f68447282d33be29c8527109e11a4a8e94f317aa05543068cef0d82531c6d8844708ba2f5aa63c1552a3a53cc4278cef0d8254ca87bc1852a2a3422677cded1bf236b43549536909f5474a79815519de213c87b95312a7543dea8e8259038e1b0487b953d1a9943de0e381551a825474a798cef109e0964a9787b32472146c69a4bd5aa3a055434e952d17aa43da657c2a31a59213e12c85390a5e149c29a940b109e43cc02a80511bba35943708caea1ef00b4a7982590c1a14e42938469088643dca638da8a1ef00b487b8dcd0bd2015ca7250f788ba2c925ead51d02aa54b430685390366149c29a81b507c243dc6f6953b1a8207e40148db108d2111c025845d099a339c52d814317a954ee12c884f21e60144708847b196d43de0aa951d2a5a1a7412c953121ee54ec6a681c72a7b17943498d34aa7754740aa952d21ee1a74a79953387c209640d981b503f200a402595371b7a336ca999276aa7316cc33a5533906e48e40c295152a6554de1f082592a6e20dc91c95350a360614a8a8d0eaa6f4e2c0dd8df8a1ef1a74a79825921ee54baa9ac1b3036a07e4014804b19c6146c66d55339a1e146c684552f805a03ec04080532a2a54baa98c259109e43cc02880532a2a347ca97c47b193d54b6a79869d04b2320ca8f952918d600c4a939353107a1a74a95c2590c31549e04080532a4d54a612c951f07c206cc0da81f90052012c63181852a4f5454633551f98f617a402b8c7700665396a72939699df00b4677476580ae1d92a8ed51f189e1aa461b8c1f2a3a30faa92c5390a5e11faa91c06310b50d4e04a80fd06a5547e109951f0d8e30dc60f860d0a72149c61f84690d82117408b8bd713ca110ca90c47b0249547e60f8c3718b630fc35f951d8a36117408b93f0a89f0934a27526189de49820aac155186e096463b951d0c321b046d6551d821e00b412c883d26a602040d4819300ae01546c38d091b52218c6b0551b84b232546aa884f21e6015c0288e3b1bca11ec664461780ae0fea0aac1a502a90c360d9804b029d055618685c5183e30cc01c8155049a09046158c2f0c2e1fec9b08c2728a2314a30bc6f118ae179c91c88372a3a18420aac1550bce17ac62b86f1185d055601c85c50366185c3f38837184e48e4931936726c244c425a8c5318560c240258154861b17140d982572a36185c3f388372472498c0d48c1f184e00e4898936726c230ac25a8c5300960c340aa551b84ae546c41b81a90c3254763608c3eaa3717ac2f48257036606d491c92630ff606a460f8c3b185e309c89881fb1856012c1f08028aa3318c496c551787fe50f2962c1b30a4e14d40a792c5029954560d981b109e205e2a89c5e70c2d5446105828292e3140c26f8970a64706cc0da85b92645543e0e884a490a706cc0da885297f315d45fc4bdb8eaa2f6aa86c5390a5e17e42fe847eaa1716ac33a54b7850652daa7ac4b9166953060298080a973175429c85270d8a18c4a5bc4690ce138ae41583fd8fca20441fe4aff863e2bfa6cdc1b3036205e26a4c11708ba26e2343c1b12879084ea7a837707120a24a5c8db90426312c02294b70a4e14e42378c8b1bea11745b74213a9ea0ddc1c48289297236e4645802b00260054087950d1a92012c1098e1b04b210b43438d9b1bb211ec71586a90bca1a4c6fa4d9b885a33be12c94c68d0f53d41bb8389051252e46dc8015002600ac645950d1a92012c1098e1b085a096465f80fb0f6648e428d8df4842736e4a868d490426542c67742138bb214e41c4837f047e09546ba8d9b0bfe08bc10985bd0c6e1b843434cef9b7254346a485d919de043ca8787b30f6248e49539511298237643fc8d750bfe188c34e90351be953062ec85fd285233bc6dc8e0d29823e12a88c05700aa014c6ec8d751a3617f493c819d1b35543e087819f030a02047068d1b00ae1c646ec550d849644c43ed92652a1650ec6fa550b884e37d2a82c19719dd53f604a80fd016553d61bb8389051252e4a8294fd04e214e429394f52a0711b461f845f022e540aa7ad4fd04e2010ca8594f519b606dc5088235049209340c18d611b0e36d414c8d08aa17149c29c846f29ff09c4a7f54fd8a72149c60f804508de52dca7e5505aa0a52e40158c7f0d76047463b94bb0b96109ca84d3f12555541e219847b1ba9541629c852708da043c138807906ee0e2414494bb2a0704ac4dc5501883636b2a7fc46316dd53f6a5d8b6ea9f74b340404b4988c62d22109c3850a6a1bc41094847908e4994955421384261b8aa7ccc1f022e30faa7bd2630fd553d661b80451a6953ce08e810f18fd53c66848d8729df0cdc99f54e3a9c636f2a76cc77084e31faa75c1b3036206740c28d3119fe0cdc0bb54e98fda539e1e282daa9cb1d2c04054e3884e37e2a70c5ff045d537e2198daca9bb13bc1a454b7a9ba52dc64554dd84da09c46a454dba9b60a541488d78a9b714e429785270a6a32941498cc2a9a7) (ReplayFast.packedGroup 6 0x45c2da85a70ce20fcc29c852f08fe4e4c36394c9183635846da8dc900c610642bc935e9837117448149f38a720fcc96e44bb91a606d40d985390a4e11a40fc80a5008a00a45cb8213036212ec63b8c6f081e50f460d843d190e09044f94c1b8a5e149c0d88c830b0215dc471c8bf0396239a45dd42b190d12ee0da81b303f2011401488530bba238c6b080450a4e14d460d83d91b82085c1828cdb09a606dc45588bb048212ec6da8db118cf10f43134c1b86ee0dfc0d883d11b0e0f1446e8bf9839622da471c1b111c52e5e1f081b118f636a4471c45d1172072c4714a5b87120dfc0da81b101ee11ec15348d39ad231fc05281b30a4e14d40da88d3048208d411e8df1038e363c0fc804524ea0f640148dad19c637f426984bd036e22ea469c0a5036606d40d888d303f2011401489f39156072c46848d398fe02941c481b306ee06d40d88283038e09b44f988d3005223540e588ae91a706c446981cb115923e60d981b511ee23e401449f38086338c0db8a1093c31a7416b826b04da071c4efc04529852766022808692a70fcca92485f85e22b723afcd61016708fc9d74007881e00e424f9035102e001c3de80b283271754362929082ab02043d9923910be4aaa052c155032602942ac82128a7f36f429f8caa8ab314e4297942b08fd14fe3708d6087d71abc24f413f9a9a367c93a8cf2814b14e40d98527036a06c46438c471be2375401694f308360f7c02b85590a7e09b46a281f908d2110c6da8a5b12a6255c0528029009633ac09f87b3010208fc12a81851ae2547c6cb413fa4721e9c09f83ea8a7f321c6238df11baa53cc2ac841b0a7206cc29381b50a7e35140fc84690886296c5b289570052012c1058ceb02822e5a29fc057083600b429f455988ba36d229fc24b10be38c20c9c155032637c46238c87036a06cc1f0853f03f600a40158db50ab235140258ceb0ebe061468b475f836a06cc1f081fb005200ac6438df10ab235140258ceb10c606746cb4559884e50ec9d94193842650ac10985d50a7e182c29c83890a5e0dfc293853508d21d7c431903d286e1bc4155876f09fa21d47bf89d929e6064c6fc8ded1a1e380426e89f30eaa188c3658e0483271034297853509fa0dfc3b781931b7a36c46e28d090d5e13742ac89f30d964caa0c9c52f0a6a13f40c98c8308ba279a0c9c37f0a5e1dbc4ef81931a49277e20689e708ba323c63386af09ba15644f986cb0eaa32624ecc52f0a6a13f429c852708d2307c61f8c37185253e46218c5708ba13744f0475f8426175429f860b17f210344ef853f17f214bc29c8d930a4e11a41bb837f0ea20f4c4ec8c3f189e30dc6198c5b084611741e38c431786166c3af49d986fe14bc3a88539090a182ca7994e31b4a166c60d925701d6385c2138d8f1c0a27647004e179b0e37246e289d9878e1d544ec4da59b4a36c42138dec9b4b10ac2188dac9b2753b460f4bf984260ddc297837f0a4e1a1c21b8f85296e1b2c1e9857f17f231fc6398c83193209541e3857516392fe629c852708d22fe412a81a91b6237b470b845d078e2c625fcc5270a5e15fc6c78d871b4a364c22e8bf8a96f14fc30593d104253e1629c852708d2084c60f8c3f189e30dc357845d1f0a2feaa21c2830ce53e16619837706fe1b2c62d83d3078e2f0266bcce70352335a6aec719030a343a60dc37f070a166c38c834893bf1b2c310475f8eaa315a29fc9df0a7e30fc60f875f0bfa0f8429c81b30a4e14d40da8c1b1aba07e40148469186e012c7c2845d184e10dc62184cd29e93576109875f18361b1431885d50a720e241bb8527296d306e4ef853f185e0e241bf82a7189e0a4c61f8c1f0a72149c2348c3708ba2bca4efc53f185e30fc60f875f0426175429c838906fe149c29a823d299630cc93a943708d230dc61384cd1886117425c942b054e313c1498b848a7f084c3af85d50a72149c29a94f30a7e08fc12a94cb18de35a46ae9275286e11a46b084cd19a635b422e84b90256277a29fd4f30ebe084c29f8c6f00aa306ca8d80810f62485c410942b191d4b5e04092d71041306ea76853f98361d7c2fe840d0a720e24297837f036a06c47c282a70a7e12128f9cdad1a6a1abc8f954019ad2109c6b04f85a802084a60dd4f30ebe084ca15802d0bfa0f840d981b5183607e4014804b2a52015404087b30f621ed491c9217103220846fc8dbd19e611743ef8f851c6e384421b94430d3a127aa94cc1b036a06cc1f081f90052012ca93ccd3030a067c68187191ad9306e0168c1b1ad235846969131287748d4a1d4c1b805a015404087b30f62498c90b88211a9a44c46de475f82aa321c6238df11ae236d4a938e1f00aa08fc087802d08ba109c04087b30f6248e490b92ab0b161d7c60d552780aa08fc087802d10421f949a98081084e36d2a90c2551b2d547ea778d16aa3b31bc6bc8d6506a63292a8dc02d006631da4eac5ff0c450b2e16589c7136e0ad44ea49c785620afc4de42cb936a271c16589c4a9bf17bc95f4d318496095469854c78baa19c42d58620a5174a2c0595417a43208829d9c24b2261306e23d8cba97ab02549d949ef87a60f1c4a8484f9876104c61b415582aa13862708c3f084a30da29fc12b01ed138621694de88af02bc4da41ad9c224e2c6d8415597aa547412c8155035a53cc4278c1b1906))))) (q (q (q (ReplayFast.packedGroup 6 0x165a64ac58b280636e23d0c41b086610c46ec8e1b0e3238322cbc7b1254e06cc0d887f91bb201d4a8b818082c708fc6ba40d383e61f0490b8221043a034c2cb81630f4131fe032821298ef106ca834c738b82091c30a4c6b89c253946d64b1d8c2248b428d49af83622c7450f81cf150915d62ba89ae98bf37e44108d68983f15241cd873e983706cc0da81b1287a021401481b1183622d40f688bc9837077c602c1cb11b52f5603b903c94331bc427e40a9815226524f9c41926bd278629c852f253526a611f82591ae1266e46889b2920f14e4297848491f3513c469d4f705ad15661bb83890ab20a2460f8c4b04e214e429395028ab323e405288d3184601c42ac47e985261fa441048f9814a234c6118071187601bc61785f7183e311c1208c3f0d8210643498c3691a7029447c8c3b00ea30a403b8c2f05220dfc0688389054a234a47cc0d113e5213e4278c4691a7034446881b1024606f44cd48d1814a04640898107183e019462f48ab8362220444181cf112114fe01f85d311a644c225dcc77190e104c63d430d8bd61892052c213143214fc052942b1be1029605284bb03f614fc6d68a190c0a084c0d9852f0a4e14d40da860d11f21774022821700520f846e68413061a095c6c786f124f20f641828e011a1e140c6fe8ce309a6137c25e8c04861b0f840d981b11156234447f843f061a24142888179120e057c687430d896a050c1868ce291f314fc63f84bb14321b8465980fd0c0a08bc14780a51b5a084c31885390a4e11a41c483770a6a0a0c60d81c7049a513c47c8ae50fb2010c4d487ed15c627841f3867115ce176c26949a388ba00e413685d3040a103c469d235255514fe4d18c6b0a7e22ee20c84251b5114fe63589a309762864302822f051e22ec08b86790436234c6d4853f0bd201745ea48d3836a06cc25d81fb11a600a450c86e11176045c29c852708d21174093889291a7268c36082130a72149c0528469143250ac45d811707120ddc02282830376234a635c9a3042612ec29c8527014a07ec2348a190c0a50ac11786e11176045c1c481b306ee06d41f08029008a010c1418c6b11a6146c4018809248a1eb4a278ca127a6333a469c04511a64a444d48ae298d71b04212869111a64a4457449a3842612ec29c8527014a07ec2348a1928561b8445d838903660ddc0da8db508ba0cf41f08029008a0a0c6a2826d16dd22ee50c8213117612ec50c86e10c0a08bc14780a503f614e40d9852f036a268c0228c62934707ec63b84250d82317c0858539036614bc0da89a318c7533401449a398d6093463b803f0b8a268c3788c950bce4e5c41b883924c61fb40dc82d905da0f0c1b549a38086318c6358377070a31cc18782ef160602144d14a19993214e429380a5097607ec234838903660ddc0da8d25143231fc6fc8df10d5254941f0903d00520a3c0228283038e0934a278a1115ca1f6405592069433029425d81fb0a7206cc29781b5143201147c24a19814a12ec64c8d250a72149c0fd846907120ddc1bf82831f6e00ac0219525207a0a3c1558a19022e47cc0758d48a3e736d469a8dbd252247cca7b944e9433321c63b842514314a466da824d1a693ede29c81b30a5e06d47c2c0291b270f8423f4d2584d6277c60d88d31a4a1094643826d1a8934960fd88d3036606d44a98fb707c200a401580431432045c136845d1a8a4d34a0d4a1998d6321c6478c630ba6093436085e5278e4e2c25c88371906498c21c81b9028e286264cc539014a12ec109852f0baa17fc7c2847e983731fc499c26d038d234e60d8c76800f117400345798d96188a104c145041112ee052821307120dfc25d8d930af20a9ca9288d329921754a868f8491a706c453c81cb142515e649988d3097615e46928c989f6f14e429785270a6a31ec136940a9b2724cc2bc84bb11a6364c69289330426029446984bb0af2364ca8685d52a4a3e1621d86269b27532464c8d931f0a34b41498d4c9f0b3e146b88d611af210948794f85852636f470f84250d8217ac3494d9398de0a4c6474c998a7214bc293853508f631eca058dd5289e1f6c932851b1b5124ce1bb838909760a0c4698213193224cca6d94b9172e364ca2787db24ca146ca694d9399760a446b84b979a5a0a44650493399320dfc1c482a506ee12ec1418b97122e22c405792a512652e5e4698c9906fe0e24152837709760a0c10985390a4e11a45cb8d9329922b6c1368d35084a35126c9c5390a5e3e125cbc8d31932045c1bf8389054a15e41bb84bb050602941098539036614bc29381b508d22e5c0148d9329923e169c984849b2726a45784c9987120ddc25d828311a6084c29c852f0a4e31bc62f8c6b046a12142348c7719324e4c7c68c86993314e4293846918ee4e4c2128c868af315e41f98377071212ec14188d3014a084c29c85271932549469284691b26106470bc40f1b69364ea6481170362364ca1e89a9810a26244d480af133d364e0d981b5005253246c3c1b11152072c4674d2584260ddc1c484bb050652e264ccc6f18d608d49528c770bee103c7c38c8f2726321c3608fb68af30ddc1c484bb0506234c10985390a4e00542d385b508d219c434e857918ee31bca6c840f0bee3e1c64793931f6e321a2bcc377071212ec14182130a72149c234857911a5306e1368d348af3) (ReplayFast.packedGroup 6 0x176c6c086d90b790c2e42b9353107a0c2a7dbcd351a5a171436085eb0c29386e7c28cef07c2215c0d981b502ca386c22a811d1f6e40f404087b30f6248e490b928d1a6a35840fc8829005201c4655503d836606d40278055005207e46964fb79f0a386c08e845519de0f840b28857207a3edc040503d88aa215c3d99353247220f4946830b1ac13ede0d981b50362013c02a80291ac222a446786c1251a200c40c950e9c3733bc1f08f8518de215c0d981b5019a4bb413580f91c361cac3ed93530102013c6c380289c374bb407c80a7036a033413f826b07c2059442b8d2d0d8201542f587e9010235343d89353242e20f441493971c353e166378d8b814e00cc0188d8a9c3711ec6554d8b983634d2698c1a31b1533be03c81b119dd345e0a281b8990f09ac0664c7780564afa637c857014a33fc68b806f18ee34c46438c6f1aca35e4a1c8d68990f215c0528d1700de31dc67f8d31190e546c052804f11a2215c04087b1242e11c414988570bd6234495f8ddc990f029402788d1190e35c470f802d25ad31de0528d1700de33fc4688c771c3637546438d71005a02ca70dc85719fe345c63b88d11c3617a4a8d92be9c37215c67f80a5009e23446e686c11c3531de63b8df10842373270dcdd518f6373401684332889385e1c28df502ad0e16297837f070a14d437187430ed538362e292aa9beb18c43b08d598d8e1a6a698cd310842106c6f84d319baa10cc6e64d17867a33fe052807910ae01c4092899a98b735c46bc938b1ac130ce6b482911965215e053885718b626a467f8c1b014a01dc42b8c5b19fe306c05289a900de30ca67fc25904963512619cc5b0a7214bc619848898b7215c4ef8559188e306c1268c2a9867215c4d48605186649e412c824b1a2e35142ee8c1b014a003410b8305030a33aa619c2592a41215ea868c3310ae306c05285d513be189c20184409867175429c852f2856189c21b847e9837012460d48578baa277c29c852f06fe532c2ff8cff1856092461982990af2316ca158c4f18261d4442b943708fd215e62b8c290a5e14d427e8857188533fe4ef94cb049634c42ff85791ab20a6467f85d50a5e0dfc29a942b182635343a88d552a4a50dc27e88571a8115e62ea857898270e241bf93db28ce1bc242bc4dd0eaa304a3dbc8570f6d36e60de8d16991736e46f849df997e277a60dc5dd04fe08524efcdf506fe322c1bb83d1071214bc2938385014a01044ef885326460234043840d1a26306c2c28581087a144ca649391045e0d2493d82aa9837376460d4d75836235d26fac37f19160ddc1e881b3036a019c052804113be37d4a6481fb09d600a41f08067036614bc29a81b102f2023427c85131bb337646fec1d703aa252a6fac067014a010429c852f010e4ec468984809bb306c4473c8dd114e079c4734d759aea23740f188a69aeb07340ec88b69a2704840524c8b8a7214bc6458d1300ca01a403580671a0609046ec4d13991606cc0d880a50082023442989df1bea10f49628d1302f205dc19d8d749a27344c0cd8ccc9beb532493c8cff049a345a4efc27f13bd376668b942b091136e670b8dd49aeb14bc29a843b087a13e26a4c5d5286d322e6458d25801a01040524d1b86ee149c33986710bb61d3264ac1b3036a16d42db8028991732fc64a81590a5e14d40468087014a048468d94c9087610f427d92c5191608d40494d1b8a7206cc29781b503f6318a65fc5390a5e4a7264ac5390a5e177410a827f1929326629c852f192b4a740524c8b9ada062466940a7814e37d263fc38906ee06d406380cb00920a12625d2e5287d05960d981b503f601dc01440d3808e0332053c0d30a4e14e42338165014e322c625812907120ddc0da8041050a0332625c0d3014e322c1c4837715030a1408247a18ba600fc2cbd2cf0409084ea0b820482cb034c0538c8b0a720e241bb8527036a0a140b2816788ce03320b2c0d3014e322c1c48377050a04140908c4b008e5412082c5390a4e119c06540fb8a4e06d400a86590199034e0538c8b0a7206cc29381b503f201240698d7501f604140148db908ce0f849768dd901f205940908c4b006602ca0b2c0a7191606d40248539036604140fc94cf0051041608281651a35041608285390a5e1204032818b189505960828dd901f6034c6ba806d00ce32fc625823f25f5058e0688480820b013c07d80d31aea029c64580490a72149c0da806b00e2312c65f81051b72119c01980cd04d60a4411f8f8d0102386c3da85d90bfa1fb4a0782d681f703ec0b2806b02c505960538c8b009207e40d981b500520f840b1cdb9081e3762069c5390a5e4a5c0538c8b009207e429c81b30a5e06d401483e10902029c64581b5009214e40d981f900520f8429786e108fd029e05180d3197e165c3d08163189608fc0b18c4b0222034c65f80a3042600b402a80810f624a9c90b87b303e614e429380a308da06c4038806d1bb2346c1ef85f710560fec0b381651502280405387a68f4335d403780a48b2f058c07dc0fb1895058e0698cbf014631fa069c0d31896034429c80a30a5e1204035821281a7034429c80a30a5e034c94780a481a735d411f80d301f7109c6dc40d3812a03fc0288d7502c6346c01680fb0f620a4406941639aea00b402881630f4203ec3d987b12472325490b92fd0636)) (q (ReplayFast.packedGroup 6 0x4a94027801b003a029c0d685d518f600b404087b1242e0cf40378d651042377431886c50bf219b41c285bc816702cca8d8d8b0167254c09f83f3014e06b42ea88570a5e18c436280b30cda19bc22a826b04fe03040aa93330b321a6408e8d69189636b234cc0570f421d7a2ccc1b503620a8c03780f68b1704743ee415580ae01e43a98d35023a0552059c02f027e029c0d686c50bf21d843d3805710ae03e404087b510321ecc931923907e616642ea85390a5e06d434c80b3257e162c2f98481293626240668455255636b46e2849f1bea1b0c6e44989814e18c442b837706fe09ac13f82051a5a355496c88431bea0ce41e98dd88f4f029c31883f30a7214bc34d80eb09011d860da80c70cd603122dcc01d25c116662fc86c50c6216e42dd8385264504fe1f980a7035a1754052801d003604fc31886c50bf216f42cc8385931218c41bb8527070a1d840ab4599814e06b409f85d50c621b14952866c827f015c42b88d101021ec490b87b3014a0f7c0d685390a5e149c29a8c1318b601cc95f858b0b3217bc6478cc31a3e38c404a87a7025a064409f4c1391a202940378c1298b70fcca8e94db1c65304e05992bf0bde35e24c4c5390a5e262434d4b47a55648d4102498981e612022bac455190d0c2e14789aa805f00bca9281ad061617fc017800d014a029c29c852f13120a8c240430b861600bc00680a5009200ac05381ad10ae0e241bf8d611a5a359402b84152a4a17e44c48d69054a03ac08e80810f421ecc13592392882032a185c055005e0034052802b014e06b442b830b2a4a17e44c4828f0aea26ac6f28dcd0bea04743dd49ab8bee49222bac0a710ae00bc0d6830b2a4a17e400985d5002a18c42de800d014a011c01586d90232015404080b30f6636a466f94c51bc10c2e1858415084e3732185d5011b5100be00680a5008e06b42ba802f0e324a4a017c0550bfa0124023802b001a029c42b8da5061600bc6678ce3023a02043d087b30f6209ac91c9217287e208422a939319e500be6d28055009200ac42b80a713561ecc3d89239242e20845a3811d182600bc9558d411c2211543d0826b2725304e0248857014e162c2e982211a9a0a3c4c44b47838e3e0c6f649ab8102067c08e8dec9313004c00a85d506ee149c31886c50b7a1a6c70b88298cda030c337457598b620a40d685fd001a0294024804710ae029c297837f0a4e14d463584cd0aea04746d68ce31bda31bc25c942b182615e43a88df91c0238143aa8b468aeb06b44148c5b18d626242ba498d828a050c4c649898a6a149c00680a5008e133442b80a707120dfca158bd505563dfc4d58143131115d60d6800d014a20a462d80a7008e31ac2fe8857071214bc1bf852719c6339ca158bd50af20aac67d857f1efe15d2637cdad19c6071c6c793fd1bd931ae21b868698b706b400680a5008e549a414c829035a00340528047084e36946ae8ce29053003405280470617336c0cf90f71b6106b603c81ad09c206b46da84271be106b642b81ad18b635c41858dd5105204642fb8c76905306b462d8d7100aa31bc053882918363512185c1ad18b635c402a8c6f1b6a00cc42b80a7036a31ac0068071061620a465d80811a8a1ecc3d8827f2472485c066881d08aa507a635c3e1035a31bc0d981b518d63514664c1f9009200a2635cc6f18b606b46b8885700aa36d4019830b01021ec490b88211c3e1ecc91c80790f4250fc13584552746032a62dc1ad18de06c467783e102ca011c675830b033a316c6cb80532a3d316e0d68c6f1b6a33bc1f08165009235142e9804719d600cc42b80a701021e843d9826b2472498c95593670fbe06e422a84b51c460bb406585db0e0e19dc2d987430ce201e49d186d0905336d42e9803310ae06d418580810f421ecc135923926fe0332185c11d1be106b60d6830b006636b2185c1ad1b5a06b467788570616316c0278071105235a262dc30b035a33bc62d8d6900aa215c23d88299966040ca68882898b70c2c2e281ad19de215c63594db1992014462d8ccd8206020262dc7b126a6485c41e847118b533266528df9193b015442d4c6b80f2296c6fc80f90bca1aa46b4805518d51f760818cb2861731bc67783e102ca011c0d6819719c506b66778c6f10ae3e1470d800d008e0124185811d0d82327423d8cc90b8a33349c593971a9a33cc2f3819d1c76367c19c9309051e06b440188090fda1eb416c81b907861f720d6d38b0fbe1fec71b92610359333600681b1106e20f491c926326a64d9c040805319a63334a77951519ad334e68b94ea999306c469a8cdb0b8e36f42f28615106e498c01d818529e13276360811d0092011c1f08857014e327469a8cdb1956171c02880810f664d4c931883d0372185417a85e70bca37046e28cd31b793276360811d0092011c1f0807910ae029c664928d08aa04a4065826b193a1ecc9a99263107a1cac9c59397199e179c3ef8d50993b02040288197193933260d8880924721ee441b8081272e014402985e7193e33241a1933e9aa335346aa8d5119a718c436c85db25b10c2e08e8c6f1c36011c0068f8519de215c185808100aa014c6698d032a2a067c6b6430b98de386c024804700263e14677885726a620f47db830b26a620f43d9923907c2215c0538d6118b6334c36086310c061f7c9cb8d7d0bce) (q (ReplayFast.packedGroup 6 0x1d4a8a4165a7d6088209fc4b717bd02ce2e2842910b500b609f802d0166310c2978527036230fc2c08577186e108ca1e8441088e17f442b80a706ee0dfc4d7857907ad02ce0598165035b01946894165814e04fc0d689e11a4a14e41c481b30a5e0dfc29381b50b0208741f0816500520a942428559092a36c46558d610aee0a4449b449586fe0e2415284250846382465b8d6d0d8a0a4449b8495127115661bf8389054a06c4619893711ae0744458421d843a37446e684231b51087610e8db1082e36b210ec411081e37b20d6c0b3027e215c0d68d250a7206cc29781b51b0e318a0d6c3890a5e0dfc29a81b100d6020c0348067054a13ec5788a7f0b6502ce6928857014e06cc0da8559081a1a1c05292ed018a241c22a826b016607ec01483e10b3206b444240b39a4a06d434380a5018a09ac05392ed08aa241c2ac840d10ae06c4059930f14b60a3c3b083850f4d02ce34380a51a4a029c4838559081a4bb40da80c504d6115442b838903660dfc15281ad01662e5c444888b005102ce42b8559081a029c6928687014a241c9768455036a031413581ad016606cc2c5838507c210ec6da8dad00521b0444c41ad843a0e140d646878ab21034692813f10ae029c297853500d601a4032806709f61a1c46889070b16024a343c37f07120a940d889a1133226b40af85b39a060a4464f458b836a031413592ed08aa215c1c287e28ab3349465f8088870b174c3a9430b9aea22aa0c0c5d3007e1c8a09fc13f0302349403584390112060409f806b08720f846928165036a06cc01480a5014e214c20584f106fe0c2c64a8539071214bc09082a5090a064c65d8db907091386060866c870b029c29381b1114a07840ef88e511b64ce49e48d5886170294692838906fe06c40448121054a0e146558d611a120a441854385870a06c4212943c870b0dfc1c482a5036230cc6878cb3061706f446b4181827e0f840168857014e1564185840d086e30fc6238c370d8217140c081650056011c0248c2718561c8c62985db070a138441b938b0c2a313c2f3863125b21b6462b44e1a472498c946815508aa09ac0654385814e00b442b830b081a04fc61b8437188e17141f0818102ca00ac2ac8047184e0124615872318a6176c03b81fb187e1b040d9946f017e0e1462785e527164f1c41b84b524c606e417686770e0e1d0c2d986d11a350e169d1813e830330dc21b8c470b8a30fc360840d185e17ac7c69397184620d490b847b00e230bc2f5840d036606c4627885b0526017c10f83ff18520c6c0c0430b8d0e00b4053813f1a921384623413f827e0c2c0d8943d117637342098dac827f04fc18581b1191650f2185c13f10ae14e4297840d0d320e14692858b1baa1f741858d710902166629c852f1a26166423f430b8fba06d40d8806325f632ec689830b01ed1f7603480651ae24bec65d458b8fba162c4984907836a241a2c5c0830b160292498c0a7036a3264483c27f01891f7664c840d10ae14e4297858b256e1f723f1cda91ac24bec65547dd836a031c22a80c504d614e40d9852f0a4e14d40d887dd00521f8c2e287532816071c2f487c30d8220d444d81ad261e3c3c657847e8fc714e429781b11b5236b469a85e90d82171c30a889b106a0874787930f1ac20a8c23f47dd836207ec19e930f051e1d842e387530f4f36a43af8d608ec314e429785270a6a502c696875f80c626aa3a9c03f168d162e29c852f0b151c8e3ef82f527dd1a661c2869910ae0294041899a8d33029c29c852f008202cc2c5c12109010e16221813f814e14e4297813f0d8a11fa09fc02d070a10f442b858b027e17e49e880a68b17029c2bac5d513a90e1605381932a4908766d6810b195506b60e3810b1941055601f85d3040904fe61d8c3f189e30dc617840f1f0d02ce0da80c5005f198c063402d814e06b4016840d0326549401683e1005e05941c481b306fe06d4059807108f65004a718029054e0a4c49d40b3805a103405381ad0bfa17549ff8906805b04fc05980a7035a00b410e8c1b1a7200bc42b8da91b9a04740aa80531a1a0a64698421d805a029c60d813f0166359402a8dcd023a00b401788571a7236a40aac03101021ecc91c81b50f4215d4a1f413f805a00bc0d6885703620f840b28699027e296c07c821d02aa50f421b81a51b6105561f08165036a06cc01481f902aa00cc04087b1242e208423d838482ab05546b0421d80aa014c6818719034a35b209fc3e1005e059409f805500a2329209fc37f07c200bc0b28389054a162c0da81b30d3200a40fc9323005a06b40538857027e1b1410e8cab1ac234d46d68291006224c449c808107fe1b0c3d88dc9242e4fb440e85f51b8908760fc83e1005e059442b803301021ecc3d89239242e055410e8455287e4aac5cb8aac843b215c01783e102ca06b405381f902aa00cc04087b1242e17f42ea81b5019a09ac31087a107fe2e5c110821d0bea0c6c3918d5482ab06d469681550aea1e8234cc02d035a029c1f0802f02ca215c02780710d32306c09f46998bfa175436284030c4104fe2c58385027e36b462f803329a10e160da8d4d1b7a00c43d0808104d61ecc0669239288104fe0da86af027e09ac066845502aa208498a87e282ab34b46b0803129f650fa09fc7e91a5a1e846b0402d99fe215c05980a511a2) (ReplayFast.packedGroup 6 0x13162629212a07715b45ef83bf053e1d3a63bcc7722a540de1bd813aa06b52ec0534fd587464e22686d38708fd312e1bd8371062d2a36021831694f329e45464c1388c62d92180c3011825096e39882e126e108ee625825b1faa08ec1298d0c84b7312c12d82451a193f5674182472131312e6258fd5046e093c6864fd5a20a08e47554c4ba16e428c1218e8a95df179430a42cf881616b425942c5859e0b1254dc1ed03ae2ae24dbd22718960e3a4d2c06b02510b1616289b7134a2b82162cb5915de0b144e242cf859e3f52548c5ad0b421c02546ca7d15360abc54849a5855e0acc4d24a79951a29e41588a76951b0adc1618a8c9fab3f544da82c313410b3e16482bd059e2b6a7eac2b1056e267a4dbc2b9055e26da7dbc5210dc512ae242853b09561a527c8c3b70fb93e360748fd295a32b445364f8986ce02427c2d485266e11aa7c1c1cb152938eea53869a95a338ec3d381cb15a13dfe95785f926393bfe56881cb14d91e9e2b783b10f4d38ee97889f68e7f21a439f4e378bbe1c0a007c065001e0222719c5df0e1108662ee82189c630cec1b24e238232044c7234e1f874240ea70dc5db0e11385e1cf8f909c230e741eb4e0d876242f2704c23b1da51a5e1d486969c0b181c9584e01a45618c46de4df9874e0e3a6fac1370a7537c63468bde9bcb1774336432586aa0c923d2c51f0f49378625886e29bbb0eec07a94b09bb33eb40818edc9bab1ccc174838e9ba3007c06346978ab61a5a6e4c3ff08892d261cb8b489b8b1ba433f4dc18082031a6dec5a10d3536e61cf83d6991f0ee46474db58bfa16f232fc5550cbe51fa6d8c1451fe136a62ee8d929b4b0a146cfc0491b2f176410b4d93808a085a6c7c5d9050d362e2ff8c3685ef15240a382f69b0f010c0a64d818b421c0a6bec5d70e0535e61d783d29aeb004400c80868def0a2414286f380921fba295c52b08d1163e37b858f0de535c6006814e989f0e94627864c86270e9400a94ab0626012c1884d6d804600540624d65874a1bfc2a9864c9ac310344724d5d8bb2175c18a4cef81ea33ba6acc5db0cdd1cb60fe81fb054d1a5e389872c8d2b1a5434b85bc9aab17543118d518b5619ba0b7c16f02d200a26a6c04700920c526a2c6052721350636c862b0e0134e6257853a990f15bc9118c86889f1214241844f28ad34d62ad87131132141c253816109c534c603a817c972f0b845cb4c4f862217746274d2d8086053a692c06d02ed1e261d987889a3f116c4724d1b8892316a689c6070e3d34367498e8104a23a6a684c5330a4a13323c4c78901e5340e2b8922299ff4c3c00692ee9993211441c42fb87460bec6644caf8746082c6574cfb802a009c0a74cf38c0a1a6a659c5fb19661c7a677c691055133ae12a8259047e4412673c4010905337e777824d1d21335e93c8c370381334e2098ec2999f3a841208eee999309dc1c7402f805e0a0a662c74f00da21b2661cc3504ae312265bc3a3196d32fe033817699770e0c1414cb7841a175c18840f78bf61c7a007c00f01ed32ce2d286228feb019c0be43278fea0c9a657c041050532ae15582a50c0a329603493908f8f01a43e34a5b8cba296a650c5072441327e34686d0993301cc9ef4c9582e2070a647c71b0edd322e346876e990f03c44364c8387fe1102079c68d01e531ee0ff8c4a98ef118c89a4c738e6a09841c740f181e24c92079c56d0ea103be07980ee98df06cc171921a8a2f13cc28b4c6b84164bba631c6d70f6d317e039822e98b715442334c57897a4f1a629c38306ea0c423dbc7b70fbd313e188831300960852625c2e30051112e1538c37055509a6225844d04d104162938539020a11b2132d22704ca0e3a621c04927c530ee03786f0986f01bc9c84c3387c6364a615c087088530a6034822a9847082c1434c1385f60e3a5efc571077e1dba5cbc3b7071d2d26320948c968f09749084aad842a011422346858d0a1a242de4a7f8ace121252dc3a3041a097414249e1881e4c4a4e3c40f20690ca620983288e0f17dc3834495883212524d7c10b13e526b62f58c729357174c7c4484b8832212a4cdc24126d51f0e2f487c28d2710943494999884a3e324c9c4131dfd14762f2851c8b17074c2c549898b86544a4a9c2bd138d08261cb8208927303f45a44937849a43ca3b2c2530ec9207601e93ba865b04d4196455d80b620721d5c55d075522661d48898926315849a049078ac24df2472c03f287d235e0318e328e7b150c39e47d387421f4a45dc42b27411f7e01e87de915709049da474180c21d02445c3b124a50bfe2b7888a82630bfc09848778742523a3adc07710ed0eae1d5875a9133156c8f0488b877603d40e44885990a320c29d417382e650b2429c37d105f0dc4142466b88921554335846c8f1f1e3c92147e38aca1e4c2c247dd8ade1e9e074886c8ec315c41df876a819f1a34067475390da50f230bc2a70556025ca2543ed877e50321b6c5db2a310ca62f485c5265a00cc41b883524724a9c9b385070c2d0c9e194836d064d0bae02383ed28a504c609882ea88e3015423846dda472498c36e451d8b821472391c06719891c1e058882f206d1a660af816115651a1e0d981b5199116ce27787208b33176c9d5458b8396075c4c9455985da19da24ac0631fa90dfe91c8e0c844312f417a8b04843b)))) (q (q (ReplayFast.packedGroup 6 0x2cea1e3c3c7164153d695387350e6623fc2de86090ff2358aa79d36700023a22a60c7330e62182419c871ea9732cc459386ed16051bbe2e286d70c2220dc91c92e929724d9c1f486ef29823132a24c52d07024f4a9b7d36f0e8125ee41b851c8fd3177c3f447cb809651220d5c7cb03551da641b897b0cfd090e12187688fd31ccc39794510fd153c64518641112553b63ee943ca9d70a4c57847e99a121c02181c3030fd253ac20d84151b5d53ae620840f18711fa618187e9187a36ac2138dcea9d314dc29284691836119a95ed2bd188210846e743038606019429687e90a6e1202a72cdd71b6e103c6f95453863a0f14585544187160de410882170bba0a223f4c40d288253743f45441a882536c6db944128a5538e317869f0c951fa6a208c3880b71aa4120805b0fd15106a208425085a1034a6e8c408b3f07cc36b83230b3e202c1125441a9b65104624840d29bb01ac9dc54db83f217646da543f8e661cc4303943ea9b34ef4a6e875aa9a753a441c54d1a45a1f7a0c2c6b30c2a20dc91c92f119ba06146854c579b3236246d18cd90d66315aa18c3e10a4a14cc0978029286214b41c084f1264203b443652f18066507245dc7350e660f8497841919b3a04047178619106e48e445d81911c1e360c68e54cf9b1236dc6d585e71b8e064468584f70685530e265813ea98318f4002867e87d711541f54d8389e63412393d22d29710d0e39987310c120d0c3934d058e661cc4304871c8c3710b4019861b1ade38dc6bf8e331b06262441b883d24724d4ca5c87df096a3354025830502a635ac097811d29823412719c7330e62530a30dc3e1085a1cd429b838d0a5a14940fc8e331b0638142ee85df1aee35fc35a861b1175533641b86189c6710b42e280330e661cbc2f395130fce20dc66a9239060a52e49b084b51c6635fa689c7330e62344aa64c4130fbd5316620842f1889530e30394bb89de1c72a5cc5c5085a1402a5bc42d1b5d52c66fd8dcf295711ec65a4e378e661cbc71b474b8c2a1d2c9d74e37860e38daa53c6031bad523ea208db6a91b1a8c3f454859f0e3882a33c7330e621c7438f84d706364d2c96d545789e61c726dac7350e660f846da53138842015c9895453886636baa25c7330e5e1c029add35b0ed1511623192aaa883109c6f9543f89de1c9aa1dc31f0646341aa1cc37907021cbc39883d10f2d03de399873101ed50b62648700a83f507c52c81cd13ad507e0e781d91329506ea0d8429085e36baa0dcdb3084a37baa0bd417083210946d554179b9e104c6d7540d8bbe1c02975cd6b00c6373a93bc5812615217621c84f110b917262e484b708b60fa255dcabb1abe36242f5940d272d2aee1f087350e6607e497585bd0bc6180c55d92771b7d4bae2ee85df282617ac6bb8d7f0d6a4baaa09c487260e38baa07c5e90bd6359aa06c6c11b2132e66b788ab1971500e6eb8db7082a31222e1c5c50b86370a90cc5f7046a157490c8154a7430e849d041658482018c0b2540184de08129ffc05b04820a440b24f2984de3ca24fdc24d04de05544f4d4f705b527964f489fb0c8e27924f4c6450c8627a29f7c5c508264cb29f6c4b70b9e1bd29f5c40f08b6172c1fc8001255505962f58164a7bf153499c53d38e9e50f29ddc56507621d3a956c36b06911c1e2e992ac8de70c1c3794237846e1c1a9dac06727a94ece17782f120614ec60328088a75f015411f8080a5b717dc96d484788c600e44238806a757063c7364207807e081a1e4d1530792478a127c24f1d1a3ab411b8e9c849f4eac127824321494eae85c8239220d4ab695683f0a74701a41174d71803235c2575c64515d54e863c8874c899f152c28784cea4630ef4918481f8e7a1bb440f539180de538253fca7f090526be02e89ae933309044cc4de185d237829c4c389005a18e41bb8288a70f00c40e3537f8a9e504a30bc72d0c2d2f2e2078bcaa14f056485347c580da1f129bec5b10c4d4dc62d38626a6d7093411a911e9bab06cc6ea536381d204a2984c4f1261134362b38d0ca6834d040664edf9d6e109476f535f8f4e075c0f08a0ea69b075c5445341803e053a992c25704aa092474545738ae64c92995c017001a0332992cdfd11ba079c4535323919207444774e478eb6120a07ec10301fa042c723531d8a5a14dc24253158d92120a987c56709f5391608e81171c894c2603a840aa5f7005c00680c4a5e3182c2de4a7f94fe102a970c4eb09f118de1298239223d099e1338636a52f4a4c75b92971dbd4b761d2864ca5af04cc0a752cf846a092c74c529b83f24a6a635c3a3050a31ac1444d4d9a9a4bba962c52d0a6e11fa95fc39d25c54ac680781b71eb91a0e25686828df707ac0f0888085cb0b9437d52a5885a45e25cbc1b1172d330e661825504b23662949d293230e10548d9529b83fa0a1294bc4131d894a4e210842d22d94a462ee8674a51f08cca54875aa4f718e4016526184de09b47af52498bb64d8c33a522b8bae176418852218e262f1a90dc3ad075e08ca2c5d2f30b162672909c1eb03c22652908c31f1625388e08f8e2299d733ac908824104ae3a4a908cceb1d3608f475552078aaa119a8f9c5a52a71478622d85cb2a1143de09490f380d6237a85ec0bf00511a0e1718682a12716a42db8674a07b177484948258b42542a37dc6fb1049) (q (ReplayFast.packedGroup 6 0x149439785330bbe083426994b91b85056e00480871b6e17a41818daf07e610fc221815b0b42177c3878dc7030e519c6b14187827a4fe46c18c57030e342a387c009010e36dc2e085e9060636bc3598615106a53a41f985370a5a1cbc398819d2a16358c31dc6e10901056e04380091b6e17042f483031b5e1acc30a883529d21cd4399872f0e62056c6e3950b033a358c48892d8833b4a9c90b83df03e620ac96d87110e2620b45ab863d167d056e00480871b6e17046d787350e6607e448885bd0c1218046b184951b7d021e18181f90bb2021c1f987350e6623fc2de85f92589021e2ec80091b5e1cd439981f90d76021a081c6c92589021e6348b4e801353a4043810302b6176404385cb001200f409e94e9060607e431d944b096a34249b38e370ffe3644953819d1882011421e9351286634443a08e028c7704f439a87330a4a1cbc29984d31bfe2cbc25e8b3b168a241432085bd0c3a2d020adc087001200f409e94e90606149439785330c76177c269870f0bd2056c6ff84bd168a2cd432093c682b75074916815a8e1f37cc712845b097a2cd231dc0870b96002401e94e907be0c0c39a87330e5e1cc40fc87e9109637cc22d8b3d1206240459f92ab167218ec2de87ff0d42178c90b8e21105a4b643008d731c4e1c3c415484b8fd2021ca74884b08b61acc59c484b8bd2021c00483030e661cbc35a884a8fd3021c2e58009007a0c0c399872f0d3a22142f48615278e20dc25a84bd247250743f448858d3a021c2e58009007a53a41f983030e6607e46f9845b164a240c955844310060114422821504d649cc3428e20810f0024a7483030e6a1ccc39781f9010e37dc2ee866d0d3a0f1c6f985e910974f1c25a84bd0fd31c046ff43c78e6a1ccc6348b2e810f021c3f483c68a23383c60d8884878f002409e80871a120fcc18183c70c1a10fc59384b9097a38521e3c009027a021c68494e907e60c0c47d8795097a2c9c4828441087e24547c34087801253a418180870a22212c47d87950b9e12f45938905122a38747c383c6922b1cd4399872f03f2306c2ee8c890b7a187433648fb88ba2cd425e8e2f2a1650ac712484b8012021c288830310964fbca6887948a231ccc397940c810f002409e94e90606149429984d3010e14b429b83f308fe07e429687330a6e1cd418183f30bbe144471b84810dc20e04398838711f62d2c5aa870d0e260d1c58945118a22143c47f8b25165616f42478b2d0d1211fa47dc5df06061cd439788fb183619b433a869d04d6245464b8117000d24563998731284e341438e8d730c02521247dc7311c3a509c0804087896a00f42e29367247220dc9f74009a9d2021c004845d16751ee639a87330e5e07e42ec85bd0bf6187433681008013021ca8294510a66149447d84cb29d2040c004415b8bd21acc9cb400982b612d418187b9183632242f4800913251ee6a818e1c8f2b38bc60d8c928e4f17142e78e2482b712d4a2883f30206056c4f983c71836173c717415ba4ea1764181852d07021cc41c38533087a499c59993d52866140c032834916520724586815b0e26349a1e3c30313e6306c62680570066140408e94fa8207116c59d4087aa0a5144299852511f6132c25a804b29d20c0c0fc8dff0b9e0f1c6f985d924ea365c48a8df70e4e118c64080871882015c019850110121ee404080f90206353465a47278e6a1ccc3978731164a2cf448185150e7216f4703861d0f290f1ea8288fb29d212d41e38df70bd251446ff85cf06061ad430a8837106a48e495394f2878f51446ff8303078e3104393931691f75414a74830313c24a646208057006623ec6408afb1be64fbc41e935326b12bee93a891529f237da48ac5d90e6a1cbc6ba866c91f751446ff85cf29d20c0c39a838b0e660e0439781f9183637dc47d85d924ea2cbca0989150b7a17fc2fc8d6b054e37ec1498afaa8271cd439987391c0e50e4634c61d18d123ee1f983df0e5e37cc22185e90d6a2c9c47d8b31164a185437387d18c7a1f4294cc9e12a0a5434a7494511bfe021c6f784b71685021e1e3945100960c0c2968381010e37cc21e926727a5021e6c88df706f20e0439785e928261ad441c87ed010e03e4591c3d1078a2c8c58c864705b5021e2968381010e01940338cb510da4a64688503d807251121e3d4511bfe173c39a837907021cbc2ee903d0cda1f2c135869d1b2235d46f994e71bf61b1c1e354e78bd20c0c30a88390fda548c6b5806913b203e4a734d759b220de41c086cb078f381c1e983c693c35414a2894e907e61cd4397950708b611744f085d91aea3e1ca87c66d0d8a4b127c3c5d906061cd439981f91c5e543c2de85ff0bf235dc7c38e2caa1f23fc482843d096e383a6bac5d906061cd439981f913e6306c6268033023a537c71685f918d324442de49f38bb20c0c39a872f18423234019866d0d8a0474a6f8c9093c3117422d950d13e631a46ba8c891842015c4f093ee9aeb306c6ce81a3189931a6181852d07022a6e9da93d293e7116c22e950d00960fcc2219281029e35d44f98c6900c2264a4f9c0f906f214b41c08c1b02423874660874f07a2017454d89f29327264c644550d860a0542a85c3f32589541667295052a0f53a459d550588b61174632ccf118363192a81c5e90012264aa80c4cb027f04fc71254f988c6) (ReplayFast.packedGroup 6 0x37bc2659361096e00141f48b45160a18f46e241f79b2237cc6ff8daf0b8a0f743978e030dae07dc9de8d6b03e61c9418f882d245e18f458a41f787020e1c1a3834900ee50c20fac0091b9e536c6f982451bfe012c1358daf0b8a3074181872906a635ac9de807710c60c6c19c8d111c061b5c2f381f51bf61b8465a86b500b2184441a883d10b24d4c38b84d709ba4e546f78439188200cc12c8ccc83eb179c36b85c507ba18bc34f851d0e2a20dc41a87590eae1eac91c867f10b2538c32481f5000a07dc38b845908c21cec1b7936686a700246e794db1be609146ff8639009609ac6d785c507ba0c0c292853303e617ac1a98dfb0c5e1a7c28e88370f5619fc32486d70dce380c71986cd099630221a9d4db1be6171418186b527fe52aa122c0091b9e536c6f983e11b5e0c0c39a85370e660e34296852503f2177ca2888bb1c0a16f467285e30c0637ec34f8e371c0635ac2e28381070e36441a38245063e4d6c58687e7188210e46f7404ba9d2012c64083df06a637da1efc7350e5e4a421a9d4ff1b5d012e0048dcf29b637cc6d794e90606306c02493371bee085417685df1bfe012c1828ce5097a1f7c06c880510aa163c0adc6410c862dba025c0091b9e536c6f98049042a177c6ff85a1183637dc6d785c507ba53a4181872f0096056c5a987330e620d4ca5d8e0286a7262436b85e7106a0d4c57288f50c7a20b21a9c63f0c8e2404416415b9bfe36bc292872f0a6637bc26584b7166a2b9c3238b4481ff1ccc39894ba81b317143ef87b72472165406c404b84ae3642004c009009603fc0ad8df306a637fc1ef83031836177412c8257048231046c88d6b008a4fe43e594411c06170c67243df81fe37dc0ad8df30b2637ec34f862f0012012c1a98dff0b8a17a41ef83030d9a096412b8241188236446b593f91c061b5c3b4851c8b2703fc6fb80090096056c6f985c50bd20c0c12c825704821ad46208d911ad64fe43028e0324f24dbc688435384b2095c62083d91b21056e07f80090bb2056ca28944b1a1238dc6c88255047a31046b5843d27c1056e07f830329d217640ad81631bf6306c6408353196a1cd4397866d0d960fcc399852d0a6607e42dc85ff0b7a164c61d82991c0625c468845939c0e0de41c085928b7303fc6ff94e90bb2056c0b18dfb0e6a1cbc33686cb1c0e18e4025800906060e2c1c085250e6214cc6b582a7052608f46c8927519ca134c25e8b8d170224d43aa87b882b70fcc96280ff1bee176439a838b0e660de41c081f90bf216f400a93e3255e1b241448e0702b6164e4f78d9082b703fc02585250e5e14cc93a86f319ca134c6ff84bd0e7225ba07fc04b001253a439a873303f2542c07f85d90bf216e42de801527c6058c1c583790512056c22d896882b7056c3708d77047e31341e3c1211091058e39a872f0d8a19b207fc04b01fe116c22e81631c3a306c6444163aa16012c07f845d110903fe02594e907e60c0c07f870f02c6387404386bb17ae110c03289d9024220446444163a9d203fc387950b00960fcc18180870dc2212c28d87ff10064a9c40c81150ff2127c3598d7681ff542c07f83c7183632240b1884b18c10f1e07f869d2a16012c004830311f638746448593197a1b846b9823f078e31222c9c5cb00ba042c24f8bcb102e205400187ab24724a9c3e093eb01ae164c157864a91f7542c07f888587e614dc296848110970024370884b110a09641e38c30910b090400443c780ca0f1a425c24118e1058e1f985370a5a058a07fc69d2a16012c1f983030a6e14b407f863b109638746b985cb25ca40f2425c04b06061fa2408c0a307160de414487e91c3a1c9e1388b6e81ff012c34e80ff0072542c18185dd0d8e1fa471481170e4e32f43708d728e4f012c00494e90606149439787310a6608fc11e8c491b320f643e587271c4a134c67692ab097a200c5fa8bf310321dd425247e98bd2171458e40ff80ba03fc4e34741997a090465347118a6e14b431d470f8e6a1cbc6f245c385da318a025d4e907e61cd4397804b1b6e17642e1950f1b75170ea85815b0c72012c6db85d90e6a0e2c399837903f217e42de8015042a0a240258db70bb21ccc39a85f90dc2358c2dc8009047e30e41e3c12113b1056e1f980878a6e4c6a025cdaf00120c0c2f4804b195a061c408883d0606095c12c86c11b1230e41ec85c30c21012e2f48daf00120c0c12b825904821b046c48c391ac6011403283d90de2170c6e38611106a4a9c954874109ae342c878833707e90026a748303001236bc0ad8cdd28a2021c6db85e90b86012c63c8c1b1b761acc30a883510724a9c3f6811f033a1f2c18285a11d2e09ac16b828f0ff23a246b1804f045d06761bc83810e5e2c8c6c4418780ba3a22025c0a3010e00240ad8cdd28a2012c6d78303022e5104182818704d609c41cc8dba810f0024a7483030e6a1cbc0fc85d9010e36ec1e3866c830f36246e18daf1b6e17a436094d3260d056e0048daf29d20fcc18187350e5e07e40ad8dbb1836177433a866d18f209ac1e38db7258a045c34e872f0d8e372c0ce8187036e288a0cec731036e28920c3c7771f260b6a0adc13d001236bca7483030e6a1ccc397873103f218e40438db70bd217043598615106a056c47f8b31164a2cb43238ae30d9a061ca7a92d91b8e06746b141878606))) (q (ReplayFast.packedGroup 6 0x1a8493941f3801236ac00280d91bb6116c05980330606172c95587ff242e17641ee87350e6607e473893e3002a16f42fd85ff03e6379c6b38de304860c1c6c640b3800a53a400481f901661764a6d8dab01b2376c22d92c502c71cd439985f912d216f206cc00929b636ac2ec800529d20c0c39a87330e6207e460d870f02c631f43658ddf08ba37ac4b485bd0bf618745ed8de68167002405980d91879083e29b852d256d036600280091b56375c1078ddb008a0c0c06c8c7d043e359c4cc8cb100ca410210fc7112589036635985c5108e24e406c8ddf0dc232c2107c0091b56171400294e90606306c38783df18fa1a74135803908ba146c4019239248a20dca7e8cb101b21b846ef85e50c2103666b3940f08b102ce00294e903f2087c1a980b3189a30e460d85dd0e1e144461088bb0d3a179422c8c3081670f8400283030e6a1ccc0fc804500d602cc084836f080a14447078e2d0c0616f42ef8e2f096e15dc64690411982163c08589991aee2f5414780d9042209ac7ca82571b3a4fe4431849f0202347426e86911805036618182ed01b233c41828d9d257e095c107458f8d8200122bbc0b302120dbc2888e0f03f21ccc39a83e11c5a180c2de85df1c5e12dc20285c5000a53a422e851b247220dc36083030c2217ac2ca8d768a230f8400294e90e6a1ccc0fc8c1b0bba1c3c45d85bd0d3a178c3018c911af61166120869282130f8439a873303f236ec6df85dd0c0616f2059c00529d20c0c0fc86a7016636ec60d85dd07be31e445d826b1ac6090408b82931f2902ce2f280050d4e0c0c2e2836f0c2220dc91c851b02121fec059879528a23192084c5370a5a1494299851081670c0c2f280050d4e171430888372472146c41c881900d601140fc93610002042460d85dd117602cc6384109991a41040848cc0880b14942998d0928a2132a1b7c045060614b41c0843926a24f4a1a9c21f07c20014a7483030e6a0e2c39983810a4a14cc0fc8e1d1b6e312460d85dd191222ec2de845d1ae6180c71082a705262dfc5798439080a08f47058b871b32141c71b84cb1709087e1f0800529d20c0c39a87330a4a14cc0fc821f06a611646db8e2108b6180c2de85df1c4a0dbc70584cb096e382c29685250b0215dc5f6436f8a5a0e041b74459860614b41c084591b7e0dbc00283030b1e358c35985c127fe11ec656458f83f21ccc39a83e10c0616f42ef8db31b86001435985c100d60c0c9de86e1063632b4085858f10c61bc46858dc70bce1b5c26e880e8b1f001435994e90606362412b8619033b20e43f6819c88b3011422c846180d642c222cc1f908c222ec2ef800508b6116471c86e103f222ec2ef8cc71c2a0014a74852d070214942c0886d0aee2cdc5608257037a368c4318d2288b307e423088bb0bbe14cc29284cb000a116c359863929d2163c36684591c25163e2ca84bd096e33a4a8683790702163c6ca83d1078a2c622cacbd50d222fba2c7c2571b29127e296853310c62862230c00508b61acc31c83e129d20c0c39a87330a4a14cc0fc858f0c0616f42ef849f1afe16542308d6e8b2b35fc03585250a6610e49ea8cd509a6508224fc2410bd6116c35985c1164a185421c8837106a20e491c9217103211ec65c85c9093e042c663458f9af61b341208b3886df10e423d875286a7087c00294e9060631246288c390d66116c1a99343107220641b78c31133211ec612436f8dc23094085849e86a731242f585e71862316403b86f119862cea10fc00506a630e422d83dd189217942e086a10cf218e41f094e906060e2c1c0872f070e14cc10f88470d9a2e246108b3917fa16e41538049198601c443186f10c2e38dc09d8c5918aa0c1437786ed17390d4e00286a10cf218e4a748303008a01ac1b785c10d9a165422d884717ae10e42dc90410b1e32142ef8353192516e659c867907160e041558bd517120a543a045958b8201ac350867907160e042c99041055632b45ea93ff1ac5164e31c838b06f20a2463c845f04e22db21a9c3530b91163e022821504d6170400283030b1e31e422f851d1992538a2c7c045042a09ac2f285c1000a0c0c22d94e30f5620dc9a1436f800a1a8431c8db708b60dba230c4cb096e2fc21b7cdb70cf253a418185250a661b345eb84391c160dbc2ef8e250996116625b8bee86df0c0ca748bd70cf20e040fc88bb155a35cc90f8293171107ce2f185f90bf617fc6ef8de71ace18bc36b81f310590d4e91c897a848b0c1474b421f851e0a4c5ea8c30841f0f1458d41f7a59a4eba0fac23f021e01543dd40ff9c660402025d361245a4a0a002c00906061cd41c585370e660e3429683810a4a1cbc39881f929d2373c6d783e129b637cc02580051bee17743369477117638142f186031ad60a9c7018dfb04820a4c9c58afd15e220d4202921715ee1c4c10f4005809609ac6d780091b9e536c6f985c507ba0f8418187350a6e0e34296852503f218e41228dff03ea36440028dfb0c5e1a7c2f2851d106e20d43d586490d9a095c485882d0dae1ba47018b07041a3812002c0091b9e536c6f986b5009607e439987350012373c1f086030b7a083c10694db1be607d46c88257048a09ac1818619106e20d400285eb1ad62f54370828f196a041c7ca40059bfe36bc91c87df19ca37cc2e283dd0a4a1cbc29981f701fe) (q (ReplayFast.packedGroup 6 0x2243fd848d092e2592064c5a70b5e188428a8513087a1d2c00a802301921eae71188a08e9716d42d3866d002a4bbc6358e231136228c44b888d112a53c410444c5800a0a12248c9750b5e16d434d856f264511f62da85af098a158434d856f08fa4edc122447d8b6a16bc262856109221a6c23e852f0e5e1d2c1d381290f3a1ac4150876c8e971314248847d002a008c0668126892313142b08490898b1cbc2d785b50d360f841f1848101d61d2c911854f092312444ba43e587c60f9406a84c50f55216695e9402909b00141c58379050915be1f083e30ade03d4240484b8b6a169c1f18d6d08d211ac2aac5550cdd12462da85af0d3649340f5448f891e226c2488964908b25443c0897e89330ecc3c29242891f123c24c41eb83ae07ac441481591d2074446148118ada0f8400e83e300464acc23f461b8c36230a3fdc3e10ff65284209880f88423ad23fdc3e122d616e48d347f99f1a22023ddc1b10f75091e12682468fbf001487d47bb8e62340a3dcc14d09a51ed61b190388e93009c00e833b0e911eae2a984d28f2b42a411f8e8e8ed316d42d3801500461ee43b48795036e1ed406686751eea07844bc864712451e563d586e88ed31ee42da85a70f2a23343b48675115e191c81647958f6a07843ca47b992c6078445c47698dd21ed470b8769117d1ede3ab81df11b91ed637481e103be385c4a547ab917e07ac0f688810f4e22da3cac923002a008c4b180cd015e3c323b4c1ed116d126624c88928d43372c2078e068bbf1d5435085df0b0d1d6645081e311911d5e0ea8bf88927230c24988808e53255c4ac85b50b4e0f8c1f2895f0cda1904053858f0a761ca44b047558d4216bc2d386228ddf153c39783e307ca1bba3a5c01d002a4bb405247418f16161a39dc0a724451ca63b98e348ddf06c437747258e4a259432389248e4b1904321891e8d431a841f0843f12b91c5e1268235224d0b5613682d522611c461be82828d630ebc95d46a18d620f843508711082210a421191a68e2b1734a00471187c21c448b7842f22d51c4620e841722f51c3e2a794968e0f09bc0aa46f384de4862377c5650a751ba699188e285ab53dc16a46b1881a16bc2d383e10d621ba431391b28dd30f84358916d084a4692358c40d0b5e169c31386b08dcf09b47b446b18d6245e420991c68d63106420791868d4310342d793708d3f4a4c20f8435085645ba325c5690a751926208841d1d7118fe01f87068c7b10a4763463b9136228c32188868c3712642ca88808bf30eec43645df8d92170a2e4c54d0cb1170e2b08c328b83158429d45b9885a334a2cbc57d0af6488a2cac3e107c615bc07484808b1f1cc42b192228aef12f41f8453f92663d6a28ec33127e9146e2d085ab0ce114460a281411439127e58281431429116603493d4880b015c018859687bf171c30a436f88ba14fa1a9c5d104da234c90443038c1e2b4a16cc54b0b01091e1249150848b37f44734243881e4b9468f421f8b8e09343e141f78c6236f433641f5807e4d9a0f9c54f274106763588946832302c4683418581d250f2084c24104ae357a07fc33710e50366296852524ed002602a811d001102ce02a8009847e5232002c1f901b2042445d85bf01fe536c0598005060600246db803308b64aac08e86bb27e1002607f80b3000a0c0c00492f1247220dc359952a8013001407f86b303f2036408488bb0b7e536c05994e900120c0c12c811d030a533c0ce8614830b0014059811d04b203fc35981f901b2042445d85bf17aa0a3c9de830310c60ce46e385e71f2a06141358244821303fc06c94db0166001418181090d6617040c88d6327fe0154656885b08f636fa0c8c00501fe0c0c05980d929b6042435992f1247220dc4d682590c362aea084cdb71ae600cc2e5845b023a07dc95540ff81b2536c0598005060603fc6dd8e1d006617140848d7702c7091c2f5811d0d821d2a084c0ff03f21ccc39a80d907c2042471686030b7a177c71780b31b7600cca6d8e1d000a0c0c5ea86e1051e058c660811d0d82014404087b526a61fb441e82d913120f0c08093dd0321042607f80d929b63874059800507160e0433c86a7021235dc5ea81630d9a0aac08e80eb1361042607f8dbb01b2536c70e85c501660c0c64e40ff81fe0364a6d83e101660014a7483030e6607e460d85dd0e1e0f7ca3b88bb0c06042422e8c89192231c42e28c9c821307e406c85dd1176536c05983031b6e04246b18055109903fe06c94e907160e040fc80ff1b7604242ee86791176058c1538d6305262bca07fc1f301b2536c1f080b329d20c0c39981f9006603fc70e85dd0e1e0f7ca3b89151176178c3018d731c420a4c0fa40ff816600cc03c80d929b600140f9844729d20c0c2e2928d247220dc0b180ff0e1e144434e8aee81ff17140b1830301fe3dcc6bb40ff82c6036418181f91176177c717898901fd07cea748303164a058e06c94db07c202cca74873303f2096411f8e1d1ae61c3c1ef860b28ed03660598079000a53a400483031b5603646eb844302c6376c60d8c7d08ba09645924163801236ac06c8dd7000a02cc03c844329d20c0c29b852d08b64bc45929239048e20dc6b3863b0a3a377a06cc0b3001236ac019800529d20c0c0fc85d901b2376c2e5845b2556200c42281f304d6087c0b18dde843f) (ReplayFast.packedGroup 6 0xd0e20c8e068643390c0028d5b1b4e09241c0838706421a1c6c24321846e0c846f58e29000a356c6d382491c0e106459743219c52390c6d38381070e182c9848d2b06920c841198e070d824fdc5dc42379c3208dc6c283d30cb218ec6d3853306861d6c29684fd03f622ec0028d5b04920de41c385d724564ed49d98b088cb308dc6c281fb068622ec32c85d5106218a434886ce8cb30f4c70c863b9c5210bc70343d39b4e0de41c083d3078a2eea1a1c7330a5a1cc4299834310ca13e21a1ce191bd618eca24834327ae390a11bce19000a356c6d386591a561a946f5863b046d1a961c0838704360d146898d2b043638640028d5b1b4e092429685331c8613f426e90a68cb3086c0028d5b1b4e09241c083870cb20a7c7218687868e484232ccda71c32086c1bc838107a60e2c6f586870cb238fc15382930c760f145bc4687843638646d3852d07020e1c299834709f21c8c0d08cfc8cb300146ad82490c02519c31dc4171c0d186e2d0871c8bf30e041c3870d068e4a8a129c0051ab6094c1248da68bbf372c2e4c4231c0d094e0028d5b0b92317412982391c52361414c8dcb0a5a0e04703842727a5172629b852d253a4f52237cdcb1c6a00146ad838b0a6e0de42928c9b051611bc1398c1287db0fb427b84828b8712a428784ca8b6b0e0c1ba830e8b5f093413688f88b4f1cbc39887968b2f005405d90bc8b2b4a7c72b81831cd9163e584835b1641127e288849e8ae7005434380a48ae3004499e41d783ae15c47ad845b1e9115c622f846322f1075e8e48f6908ba462206ac1d703c2280a00ac01501aa25d22b7c4df1c85155e2b580c88aab158c3b345438a4a14b42c2451784963142262c3af243d12ee25d90b904aa3a3225dc24904963ab2249d0e70492093411a9104892303ac154448fa472239223ec2491d4d0f960028d431a6e12dc6a943e3800a09bc0e343e1871613121eac3d50d7a1a948f243d5a3b21aac8fe4319883210cc7594015802a170a07dd2cf038d00762a184a7028a207a00ac0d512ea00542a6801d0b921b1c99c4023849608d41268e9a802b232400a83d501aa25d400e87931b720ec407d401587c20f542da85a7002a008c066867507c6007406a89750f26177c36983190f550f8e00e80d512ea1e4c2ef85af0b4e04ac63386d287c3007406a897507aa1e4ca2a43d592a21d642ca88c9039e23ba1e4d099047e3a0a185c45d1ed50a7636483d6848b039c0b942139dfa11747dd41efa85a0c3a0f5d151226a104c8a141e7873a1ed20f2d0fd048242b2086c5c5007e093492540d58df6165499140c981ce17e2013c73f0eb9007600e80c9004e526c06a85c9021a0efc3ee81e503ba22820f2c4931171043646480fb839623ba06ac5b50b4e18e4336854d005a163a013c01d01921d5401380d501f61cc40d885710f760efc3a783e50e8a0f2207dc975093215ca06ac97507c6481c2478f8d0dd1009e4ba80270f3e007437487a708fa186a013c0c90eaa12441f080d50489007600e830b01920efc3dd80fb004e00741098755002a008c06a87dd0a961bbc2a680c719f604347af9011036e0a7206ac3bf0ae21d3c3dd81b10e620f8c4ba83c9108a03541f285510ed103ee013801d042603243aa876301f615f44ba824503ca22dc7c6856e83cb079c0f787f881f71cc43dd9223014e196408687830489009e06482130b6a169c33780270f760074122949b0191007610980c90b6a169c25d801d1c3e19ba013c5b50b4e1554338401d819212ec1d99243003a25d407d87a70976084c1ea881503ca478a00ec4bb003a084c2da85a7004e0054011814f28aa19bc99c854d019a145a07dc01d042603242da85a70aae07ac43b80fb0ce107ae3aa80c90976084c00e855712ea0ecc0f587d30ae21d843a4874e8aaf35b437d897510220054013814f0b6a169c33787bb0a9a145e0868f5f202206dc46444bb8976084c06487850e6200743b1878b109616d42d3866f0aae043439d44bb8f4e03243c586e883cb07940e888af0c8623320f2c8d50c8623ca00ec0c9003a1e2c0f283e18f4e1ba20f2c21312ea25fc1f0888703ca22ba1f0c2cd114104363928981125619144b5401d8a2e03243988755003a0f942a9927b292103ee6b6925c803b145c10980c90eaa16d42d785a707c2007400a866f01f635b42cb86fb12ea152c28a87290b1e022431084bb014e213c086863a8b2f0f8c93840fb842616d42d3866f0f4e03ec2a586e881f7084c28b80c90e62488c1f18c5b01f640d44b445178ada03221eac3d513021df44bf43c98a2e1d82109c2130b2a0f2437443d58efa26121e4c21301921654a2e830b8eae1edc453421392fe03243aa849104261e2c1d9839f07aa1e2c2b683b30ed61d249dd8810842723242b687310b6a169c18582130b2e163c2a6866d10220efc3b0874f0e921d2c0f194f107911d2e0ee88908adf07940f38890892323244ba847d83ca228214ec88103d222da109c54f0b1d032606485af0b6a1a6c14785a707c20f8c14e84910ac215342e484810c720a8c01692230e5e19bc135811f000a0f846b592eb1b5e373c0e385f7046a00fc2e98212853b16bc2da869b114215bc1f083e301d612042b086e8819316bc2da869b0eaa0f8400e801507c611f4248856109020a7407580c918562574450801d002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c2128bd888df0054002838b06f20a1439a87331a8e37cc137845b0d762d945b6891d081e1b34a5385bc87d30054292853708ce00141c58379050a1cd439985e30b7a0fa46a38df304de116c48e43e983f6179c2f5846f1ad6116c4aa43dd80120f4c292853708ce00141c58379050a0fa41ee85e70bd611bc28b845b16ca09bc6ab94c11a5d145e70194c11ad511be2129417283638cc70143e9800a0e2c1bc82850012351c2378df287bb149429b8467000a0e2c1bc828507ba1094a0b842d038e3104126806b07d2118c9ce8c8087d30f8c57243dd8d6a172c00283dd038e116c5b2827118da0fa412c8241185a34bc225c06927390fa6002872f0c2a492c41b803d247233441f4830907e712d433b43dd8d6a172c01f826f28110f4e002872f1bee352c70e86c1007e174c126842507a60f749cb88372472498c0fa81b9096a15621eec5e70bd60404a608d7687a7005470e80050e6a1ccc2f08e2f07a6178c2f585bd03f635da1e9c0051a96174c3979397106e017e1908be88013012c002838b06f214b41c080090bfe0a643148579269e1b24142805f27224f4c292853708ce00141ee8daf1a6e36ec13783f3261a0f4c22f8c7887e7001469b8daf0a6e14b461c824b023a51f44cf43dd802a149429b84670e661cd40fd85bd0b7e53041f98df71bfe380c36b8dfb000a071c0f883dd0c5e17b441688410faa201c3838c8104964c3462043f3884e0fcc9c78c4c87e7001429b852d08b60f4c616826f28fa047c4dc43d3800a4c345b7826f047309c4636405f809618a4364931c8013012c39a838b07021cc41e980090bfa11ec36482a50d3500262fe805f0af24d3c1c58381054e17f431385bf000a0de414286290d3a149429b846707e600240358a7f01a24c342258239038e52c428b8d6a847300142b78d4f1af638b411c8dbf046a116c572456f8a66149426580050ade0a4c28b83e51a9634dc22d8b848adf35dc6b18c710846211a28bc23505262be2225c0051c2637bc6a18d6f1c2a321411a8293022e0d4a004c38b07020a9c0028379050a002422585170ade37bc2138c448adf10ac2118c408a2f145c2b7826f068653ac6bb456f8a66149426580051a5e0f941498b808a2f14cc29284cb15c62d9c1a183e4889700141c58379050a353c28b8c511c2637ec11c843115c5017e719838707021c641a785fd000a0e2c1bc8579269e189c22582850b7e08dc6a78d2f1a96355c6808d371aa60a4c2f8862f00be0f742cf42378a4a14dc233838707020d3c11b8d6b1aee358c237c26f0843116c5b74237846a108411b805f0646380c0808e3d023e09bca464237846a348411b8d1c88432bb456f8293047100260028daf1ac636ec61c8d371b7e09bc00443d38206012a1a1c235049630c2129d24d2879040e0818628847300146a7826f1c5908de149826f15b508862fb80631c55012e0028d5b009637ac1108e2907a6094c67e8dcb0ba611bc70c8411103a1ffc95382371b0a018c96d938309ae10847214237846e012c6f582211c520f4c2378e1904a633f40028d5b1b96174c208881d0ffe4a9c11c8c5d097214cc29284cd05320d0c9fc8d2b0ade2f7211cc0051ab608e42c88d852982390a237c2211c5208dc1e98253009600146ad85250a6608d46c285ff06864d3c269851888431ccc39885fb0e390f4e0258deb0d422cba1a1c52d0a660a64a608502864300fc91c926303ea1bb40dc4221809637ac1908c5d084200146ad82210b8e4c4c9964321809637ac11085e9064211bc6e5432180960d0c6f54221800a09346ad404b800a356c0258221049a38a2110c04b04a633f40028d5b06f214941c385330bfa4d3c720831705ea372c26984bd173d012e1108c5d07a600146ad8dcb00963864703811d064238a438c8d2b00a61e841378e350096352470c432184423174703811d07a600146ad8dcb0ba600fc0258e190642390c2f381630d824e5c6c2883d0eb64d4c278808100a634aa110c3d31b960c8472182211c52179c237ce07000a356c29683810d820dbc64d90430ea50f4e6e583d31c52109470343d39b96088462e84271c0d08862fe8dcb000a356c1bc8525070e14cc03593d5269e33f418b8e4109a60882025c3211c8614b41c083870a6614146e5804b1a5613f426e875b1b0a0d3c1918bad085210ac7148fb518b9012e6e585c9002a0c84721804b1c5217f439a873307a6256c2de43d39b96141429285330bae530c720404b800a356c6e585d3007e08dc399872f0bce10a402587e72506390467e8837061204bc91c86dd03ea011c25a8e1b08dd0c862968381053e4f4c71985df1c3108de11b8c5d0346369a11bcda7000a356c1c58381070e092411b806500d2019c66582a51b0a34ac1a28291063a2bb211bcda706420f4c11b44878e660e043988387068e0d142fd945683df001439983790e5e0e1c0f743d3800a356c399872f05da0bc46be8e40846f0c8411b80051ab6369c12483790e661cbc1c383d303df175c0f78d7c87a700141bc838706222c22190cda7046e0c840028d5b0e5e0bb417882ef1c82413467e43219c5208dc19093e91bd617a40028d5b0b8e369c124872f07a6372c01f841303721f6c9319265106e07d49558615090e12d422a869d0b3238d21e9ce29046e0c849f48deb000a0de41c383111732) (ReplayFast.packedGroup 6 0x92c3d08405009e014402980551bae32f468c8d7308f60cdc0fd860b24ae3884a3b80eb0d5e276a02fc38b06f20014141826b1a8e174c01f808b1ae608d410287d5242e021c02f8dd6810f103c787405f800a351c11a80410a5a0e040358089024232f43a9855d084617d47058e331c4d003e004805b1b6e37cc0028d470406012c29b852d07021494397873100be103c21384231bae3124705806b010e032498e80ff26121d3c0078121191211a4136845d1526072c51440ff8a6e14943978825064211a2064c6c71c01021e1c58381271e0aac363808680bf0024002805b1a8e14b41c0805f046a092c6b98c49011e50f43a993d3019203fa02fc00900b636dc0028d470ba600fc6f9820300961cd439985250e5e14cc02f8e0b021a19d422a88e510121eb40dc82ed0e065402086c0091c16149429985db296604fa02fc72f0e6250f402f869d0d5e38849268e0080bf0e0429693d30ea650f408f80051a8e0dbc644803f0e5e1cc40b28e2100be043422a848f102d05963638e010192276a086c3eb00bf1cbc412930d26123124a6f8dd680b7080c02580050e6a1cbc02d81c71b5e174c12681651bf617943548181030a4e2c086883708aa19d42ed805f1bfd061600281c7049a05946fd86a90bca36bca0b842d188201ac0c2944f1902010404481212639061600281c70ba652f20c0c6a9000a071c1268daf007e0e2c1bc826b05061cac3ec92630fda20dc9c59417085a3104020806b011602246b580f905260b5a0b2cdaf000a071c39a872f0e621b1c0438c41085a060413586731c02356422a828f1bfe23943ff9239242e20dc2388164830310b43638005038e00fc39a872f0e620e1439584550faa498c0fb866d242e20dc14785db08e237fc0b2c9890a2d021e0438005071614dc1bc85250e5e061202dc203009600141c5853706f21494397805b02ca06043638087030b11a4a214087830a0e2c29683810a6601041078321010e0a943ad93f910c6118427e432180821422107c72f0e620f74700418580d6083a0c0c425000a06046a7824d030a0c820c0c425000a0e2c29b83790a5a0e04292872f03020db41208d2f030a11a4141943d27a6209419b8cd686db179421286c1000a1a4c6368185808214b41c087e10ea506062f284250d821cd4397824d06de04341ef8455106e498c0aa826b0cea176c0c09043263906062e2818482cb012c101805b084a171436080050e6a0e2c29b83790a4a1cbc0b28469050619d433985db0d8e060412c83210bca4e2c349883718da06160c28c92864300146a7836f192106061e98c5082cb0054025820300b610942e286c1000a1ccc3978165030230b412683d318a21b1c1b68be718aa0c84a6643d3800a30b412685c50e6a1cbc2f2938b021a20dc22a926302aa09ac33a85db00be31520c0c04b0406016c0b281fb084a171436080050a6e14b429285330066047412c818107a61b1c6a7938b29be20dc41e940b24724d4c30588bb0a0202042ed83e500a64c2468043d3884a0e04a7689da8303012c0b284250d822f94360811d0eca096401984250b8a1cd439786c7030217949c5810d106e20f422a923924c64d4c0fa815503720204135814500a619d42ed801503f614dc2968485012e061467c8d23008e3bd20c2c72f00bd060600a81fb0a6e14b41c08ddf117612142ed80971c72060467a80471dea4f4a0b2c4250d82001429b852d02ca34bc618824d023a2cb44d386c7030a12120b2c4250b8a1b04002838b0702090459686c7054e2bc41498d4f18a200fc0b1405b8d82001469b85c700b609b463c81651ac60f4c61c84330062058a1e9cd63000a34dc2e3804107a64ffc3f08cac87a701046b1941700d6022407c8121195a266c1e185a70d8e4c720b2c0051a6e016c1368c7902ca112c61c4165800a34dc360852d070210cc08e87651b561d6ca1e8753295203d4119405b800a34dc12686c100b630e42198031216a1caa02dc38b06f200141e982831a6e171c12686c1008205946df808b1ac612546d5806b011203e4090805b1959022e00a8041070e14cc0fd845900d2022c9a8813b28dd059600a838b06f2001414180410a661b1c1ee81650c0a49e422c8069011602e4a1243dd80821cd4296872f0e621a6c0fb8603266603049d841659ac6001469b85c707160e0414782a508f636aca0b816487a7001469b824d0d820f4c61c8ae3282e047c1ee86c715d10f76035838b07020f74305822f2906023a1eecdbf000a34dc1c583811ac60a9c149805b136a16bc656812118f10f4e0028d37086600c45b4872b0d8e498c6df88370bca0f7a101c009009600141c58379050a0f4c69b8dbb04de2dac10185a11b6e001469b824d1b7609bc6d786c10a4a14dc233838b06f20a1429683810866505ca0d8c3926121d3c68583dd195a11ec98686cd0b250f760de8a76840736dc0028d37049a36ec13785cd1b5e1b04292853708ce0e2c1bc82850e661cbc39883e90866505ca0d83dd1872370c03587010e06047c17682030fb21fb416d83c326161e5c28793950d990fa66db80051a6e09346dd826f07160de41428ae287bb001469b85cd03e21cbca0b941b1c66371c2f386d70c2624a45ba87d116dd0f4e292853708ce002400283d30b960f742f083e908de1ad42ac81c707c600fca5f455988de)) (q (ReplayFast.packedGroup 6 0x992084c0150c2d03d600a94ae81b3005432740d7802a1942058c01528dd022e00a87c4809f0054973404b802a055a01dc0150b7900a600a8028801f10649aa818680130024007803b0096013c29b852d07020e1ca0b80b1053e4c241a38603090a217404540b1a82e0e041c38345287e02c470184251b8d02c6058943b07020e1c1a28109162502c66b584251ac501464c789d103ba293a027c009001e04fc025c0510096002401d852d0702013c9e94087810e087a027c04f0c0a317a027c04f2589021e41b9263289d017ea54851880a3002400780510075012e004800f0076013c02592bd0096003c306800919862cba025c04b001200ec0078379070201441e8930b011e014e8fc943c80a3183402f804f8c160e1c1c0930929b100ee043805303f6003c00480050076350c6ca8db304a202c445d804f106e0d846f7404f800a350c01f8d9504a2171c91c92630372014402740b1800a350c01f8d9504a2171c399872f1ba626ac99682ed009e20dc91c81f5096a1c24028c5db00a100ee00a808700a607ec00780090a5a0e0406b80f50b8e03646c48dab04a217a49968837106a498c953803b016206a466e8d0b1872010c039812f0052513c0868c7881b303646c6824d0bd2171c194932d0fce30d441b883519b2054c953819081b3171c399852d0e6214cc1288f8f01b206141948de3038a00fc2e387330e5e48e493181f5037212d417687090bb6376ca0e8dce830b171c3978c3d18aa26ac99682ed106e48e41f981f481b309442e387330a5a1cc429980d9030a071641b951310ca379a0c2d3fd030a338206cc25127fa3e3c2e385250e5e14cc4d5932d05da20dc0c280d919f10616296838127a6054e09780430db903d600281a71a65035e0438053001e002400281531a6606846688681000a34cc12b8d3700ee07ec45d852d0702186441b883524721f040c280010056000c0198039185a31b40e380d70ea600541c68381012e048477a81c481af001414780d7194603d4a1e40d78216035a0c2c0051a6e16fc9b383e50bb6352ca0e81c682a7014c043800f0012012c39a8731030a362412681db02a607bc34e86a919e636820f7cd890406083c6d081ef126e31d2107cd89000a0e2c29b83790a4a1b1c6c88d9d050a119c137845b16c907be12681ee8407093439a873119e62e0c6d082950bca24dc654904318e9054e12683790702149439787311b221b041b78c7503de1a440a941ef9b424c742f2904283b714dc2968c3517aa3644360811d165a51f44d34185810e003c1288b2e810f506c0074053801e014c043800f001204fe0848b2e820721a41d540538012003c0c28053276a0e041bc83d10212040c1e2813e820700141c38379061e040c580405387020de41e881090a5a0e1c1a2874f03b6014c09fc13f1b29014e029831d1a2a10bc68841db8a5a14945858a7b03b6160458841858702002400781090a5a2a6c004800506f20e1c1878b030207040c0c2415387a24a1c3cd413f885e3642081c5250e5e14cc06cc4cd0ced0146707941d1bdd013e6ca82f11c29003e09f8009009600141c585370e660de4292872f001e03646be94390d960a140818051009e119c0a981c71b220bc46ff415382a62cbc2138d8905e2370a0a9c0051a6e352c213845b1649013e002838b06f20a145818add009e109c6dd826f1a6d01460818005186a30b4028885f18a9040e0028103186a09246164103800a092c12a8d3281b30de41c3922b26fa36d4081400f827e0024025800506f20e041c383d1001e0c440f780d8801f012c004813f07020de41e885370a5a003c10185a70e321b2423f40f78baa19b2007c04b001203dc1c0837907a2169c36585250a6e119c364852d0e9e11fc002838b06f2012c2d386cb050a1b2429b85fd00d629fc986800f16be075454740f787020de41e8800507161ccc296872f0e6214cc1768d7d030a080c22c85a70f32121c36486cb01ee0a9c1428153041e01ac0328503046e024a107d3d50309054e0218067025e05f4430815284070e041bc83d101b1061600281851a66354c1798cd0830b4ae417882f519b106062ff8ca482cb1b2c337413f801205940028d471b3209242968381027e060458182ef153633b20c0c13f02ca00141bc852d07020e1c54d830e827f017c0b280051a8e3664124837907020e1c0c2813f05de33b49da8d191b6e06041e88d73068a514a0c2c06b000a0de41c393d5061d04fe0028d471b32092439983810e620e1c6db8181027e35cc6cc8381070e389c1a38afe83030e041c3875b1be6108c70584f129b105960028d471b3209241bc8387189205941888e2505e2523c5814165800a31246a38d99049206146f9811d0302269c1018d7302ca17e4713420391fa14dc29688bb17aa176ca3e8e1d0d762cb20c2c0051a8e36641248379070221641e883c5162d06062138db682cb1ccc1c08731070e04fe14f8607068a1c7a086c0970ea5035606a8f83145503fe002824d048234ba064c005049a0964616408b811610cc2128c38811752dc6204087a98a10cc21a8dee80bf505ca72405b849a08d46b940539ad610bc6b74051800a30b41378c4c809f0f8c6fb400f800a003c11c8d4a801f09bc1368c8c8013005400480050e66080c02d8d471be636dc2e9800f04d6017c6248427023a) (q (ReplayFast.packedGroup 6 0x51940ec4109849e004c012893b25960ebc08484aa82cb00bc49381ff040a05941c288b103ba22220b2c16503b107fe0fd81fd06e20e7c0ec82a501d605966ee816483b30d84497405b874e0fac02d4167874e1352017c02f124d05960ec836111b5016e0fe81ff0036113a017c24f073e4a6c31c802d005e0f740b387930d961e9c0fd81fd03fe07e402d838f079a124c0b2405b80b605920b3ce1702cd0f7644e811f05720f741d881d3119d0f760fd83df07ae1b1c6fd82931ad500be1cf83dd040a00bc0ee889c89c307f40ff873107660e3a017c87f005e0b04460444f8e5e37e21c2c28f03f6004c0fe81f9098a12ac1cf86b100120a0c977840d08aa11ec22781fb03f213843af8d2f070a358a270cd3b070a36aa127c361129908162db85a903fa07e414184e1253500de01b928b0409006e28b83dd0a0216dc2d88529077e093ca51869b003514a61ee83e88037153c00d80250f3a4a1c1f483b7055603a40be84f10905145e1ee9455071911c60fd84710a1308d4126912e87d314241f481d51149142660288b4879307ec0fc83c9046a092c74943df87be00821eec3dd02cd14060e6889c89ab198494d429d83f607f414e44ab875e0f7a237c513250d073646281e3039a253447583dd83621cbc1ee43bd930e1de44be429d877a0a72233d29b0af2016a227c39f03f613141d7929b07be50ac02d440583fe07e49e543eba4f64a6a1f4c1cf11d50f860748f8a877708d4126912c86c3077c46242f18a26161a16fc2d90a9614a216bc77b130d0a7634782a6849f07ec0fe83bb092907463c0897c804300841d7893b124e0abc487416782ce23aa07fc98301fe25ca0b3c1cb1189053628a93c481ff1dd44c3402181fe16c42d486230042243c493837903f607f4157893b053a0a9a07fc021121e016e0fd81f901fe016c6a34021829a004c010801b03fa07fc1d0838f014a033401686390a72481a0b2c8a9119e0744484414d8b5216ec0b282d707c2249c0b3839d079e1c0c0a683c30b6216a400981f90042093c17880c502420b7c313843d0b0e0fa422781f904023f6c0cd90ee85bf004c01081f905e2031407c863903f61b4c1f582df02820d84460424f829a18e412784050c8625f436985b10b52189c21e84d0880b232c202854b039623c42b2858482cf059431c801303fa006c0ff8021071e149c29c816701490536009802502990f861f08926880b232c0f0897687c305944c1864312fa496423742f184e209bc79742d782ca0b5c178839d07c210121f4c3e9121110162d481fb0b7607e438183d3121d0f860fd81f9124e0f84487826f1d2208fc85643e18e72260a178c3d705af05940fe81ff05ae0e3c0fc81fb299606c446788a9122623dc0e8864312e61e4c48642d785ae004c01080f9018a388a16bc3cf073a18e40fd85bb03f2243c2498d7d03f207ec1e980130042227409580cd05ae093e127898285af004c012855108ce14c43dc424f87c2250a0b2c02d244e0bc416b83cf121e16dc2d481fb03f2124c0b2824e87e7090474543d387a61e5216bc8c5073a11bc0128013029a0b5c4a1892707e64f7c84943f38282004c01083f304da101216bc025002605342db85a903f200840e584ab11b2246416b8675019a24f40578f2c895707e40a08fd907e6424a24ac0e705490fa60f088a885e300b4913839d0b6216a417883cf07d2189c21e858708df25cc0f088c4889f11bc45943e9805a489c1ce844f07d2249a247cfe504824092243d0a1048243aa1f4c013004a0534487820107d207ec0fc8fcd04823f5a238c1fb03f20792237c1e1127d113e1ce8942880b033478443f38396078447582d712e50fae81890251fca3df435f899a87d3050446243e5a1f2090485443e3a17209b479e42f185e2024448785b70b5207ec0fc849302ca42e411a910685e307ec0fc82f10926243a178c0910b6e16a42dd81651afa16c42d48013004a07e40a6819905e20f8c459843d03c2188492c893e87c7069c80e43e18dda25b2178cfef20520bc47ec43df83fa07fc1cf929b24f60e3a1eec3b10742489a1e9c24b046a3a7a1c6c38d03da078445a438d917a077c4a4438b8716066c0d281a71cad0e2e1c58ea90332397a1c5c1a3032e3faa1b7c36f0716062c0cb8fc087170dbc72f81831ce90dbe0cd81a5031e394a1b6c1a303164162017c39f002607f40fc8021005e4a6a1b0c8cb0c8622b21a2c3c9046a3f72087c713021d0c9619283452006109c7fa4345882a106c7fb43259cb639642078e5c83b30c940e781d910fd0c9645a81cd111d0b7e4a286431281043e16f832481fb03f47228e4d021e3bea194c0ad015628c2190c9e5137226f432089c0863b19247594109800a0e2c1f082830d8e0422187c017001a031a179c56707fe4cca177c3b129010b5e2b281a8855703a4a03427d8bae490213bc3ff261d09962b1878b07661daa128c3a50e99012e2b1854f0ed6012c3a842398532218c21f4237866e30a2107c27704fa0e3a101c23f104107d620c849b25823a2200ac097008e0052025c601247618c402541ef84ba20bc90f41db8c62180c01d41c58abe13520d4c54d0b09005600a8ef48323005463d4187802a26da0c2c015095505be00a816e82af005434a4153802a113a09fc0150d0903be00a80ee81e30054078410d802a) (ReplayFast.packedGroup 6 0x171a148c291052a0a4c7cb45c7872e281a27dd32b0245115e27d84f88653187436840ad865202ac0568a268653115c4c542d38652265c05789c28523448c1488faa8037177400d42c985a603e41644157a6e6055a294c6bb0d0d13863c98528875314c427041678b8e059a00ec5070039043e1d4810e878f01941e345778b9e15da087c161021d058e21981628ad310643f443ed8d6a27ea1dfc5670ad10d561df80e90d1a0fb41aa47079f5a0a4489241ed82862e4a0f0c1ed03c11c0e045874e8e03049c09580e50119114e017812683c3078452c42d385a62dec1668b5885a70b041598b6084cf114c13342c985a6254c1648b5c82af4c7c0ab46a1805a1a849c446958d2a1b4a2dac045008616d465746fb8456159c5ea93db066e140a37ad36b038d18d630086348ddf1e9426946e984b208fc89746dd84b2092c87e46bd8d6a478a355c5db062d16261cf858905051a966ec811d02163942330c25d073e1982350c63918fd192e398864a8d2b17546c746858a3e4dda027c3830276013a315c3b129520d9c1e845cd8b4a18aa27dd0df09f505b60b685cc812b159c3a7816b01291986919866105090a266d282888ca7194c12a86848b1b16842c6468f8d0e474c35491dc8d0f1a8c35a91d487e746fc143422d80f60fca115c23310e651a4115822d193103260648c4887e7008c1f98e808d0b08f474c468189e249aa31ac6350d3510d621a84291d6919be33787608cff4cfc94046318c622b5a337c4f32701198602492ee88e711cc9f34659836634e232ac98d132205044e546539d4e08fc8814569a592140a174c2e9292913862b484e084b7194c12d8baa8c6318c456442bd85a60af45c7465384b6194a0bac17502da0082329c35b172119465ca8bd10dda2f12327cc53050519364f689fd0dda2732324c2e1069d18eea508591101e45aa145c261051518c63768aa8839b07348564619875a36e218ac5b528b60c5230bc6670cae0092193c32710f517e62d28d3c8b6f21a439e45298d221b3c29486d0871b1bd442a85b680170e3400545bb871a19fa2dbc38d0f51030e21b86d08163030c05845298c7200b42ea839f0a52097492884c50ca617fc61b80250e6614722d8c78b27bd0ee61dc80f38f0e03ca2d4c15d176d165e21c848283f30edc0fc809724a5160e2a687e282ff1e2c0bf456d890e21b20e4c56b01160722270c71b191e11cc281448781c2036c010446781c252921e4c561090d0e36233838d0f4e0f22233c467129d121e2a787910b0511c67e9847b2075119e0ef88c6880b153c3cb43e98a260f7e1ff886687930f2444f42778a4209da1e4c1dd118d0ef63c98db8871b23b40e588c680970ee402543558ada322a180c717090d0b5e13a81d8853b1954012425b86aa0d5c5ca424f80e221d20fec54f0c9907ee035843b27a9053e0238dd1029d07e62b280f581ea1d3a0f7c5d50c4d076e11f824b215505f60be935083a303a424141858ac24f620b7c33b06cd059e12681b88027004c2db4015802600520abc01303b5012e009804a82a7004c2cb413f8026061207ac01302dd03c6009815681df004c0a940d9802604fa06bc013060102c600980ee812b004c078408b802603d202dc01301b100ee00980d6805f004c05840298026022a012c0130075008600980288037083c10a40138026006c127401383f6243c0fc8493002616c42d4862300421b2c364872d03de0ebc1c68926804324ec0098771121e0abc017401b8026243c2d88021073e119c00983cd07bd004e00d83c3004a004c48785b10b5207ec0fe81f90c46124c238836b06d20ef404a83a504b6153c91d89df2995006e00d8012804b004c0b38021129a004c0b3802500b65184009405b8026059c010890f00b60a7423881fb03f2124c1b481fd06d60e9436989df04b651e40e8429d8b6216a46334025921e0b0c012405b8026059c487805b053a0d7c1e4429d80261cbc0b3802106d60e940fe8369172e0fa20e6c24b1d4103fe11f8e90804b0084487891b005e248415b877b122e0a74496401385ae093c010839f121e4a6c31c885709c203fc1278021073e10141eb83ad06ce42cc2d48013004a16ec0e644058122093a16bc2d7049d0e36161894c85af0084135802e839b053c202405b8042253200dc1cd00b60084447838d07d20b5c00d45f18a96146216bc565265d006e00d87dc83a3253416b8972812b07444b94037812a00da2bfc54b0a2a15fa202c7010809179689e9163084a45522f0d3bd25c1016636886310da5002e02c80950015177e3a185988b9b0b9ca4a45cb881a18622e4c71504de234a2e1c3070fdd05f6008800d02f916f602293e48b730cdc195813a8b6f06cc05893888b3f167c50081df14f9167e0e581d5142d091e12381c6841f00141074577807a15da2c9c41f0c91164621285b88adf00149ab4559800a491a0a6c54b0299080e02a8202838b143c0e24529873e35e228bc54b0b85140621e8458840f174c10344d58bae4ca2255c00528090fae2ec8d9287bb07ec45d4385800a34ba1b0c00518590c4e0028d46860306c464342fb8bb22752152c3a126fd054e2b38152840b004c18941ff800a0bea0ecc005060105961d6878e821312b4266404b8f06012a017c927005e016e0b3805a805f00bc49381fb03fa05940848371073e)))) (q (q (ReplayFast.packedGroup 6 0x2f0c34b8bbe918b2ae40e58a58918323045e048c38c76230c213840f1d8d230e75c841b22dd195e243941485170e9c32b828a91832b140e78a62917f148c86448bd8a465062295c54d0a5651ca45dc45f08b63d2a45ccbcf0c1e167a45bc1cb14dd22d61b1817a91672e940a28a6684a3153c128473f8f22305218ac73f062a2f22457c865112a0afc45748b183be2972457c7a7177510162c384050b0122b635d91e4915338447c448958f4e225244bc5650e09225644b8894914b1a042c34897a3f2077c51e4895a3f22df2448c1dd1379216642c8201109d12ce9f384b28e6316846a846a18a9a51fa2e3cad315ae1904562458b96da0b045ad45518e622b0a293ca2d0b8e2982190c32110ee22544488645112d04160af8161156102c60d9837703620ebc05880f90e56038c0d6802b014a0f44023929502f204146928363066e229424f85270a6a06c4266850f0aa104160168c2719c6336c35d889a816306cc08286a101624e22082c389005a18e41bb92fb0b1621dc45388d1005a18e408283208b1706c42c548a5a99622940068572914f1e4c9654389814a15cc1c48377005a18e454048a5a996365c4d48c47048230ba0b2c16506cd228e76b818b20fd1eee3dd81a30332398a450c30706d5227e548934e8d1f47647b6845d232d14a6294868f0d5e1b048fa44afa14608fc745404f895e52540278373050922761b98cba9137109c8f041e183c23bfa3ccc1e10f3107d60f081f4801f0784007489983c226ba24ec1e10939225e0f089f4912b07844f144a583c21292251c1e10945224e0f08c0c912307844dd488f83c22912250c1e10941126e0f0849a911b09341258c48869b0d342f4909c91133fdc80784132005221e52b81d5141922163bb8a748be305440b685188ac7158c2c385f10b09220e04b81211b811a062af82ab01d21a042c2476f88ee1dba440c5d525a11cd63998735004921fe1b890c090db01ac20543e383c229b2138c3e304de09c4790486988ea4f9a0b1c0330b8a058a3dccad7158a0e4c5644759805e04aa265cc5b0e86132a21ac7b9086a21a43ac8427230d21a621992a48f3707843cd486583c22f8a3e0c2330f82495a42fc11f258516de2db83aa90bb217442f877f0eee305a42fcbcf0ee62f4a42ecc1518321de45e8485b83c22d3242cc1e116e5213e0f08ba28db71b6c259484b83c2301a423c1e113ed21160f08ad085e707845e640b981d64ea417980b911bd21060609232889b113453547d18fa227fa418c06702f1088e1d88222905f08d45a5482da066090481f41ed8f3e07b218ac31517a51e8634887a101d6391a3cfc141028a294a3c7c0670251159e3d3943c8ab702dc3c743278e260c9a0a3c395028d15469a6879e89c7156c271431589ae1cfa12fc0bd0aa102e60728566816f02e412f40b5874e0c52001c0b7000602d2411c29315b5207e93081c6886b141421a481d86062af2407c80f25c51b9e37382711e511b9e37390ec901f0dd440748118e4a204240ac129002a04aa408c1471591203e0759214900f09341258ed28ff7474c8bd84631eb91d1e3a38157259102a693480a88ff349344e442d385a627aa34fd081239e136c8d7463d90864bfa226c44d14e9164e1588a270586284a158c2b1056e2842193c327113111363898a4c844f48ac31340dd84ae095476940bb876a089c32440a184c6037422680bb01411426655812885e703ac17941e58a12079218ed297063a1a7c2c9863c8dbb1b7466f47f3808a2a32374c6e9199d1fb635a87e9849a2ba23f3d07909be46922a8c25d07465442234c551089203940a984688fc3037c24045678ace524a2d6c5ad1b011f6e24990d919d51f4e03794a48fa31c4c4e747c5808604aa17cc1690d05051e39e86ed028e0be207ac3b701e91ee621a87b88f8301bc24147bb9d5a065c7f744358f7610d43ac47bb884610bc2188eb88f733b7c76847b780ea05e2377c7470ddd1e6e54a879b154d1d36042808300411a5e3a688230d2d1ed639182aa8f5702f461147998f321e9c77f47a981d603c415447a58bfa120a3c2c0eb0f0919ae060866a8e9b156c3a647a18d2212423cec0dd29591e663cc8bcc83830edc23381c10f3a049a091d33721b2048a3cfca850396287a3cec16902a51e6e1008a84839311440e4479983be29b23cad39f069d1e3e07280208f0b097491282831b52048a12fc25f28d91e06132878b09e6161a3bec647004d1dee2a787910b09114e1ff92ff08dd05c601792df025505ae15580e902d605c422947038ad61c0a3bac0d102511dae99c8fb701b11da63c98e168ecf1b3c3688d4925fd1d96017828680b71be402d476385c20c5a3b0c0e9024d1d7e2898c828eb345ec8e3842b1da50c7694b869f06391aae1f983830d551d5e0b0815f155d1d563aa8a41028a297a3aac14102862e6a2a9c5530dfe313a271c89902c2138a087c7f3021d1d4e02393408ea305840af8aaa8e9b05843898ca08e9703a43d242cb857e27e2164c2c905951d261d18b968e8b0d8c41d44e38e26138a39fd22117551cee072808302511cc654b864715a91cb611483668d1703ac9bd43298d160ca2395c0dd01c600822c7c58f0e530d7499a47259512080454c4717824e04a4384c04101991a1e1e7838e83c307849af92128b8f191453842958736) (ReplayFast.packedGroup 6 0x98c07581e10e2d08a634e80a1075e2114a408375073e113ca3a82290e3a16942fc86230a520a8c2b093a9024e1c149ce412386ea51d2081c0e30142043438681230eda078408182c8824702e442280a1075e0ce4a3a837505ee0f5a071c10d01720e54050884523f21c34071836106a20bdca2c81cb1021038e42280b923f20d1c09188448173043442283af290247e4050870d14e6283c53a83ab10f221ac39e8a69017229bc92c80e3144102e642283af290229cc8b4869d01710a560868845075e5204050870d052a0a9c5398a75075621e4435873d10c229a2153c1cb052b0a9c0868845075e52048fc916915ae283c14a854901470de40a080a286f30ebc422948123f22b5c34e87fd183e2a6431c88410b8d028e43887af035e028c9f942a7908a157c08683af290247e4050870d10c20d8419c8377077a229c3c9839106ea06a4a3d82a70a7a19e41bc8a990f72283a1bcc1cb145e29cc53a877d14c50dde1a38a6e86c3024492c873f182e2b4c2db8c08864305441c542dd8b5a4f020f0c845014203ac2b093a9260a4fa4999410382060c82086c10d22d2291a086c84523f245a416e40ff8e6a0432071c0a1067221148b483af077a1e4c071821110c203fc2c3860103ca1c7421e85a5286507361c2823f06c10286050879882e7072c56b40a181420ebca4091f915ae072c53941238f2642ca071c3af02e50286050921d01d6049c094939d01c61e3c0914173914e1e4c36783750b0e1b442ea82a70a2a1cb431341478a9e1e6207fc6e91ce2039e0e6823501fd0286050814702e60ed41eb837503c20ed4073942f066e12520b9c14722d21cdc0b9815123f251641bb82dd0282072c33b8a990f721c947c28fda86ef47e40b991690e6e0d260e58630848b2d0c3768b08828f02840b983490ee245a41e7815106a21cdc33b83b5109e212c00e8147048a224a1a4c0a102e60bde8fc83cf0ee245a41a883b505ee072c56442f7a3f21cdc33b8151028e0b760e58aa8828f050c376814705ee33e467b81cb05ba4a24392434783962b4a0b9c3e302e61e4c3b8826522d20ed405c432196aa0b1c5bb42c996921cf45f840b9a3f229d45238a0f14de0e5c16480eb01724c1484f93a911a224c2164ca630c82151401386790f3a03ac928871682e75164517817314420b1c537421184224cdc100c045025507062b8808c82e70ed43f883d6824702848b4948b01c60b22050c80f0142024206ac249049a44e2050c321089e0ed48b492e306e60ddc1bc839f068e0d24151817301420e8442d8123038204a4093804102ea024c3cd80d50402072c44743a1824e054c09b82cd8a9a11242e04173a2d20ed49718373068e0a8c1cf812307420e443b88679059a05cc3c9878b0b16149c25d8489258e10ec21e88668a4f4b8c1d0839f02e61e4c8fc815b82b615440e5852682b7056c5ba864517fd162e2c5862b8c5619545758b3c8cab190c3208ae48c572fec574864716a1162e8fc858b1512158409481270e2e010404d848108c24a1c29e802716a5162e8fc8a8b03962892244c4890492095c87a4173a5c60e7c8b483b506e60d1c1518123025205cc42d4489a2c2093485c417382e62164049417382e60782227c3b528c50c8614d8230859b1b1c33942c9876a1e52088c03908ba109c0889508812b0254241422b938a077c4c54095812a0ec407488ee83db065c0c58fca839339a40c18e7e8157274c0ef8990812b02ac04a80ab0ad6072424440ad83da1e7c51f40ab859a02b417981850ad649343ee874f08a623e497f9339059202ac3c988ee81571e5c1ce839f0ce6032c11588e90642388c02281c724c228bc448858b01563d82190c1510caa0c8480842c98fba49341ba837303620bbc227947905910b4e0a0814514d10b3643082f285672e940a088b2845727740ee8a3703ba0b0453740ad85e61f749298453012a23dc05682f30ed252a4926862b011e08ac314820b063227741168b2d05822bc2056d2ff05e606143ee80cb015a114c0c289e7011e388a056c2f3030a1f742b5874f11ee23c43f18673019623e4229924d056627e419089dd09163d848ee82d30cf602b2159c2f30fc649340ee8a2f05660b3451d48fb94c607744f348f985e62f7c279930091ef1f7447748f5a5fe4ce2479c67702a219543268ff091e30bcc3ee82ef11df4bdc476c9d703be2652474c8e913f2122c4f348eba26a450c20a8ea691d3123424b8bfa85e74bcc42387a705e6077c1f148e7977a02ac529429d8cca0a72461c1df145d21fe1418da910fd1aae1d186ab050d1eae1d187ab04161aae35582828eff1dfc5ff476386be2f3a31bc1c70c6e382474c47298c620754328463b8a424eb22c8c36906d610261d187628607167c181943c83d7163c1b5913906d6167ca1e872903d6103c8a34319918618ec2c88318880710242018518843b087494a48b986be231231ac8c5097f07540ef8a0e877f14640468409097e0cf49648635077d0c0e18181d51171239665b93a491c7396472e84251cc10d5e1ab8b2091bb50f42458887910e077c0e58ab69197232c18a48db86be0d645d548d9a276454c22e8f3c91ab4f9c16748d38eae057455f48d180d610e49ca48cf8e42232c7f948cd85ea2e921abc35f06ae2c4a465c1df089923268ab8f4108ba44fa463cbbd174e)) (q (ReplayFast.packedGroup 6 0xefe2868390855b01b415643af84ba0e7c1d7838e80fb01f41c8410b8216392a1d3c31908f61b421adc5fd068b21a420542cf9cba042c724428b93ae0d6c4e642838722163c1b5808f07c5097e0d8817d941205f2118c199031a3f0a0e0c0670381082e03387f524aa05e200cc01100320232102c60b0bfe0c62100c7990f2202420a3c3c90f31049621a8447072102d609282010f3252242c780b5001a0e9c12f94e104020d443cc80bd2912511c1058283113a0d5c4728230824b02d405e8345024a08041a88799001a0294a4481470632163c10582cf113a0a2c2008204868b08041a880b50f3252242da858e868311e443484c10db5080605a80bd0f8a1e641d380b5017a511ca44866b04020a1c44e8761028e0134042834106d61fcc3a19338840302f41004341872218a41a042cf8e5e0e440068011009a0c6421a814b08f221a41674341868a0d04123859e868b42bc06a859e8683109479d845d1181097e05e825f0f090bd6245839085d31afc3619150852f30240a18a6e84c31d8c5a7413f887a18a2003c6af000d02d605a8761027d07ae22f8c7682db22e42cf40b5816a03a409f40ef9dae065c80940b582521e640a39287074e02d491d878303fa1584a44944701de1bdc1be825d04c2494c0b684390e0a38ec241416d8c520234035830303d503c635d845b17f503be0948799028e4a1c1d380b524761e0c0fe8561288e1bfc37c86fd02da11bc07780f126a20efa0b6c799074e07f437f866b0252051c943923b0f065224a2385190872120c33c8297027e3e441b4835705d2077c0b68a2085d30c54463810122ae116c89f416d83be0b44537413f8f32522431a40b58f32051c05a813f02da0f8423781779ae24f520b6c7992912126c31a413f8f3252249b18634816b1e640a3933904fe02d439781470f32511c2b086670f061d0c09f827f0a1218e4016827929120e9c293801902da05dc0748121250e0ba423783410c2e1024200879f063217fc1b5858f068a167a174c3910a3217c4434836504b60f8a0bbc16d0e861e6431c802d04fe199ca449447028e1cbc2968391099a4a1c28c85f105d20d9412d84730bca05dc17a90ca8a5b05b400c87430f321e0c13c827f2912051c1d3846f250e04a41a0843d06d6163c30b84090f3e3fa43608fec8a4f156c017873b099a04a4033806906d6195c249859e899b4d143d2862082db1e6433594890f061d0c5ca827904fe15840a383a7003205b41a08617099a10263cc87830cd652240a3928708123e4425f440986ca096c4678409110610f46738d450926127a204d36302f616520b6c16d06ca096c237839108121d542459155226a077c25e8a4288133fa415f848b03aa2254551413f8c7200b426983850a62156c09f40b58e861e64a44840906d202d2284c799288e5224263ca6f03be2f3a1a0cde11baa131c1a08720899b14642c04385895a134a192c391070a21d419242e981de120c42882e8897751543cc413f827e1d1a24dcf910f6a4d8a1f0c5170e8615021d4c00d00220f840bc437f8f320ea20fac1470a9e0ea2000c49b03ea205c000837e892b3fc40cb8eae89231e4c114444f8a0e2f12222c7d113e10f9e33b849f048a3fc21abc8db06ad0f8e47592b51d46106c899407f80fe0e4218ec44506390eae46c8f3708b63ce218cc44306320e4218ec31d07210ea6979884687430f9c1c8439781a6134a1cad4890f310e461c888b117750e461c8856713b90e460ee8a5c87170dcc1b892ac870b238c1c28ff708663fea1c2c42d084e403a1bac15f02ba2c3a109c2131f7d05de4448177200a103c7fd4177883205da193cfbf1f863ef444c8f7884732ad40e58a5482ef10947fa405182ee014414c8dc90471094e36091fa847305dc14c8435066e01cc11c825324ad08e6028860b0c121814686417780a20cdc0bb85e10ad64cfc11c935082ef0cdc0398051046e04dc0bb82390aae023a0bed41f1339014602883371fa208ca028c29906ea05f4222886500a20c9c19b83850716222c42193008717159434e8404870b0a640be844506ea50f2028c327053205f4222837510ca50f4457874100a10de60398d4509d648c4a434327866e0a640be844506ea086c0ac88650b0e0d44193417d85320cdc21f817c86eb0a6419b840d02fa0c72193c77117ca21945f08baf0f0e0c9c5f54361a2b21b048b34347873a1d1217bc78d0e1d0b7e16482df03ba29a216fc6ed03ba29ca164c2c905be18c40e58a4685930b2452342df8f4e291c0ee89cc8593077c32842a7974a30543768c0884c715ac0708c9482e711440ba83a8826309740b9405384521dc405083af04c609743b68053081a00241b38c6f04be1cac284405384c609741cf83af0142014c2a585150e0a18ec296852f071e133409882de84c750d428a88612752098c035875b272a1242131c17304c603ac84f87168547305c9cc8bb8852b040435188ac848b09145a94229875e0284454417f8282050c0e58aa482e702841d780eb0a11048e46987571761028e56c877315ad02861d780a101461dc404883d70672048a086c6310396040e3858a7281c73f1c0c58e648173062c73140a3908a05fc42283af290247e405c8173021a02e41ca854901c6040c05141e18b4a186a081c29501c60ebc050810304520f4419c947504ba) (q (ReplayFast.packedGroup 6 0x210699090028e07104c8d5408b80421c0c0459036905b48fc1bf481d887215d61bf854d24b6048484f42a98aea0aa2387c81d0e1e3b6c2128eec8e1f10b4387481da32e3afc2199182902310648708eda84170dfc0238015025e082c43092808207040c164450d80fe31242aa850d03ba29ba407c37f00121dc42a147fda50e0dfa3fcd33906fd1236831906f082641ea1c9c48d0726279a3f9c03f24fd1fc691a85268f9f060c8084317873a0c5a3e6c58d27a11b9e9c881288cf708f488a44aba286092412a8257038e3b0c25591a68c8b306c62186d28a8f3a3411f90a4865308d4416431d98520ca4652423390fa08cc614831c8a172f549c88482893b063475340a381462b4a1acc35915650db60d2836c873712741fc439385ea12344fc41e7a3ae460421491cc839f073c51741af8dce075c5b741418dee0022087c431082e0f2475940a98e561912013c1e7004e27e41cd81cb108e1e4c4f38547133a273c1d887691c2202a44e68141072606bc2a087cd021e27c20f3c1e7039626720f3c847004e27e43c981e70736279c2a3856527761da4a54809102b226fc4f88351015e27344d98393028215fc0d7850b00fe06ac3e740278cf6279c2a3839b0ee6190401387f1057626ca33dc1cb0cf61fc63fc899c8b5b018c2d647a5804620b22f2c3a702510f561ea85e488af2f5422b47958f2a1e923f3cea3032e3f9a3f0c36b0ead1f160ee81e914a10c2e8c8830b23a5080e11f8055289a080a3dcc031049602023dac7b50f7246d420791d28f73109420991a88f6b46448b8841922f9123624b848d17f509ce1398b6e8f63062c82b44e989d23b5a39bc7371d3119163229184882b44d48a184151d4d0fc601f83f08f5f222c7e9932703fa1e5a20fc7af22f23ad420f916a8f5f1ebc1c8841523491ebe76184111da11e963d2917c8e6f443420a911489d31cdc8bf42cb89d24f0a15ec2bd13ae0b2c4e4410780fa041a077c6a301dd1e968d484151da91e7e2fa85ed0be644623ced07d03163b523cdc2930b911e6656281cb14c51e563ca840f08363aea3cad171084e3b223c7cf8d0f1d0f96206840f07c91e3ea2e86348f0b2ad40ae8ba88f0704847ce477d88f60c6211cc23903aa077c50546478c8e2f423bbd19f08be46123abc7770eae109c2128eaa8eef44d4753842d22a11d8e58f81d5150d1d5e751843322711d1e03c831909e2062c3a2d07b084e419a39fc18b21151cf62868ed28e6f105421391aa8e571cac396c40f08363b02395cecf084e45da128c251235a3b6420a91808e4b10942168ed88e2f474c2138ee68e2710942168ed48e1f109c8ec46478c8e2b82385c42708624622307c1c7270e00fc75a425184a245cc20d8ebc84a3109c12841cf9532073c5b140ad815a05443288ff08757183c5a541eb91b207ac1d540b98172065c0c18e78817302e47e246ff9742050c524419f8cd605440cf8197201a109c7fc419f833e0e442188ff68dfb1bf48c791d1084e3b9237ec6fd230a10c476046fd87920e4476e46f986e249ba37bcb5316aa1ddc59043e387c62f0236dcac90396075452946a7918a077c442469f9aba189a335d1690ccf52a431a4655897e162a28fc1990336060c82c44f98a3e148497c84f88c9f454489a84132285191676e841523610d6e038835a86871534094812b00da054c2b08449036637d20e6c3430399094e35d82528bdf047435d850889bb17bc357860487cf05441f344d98d3e1f9c26e84d920dd18861df8620820f041c08f8e4c8217042c739462187423ada30dc24d0c55185e7a38f5d08523d6a144cdb9073e0df414446159d7e103c7664611a30646bc20a8eda84a33b2c2078ed880b7016c12842bd857a2df41608bce8c1f2c4c3898b5483c70c540f1844c8c134d2c1fd460587f24b0425146038c06020224ed2c10939180e3d187b08c032a5c0e58a2e89f7180c23d84fb081517c69ef8ac68bcb480c8f586a72415178654f81cb147911b6236908903163b8a236c1a5031e39f2134c2690f9211b21c9c9fd13ce26544f68393137d171e4ce848d1589170656681cb14d516de035848285ef144c17b45b597aa21f461483188b5b4d2c1fc458b877e2f12267c6e5099e09122b5cc0f0a1a2d2a2aac55513f1159e1be887e8aaf207454445558a1a26ca13bc277250d154620c84132301153e2b087e08a9346541e491ee8a8b0784a1943e5a22e08d486943bb87760f9229ed0ef046a44a2180c3010dea10bc1e4840da22208d48624081881a0202297c40d0c2114b62068614893b103424e44a5881a1292251c40d0945149e20693668857103495543fb881a0fea1fcc40d07f10fde20683f6872310ac1c8450d8c1e0e42216c42d072110a62148390891b12341c84497892e0e42213c427072110962128390886310c41c8450b8a160e4220fc41f0721107620e83908837106c1c8441988320e4220bc4170721105620a83908827104c1c8441188220e42207c40f072110ce2198390885f10bc1c841ed8746193a000c419000107260f681c8844b17dc11241bb884a06ea284c03311350d36306834c85e7229417944cd8d8a2202245d32f0f3110d6a30879884a309441bf4423912a1e621fec1f525b90bee17d8318844b018c1fe822488131e1c2aa43e398021ddc5ff43e18032361a1e4c4230721) (ReplayFast.packedGroup 6 0x10642128f45217e1b04a27824d13d105ce0e3824d02e60b6c3f59263289e05547a3417382e61aa438142bf910e178415f88c488a3001c0838549039e0aac2418303089702d42284007820e15240e780b50556112c003848311ba11463c5813103ed001e2a48107015623ac18c812101d60394225857b241a073c05a866d0bb6177413582ab01f215f446e878b03ee11fc298845109a61aac17a90231e0e3fec003900488a34f5418c444b820e02ac2bd920d0a92073c05a866d0bba09ac475831920f60ad4072818327aa403a15ac1c70632049c22583be839f041c2a488eb06320aac3398791039e22f409384510e11073e0758887039e0ad42f04549820e18a427ec08f063112168eb85512359115e22b841320061b547a944579e8e1b547fb411382262652202d1af23b2104c8c143bfa2f6469c88f92191f510b667fd84191fe9041e055857b0afa1dc400481070b1a2144303840707260b640d894070e9e11e41db85190f22221426181e32102060c80b42d9820e21442c6879102f9041e055857d0c721dc400481070ce61e441df82d8868b1abc8c941738d5245fa083c173020e02ac2be877100120b660be825f280e079e038834482e7041c055857d0c721dc400482ab016a00b43cb81e728e2049c094804110da1394325847302e61f0446e82d8820f02ac2be86390ee2002408383bf805a079c0abc15702510bd615982f50ea90b6614885e084570a9c159901483cf03941a2415780d621b40468869107d041e04783931c1a18a4055810702ae15540e9855682af1d1c769410787261e443c58629015615ec3ad840b00e21ac40ab84850c6619b42ee86370522041c4d040ab81561e4c0f386290455079e1df80ab0f261e442c68629233a19cc3c5813102ae158443582d9024a039409085df10da079c22b8404821b04341644457824a18ec04693b508ae01143558548880b0494436863b05b213f438f866b08ae36a41808244877f02ac3c98629083902ae0558629080a08ae04781248157101436586c7120610740359349083a11140be924d04564a3c3e283bf0156047c0f488e70c2d0efe1df83a10ca91f163e289e68cab443c149918a880b101436586c7120622bc22285610ffa1d2ca3e86db118219541d0918b120a21e49d1910e920b1074305910f10f30a4c2f04405888a15842028f8d10f1240e3658124845708ac0ee81e91469240604a817c91ff0664806487991821b6c46e887891fb0dc42b348dd91ba230247cd00308263fda47bc425218517ae2f5910e91eb461c8758faf0c4b117401b45eb884a17ac3128fa0861b185c8e38fa7061a4472455d1c71f4e22ac88e48f19e9210947b348eb8d9618a243cc3a1077e45e2350d2ff10f1107620e86a08b170efc2c5841f83be29a2087c41f021e239620f88e51d6e103c76248e99f6a093c09444458a961ff2145d2f70515078e0f1844491cb107c20d842722d9236636086bb23d906be14381ae883b2364217841c91b3236420b83c922dd236646c917a91b7236c89a48e3a26e10948ad48e1879210bc8c8845f1e95236e8a88429229d236620891a6883b1a8420e842922d5234e25293cf1ac11086125823504de108474a45478a8e092c11a8e9c8a930c0426741e783ce152421784252319216646988d9082e216246cd1350822450a22bc75b27e6115a323c6471631234e8a2914f081e44da350c6a122f245b420c91868d431a848d28413238d1a86207842523650dfe350837e8f5f1ebc1bf48d1a47a0dfa3c7c78f06fd0fa61f4837e84ef09dc1bf42f785ee0dfa467d0dd06fd0f7e1ef837e8be317c41bf454f8a9e0dfa1a1c34306fd133e267837e892312441bf48c791c20dfa204c40906fd16c62d8837e917f4c041bf48bda5aa0dfa166c2cd06fd014e029837e917323d41bf42ef85de0dfa459d47b06fd195e32b837e8a5714ac1bf42f185e20dfa458c8bf06fd18ee31d837e915f22f41bf4897912e0dfa202c40506fd0ee61dc837e8d031a041bf45638ac60dfa3a0c74106fd1e063c0837e88a7114c1bf475f8ebe0dfa3bdc77b06fd1dae3b5837e8ed31da41bf44e189c20dfa079c0f306fd160e2c1837e877b0ef41bf41f983f20dfa456d49906fd012e025837e83fb07f41bf4185830a0dfa453d09f06fd2296a39837e88df11bc1bf489ba1660dfa2bfc57f06fd2256a3c837e829b05341bf426584ca0dfa0e2c1c506fd224e9ef837e835306a41bf45438a860dfa28bc51706fd2246a2e837e85b30b641bf41f383e60dfa447d48106fd222e483837e8fc71f8c1bf4889a4b20dfa442d49b06fd21de43b837e91034f241bf487fa79a0dfa43ed44706fd15062a0837e90f34f141bf4875a8d60dfa152c2a506fd21c69b6837e90d743941bf486190c20dfa433d2f506fd2196997837e8e0b1c141bf43db87b60dfa42dd25d06fd157e2af837e8af715ec1bf450f8a1e0dfa28ac51506fd144e289837e8ac315841bf454b8a960dfa3c6c78d06fd1e1e3c3837e8acb15941bf47938f260dfa3c8c79106fd1e2e3c5837e8b0f161c1bf45858b0a0dfa2c0c58106fd15f62be837e8a9b15341bf4859879244ca428c51b016a1632427c36b0fb51af612986bd23b5212e1ab836906c30ba41b04847a60a0dfa422cd61259a1ee2421cef90d5e3b722bac37f24ba15d409093951261))))) (q (q (q (ReplayFast.packedGroup 6 0x66c09641fb8086097c20e819f80d6023201bc25f006e010c21783c90ffa063c2a5928120cd00de21783c904be066c7fd400b81a2002c01b819f03fa0f2421784172222442c0fd819b1fbd07f60cf910d0852104488f9115033607ec7f0419f833e44341c88e98833f0f242188e94806f00dc094412d9fee10a48074037907e4f92005c0d105aa07f488e812902d618a48bc85bd038e00fc0f8860b00ee1d6c07c803708b2218c806808d274641e4020828f025a002c30b4037a38e37b46f788db031a41e427b84f5239e0b342f380370082218494088fe806f071c8e3824d22f2174c07c86170a7e513c01b926303ae20dc00386130d7e067a0fec2d501a203e418184250252097c893875b0b7a43ac01f834122b609241868f67008221840fe818d250242121a0c5bd21d607c4305806b08b2218c80d808d27464214020828f025a002c7b3430d8ba609b4312430385aa034488781290c1601dc07c8303230e1b042de90c3011a4e8c020828f0b5e3d22181d3e529c20b6602093f285ab107412fc16b0c5106be07c830d11e2097c13681af04be10942e988f484bf23dc87541af8bd6461a0cfd1f1231e10948e8416b84be111445785870d96231c36487930b1606bc472812911d21ff43a580eb02d6230431083a1032e062c0cf8ff90cfe419212fc7fd024a107403585870a9a001c366847b11bd05ae36d816b178a077c1588a3883fb238c0cc901b084a3fe20d7c8af0b0e1b2445f88c700d617f49b28a7f110606ba0f3c4e7026e4fea0b9c5dd0bb607cc2c4867282e3004400f80b5019904ce0b0815d1415041e836840f210503562b285870b0a152c28c40d38b1e1f8203ac0b503ea04ac094809700ea034c26184c9072d034e03a850f025604a404b8885016a07d439780cd2656004418c840b08f608742d085ab0c0e22541a08395075219c438783fd0a5207f41c582a280eb04ac094831901a6146410e807481a7025c05a80d280eb07d439788688013002487b8482801303a403a80090c52001c0ad87b4801303542be87710012041c23c81ad0439041e06a80750afa001c3b880090a6a0d6c29480ab0afa1dc4004853506b6039427280e901be001c0108571020e220c0ad80b8820f2fec003815b061622dc2ab40d581ca15ec2be87710012035429885350266130c46a847e81ab03942be877100124f5406a40eda0e6103c83440d581be03940958047004206cc23c82bc80eb001c0728075009a037c01080130afa1dc400482bd0157079c2038479095a146203ac12127720a1a026c01102e1001e00380d500ea23ac02680ab10a24c242a440958a7613b409b84c080eb013406a8007015615f43b88009012a4c242788075272a16346cd87910e860a4c28c83850dde05f40768020812b013400392a101aa0af2026c0d5000e02ac02687910b1a18a498484fd000e02ac06a804d0f22163498486290ce60e7c13583c301f2025409880bd0896010c02293a307e61eac0b985db090a041c1f284cf0751041e0e386f5020e45ec16a8f5c812b0354003825f0155013606a800701560254026825f90a223ac9848318809b025400680d5000e02ac2be87710012097c0268293057b18a418c429389e24b4c28c84c308f1013604a800d01aa001c055877100120a4c02683190eae13c40cc8324809b097c008817d057a0134006801106324c242788d310a360cb41db820e857b032c13c831909e234c43a4836a8527035431442378332397204ac0d50c52004406a80070156025498484f10f6e214492682bc8227403c0cc9150812b010402180d5000e02ac2be8771001202542878571046e0e4c22b92b102263d7211bc0410ec1041e88f829323a9025631c802d0082010c022851909da025436d88c111ba0e84181917a812b1d8404a94a9249a0e4c23b87c708ae071c7ae826d077d035600380ab0f261b2c36382d9020e143c4808319012a1a2c2a4804502da167c36d88c10742035411b86f5081a106412690be81ab03548574549a6a20c62083c2d90d96001c18c810707524d42260d3fb090e20c2228d33b0e46010c16dc3b702d215b216cc0ab0afa001c3c684f10a321dc4004810707524d4416d415794d6077c5e341078f2623ba003c107000e1e4c3b880ab0afa1b1c16c845102ae07444624485890a1304212840f236d13068b98419232911460ab8450892715240c18f0088a3077c0ea8095141d055e31c802d001221a4203815685b3041c003878d0d9602ac2be87710012146416c82db06310b663b88009015615f400387930d961e3436381070a3218e4016845105b21d6c43684790556209426084ad0986156c022859f0b22124a16cc0070f261b2c363810708a2074409088c10bbe0b642a481831e063c142078f0085b316dc0c182d90bc323e480742d988ba0b622efc06527a916de246845d20c2154620c906686a70a4c1a945499e2a3c642078f1688a3049c02085b701190b6e31c802d0252039423c81e7095a1d644124107800e1b2c0558771001215f42bd87930d8e1e1c08342bf9ce639bc2128e7683c73bac3928ebc820f18e4016810702fa0254a03840703cd073e0cb81831cf5041e0be874f076e1c840f1808f0e1d001e08380ab0af648342a480f911d60aac18c81cf04d602d433685dd000e11440758121057e0f0c225817382e6) (ReplayFast.packedGroup 6 0x29c2638877054e19dc041800f017e0d9c0b88bfb02a20acc115845b1ffd05c605083ad0a9a11ac86788c7241e1a140a981a904d214e429b82e70d0d02fe07c913d22aa02fc22d90bb17f6433c10840ef8d761ae476e40a78a2a05440cf80a7001e14540778b4f05660954125828910ee02d41b582111f9d03be0cf81290256003c28980ef0d7605c2077c00f0d7621dc094812b014e003c077847b06321b846cf830d01f616c4448862a833f029c0078515033e094c094812b0d7603bc72e82bb0dc2127c6cf80fa84a70acc1298677054e399215dc6b50d763b4a11bc2371d4d0a26159867704560a9c2f78ffe84a721dc26341e180621c543eb87b8814f04a409580a70d3a003c289851501f2078428482531112163c0c587e720aa011c0144253825204ac1b5836710ee1e4c1d686cf11620ef437088c705d6065c33b8fff1fbe08fc12241e1825204ac0b888770f2619dc36786d311621b841448d9f118e03ec122849f05d640520b8c36b0b1e039c02380290f61039e0cb81a31fd1029e34e800f0a2a03e40958129014e124443b87930cee1b4c4588d9f27220a2446382eb01ce3b640b88ebc81cf03e412280fb01ce1ce40b88e5905a61bfa0b8c45b11a61d5472a40bf88b6234a053c51502a20dac095800f0a2a029c05f858f1d4e395c3f3845b0ea9029e1b580a70b1e1652053c12b0252025c036802102e20dac05341718cbe05c2053c5150cee029c9b18728814f12540cc8e64801f14540a8800f0256094c19382bb03c2003c05381290f7602e404b83651c6201b40108333026e0d242be87970af6169c3b7853a8693527442e8ef7032e40b2193c2bb001e144c19387a7025202e42a18343012e05ec30c80cc8577003c15d879311621b4c0948289012e231c06642bb801e0dac3dd4253801e144c9b18571017107860078513033e02e41d4800f0252067c05c806d0256025c05a872f014e008406681370599067e28a8150801f03e421c843d001e21dc05a836b0b1e43648a991492276458485c86c11132234c7cd812103d5003e28a843d057610e433b839301060214289819f23a646d47d8805d03c21a74361800f04a507868e98245014e03e415386050da6178c2f985f70f0e1e4c080912b06d607843ef8488833f19dc1c9824504ae05440cf82a70da61e4c1b59153229222647cd419f8d3a1afc0cf86bc8577048433b838b048a03e41ca91d323220c2c7b580390b9e10ac40192451032129416382bb0006108c1a44395848a095c1208395054e14a436086e122410e5636686d30dc21e4c1b59106871703e48ef91f723363dc436081ba801f03e41c583930cee1e441b5858f22a645848a48f9b0d82003a1c9d1df237a47dc44c8fb2871705440cfc6e50f5e067c3c880b506d6167c86c8488833f1b943d782a70c620e2c0bd886f0d82067a1c5c2a70a52091416886510f160284413931f042e024c126823522550c9e43b85150cee04ac0948327072a05443dd838b072609641224395832e062c8149091008e4c421c5c4370a2a0c9c09488770cee1e2c07c838b061a477c8de920500ae13721c9c73f002a065c810438b825204ac28a88771b3e09141b380a12722151a193c8770cee3bcc153878b02523b5436086af1dce3bc4186c0eb1efd0bd66078c09182a305c253801d09c62e948b48bb88463018c302411f8f2a047c11887130e2d047e118837f064e0c342a582f51daa0f24770857d023e08c476a83c91dc21c6473c838b1c9e11ec1c8c6cf0c510e2e06881bd280e2b241d083418252279a17ac2310722109c17a91c8864f31342138df6861b1ff438c837f014e0d6c1868ed51cf2393ca0381bd0252171a186c7fd0462109c17ac7190f3908c675d917d0e160bd48c8871904610bd675d843322f908c6834818b1d7503b605c80ed1f8a063c80e85150a1e067c11890211f6a401c2078ffc846310947fe40ed8462145428780b90306067c17a908b1f6a03b217ac42520d108c60cd8183210d084e3398151033e02e41098fc503360acc17a9087087a1b0484542138306063c80e813f204219dc81486c1054d067e3e7907c811306340d381a31f82394c0448439087a3efc7de8231061a17a419382570d820f1c3498efc811306340448fbd06823efa044c18d1f7e06340d18e53061a0d4421282310c52222404480411dfa084c08a89e70ec22302044c351031a068c729830d084a08c4314888900d602240cf8761042623020cfc18d1f7e067c7de8341881e3eea0cfc1a3031a067c729430d831a3eea0cfc041033d0c0e035857486030c0420c84251fe90c06802840f1ff5086e10d8405084a10648ba42d5843620447668433235d097e2bd889a843746e48ec840f232d07f62fe888b089215e446341fb8c2206be30a8427083645d20b5cec904de3a1a099c133149504b625492d6806f12b4166400b82d618a4005816b024a107401b812d079210bc7d1812108f6161c2958345000e23845fd412d806e049420e806b03364f540964037883a0494005816b006e3e9c8e3812108f6161c29591cb000e1aa40fd4037824a002c0b580370242161c29581ae806f3ebc2128fa0801700dc00541af800e23640fd40378eea097ca6e841c8017002c10d825f06021dd420e806b006e03449ce81ae83f7075c5fd403781a204a412f81fb006e)) (q (ReplayFast.packedGroup 6 0x132055c60d0a2a02ac14f83188157183438740698a2a0024047850f00d2060c0cc80ab0a8a39f4059c71903f502ae03a8e768137014c28a8009011e143c706807f01361554034819900e9026e2a587e2804f265401389fc80ff14542a587e30c5101d67768eab06761c82034c5150012023c2878e610a8a399a029c00900a626540ef89d70012014c28789f1296a1f447068169075a159466282ef13661454047854b13fe27f401385830c52143418c840b01ae346c92d85a10b5620a2029c00900a6145401b808f0a964c0c0ee92f70fc618a453784970e79014e0ee8a20809b1c84758403780fe01f44d94017844a193a006d17708324662004c00904be003499980090a2a203c23481b3006d003628a880f0012152c87b8469036602aa004c25f0a1e145444d8007001a23a43ad90f708f603a429486cd00121dec6b280b5109e1d8a006c51500a618a400b83191136001c3da800d26a212340c6850f0032195c02691510306403c3808121011a4cac13582b5060a0f82026c56b02be155a006c00d009a01040218045038e207c51787ed2561014e00b85151136001c3c980530256049c380804500ca013440f8a2f03be2d8a029c05300d208ac18c40698a2a226c12f8053246e11fa029c89b0f26005c28a800700a601a41298d9f06d6163c090804127ca071c89a915322063e64379914280d3143c28a854b10fe014c2a2889b246e026c2988017000e0b94034800d009a01040248397023e13a40e385d7269e09bc2ff87a90e6e03ec4114069913648dc04d869d000e03e40668069038e2d1c98a850b0242047c30784e90e6e03ec3cd4069813603341d1826b113648dc29c854b10fe1e4c003880f01f2176413a86270bfe1ea498a81d1024203942ad811f09d21cdc0c38683029202cc1e08333046d014e29c85310a9621fc44d8793002e1454003880f0a1e0c643668019008202349a880bf00d2195c0c687a10472057c53c859f0dea09d413d8053041a03641728721065e193a029c54b07c21fbc26940178a2a226c003850f00ea21dc3c9801700124e5423d89a4802f145444d80750f2618a43c580070a1e1ed400b91690e42086c35d82a2802f01d4076851511361e4c31483190082023400b80cd073e01a400c850f02424fec029878b000e21dc1f08301033208941b383cd0176085c98f800881770c64049828507060d3c16e8833090a14a4466407581da145444d850f02d601d4090808d00d602ec98a8628817702340358121067a023403582bb00d2005c00c93510cae048444d8007019a09a42cf822506d602ec10d833505ae0ac404940bb8e1a02ec46240758a2a226c003850f02520384474847b00ea0842070c5151136001c08f816b01da143c2a583190c5221fc2a281af04d206ac1b481f91182231422d80e084d30d5c0fc816c82d703b428a889b000e097c287854b096a00340268041008e0124192811f04d218a4474887f091615140d781970332060c0d5836b05da05ac0708e6f1d0a191c14c842082d7047c207845b02d618fc74342698a2a226c003800d009a143c18c807509f60846366800881db145444d80070a1e04ac093870100ca0114026804304e603b416882d904d2084407488dc85b3001c43b87930f4e056a168c51505a20b62076c89b000e03b216ccf2b084a3c8a139c5151136001c095812700ca1c0402680450a1e23a4134827305a23c8c2078f2485a3117c3934273a18e103c86a42698256226c0038043024e0194026827304d203b61d480ec84e709cc1378b6f08b60ea424942c983d62dba161c65d0d290aee1b4835704490ac612683e484e73d342078f5684d3117c13942558c6619d2129c36b0b1e105205fc5150a96344405f848c844b09542078425228d052e1e181df03aa1b6c3188db1140d0386314870d07861464474889b0d9648dc112826906d6038438680bb249a119c046804d03be164a05dc3c30382167c15b82c3029602ec046804d1185052e0ef81d5140903861e1836b113618a436588e9025604a4070859f0586052c12985ff00de08bc3138a5b1185052e1e1859f0a9608d411f8e85060a012445093e3070a156a070c1290256047c34e80f901c20be424387590056052c024832503be065c1588a2f1d0a0b0c2e442698a32226c91b83c504d10a2628085ff0d3d09a647481ab04d217fc9f282d9274509a647481ab069607440e042258c521c341e1836906ae06ac0c080190fea10241d583c520aa44cc88082b70646137c11242539d2a106c885421186064e54129821084ab44e420c913284a7001c366422b824222f2108cfb5272a1b420d5c1ab081e109c75241ab9d46106c899419f8d861af20b8c6bf23a502fe03584732729007628c800f8a0a1454289800f014e021421e801d017e21dc1b5858f0d6a1aec8a840bf8cee02fc35a86bb23ad02fe294867900f20914164835d017e1e9c0b88631033e1dc40d586410c861bb45f890cf16e106ae60c8c1118161d740af8145035621ea0cfc5290d3a08a435e8827263e1adc10b86f482e31e9c34e85b11122056a05fc24505a2194200ec0a7087a10e42898515017e1b4c3b8878d0f2619dc1b5858f003a0b240abc0f9227a45548b1914b037622643c18f3e803b055c00e841f1789007600e8bd103be29ca05fcba5017e0d745a740bf8a2a) (q (ReplayFast.packedGroup 6 0x384473885650afe05443aa86770122383414c80f30d3a03ec1e9810300f6396472a81dd11a501ee04f87710f3215942bf80cf0762384433b80f30122383414c87691ce20f4c07d861f0c3a1f8c290858702de0bc4662832d0dc6009431687190d3a01ec4f384a5014e205c26681db0dae1e7c5ff896717e21bac2dd410b887222c445e40f3813e03cc067877111f622b444d80850a2610f40d886790215053e33b83d924920e743888e1082172fc46008bf70f321a5c2b28e0d05b62eca06ac7210c32084204fc09f019e1dc406a88ad1136086c45980fda1ee11ec3b340d5819e027c3b889e7011e03540d886d3074e1a4407e8bd5183608b459d40d5811e279c04f85fd0216102c12780d48217027c2fe8771021611ec0f786ce82171dc42a0809f0bfa279c03e808f01fa032c0a782cf0eaa227c31385d50bb23f5204fc0cf0ee2027c44d88ad0a3222c445987a7117249ac0f4868902161b149a78227023e094439c8a65039617c2113c771019e027c456889b0a3222cc93588b103d2042c45c86890c4e17649a786c50922148444486fb0f4e157c04693d50486140c113933e84871dc4067809f113622b428c88b324d622e434488b103d2042c31393d50bb24d3c36284910a42222437d87a701e61734113d1690eaa04340d7cfdb1fca40a48048fff04864052085c3a7002e4f540c3409f8ee2033c04f86910d12023c4f383190d8a4d3c08f82510e722cf415c8b8a813f158436886a10d9e120c02992ff0012175429882550fc61464a1982ad09c2027a079c789019d035618780fc819f1dc414f83e3019e230406180d4819f033c1f1829f056a030c07983b9035e0dec1b885fb06d2089c14140cf93ce0ad414f83e30ee2161c06780710b3606ba067c2b50e321dc414f83e3019e030c03e83b9035e4fa4277812302150ad61f1829f0ee2327a06ac35501a90ac6600877317fd0a7e5fd877f17810a4e39082a31cf90a2e1bf8c1b10b509ee590877916a909ce1608a3c84e30e7c47e83d084d307d4459425ba5ae011c42d4115908e1114134851f031e3ee482b814f1e2604540c7851f1f7209a4222884713ce096c0a7845d1e2509a6134827704e20aac2e04271831e415c2c38445108e141c138905517e2116c82e85d50d96026a138c18f20ae147c7dc844520b61b0424d8ac90db6222445b426986da4eac005885900d6096c3df83c92631096e0c7905484a7417c0d39088846f139c0bc422b887a092c11f822b08b6065c2a392751fc508ae84d819724ea3f7a112ce7d020241140ed81e08437146400541fb850e07ea10cd1e32382103c8cf41fb84e20b22096c12d21ad07a607288bc8237420408d8e7d087241ac83a81e90ad23c6a0f4d08102360f1c73e411b84b210cc2e5811b10722064251843283ab062c0c18e66838339f40cb8fc882af0334995926c829713c418c40f58f26179206dc513001e15c41078218815b008c745408b86d602b406d812b024e022c3c6887d086a10f42cf86d10dc21f6a045c08b01b602b411c858f02560dac34e81c10cee03d421c8729087a055a07ac67701ea113c328915c81eb19dc0ea8ac90c62141c8ae40db82fa02b61b585650e0a219406d828b0cee02b40f488f281b7159443287050cee022c1b580c30256021492681270b1e0f9c0a880db015a03d40ef8721089a3fcc15b8a39028a28ca045c36b0a260bdc430863b064219dc0a8814b2952096c0fd81e911e60214041812701b6022a0a5c86102a20bdc33b836b0b1e052c0564211904a47cc38e40c390ea1e1c34680c31171083634c85a9159907ee12d80ac83f30bf40a841c38ba61fc410341c18ac21c120d8c7930da106be3c388008357016c468419fa36246ec2129176830f03840c1807e82e33a642128e9482d746848e1840f23d105a60c68756820b04145da815d159504268418425211d0386246810901c24182044c1990111057e458822a8293067c35c817082830edc16d874e820f041c83b4109884a103c83840ed876205ea070c551091902ae05593e681b3152c0a4810881af009c4ff40bfa0d6116c84040bb8baa1e4c04d40b387560a8c35d80fa81372144311407581ce08da029c56108fd005e029807526a201043b09351008a01d402093b5003200240e08cbf09e2139c00b809a81571cbc0a0409ba76a01fc00c8cbf26a20114055401780fe4fcc1a3849f033202cc04d86fb002d02ae2cf80ab01671bd4a7782468157066400b833701370ac41f28425083242fa02fc00900be0da203fc3010bc101d693e805380a60c62034c4f102f5014e278804d8012146201bc2bf0e8a10b4219906280131454004808f009a0c6401b854b11021454004803708e205f2026c0370a2a152c43f8628806f0024a5a80370a1e01d428a807d00a60024047804d0a2a0024047854b0fc601a4314829f0e1d01d697b803680d31454004808f0a1e0c642a281fa806f00dc00494b4806f002428a80370362143c00480530a2a023c2a580690136013403a8f2700fe01b46248293063101d628a8009011e143c055854500ea26cc1af89d68157002428a808f01663bb2026c5651c1a013204dc069098615940d880530a2a0024047850f0a961834055874f03860e041db84790e420b52034c56500a61454004808f0a1e026c03480ab009b1d3c1db836906ae) (ReplayFast.packedGroup 6 0x60c07b806501fe103c80c804301e903fe9ea900081ef49ac45940f58a8240646b8808c81cb039407a8edd084a3b0207ac42d08664612072c0f51dba3bbc07285fd0e55039607a8eef03de03d40728edd0e5a3b3c760811f08b603dc23d86a5068103de07a83911ddd039607a8edd0e56039437e40f583160002072c54d05961612000c001210501de3608117037500062c3800100ee39fc213906c80ef0004083806b20da04240729365208e023c07c8077273a3c7203bc5d308ba09b4250881724721ef41f8800302864f547e54001a0da01dc21e8439211e41dc360800108ba3c7444c83c71f0101de83680f5086e423c36085c51cfe044478e8077039103d618c8e7f20ee015c83685ef023a137484a942b212d039634e86bb0d5e425484b85d5255d01de2c38e7f210610cc6948d2b0a2a0394829820500ee224c0a890e90ea5039683681632105012e3b8889b0096225402580e50436030c1a8877101221bdc1ab835f01223e44462404b86a2012c3b8809110ba3e3431a404b816a0d443b8809106ae163c13083a5009609ec1af82c716c503961a887710122199c1a8877101c903b6071928081cb02441ab40e386a201140218091002e0d5c2c782890df220ea064c89b0435031e50788ad03be2ae2062c565028102ce40381c6816302c4157860081632a740e58a3a813b0134005808e812f1abc360908c80f70d5c1b4817b110e01ec3a8878480f7416c360905680df1b041a240558f2e2174374404f866605ea011c33301da0da2008c0550ac2153492d801100d6010404684390b01004603d837f0c72215c02a84490a9a049400480110a32203c9f3401180f60044145812500120dfc31c885700aa100402781cd06860b3401187a504b6060c0c58e54809f015403d81250012100c008828b04760dfc31c88570a9a224c2248561039a01bc166804f0f26198c01d836906d60b1494286df1bc20ed467782370c9101ee2a6837f00aa15842fe85d52852160202ac18506fe50ac02a406f8c6e008c36084ae80ab229c2a6925b078e0c62027c22d13f1007e0d980a502a60e22008c0550c16013c9de832b17aa0ed42b0854d06fe18e442b858100220f742c2801f0f260ebc3c883cf0bf203fa00fc54d0ac2161402a8077009e182c1bf8bd50de20fbc00f803b053a1e5a00fc54d0ac2015403b804f0c16496c2c0837f0c72215c00883dd059a2f5493c82ff0962054c0be401186fe1994334865b0b4a153492d8055009e01bc5ea80770de20fbc9de828b00f6007c0088461018a02843cb885d0db901ee004837f0c72215c2a6925b00aa01bc03b844902a6212403d84b3059901ee44680c904b20c4a037c1fd286e17541bf404f809e0154305837f0baa50a4423404f8516013c2a6805500ee496c02090b1108d013e992804f1d06096485b4055914e1b840c2404f84960934755403183e60f4c081810d03ba1e9c326401d82a2091424f8e65202a3f6c7f28055034a068c0c5811d0062407c1f38fc702de40bc2fa92fd0fca4d4c0408629002d004e03780e500260e7c03483cd18e602f4017888327521e2c3c985610ef600742cc867728222a4492f804f22d21a6c33e8529054604140e0401d80d20f3403780e5002602f4017888327521e2c3c9801d02a24b5c8b4887300f6027400582770e42025c236409d909a21cc072801301f215f423c8e6b057a144c1068721044a025e0598547075501ee3c985610ef605448b483cd0f1609e407a8007017607e422383ff0b6607341d58c590316349a00ec39f02760dbca4a83170a662a8400e406f873e220c03487930ac21dec04b80c7061e33fc04e804700921db433080f30b1a001c26280b1021e1c14a7783870bb602e2034c09100d20dcc1bd83d680d31fe4441854b0b0e15843bd809700d20e741cf82eb0cee4cac066801100de03dc0bc406f8ac21dec3fc854b0cee027a034c06f0ff2220c2a585610ef6025c03480cd0ea601241eb8871075a4cfc03d924901730c5c04fc10d039e038a03dc3ad267e15843bd80b90ff2152c2c38367189635040ad86d3113e1d7c0e4807b013e0eac0ea81c0813f02e407d845b045639640c18e6e80d301bc441945919fe039401780bd07ae0eb41be88910ff214842c385610ef60d9c08c847b0b661d9c034813b060a214c3e6814b013e062c0b883d50f4a0eaa0b8c8b70546076c543409f813e0414149409f813e210a0a5c2f10e1e00dc0c5814b1dde028c04f88b68297062c0b885570646072c52641198ff214842c392ff06321334186828524ea17642e1813b26f21daa07bc2f109e20434128406f8ff2220c03780f71b72032c1148205045d03de1d6921b0c7902c6058825d073e03da087c0b10e6a03de28e8c3681eb158490680f7063103ce266877c81df1104087407d80f62fec067877100fa161c09f82b102922244339407d80f62fec07980f513ce01f4077809e81eb03cc03d8bfb0ee2226c00585190c52052c04f818b006d03ce03d8bfb019e1dc407989e70b0e226c1588513112221c4339839d003903ce03d8bfb01e60464077c7710d8603bc3568ed5099a3b5a079c07b17f6046404fc6c30d7e3b4a03dc0cf0ee203cc03d8b3b01ea279c04f81b10dc21b4c1168c1b1c45027e07980cf1e4e04a456281d313cd01ee59d809f019e1e643b487710762)))) (q (q (ReplayFast.packedGroup 6 0x21402c8029018a000c1e588c4805301642c383690052000c35f803508aa144c02583cb00ce15942638865018602bc18a88c880cf000c1e5858706d200a4289843d009605ec03d859f04720c7412087512091016602c802900061afc2c38513045245a4708812710e60ecc1d8872102f6019c0bd86bf01f20eac1068241209e3c440dd904a80cf144c106811a80bb0dd434c8a8280b300a400186bf08aa161c28a8059016a017404881650549016601480030d7e016402ec08b098d016609385870a2a19dc042803528be11540148439087a000c07c809106ce013c0a883ad0da201641de86e10cea16fc02e86f5093e091480a405d8d7e128c40b881b24c620f402e8067069a3c7c120852c80cf093410f849f1e05017635f944f069a14ba027c36b06ce0eb41eb888f073e19ca01ac0290b0e10e428a843d00060524369800f11a2012c0f58455079600d4027805d08be06748c083d9050e186c0e3405d80ba0c1414b8ffc80bb431c143824d04da2ba2027c07708c6013c40f82870fd2071a027c305052e404201ac0f9006a013c7af83ed033a071c1ec8f62809f0bb40788f57009e3cb418282971e11013e2e2821f049a1fda01acf4d033a3d3c1ec82870c363c8a014c587087a00d4027802908d61b4c5fd87fb11760c2a014c067112a00d40938587087a019c36886e1018622c4416804f005210e428a8513010a000c03e83cb015e1a3c04980a3029e021c8eb876100b902be06185870a26021400180d50e422f4406286a68127161c21e8035116220b4001807d024e1b44370804f087203e404940a386d203144624093814611748b780932221017602e810d22d2113202ec399039602bc7ae86f500ba29da057c0f901461174057840d14ed028e7aa8f33012717cc11840878da20b0c6dc837b0ed5019e01a88b1105a013c00184bb0ce6019c70b8891116e028a033c78f10b9013e01a8587087a000c34e8149009e1ab48ea806708aa0f2c25d81270dc24b442ee81730dea2c82033c003006a00e202ec26b04da0322027c6c3000500e6458882d097601f201ac5870872057a014c5870872057c2c3843d0006012c89c915101220ba404280f91e76117401c88d3094a42dc40b9239116210ac41685bf019e02d410a400d83860bb41b540038b0e000c042843d0a2614540068035009e476c8c285e900ba3eb4090802909823d9480c8199036e456403391250482018c50e84bd23d20f64072405d806a0344093820b0006013c8c29019007a034421e91db0b8a0034289819922b201743ea87ff2992149c8f4814507b2059c049405d80ba17a43d1404f800610e40af80030106029401a800d0a2a144c21e80851162049c260882d005203d402791991ede409c22e8199036e297c50d9167097a019c90083d903c9013e0938029026a03e42f4804f00ee400436081992282019c118911280cf04dc2dc83f4809f049c0148f511e1a171401e81991e86019c798801b037e013a033c21f049a20dc28890d0806b0034001843d01f200040308067024222c4416803501ea03fc2f480871ea2171426e8183031a3ddc0768f430dc2038c79a81e50f8620d490b92a701ee4bf2043c0ff116220b407a810303060634076914101c6021c86641038bd2018407c845d073503fe458882d01ea018407c91991ede13740c1818d23fe409c8b386e101c607944d190fc81eb03e436986bd17f603fc22e80f5233103fe7a8845b1ee903b6800902700ee3c3201ac06123b646147b280350b8a060c01c901901da10ac40487ad289e071c18280e3001d03b62f4846323c6038c072c1c729aa513a071c5dd0f9503261cc81c680cf042c0014035831a4562006c0030872145421e8083236237a46f59177237601dc3608f5902423e944cc911b001a0004a038183031a06f4805914d15a61b4418e90e306620a6c0fc400d800610e421e91bb22ee46c403b8f5902423e944cc911b0d82144c042820b03ce1304275900b238a06648a685b906f20c7415140038192010c2798067008600d40068003081e067c02080e31eb203fc0814067a6a2010a006c003008600d4006804324ce000c01a91771136433428c84d709e6468c03380e50492038c9f29113063e0882033c043006a45dc44d851909ae499c8668067011a0a648898681046a088418d933e800746140218035236203e4001841308aa476c93381c7113614640768f6508c6086445981f5099a479c0839159027e0a6444f869d224a05ac11a8352820f010c44d851909e6038c0cc9281203103b60218067273900d627880c8800746c4021806701f2104c8ed9267038e000c8ac808d27aa0a640209019224a00d47b24003808646c420991db24ce071c2e980f90492000c7b281210082226c7d693e50a320f1402e8707224a157c2fb92190de606a49cd826b04321a74a634003808603e4136902b0fb2491444d80030a3206dc27980ed2031040e07c8587087a010c072840f00ce499c14c93d52016446c86d8035846a09b489887d9248a00d207fd1b11eb211748bb40f782c20fea07ac46b17f61ddc0dd846323c503968a6840f2281010e021808f01c9010e005804301ea11ec07b86d11a921b3a07bc0e5008601ac000862903064f548009019084a409a07ac0e521e6010e06480e500021504021818302ee402a021c0e50002) (q (ReplayFast.packedGroup 6 0x30fa00bc0071836003c024851305ae076410a80990b4603343e48011249a05ec8b480368003002c03c80350002005c18c8079025201b40958299004a01249f18d9f0ae60b5c1e69346804b01e40958129002a01642fb8057000e03e49c380fb0c05005e00080350316002c02b8079000e03e40cb8fbf007249d40e3938704960784027907d040a15e2000c587006a062c0058079007200cc095800100f204ac0948057002e06fc00a805900820c6c062802b009203ec012404191520da2019c039006a062c0058057008a000402583690636017c831904f008200cc012405f86d20c6c1b5807926f20ccca4f805f00ca08fc012c057000e03e40124065a70e00cc6d6805a80bf0dac00391251ad2016c07d827b0dee2d3c30e81aa80b70b5c6214059832e3f82027c00701f202043d9926320c6413c0f0884502aa080c83e845504d64e4c83f404b80f2005c2a18129068601a200bc00700f203e4831904f008200cc1018081032e228c3d98fbf2856498c00b80a6800300e403c800104521b9a000c18b006a00e414c80011a1e01e400382050016015c07c93dd06d60da4a4f83310096071c12581e104f61bdc5a7805b20f9012e17d82d70c89011603c812a808308fc827403980f20c6201ac1a30316415c03c8129025600540734025a89a20aa00bc2ed06120c140e381b90ba617448c0400b80163b0c094812b0316065c83780152005002e0038085002e450c005802186d2031431a400b800e002c21e91a7002e450c0108241222a00a42bd85150a2614143b88dcf1b9a1e4c3bd878b079e0bd415086a92355008600b9143000e002c014857b0a2a144c042802120de060c80180370ef61e2c01a9411235e46b401283aa806f0da4062859e806b001c014800b004241bc0c19003002e450c2bd85150a261dec3c594110e4246b4012d169048900860038029001615ec2898451000e002c28a900300332d0c0a18a20802f001c00580290af6144c0cc818d20061144837400b8016003621f800680174694003802922d600640129003001a445400b80210016071c40285d907d60c1c42a82ed235a0624837802f235e4e9419d879306d100be36b93ec801b4694003916b004a400c25c803d0032021404180291b9a53840c085ff0ab202842bc81c7235209bc0064025800e00a400c916b234a020c6e78dcd270a49d40e381f10ba6008415093f929c206042ff91ab235e02842bc85ed06d64da48d482ed235a18bc25b86d70719008600c9115046a005a00cc02f2286001c0148021277e009400c91aa8043450c0178021234a001c5a181950a2e225c268933b20dd00be8a18dcd095619ea012c5d7000e00a49df8021168600bc2fd93a709aa1b6436580d9004a099c3a6402f800e225c8d28083038a2d2c0d0884109b10086003843f22d646940428029096a12dc25c91ad20064efc8d5801904fa04b494084d9169500660038029028e1e343a191a90d46098200bd16b234a00648018017096a12dc8d69411028e4da200bc017038e001c21f802922d61fcc135826d04de3d4c8d4812128561754365809b0552119431d82911aaa15342658af48033005c0e38007087e00a48b591a5027a12e43f9826d04de3d4c8d4812128561754365809b055218ec148924f15e9005e003843f234a49d40cd90028017001c11a823d038e450c1f59275060e400c8d6803d0972173c29340098252001c2cb886a800f002c003862900120064001400b8016001c314800900061e4c365804d2952098c02f8357011a0114020802e8013005c0058009000e00d4314848b113e04ac094825100421b2436281a90152047c39c83cb17a24d8c0344021800e18a400b81d1117200663c98634802f203c00580070c52013401a85fd21ee50a4038847b0baa037c23a86cf0afa19641ad8021014a06b4023821c800f001c00b8129063211ec1ed8038802f005c00540078016001c00bc0030afa203c00b804d003200dc07040198016000c2be880f009a006401bd0f709ca06b423c40198306002c00c80091a5a01fa003c00b002e002401a803702520c6423d8007031605a40c180390ef6012c7698e611dd2504435781e3054e45a418293bd015a2d3a025c00b002e00e470680350ef600dc0c1816903160c64094847b0012155c0ae804f11463974354804a809f10943608e5900972ee4a088363054e078a01cc00b002e00dc0b4804d01a619ac1b44007863204a423d812b001601341d386cd036215f431c8007005a119400880aa806b002c2af825f043500be23581fa8007161c014889b0a32000c17986348007161c014889b0a3222cc01a926b005200bc01c8193006a226c00185870a32157c245889f003234b4114806527224ee4340804b18963842025c10d035e0b4c0bf8a46807322e401ac5870052226c28c88b301fa000a017c89b0006161c01480191a5a005c368818708f643da001c0290b0e000c01a809d0012006431480171a5a00e40488229044600bc0a4818700d653743b280b0807300a404e85870c52000c025885d00720a34425404b805209a404e403990ba19bc44340358052000c025809d0c522d3c0a48361005e212c146827a805f161c0048029003202742af8d2d0c52005c3bd81a9030e1664339804f00d65374017889d279500a62c3843902be00a401c80028053) (ReplayFast.packedGroup 6 0x4e8c38e81f70e9a0024090800d22d20b8c009820f0bba0f34336920d087208340228253012e0a8a009c00b03da0d440098b4f020a0a8c19490508027001c2b087050016004c01c820d012d004e1d5805d012e4202006c39f0ace09c46d48367113a0d3a000c7910ee200140948013000203cc05d800c8003001c2b087050016005c8b48721002a000200bc0070ac21c140a8800f06dd005622681cb15922b3456c8d35156500060948295020211ec35d80008027002c1bb400d8252037c0958005000e1584382873b001614a4339859904fe0a0405e800d0322004c188400d82a2027a002c0070ac21c1439d800b0a9a007c45281a924b603040a9800d002a1004a3f801700760a7469f800504b604dc09c8019051602e200cc00b0c6900160038015080215342b088a528fe1cec00f925b02a6005c01d800d025211ec21b80eb00220b34002800701f22d3c11780191882183c6fd82031ad5006636086af1c41005e39984b1059900562b08007114a003422480530a9a51fca158442801b2074003400b8f4e00342918565000e4d8c1558f9101d21f741f48f8d090211440118721008210e400588cb0336457a006d24d000e219c237936305563e4407487a70fba3e3421c843d1852008c39080410002232c7cf913f22ca2664884400b8e42232c7f94001800e005c21f8017001a056400580610002001c00a8ed1031a060c8bc914f201a49d40e3801909b205849fc911d0bee08d42d64019838e00fc2e9800707ee203491c92631ac2149c22a84b502a20bb4103826b0ea614fa00ac18f001b005c31d8001006a0054739930f20f200640cd8fbf001a49d40e3801b209e4fe401484d90b81003600b800c802b005c000800b000e014400a8ed1223a00642fb8063005e0fe4409880b0042471c4558241008d008600a8017000e00047688085003200bc260812f201a002c028911d00c617dc1fc88131016203491c8025004645e401e8037024200840e38235006500868bc83d900420fac0ff91cd03ae15da01bc1271f4e00dca6b855c802b066c00a40478bee001c2d6831b008d00be31d8587000e11bc86b84f906d21e2c659843e802b000401781290256005472e402f800e00bc097820b26ba1d32017c019000e005c028800b1fc217dc03183f9101a4ba402482350482071c80785d907b20fac9d290151fee0bb401790168093001c005801700a23f8403185f707f2204c40580190c76161c2d688d70aba208418d828f1ef6404c9ba90d7008f03a40bd4035802e161c0008045008e3a9c8a78019006a4c62023c0170b0e00040d38ed1003200d447f4045a0ae069c83c4035800e021401a8897250100d60978007010a020c65f932126624a04096916905c21c6c3cb80b50aa500a692694e10fa608ca010d0ff01dd006e010800b00c6001c00b801b002e13fc417401b80520c6c11a801a80530da43a08cb28043001c00b800b0a0e136c01084d920c64e9411a85d50fe609bc83e40218a0e135c010817b0f4e0da2010c007010a020c0629321106208d409b88cf1685006e2fb86088033001c00b8085115a006c00c8357018a05b200dc007002e021445680208033001c042914f26320454097928110c2130200bc00b0002005c00c8e730052006c75380070a2a144c09581831cba011c0628151030639748b483050472137c76d833901f6167a014c3510939006e7538e73000e144c094801b030639741b383050166362c07d401b80361c841d58eda80374e0409581290c6a1e2c2d880688033005c0038029003200d400d80450f164e042cf4045800e144c39083ab22ae42041b483751c1a2a2200dc017003200d40038029087a1454289801b00721e2c9c0863480731c840229157210247640c1824d0072405a00dc007087a003c1b3801a808b232c2268e0d03962b2456681430d323efc83d9057049a00e618281c6806b001c014851306ae38343c58721006a0eac22681cb06b100d60c690808033001c014857b010a005c0a0801906a205b43bd9169075a1e4c050938d2452003c39893a2803300640038029010a15ec0a08634803736a41234019800e00a42bd85150ef645a43c980a1001e36a400d81510031006e003843d0dea4e8c008858c8033001c01491690af61dec28a802b07cd005e00385150a26005c01a8039005215ec228801b00323fa200dc007002e00e40428513005215ec228803500360d5c3d3817a8037001c28a81410b3e08048b4801a80830d5c793817a8073205403a4035802e00040038035038e091c21e847c806b005c00385130002009401a8039005202142bd84c108a204d408982570482440c020817b067e036c8b486348083493406285b4807303747534035800e144c21e865300e615bca70924d0ae1005e0038513000200940058017087a0a640118035007203ea01ac0070a26008c21e8025006a00e6095803780b6367a01ac007087a0a6474c80630bee3ad40e3860f025604a400a8e5d006620341fc40338ba648e49318d170a4d005e00380170a2a144c011831900520214260857b025e1f740bd83370dea00dc015c77b06c6006e24f82450cee405200bc007000a144c00080250046005c09581270052020c042857b0afa0cb400d8095001e11dc29486cd03a222d44434017800e144c0118016804b001c0da81b30e9a))) (q (ReplayFast.packedGroup 4 0x9dc1ef863b115e03bc86b854f01d602140ba93748003001c39d80010006161c3fc88b1097604a40758005001604ac034859f000e002402a8f7f086e014a004cbd521c64bfa000c019000a001c2b087050e76002c3c8800102f64c840bc8135063645a41d680a1036619dc00686730b1a07dc914820f045e4f44004800f0242004c08683ba8027001c2b0870522d219dc5a78245093e00ac0378f0b00ee4092007c0070ac21c1433b8012801b1e4400385610e0a002c000817b22d219dc39d817903660eb418d81350ae2001400785810a4a003409580ef0642055c43183cf071e09d4009c03100390036005817b22d2001c00788af0ac21c1433b80a10e764c842b8800d021a004c00b8015169e127c81490150d66409200bcbd5104e014a00ac48f033614f2009c007001e085c21f931f17aa14a45a782b3091d0036003843b1efe014a000c7910ee2001400385610e0a002c000800d00260544007863b002a0d9ca11874d016e056c10940158cee054428f810d01123fc2009d1690e4200140058013002e048c00a81010c821a6456781cb0265005600580070ac21c1400a4017800e158438287210016005408086bb2101004e3908bfb020a0a8c05f8100801b001c0008791000a1584382800b0c7219cc2cc858d233a1f340168131016e) (q (ReplayFast.packedGroup 3 0x4e043c0856313e205344f682091c222732003c001002226ca002c001000e00144764007a5ee001600080070ee2000c3b485830fc60bbc1d880cb0a96161c70880050cee0032003c00300161da42c187e305de1e4c1d8854b1c22001c00086770196003606b82df10bd002e97b8009800223b2003c00101861e1c6f8808f0dfa010c279804c800b1e4c04880c310e20994026871b0b39000ea5a8001800e000400584bf00061e4c2be8a590396031a001c0050016000c094812b00d22312003c561000216143c9801880030014000800b000604a409580690c690006003800100161e2c31a4007800e144c17883ff08a6) (ReplayFast.packedGroup 1 0x28001000649340ee827314dd00062b080090ef600040058009000e009a005c00113fe001400080090f1612641d9800713ce27e44fe8641296a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36655 : (runProg 6 (evenMask 217) (s36655,get4 s36655 0) p36655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h76 h78 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7256 u98 98),(R u1 Z3 1)⟩,⟨Z894,(R (R Z5057 u78 78) u84 84),Z7841,Z894⟩,⟨(R u103 Z1797 103),(R (R Z5815 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),(R Z6622 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z164,(R Z3980 u78 78),(R Z7375 u104 104),Z164⟩,⟨Z1141,(R Z5199 u84 84),Z1141,Z1141⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6072 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2810 u39 39),Z6793,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4277 u84 84),(R Z7578 u98 98),(R u16 Z358 16)⟩,⟨Z1344,(R Z5341 u84 84),Z1344,Z1344⟩,⟨Z2240,Z6240,Z2240,Z2240⟩,⟨(R Z2993 u124 124),(R Z6907 u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z564,Z4716,(R (R Z7745 u98 98) u104 104),Z564⟩,⟨(R u93 Z1492 93),Z5544,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6442,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3284,Z7067,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z7278,(R u65 Z29 65)⟩,⟨Z959,(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),Z959,Z959⟩,⟨Z1828,Z5956,Z1828,Z1828⟩,⟨(R Z2675 u124 124),Z6660,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z244,(R (R Z4040 u60 60) u124 124),Z7494,Z244⟩,⟨Z1192,Z5233,Z1192,Z1192⟩,⟨(R Z2054 u39 39),Z6114,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2843,Z6817,Z2843,Z2843⟩⟩,⟨⟨Z380,Z4350,(R Z7607 u104 104),Z380⟩,⟨Z1370,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1370,Z1370⟩,⟨(R u109 Z2314 109),Z6280,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z6948,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4785 u84 84),(R Z7767 u98 98),(R u12 Z581 12)⟩,⟨(R u93 Z1530 93),Z5636,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6520,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R Z7130 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,Z7315,(R u65 Z62 65)⟩,⟨(R u24 Z996 24),(R Z5118 u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6000 u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2748,Z6708,Z2748,Z2748⟩⟩,⟨⟨Z289,(R Z4174 u78 78),(R (R Z7523 u98 98) u104 104),Z289⟩,⟨(R u24 Z1211 24),Z5280,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2165,Z6152,Z2165,Z2165⟩,⟨(R u24 Z2859 24),(R Z6847 u98 98),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z471 12),Z4454,(R Z7696 u98 98),(R u12 Z471 12)⟩,⟨Z1405,(R Z5399 u84 84),Z1405,Z1405⟩,⟨(R u45 Z2334 45),Z6374,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z6990,Z3183,Z3183⟩⟩,⟨⟨(R Z771 u80 80),Z4811,Z7790,(R Z771 u80 80)⟩,⟨Z1604,(R (R Z5722 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u49 Z2523 49),(R Z6558 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3382,Z7181,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3857,(R Z7353 u98 98),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R Z5161 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1941,Z6032,Z1941,Z1941⟩,⟨Z2775,Z6758,Z2775,Z2775⟩⟩,⟨⟨Z331,Z4215,(R Z7541 u104 104),Z331⟩,⟨(R u93 Z1281 93),(R Z5316 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,Z6200,Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z6864,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4588,Z7718,(R u12 Z522 12)⟩,⟨(R Z1435 u60 60),Z5460,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6410 u98 98),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3242,(R Z7012 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4870,(R Z7810 u104 104),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5776 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2574 u98 98),Z6590,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3500,(R Z7219 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z7262,(R u1 Z11 1)⟩,⟨Z908,(R Z5062 u78 78),Z7846,Z908⟩,⟨(R u103 Z1809 103),(R (R Z5847 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z6630,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3994,Z7381,(R Z189 u76 76)⟩,⟨(R Z1145 u88 88),(R (R (R Z5205 u60 60) u84 84) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2029 103),Z6080,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2819 103),(R Z6798 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4294 u84 84),Z7586,(R u16 Z362 16)⟩,⟨Z1349,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1349,Z1349⟩,⟨(R u12 Z2249 12),(R Z6254 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2997,Z6912,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4752 u78 78) u84 84),(R Z7749 u98 98),(R u12 Z569 12)⟩,⟨(R u93 Z1496 93),Z5555,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6496 u98 98),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3299,Z7086,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7284,(R u65 Z34 65)⟩,⟨Z980,(R Z5093 u78 78),Z980,Z980⟩,⟨Z1832,Z5966,Z1832,Z1832⟩,⟨(R (R Z2679 u84 84) u124 124),Z6672,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z261,(R (R Z4126 u78 78) u84 84),Z7498,Z261⟩,⟨(R Z1197 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),Z6128,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2847 24),Z6832,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4359 u60 60) u124 124),Z7615,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1385,(R Z5376 u84 84),Z1385,Z1385⟩,⟨(R u109 Z2318 109),Z6290,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,Z6952,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z585 12),(R Z4790 u84 84),(R Z7771 u104 104),(R u12 Z585 12)⟩,⟨(R u29 Z1566 29),Z5657,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R Z6534 u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3321,(R Z7146 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,Z7321,(R u65 Z67 65)⟩,⟨(R u24 Z1000 24),(R Z5125 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6008,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2756,Z6731,Z2756,Z2756⟩⟩,⟨⟨Z296,(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z7527 u98 98),Z296⟩,⟨(R u24 Z1215 24),(R (R Z5295 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2178,Z6162,Z2178,Z2178⟩,⟨Z2871,Z6851,Z2871,Z2871⟩⟩,⟨⟨Z495,Z4534,Z7700,Z495⟩,⟨Z1409,(R Z5404 u84 84),Z1409,Z1409⟩,⟨(R u45 Z2339 45),Z6382,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3201,(R Z6994 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z776,(R (R Z4823 u60 60) u124 124),(R Z7798 u104 104),Z776⟩,⟨(R u16 Z1625 16),Z5742,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2527 49),(R Z6566 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3390,Z7186,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R Z7357 u98 98),(R u65 Z117 65)⟩,⟨Z1091,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1091,Z1091⟩,⟨(R (R Z1972 u98 98) u104 104),Z6040,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2779,Z6763,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z335 103),Z4240,(R Z7545 u104 104),(R u103 Z335 103)⟩,⟨(R u93 Z1299 93),(R Z5323 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2220,Z6208,Z2220,Z2220⟩,⟨Z2953,Z6870,Z2953,Z2953⟩⟩,⟨⟨Z550,(R (R Z4612 u60 60) u124 124),Z7725,Z550⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5469,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2420 109),(R Z6418 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3259,Z7017,Z3259,Z3259⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4874,(R Z7816 u104 104),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1733,(R (R Z5786 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2578 49),Z6598,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3545,(R Z7240 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7267 u104 104),(R u65 Z21 65)⟩,⟨(R Z930 u84 84),(R (R Z5073 u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1820,(R (R Z5860 u60 60) u124 124),Z1820,Z1820⟩,⟨(R Z2649 u60 60),Z6638,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4008,Z7389,(R (R Z193 u76 76) u84 84)⟩,⟨(R u24 Z1154 24),Z5211,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2045,Z6088,Z2045,Z2045⟩,⟨(R u103 Z2823 103),Z6805,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z366,(R (R (R Z4304 u60 60) u84 84) u124 124),(R Z7591 u98 98),Z366⟩,⟨Z1355,(R Z5358 u84 84),Z1355,Z1355⟩,⟨Z2270,(R Z6264 u104 104),Z2270,Z2270⟩,⟨Z3015,Z6919,Z3015,Z3015⟩⟩,⟨⟨(R u12 Z573 12),(R Z4761 u78 78),(R Z7754 u98 98),(R u12 Z573 12)⟩,⟨Z1500,(R (R Z5595 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2494 49),(R Z6504 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3306,Z7090,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,Z7291,(R u1 Z38 1)⟩,⟨(R Z986 u84 84),(R Z5101 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1836,Z5980,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z6682,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z269,(R Z4134 u78 78),Z7513,Z269⟩,⟨(R u24 Z1203 24),Z5254,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2128 109),Z6136,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2851,Z6837,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z440 65),Z4382,Z7625,(R u65 Z440 65)⟩,⟨Z1391,(R Z5380 u84 84),Z1391,Z1391⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6958,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4795 u84 84),(R Z7775 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z5674,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R Z6542 u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,Z7158,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,Z7330,(R u1 Z89 1)⟩,⟨Z1004,(R Z5139 u78 78),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6016,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2763,Z6747,Z2763,Z2763⟩⟩,⟨⟨Z300,(R Z4192 u84 84),Z7532,Z300⟩,⟨(R u24 Z1219 24),(R (R Z5304 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2186 u98 98),Z6180,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6856 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4544 u60 60) u124 124),(R Z7706 u104 104),(R (R Z508 u76 76) u78 78)⟩,⟨Z1413,(R Z5413 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2360 109),Z6390,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,(R Z7000 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z781 16),Z4849,(R Z7802 u104 104),(R u16 Z781 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5750 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6574,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,Z7206,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,Z7364,(R u65 Z127 65)⟩,⟨(R u24 Z1111 24),(R Z5188 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6052,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2783,Z6770,Z2783,Z2783⟩⟩,⟨⟨(R u103 Z344 103),Z4246,Z7550,(R u103 Z344 103)⟩,⟨Z1322,(R Z5330 u84 84),Z1322,Z1322⟩,⟨Z2224,Z6216,Z2224,Z2224⟩,⟨(R Z2968 u60 60),Z6874,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z556,(R (R Z4684 u60 60) u124 124),(R Z7736 u98 98),Z556⟩,⟨(R u93 Z1484 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2424 109),Z6426,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3264,Z7028,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4891 u60 60) u124 124),Z7822,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R (R Z5799 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2588 49),(R Z6606 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3566,Z7245,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R Z7271 u104 104),(R u65 Z25 65)⟩,⟨Z934,(R (R Z5078 u78 78) u84 84),Z934,Z934⟩,⟨Z1824,(R (R Z5872 u60 60) u124 124),Z1824,Z1824⟩,⟨(R Z2653 u60 60),Z6652,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4034,Z7490,(R u65 Z226 65)⟩,⟨Z1186,(R (R Z5219 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2050,Z6098,Z2050,Z2050⟩,⟨(R u103 Z2833 103),(R Z6810 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4318,Z7601,(R u24 (R u16 Z370 16) 24)⟩,⟨Z1359,(R Z5364 u84 84),Z1359,Z1359⟩,⟨(R (R Z2292 u76 76) u124 124),Z6272,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3025,(R Z6924 u104 104),Z3025,Z3025⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z4768 u84 84),(R Z7758 u98 98),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1508 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),Z6512,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3313 u124 124),(R Z7120 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,Z7311,(R u1 Z42 1)⟩,⟨Z992,(R Z5108 u78 78),Z992,Z992⟩,⟨Z1853,(R Z5992 u98 98),Z1853,Z1853⟩,⟨Z2734,Z6692,Z2734,Z2734⟩⟩,⟨⟨Z276,(R Z4156 u78 78),Z7517,Z276⟩,⟨(R u24 Z1207 24),(R (R Z5265 u60 60) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2151,Z6144,Z2151,Z2151⟩,⟨(R u24 Z2855 24),(R Z6842 u98 98),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u65 Z452 65),Z4406,(R Z7691 u98 98),(R u65 Z452 65)⟩,⟨Z1395,(R Z5386 u84 84),Z1395,Z1395⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3169,(R Z6984 u104 104),Z3169,Z3169⟩⟩,⟨⟨Z696,Z4804,Z7785,Z696⟩,⟨(R u93 Z1592 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),(R Z6550 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,Z7177,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3850,Z7346,(R u1 Z99 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1930,Z6024,Z1930,Z1930⟩,⟨Z2771,(R Z6754 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R Z325 u39 39),Z4202,Z7537,(R Z325 u39 39)⟩,⟨(R u24 Z1226 24),(R (R Z5311 u60 60) u124 124),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2197,Z6192,Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R Z6860 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4576,(R Z7711 u104 104),Z512⟩,⟨(R u12 Z1421 12),Z5420,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2383 45),Z6398,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3229,Z7008,Z3229,Z3229⟩⟩,⟨⟨(R u16 Z785 16),Z4858,(R Z7806 u104 104),(R u16 Z785 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5758 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6582,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3491,Z7210,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R Z7370 u104 104),Z141⟩,⟨Z1131,(R Z5194 u84 84),Z1131,Z1131⟩,⟨(R u103 Z2021 103),(R Z6064 u98 98),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,Z6774,Z2787,Z2787⟩⟩,⟨⟨Z353,(R Z4256 u84 84),Z7554,Z353⟩,⟨Z1333,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1333,Z1333⟩,⟨Z2236,Z6224,Z2236,Z2236⟩,⟨Z2979,Z6880,Z2979,Z2979⟩⟩,⟨⟨(R Z560 u76 76),Z4704,(R (R Z7741 u98 98) u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),Z5532,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u16 Z2455 16),Z6434,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3273,Z7037,Z3273,Z3273⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4898 u60 60) u124 124),Z7835,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z5808 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6614 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,(R Z7250 u98 98),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7257 u104 104),(R u1 Z4 1)⟩,⟨Z905,(R Z5058 u78 78),Z7842,Z905⟩,⟨(R u103 Z1798 103),Z5839,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),(R Z6624 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z174,Z3984,(R Z7376 u104 104),Z174⟩,⟨(R Z1142 u88 88),(R Z5202 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6074,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2812 u39 39),Z6795,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4280 u84 84),(R Z7580 u104 104),(R u24 Z359 24)⟩,⟨Z1345,(R Z5342 u84 84),Z1345,Z1345⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨(R Z2994 u124 124),Z6908,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4722 u60 60) u124 124),(R (R Z7746 u98 98) u104 104),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1493 93),Z5547,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2484 u80 80),Z6444,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3293,Z7082,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7279,(R u65 Z30 65)⟩,⟨Z960,(R (R Z5086 u78 78) u84 84),Z960,Z960⟩,⟨Z1829,Z5958,Z1829,Z1829⟩,⟨(R (R Z2676 u84 84) u124 124),Z6662,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z4044,Z7495,Z247⟩,⟨Z1193,Z5238,Z1193,Z1193⟩,⟨(R Z2055 u39 39),Z6116,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u24 Z2844 24),(R Z6829 u98 98),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4352,(R Z7608 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1380,(R Z5371 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z6284,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),(R Z6949 u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z4786 u84 84),(R Z7768 u98 98),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1531 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R Z7131 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,Z7316,(R u65 Z63 65)⟩,⟨Z997,(R Z5120 u78 78),Z997,Z997⟩,⟨(R (R Z1867 u98 98) u104 104),Z6002,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2749,Z6712,Z2749,Z2749⟩⟩,⟨⟨Z292,(R Z4176 u78 78),(R Z7524 u98 98),Z292⟩,⟨(R u24 Z1212 24),Z5281,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2166,Z6154,Z2166,Z2166⟩,⟨(R u24 Z2860 24),(R Z6848 u104 104),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4458 u60 60) u124 124),(R Z7697 u104 104),(R u12 Z472 12)⟩,⟨Z1406,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2335 45),Z6376,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,Z6991,Z3195,Z3195⟩⟩,⟨⟨(R Z772 u80 80),Z4812,Z7795,(R Z772 u80 80)⟩,⟨Z1606,Z5724,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6560 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3384,Z7182,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R (R Z7354 u98 98) u104 104),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,Z6034,Z1943,Z1943⟩,⟨Z2776,Z6759,Z2776,Z2776⟩⟩,⟨⟨Z332,Z4220,(R Z7542 u104 104),Z332⟩,⟨(R u93 Z1286 93),(R Z5317 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,(R Z6202 u104 104),Z2212,Z2212⟩,⟨Z2942,Z6867,Z2942,Z2942⟩⟩,⟨⟨Z524,Z4604,Z7720,Z524⟩,⟨Z1440,(R (R Z5461 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2411 109),(R Z6412 u98 98),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3245,(R Z7013 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z791 16),Z4871,(R Z7811 u104 104),(R u16 Z791 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5780 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6592,Z2575,Z2575⟩,⟨Z3501,Z7222,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7264,(R u1 Z18 1)⟩,⟨Z926,(R Z5067 u78 78),Z7851,Z926⟩,⟨Z1815,(R (R Z5850 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6632,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3996,Z7383,(R Z190 u84 84)⟩,⟨Z1146,(R Z5207 u84 84),Z1146,Z1146⟩,⟨Z2042,Z6082,Z2042,Z2042⟩,⟨Z2820,Z6800,Z2820,Z2820⟩⟩,⟨⟨(R u24 Z363 24),(R Z4297 u84 84),(R Z7588 u98 98),(R u24 Z363 24)⟩,⟨Z1350,(R Z5352 u84 84),Z1350,Z1350⟩,⟨(R u12 Z2251 12),(R Z6256 u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2998 u124 124),Z6914,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4754 u78 78),(R Z7750 u98 98),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1497 93),Z5557,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6498,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3300,(R Z7087 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7285,Z35⟩,⟨(R Z983 u84 84),(R Z5097 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1833,Z5974,Z1833,Z1833⟩,⟨(R (R Z2680 u84 84) u124 124),Z6674,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z262,(R (R Z4128 u78 78) u84 84),Z7499,Z262⟩,⟨(R Z1198 u88 88),Z5247,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6130 u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2848,Z6833,Z2848,Z2848⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4364,Z7618,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1388,(R Z5377 u84 84),Z1388,Z1388⟩,⟨(R u109 Z2319 109),Z6292,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6953,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4792 u84 84),(R Z7772 u104 104),(R u12 Z589 12)⟩,⟨(R u29 Z1569 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),(R Z6536 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R Z7148 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R Z7322 u98 98),(R u65 Z69 65)⟩,⟨(R u24 Z1001 24),(R Z5132 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1905 109),Z6010,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z6732,Z2757,Z2757⟩⟩,⟨⟨(R Z297 u78 78),(R Z4182 u78 78),(R Z7529 u98 98),(R Z297 u78 78)⟩,⟨(R u24 Z1216 24),Z5299,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2183 u98 98),Z6168,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2877,Z6853,Z2877,Z2877⟩⟩,⟨⟨Z505,Z4536,Z7702,Z505⟩,⟨Z1410,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2356 109),Z6384,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3206,(R Z6995 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4831,(R Z7799 u104 104),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5743,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u49 Z2528 49),(R Z6568 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,Z7187,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R Z7360 u98 98),(R u65 Z118 65)⟩,⟨Z1095,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1095,Z1095⟩,⟨(R (R Z1973 u98 98) u104 104),Z6046,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2780,Z6766,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4242 u60 60) u124 124),Z7546,(R u103 Z336 103)⟩,⟨Z1304,(R Z5325 u84 84),Z1304,Z1304⟩,⟨Z2221,Z6210,Z2221,Z2221⟩,⟨Z2963,Z6871,Z2963,Z2963⟩⟩,⟨⟨Z551,Z4616,(R (R Z7733 u98 98) u104 104),Z551⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5470 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2421 109),(R Z6420 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3260,Z7022,Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4875,(R Z7817 u104 104),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1734,(R (R Z5787 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2579 49),Z6600,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,Z7241,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7268 u104 104),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),(R (R Z5074 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1821,(R (R Z5861 u60 60) u124 124),Z1821,Z1821⟩,⟨(R Z2650 u60 60),Z6640,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z194,Z4016,Z7390,Z194⟩,⟨(R u24 Z1155 24),Z5213,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2046,Z6092,Z2046,Z2046⟩,⟨Z2828,Z6807,Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R Z4306 u84 84),(R Z7596 u98 98),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1356,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1356,Z1356⟩,⟨Z2273,Z6266,Z2273,Z2273⟩,⟨Z3018,Z6921,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z574 12),(R Z4763 u78 78),(R Z7755 u98 98),(R u12 Z574 12)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6506,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3310,Z7091,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z7307,(R u1 Z39 1)⟩,⟨Z988,(R Z5102 u78 78),Z988,Z988⟩,⟨Z1837,Z5986,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6684,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,(R Z4138 u78 78),(R Z7514 u104 104),Z270⟩,⟨(R u24 Z1204 24),(R (R Z5255 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2133,(R Z6138 u104 104),Z2133,Z2133⟩,⟨Z2852,(R Z6839 u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z441 65),Z4386,(R Z7688 u98 98),(R u65 Z441 65)⟩,⟨Z1392,(R Z5381 u84 84),Z1392,Z1392⟩,⟨(R u109 Z2323 109),Z6360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6965,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4796 u60 60) u84 84) u124 124),Z7776,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),(R Z6544 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,Z7164,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,Z7331,(R u1 Z90 1)⟩,⟨Z1005,(R Z5141 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1917 109),Z6018,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,Z6748,Z2764,Z2764⟩⟩,⟨⟨Z321,Z4194,Z7533,Z321⟩,⟨(R u24 Z1221 24),(R (R Z5307 u60 60) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2187 u98 98),Z6182,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6857 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z509 u76 76),Z4553,(R Z7707 u104 104),(R Z509 u76 76)⟩,⟨Z1414,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2361 109),Z6392,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,(R Z7001 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4852,(R Z7803 u104 104),(R u16 (R u12 Z782 12) 16)⟩,⟨(R Z1654 u88 88),(R (R Z5751 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),Z6576,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,(R Z7207 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,Z7365,(R u65 Z128 65)⟩,⟨Z1114,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1114,Z1114⟩,⟨(R u103 Z2015 103),Z6058,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2784,(R Z6771 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u103 Z345 103),Z4248,Z7551,(R u103 Z345 103)⟩,⟨Z1323,(R Z5331 u84 84),Z1323,Z1323⟩,⟨Z2225,Z6218,Z2225,Z2225⟩,⟨(R Z2969 u60 60),Z6875,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z557,(R (R Z4698 u60 60) u124 124),(R Z7738 u98 98),Z557⟩,⟨(R u93 Z1485 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z6428,Z2435,Z2435⟩,⟨Z3266,Z7029,Z3266,Z3266⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4893,Z7825,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z6608 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3572,Z7246,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,Z7272,(R u65 Z26 65)⟩,⟨Z936,(R (R Z5079 u78 78) u84 84),Z936,Z936⟩,⟨Z1825,Z5879,Z1825,Z1825⟩,⟨(R Z2654 u60 60),Z6654,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4036,(R Z7491 u98 98),(R u65 Z227 65)⟩,⟨Z1187,Z5224,Z1187,Z1187⟩,⟨(R Z2051 u39 39),Z6100,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2835,Z6812,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z371 16),Z4326,Z7604,(R u16 Z371 16)⟩,⟨Z1360,(R Z5366 u84 84),Z1360,Z1360⟩,⟨(R (R Z2293 u76 76) u124 124),Z6274,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3044,Z6930,Z3044,Z3044⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4770,(R Z7760 u98 98),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1510 29),Z5618,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2499 49),Z6514,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3314,Z7123,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R Z7312 u104 104),(R u1 Z43 1)⟩,⟨Z993,(R Z5111 u78 78),Z993,Z993⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨Z2736,Z6694,Z2736,Z2736⟩⟩,⟨⟨Z277,(R Z4164 u78 78),Z7519,Z277⟩,⟨(R u24 Z1208 24),Z5271,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2152,Z6146,Z2152,Z2152⟩,⟨(R u24 Z2856 24),(R Z6843 u98 98),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z455,(R (R Z4410 u60 60) u124 124),(R Z7692 u98 98),Z455⟩,⟨Z1396,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2328 109),Z6368,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3176,Z6986,Z3176,Z3176⟩⟩,⟨⟨Z724,Z4808,Z7786,Z724⟩,⟨(R u93 Z1593 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R Z6552 u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3372,(R Z7178 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,Z7347,(R u1 Z100 1)⟩,⟨Z1009,(R Z5148 u78 78),Z1009,Z1009⟩,⟨Z1936,Z6026,Z1936,Z1936⟩,⟨Z2772,Z6755,Z2772,Z2772⟩⟩,⟨⟨Z328,Z4210,Z7538,Z328⟩,⟨(R u24 Z1227 24),(R Z5313 u84 84),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2198,(R Z6194 u98 98),Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R Z6861 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4578 u60 60) u124 124),Z7712,(R u12 Z516 12)⟩,⟨(R u12 Z1425 12),Z5422,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2394 45),Z6400,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3234,(R Z7009 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z787 16),Z4864,(R Z7807 u104 104),(R u16 Z787 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5760,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6584,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,Z7212,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3883,(R Z7371 u104 104),(R u12 Z158 12)⟩,⟨Z1138,(R Z5196 u84 84),Z1138,Z1138⟩,⟨(R u103 Z2022 103),Z6066,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2796,Z6776,Z2796,Z2796⟩⟩,⟨⟨Z354,(R Z4273 u84 84),Z7555,Z354⟩,⟨Z1335,(R Z5338 u84 84),Z1335,Z1335⟩,⟨Z2237,Z6230,Z2237,Z2237⟩,⟨Z2982,(R Z6893 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4709 u60 60) u124 124),(R (R Z7742 u98 98) u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z5538,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,Z6436,Z2467,Z2467⟩,⟨Z3274,(R Z7045 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4899,Z7836,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z5811 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R Z6616 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R Z7251 u98 98),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,Z7259,(R u1 Z6 1)⟩,⟨Z906,(R Z5059 u78 78),Z7843,Z906⟩,⟨Z1799,(R (R Z5840 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z6626 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z180,(R Z3988 u84 84),Z7377,Z180⟩,⟨(R Z1143 u88 88),(R Z5203 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6076,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2816 103),(R Z6796 u98 98),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z360,(R Z4288 u84 84),Z7582,Z360⟩,⟨Z1347,(R Z5345 u84 84),Z1347,Z1347⟩,⟨Z2242,Z6244,Z2242,Z2242⟩,⟨(R Z2995 u124 124),(R Z6909 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4724 u60 60) u124 124),(R (R Z7747 u98 98) u104 104),(R u12 Z567 12)⟩,⟨(R u93 Z1494 93),Z5552,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6448,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3294,Z7084,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,Z7280,(R u65 Z31 65)⟩,⟨Z962,(R (R Z5087 u78 78) u84 84),Z962,Z962⟩,⟨Z1830,Z5960,Z1830,Z1830⟩,⟨(R Z2677 u84 84),Z6664,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z255,(R Z4122 u78 78),Z7496,Z255⟩,⟨(R Z1195 u88 88),Z5240,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2056,Z6118,Z2056,Z2056⟩,⟨Z2845,Z6830,Z2845,Z2845⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4356,(R Z7611 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,(R Z5373 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6286,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z6950,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R Z4788 u84 84),(R Z7769 u104 104),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1533 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6530,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z7144,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,Z7318,(R u65 Z64 65)⟩,⟨Z998,(R Z5122 u78 78),Z998,Z998⟩,⟨(R Z1869 u104 104),Z6004,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2750,Z6713,Z2750,Z2750⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z7525 u98 98),(R Z294 u78 78)⟩,⟨(R u24 Z1213 24),(R (R Z5282 u60 60) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2174,Z6156,Z2174,Z2174⟩,⟨Z2867,Z6849,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z475 12),Z4462,Z7698,(R u12 Z475 12)⟩,⟨Z1407,(R Z5401 u84 84),Z1407,Z1407⟩,⟨(R u45 Z2337 45),Z6378,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3198,(R Z6992 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z773 u80 80),Z4815,Z7796,(R Z773 u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z5735 u60 60) u124 124),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u49 Z2525 49),(R Z6562 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,Z7183,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R Z7355 u98 98),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z5163 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,Z6036,Z1960,Z1960⟩,⟨Z2777,Z6761,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z333 103),Z4234,(R Z7543 u104 104),(R u103 Z333 103)⟩,⟨(R u93 Z1287 93),(R Z5318 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,(R Z6204 u104 104),Z2217,Z2217⟩,⟨Z2946,Z6868,Z2946,Z2946⟩⟩,⟨⟨Z528,Z4608,Z7721,Z528⟩,⟨(R (R Z1462 u76 76) u124 124),Z5464,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2412 109),Z6414,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3255,(R Z7015 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u16 Z792 16),Z4872,(R Z7813 u104 104),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5783 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6594,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3505,Z7224,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7265 u104 104),(R u65 Z19 65)⟩,⟨Z927,(R Z5069 u78 78),Z927,Z927⟩,⟨Z1818,(R (R Z5854 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2628,Z6634,Z2628,Z2628⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4000,Z7384,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1147 u88 88),Z5208,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2043,Z6084,Z2043,Z2043⟩,⟨(R u103 Z2821 103),Z6801,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4298 u84 84),(R (R Z7589 u98 98) u104 104),(R u16 Z364 16)⟩,⟨Z1353,(R Z5353 u84 84),Z1353,Z1353⟩,⟨(R u12 Z2257 12),Z6258,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2999,Z6916,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z4755 u78 78),(R Z7751 u98 98),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1498 93),Z5571,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),Z6500,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3304,Z7088,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z7286,(R u1 Z36 1)⟩,⟨(R Z984 u84 84),(R Z5098 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1834,Z5976,Z1834,Z1834⟩,⟨Z2681,Z6676,Z2681,Z2681⟩⟩,⟨⟨Z263,(R Z4130 u78 78),Z7500,Z263⟩,⟨(R Z1199 u88 88),Z5248,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6132 u98 98),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2849 24),Z6834,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u1 Z408 1),Z4366,Z7620,(R u1 Z408 1)⟩,⟨Z1389,(R Z5378 u84 84),Z1389,Z1389⟩,⟨(R u109 Z2320 109),Z6350,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6954,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z618,(R Z4793 u84 84),(R Z7773 u104 104),Z618⟩,⟨(R u93 Z1580 93),Z5666,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R (R Z6538 u98 98) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z7151 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3823,Z7323,(R Z87 u98 98)⟩,⟨(R u24 Z1002 24),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1906 109),Z6012,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2760,(R Z6740 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R Z298 u78 78),(R Z4184 u78 78),(R Z7530 u98 98),(R Z298 u78 78)⟩,⟨(R u24 Z1217 24),(R (R Z5300 u60 60) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2184 u98 98),Z6170,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6854,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4542 u60 60) u124 124),Z7704,(R (R Z506 u76 76) u78 78)⟩,⟨Z1411,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2357 109),Z6386,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3207,(R Z6996 u98 98),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4835 u60 60) u124 124),(R Z7800 u104 104),(R u16 Z779 16)⟩,⟨Z1639,(R (R Z5744 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u49 Z2529 49),(R Z6570 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,Z7202,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R Z7361 u98 98),(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1974 u104 104),Z6048,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,Z6768,Z2781,Z2781⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4243 u60 60) u124 124),Z7547,(R u103 Z341 103)⟩,⟨Z1307,(R Z5328 u84 84),Z1307,Z1307⟩,⟨Z2222,Z6212,Z2222,Z2222⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨Z554,(R (R Z4662 u60 60) u124 124),(R Z7734 u98 98),Z554⟩,⟨(R u29 Z1473 29),Z5477,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6422,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3261,Z7025,Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z4886 u60 60) u124 124),Z7818,(R u16 (R u12 Z796 12) 16)⟩,⟨Z1735,Z5797,Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z6602 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3547,Z7242,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7269 u104 104),(R u65 Z23 65)⟩,⟨(R Z932 u84 84),(R (R Z5075 u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1822,(R (R Z5869 u60 60) u124 124),Z1822,Z1822⟩,⟨Z2651,Z6644,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z4024,Z7391,(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),Z5217,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2047,Z6094,Z2047,Z2047⟩,⟨(R u103 Z2829 103),(R Z6808 u98 98),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4308 u84 84),(R Z7597 u104 104),(R u16 Z368 16)⟩,⟨Z1357,(R Z5361 u84 84),Z1357,Z1357⟩,⟨Z2279,Z6268,Z2279,Z2279⟩,⟨(R Z3021 u60 60),(R Z6922 u98 98),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z7756 u98 98),(R u12 Z575 12)⟩,⟨(R u29 Z1506 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z6508,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3311 u124 124),Z7093,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,Z7309,(R u1 Z40 1)⟩,⟨(R u24 Z990 24),(R Z5104 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1838,Z5988,Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z6688,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z271,(R Z4146 u78 78),Z7515,Z271⟩,⟨(R u24 Z1205 24),Z5262,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2136,(R Z6140 u104 104),Z2136,Z2136⟩,⟨(R u24 Z2853 24),(R (R Z6840 u98 98) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z446 65),Z4396,(R (R Z7689 u98 98) u104 104),(R u65 Z446 65)⟩,⟨Z1393,(R Z5383 u84 84),Z1393,Z1393⟩,⟨(R u109 Z2324 109),(R Z6362 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6970,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4799,Z7782,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5694,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R Z6546 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3353,Z7165,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R Z7343 u98 98),(R u1 Z91 1)⟩,⟨(R u24 Z1006 24),(R Z5142 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨Z2768,Z6750,Z2768,Z2768⟩⟩,⟨⟨(R Z322 u39 39),Z4196,Z7534,(R Z322 u39 39)⟩,⟨(R u24 Z1222 24),Z5308,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R Z2188 u98 98),Z6184,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2893,(R Z6858 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z510 u78 78),Z4554,(R Z7709 u104 104),(R Z510 u78 78)⟩,⟨(R u12 Z1416 12),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2363 109),Z6394,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3216,Z7003,Z3216,Z3216⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4855,(R Z7804 u104 104),(R u16 (R u12 Z783 12) 16)⟩,⟨(R Z1655 u80 80),Z5754,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),Z6578,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,Z7208,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,Z7368,(R u65 Z129 65)⟩,⟨Z1127,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1127,Z1127⟩,⟨(R u103 Z2016 103),Z6060,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2785,Z6772,Z2785,Z2785⟩⟩,⟨⟨(R u103 Z346 103),(R Z4253 u84 84),Z7552,(R u103 Z346 103)⟩,⟨Z1327,(R Z5333 u84 84),Z1327,Z1327⟩,⟨Z2230,Z6220,Z2230,Z2230⟩,⟨(R Z2970 u60 60),Z6876,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z558,(R (R Z4700 u60 60) u124 124),(R Z7739 u98 98),Z558⟩,⟨(R u93 Z1486 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2452,Z6430,Z2452,Z2452⟩,⟨Z3267,Z7030,Z3267,Z3267⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4894,Z7833,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1786 u39 39),Z5801,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6610 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3575,(R Z7248 u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,Z7273,(R u65 Z27 65)⟩,⟨Z957,(R (R Z5081 u78 78) u84 84),Z957,Z957⟩,⟨Z1826,(R Z5922 u104 104),Z1826,Z1826⟩,⟨Z2660,Z6656,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4038 u60 60) u124 124),Z7492,(R u65 Z232 65)⟩,⟨Z1190,Z5231,Z1190,Z1190⟩,⟨(R Z2052 u39 39),Z6102,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2840,Z6813,Z2840,Z2840⟩⟩,⟨⟨(R u24 Z372 24),Z4334,(R Z7605 u104 104),(R u24 Z372 24)⟩,⟨Z1368,(R Z5368 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2312 45),Z6276,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z6931,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4781 u60 60) u124 124),(R Z7761 u98 98),(R u12 Z579 12)⟩,⟨(R u93 Z1527 93),Z5621,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2503 49),Z6516,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R Z3315 u124 124),Z7125,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7313,(R u1 Z44 1)⟩,⟨(R u24 Z994 24),(R (R (R Z5112 u60 60) u78 78) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1864,Z5996,Z1864,Z1864⟩,⟨Z2742,Z6696,Z2742,Z2742⟩⟩,⟨⟨Z285,(R Z4170 u78 78),Z7520,Z285⟩,⟨(R u24 Z1209 24),(R (R Z5274 u60 60) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2156,Z6148,Z2156,Z2156⟩,⟨Z2857,(R Z6845 u98 98),Z2857,Z2857⟩⟩,⟨⟨Z459,Z4434,(R Z7694 u98 98),Z459⟩,⟨Z1400,(R Z5388 u84 84),Z1400,Z1400⟩,⟨Z2329,(R Z6370 u104 104),Z2329,Z2329⟩,⟨Z3181,Z6987,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z729 16),Z4809,Z7788,(R u16 Z729 16)⟩,⟨(R u93 Z1594 93),Z5718,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R Z6554 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3373,Z7179,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3855,Z7348,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z6028,Z1937,Z1937⟩,⟨Z2773,(R Z6756 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z329,Z4212,(R Z7539 u104 104),Z329⟩,⟨Z1254,(R Z5314 u84 84),Z1254,Z1254⟩,⟨Z2199,(R Z6196 u98 98),Z2199,Z2199⟩,⟨(R u113 Z2928 113),(R Z6862 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4580 u60 60) u124 124),Z7715,(R u12 Z518 12)⟩,⟨(R u12 Z1427 12),Z5427,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2398 45),Z6406,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3235,(R Z7010 u104 104),Z3235,Z3235⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R (R Z4865 u60 60) u124 124),(R Z7808 u104 104),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5768,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6586,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3496,Z7216,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3885,(R Z7372 u104 104),(R u12 Z159 12)⟩,⟨Z1139,(R Z5197 u84 84),Z1139,Z1139⟩,⟨(R u103 Z2023 103),Z6068,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2808 u39 39),Z6777,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4274 u84 84),Z7556,(R u24 Z356 24)⟩,⟨Z1336,(R Z5339 u84 84),Z1336,Z1336⟩,⟨Z2238,Z6232,Z2238,Z2238⟩,⟨Z2990,Z6901,Z2990,Z2990⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4710 u60 60) u124 124),(R (R Z7743 u98 98) u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,Z6438,Z2473,Z2473⟩,⟨Z3278,Z7050,Z3278,Z3278⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4901 u60 60) u124 124),Z7838,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),Z5812,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),(R Z6618 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R Z7252 u98 98),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,Z7260,(R u1 Z8 1)⟩,⟨Z907,(R Z5060 u78 78),Z7844,Z907⟩,⟨(R u103 Z1808 103),(R (R Z5844 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R Z6628 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3992,Z7378,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1144 u88 88),(R Z5204 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6078,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2817,Z6797,Z2817,Z2817⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R Z4292 u84 84),Z7583,(R u24 (R u16 Z361 16) 24)⟩,⟨Z1348,(R Z5348 u84 84),Z1348,Z1348⟩,⟨(R u12 Z2246 12),Z6252,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2996 u124 124),Z6911,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4726 u60 60) u124 124),(R Z7748 u98 98),(R u12 Z568 12)⟩,⟨(R u93 Z1495 93),Z5553,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6494 u98 98),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3298,(R Z7085 u98 98),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7282,(R u65 Z32 65)⟩,⟨Z979,(R Z5088 u78 78),Z979,Z979⟩,⟨Z1831,Z5962,Z1831,Z1831⟩,⟨(R (R Z2678 u84 84) u124 124),Z6668,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z256,(R Z4124 u78 78),Z7497,Z256⟩,⟨(R Z1196 u88 88),Z5242,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z6120,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,(R Z6831 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4358 u60 60) u124 124),Z7612,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1384,(R Z5375 u84 84),Z1384,Z1384⟩,⟨(R u109 Z2317 109),Z6288,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,(R Z6951 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z4789 u84 84),(R Z7770 u104 104),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1535 93),Z5654,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z6532,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,(R Z7145 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,Z7319,(R u65 Z66 65)⟩,⟨Z999,(R (R (R Z5124 u60 60) u78 78) u124 124),Z999,Z999⟩,⟨(R (R Z1870 u98 98) u104 104),Z6006,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2754,(R Z6723 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z7526 u98 98),(R Z295 u78 78)⟩,⟨(R u24 Z1214 24),Z5283,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2175,Z6160,Z2175,Z2175⟩,⟨Z2868,Z6850,Z2868,Z2868⟩⟩,⟨⟨Z478,(R (R Z4504 u60 60) u124 124),Z7699,Z478⟩,⟨Z1408,(R Z5402 u84 84),Z1408,Z1408⟩,⟨(R u45 Z2338 45),Z6380,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3199,(R (R Z6993 u98 98) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z774 u80 80),Z4822,(R Z7797 u104 104),(R Z774 u80 80)⟩,⟨(R u24 Z1624 24),(R (R Z5740 u60 60) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2526 49),(R Z6564 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3388,Z7185,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R Z7356 u98 98),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),(R Z5174 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1971 u98 98) u104 104),Z6038,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2778,Z6762,Z2778,Z2778⟩⟩,⟨⟨Z334,Z4236,(R Z7544 u104 104),Z334⟩,⟨(R u93 Z1292 93),(R Z5320 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,Z6206,Z2219,Z2219⟩,⟨Z2952,Z6869,Z2952,Z2952⟩⟩,⟨⟨Z531,(R (R Z4609 u60 60) u124 124),Z7722,Z531⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5466,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6416,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3258,Z7016,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4873 u60 60) u124 124),(R Z7814 u104 104),(R u16 Z793 16)⟩,⟨Z1723,Z5784,Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3506,(R Z7238 u98 98),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z7266 u104 104),(R u65 Z20 65)⟩,⟨Z928,(R (R (R Z5070 u60 60) u78 78) u124 124),Z928,Z928⟩,⟨Z1819,(R (R Z5857 u60 60) u124 124),Z1819,Z1819⟩,⟨Z2647,Z6636,Z2647,Z2647⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4006,Z7387,(R (R Z192 u76 76) u84 84)⟩,⟨Z1148,Z5209,Z1148,Z1148⟩,⟨Z2044,Z6086,Z2044,Z2044⟩,⟨Z2822,Z6803,Z2822,Z2822⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z7590 u98 98),(R u24 Z365 24)⟩,⟨Z1354,(R Z5357 u84 84),Z1354,Z1354⟩,⟨Z2269,(R Z6262 u104 104),Z2269,Z2269⟩,⟨Z3012,Z6918,Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z4758 u78 78),(R Z7753 u98 98),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1499 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),(R Z6502 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3305,Z7089,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z7290,(R u1 Z37 1)⟩,⟨(R Z985 u84 84),(R (R (R Z5099 u60 60) u78 78) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1835,Z5978,Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6680,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R Z4132 u78 78),(R Z7512 u98 98),Z267⟩,⟨(R u24 Z1202 24),Z5249,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2122 109),Z6134,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2850 24),Z6836,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4378,Z7622,(R u65 Z434 65)⟩,⟨Z1390,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2321 109),Z6352,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6956,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4794 u84 84),(R Z7774 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R (R Z6540 u98 98) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,Z7152,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R Z7324 u104 104),Z88⟩,⟨Z1003,(R Z5138 u78 78),Z1003,Z1003⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6014,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2762,Z6743,Z2762,Z2762⟩⟩,⟨⟨(R Z299 u78 78),(R Z4190 u84 84),(R Z7531 u104 104),(R Z299 u78 78)⟩,⟨(R u24 Z1218 24),Z5301,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2185,Z6178,Z2185,Z2185⟩,⟨(R (R Z2890 u88 88) u104 104),Z6855,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4543 u60 60) u124 124),(R Z7705 u104 104),(R (R Z507 u76 76) u78 78)⟩,⟨Z1412,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z6388,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3208,(R Z6998 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4846 u60 60) u124 124),(R Z7801 u104 104),(R u16 Z780 16)⟩,⟨Z1645,(R (R Z5747 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2530 49),(R Z6572 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,Z7204,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R Z7362 u104 104),(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1975 u98 98),Z6050,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2782,(R Z6769 u98 98),Z2782,Z2782⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4244 u60 60) u124 124),Z7549,(R u103 Z342 103)⟩,⟨Z1321,(R Z5329 u84 84),Z1321,Z1321⟩,⟨Z2223,Z6214,Z2223,Z2223⟩,⟨(R Z2967 u60 60),Z6873,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z555,Z4668,(R Z7735 u98 98),Z555⟩,⟨(R u29 Z1483 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6424,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3263,Z7026,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z797 16),Z4890,Z7820,(R u16 Z797 16)⟩,⟨Z1736,Z5798,Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z6604 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3550,Z7243,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7270 u104 104),(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R (R Z5077 u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1823,(R (R Z5870 u60 60) u124 124),Z1823,Z1823⟩,⟨(R Z2652 u60 60),Z6650,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4028,Z7394,(R u65 Z221 65)⟩,⟨Z1167,Z5218,Z1167,Z1167⟩,⟨Z2049,Z6096,Z2049,Z2049⟩,⟨(R u103 Z2832 103),Z6809,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 Z369 24),Z4314,Z7599,(R u24 Z369 24)⟩,⟨Z1358,(R Z5363 u84 84),Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u124 124),Z6270,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3023 u60 60),Z6923,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4767 u78 78),(R Z7757 u98 98),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1507 29),Z5608,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z6510,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3312 u124 124),(R Z7099 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R Z7310 u98 98),(R u1 Z41 1)⟩,⟨Z991,(R Z5105 u78 78),Z991,Z991⟩,⟨Z1852,(R Z5990 u98 98),Z1852,Z1852⟩,⟨Z2731,Z6690,Z2731,Z2731⟩⟩,⟨⟨Z273,(R Z4148 u78 78),Z7516,Z273⟩,⟨(R u24 Z1206 24),Z5264,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2150,Z6142,Z2150,Z2150⟩,⟨Z2854,(R Z6841 u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z447 65),Z4402,(R Z7690 u98 98),(R u65 Z447 65)⟩,⟨Z1394,(R Z5385 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2325 109),(R Z6364 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z6982 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z682 16),Z4802,Z7784,(R u16 Z682 16)⟩,⟨(R u93 Z1591 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R Z6548 u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,Z7174,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,(R Z7345 u104 104),(R u1 Z92 1)⟩,⟨(R u24 Z1007 24),(R Z5144 u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1925,Z6022,Z1925,Z1925⟩,⟨Z2769,Z6753,Z2769,Z2769⟩⟩,⟨⟨(R Z323 u39 39),Z4198,Z7535,(R Z323 u39 39)⟩,⟨(R u24 Z1224 24),(R (R Z5310 u60 60) u124 124),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨(R u49 Z2895 49),(R Z6859 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4556,(R Z7710 u104 104),(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1419 12),(R Z5417 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2381 u78 78),Z6396,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3228,Z7004,Z3228,Z3228⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z4856 u60 60) u124 124),(R Z7805 u104 104),(R u16 (R u12 Z784 12) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5757,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,Z7209,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z7369,(R u65 Z130 65)⟩,⟨Z1128,(R Z5193 u84 84),Z1128,Z1128⟩,⟨(R u103 Z2019 103),(R Z6062 u98 98),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,Z6773,Z2786,Z2786⟩⟩,⟨⟨Z347,(R Z4254 u84 84),Z7553,Z347⟩,⟨Z1330,(R Z5334 u84 84),Z1330,Z1330⟩,⟨Z2235,Z6222,Z2235,Z2235⟩,⟨(R Z2972 u60 60),Z6877,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4702,(R Z7740 u98 98),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u16 Z2453 16),Z6432,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3268,Z7033,Z3268,Z3268⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4895 u60 60) u124 124),Z7834,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1787 u39 39),(R (R Z5804 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6612 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3585,(R (R Z7249 u98 98) u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,Z7275,(R u65 Z28 65)⟩,⟨Z958,(R (R Z5083 u78 78) u84 84),Z958,Z958⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨Z2666,Z6658,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4039 u60 60) u124 124),(R Z7493 u104 104),(R u65 Z233 65)⟩,⟨Z1191,(R (R Z5232 u60 60) u124 124),Z1191,Z1191⟩,⟨(R Z2053 u39 39),Z6106,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2841,Z6815,Z2841,Z2841⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4336,(R Z7606 u104 104),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1369,(R Z5369 u84 84),Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z6278,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z6946,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4784 u84 84),(R Z7762 u98 98),(R u12 Z580 12)⟩,⟨(R u93 Z1528 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6518,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u124 124),Z7126,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,Z7314,(R u1 Z45 1)⟩,⟨(R u24 Z995 24),(R Z5116 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5998 u104 104),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2743,Z6700,Z2743,Z2743⟩⟩,⟨⟨Z286,(R Z4172 u78 78),(R Z7522 u98 98),Z286⟩,⟨(R u24 Z1210 24),Z5279,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2159,Z6150,Z2159,Z2159⟩,⟨(R u24 Z2858 24),(R Z6846 u98 98),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z466,Z4450,(R Z7695 u98 98),Z466⟩,⟨Z1403,(R Z5389 u84 84),Z1403,Z1403⟩,⟨(R u45 Z2330 45),(R Z6372 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3182,Z6989,Z3182,Z3182⟩⟩,⟨⟨Z767,(R (R Z4810 u60 60) u124 124),Z7789,Z767⟩,⟨(R u93 Z1595 93),Z5719,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,(R Z6556 u98 98),Z2522,Z2522⟩,⟨Z3375,(R Z7180 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3856,Z7351,(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z5158 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6030,Z1940,Z1940⟩,⟨Z2774,Z6757,Z2774,Z2774⟩⟩,⟨⟨(R u103 Z330 103),Z4213,(R Z7540 u104 104),(R u103 Z330 103)⟩,⟨(R u29 Z1255 29),(R Z5315 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z6198,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6863,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4584,Z7716,(R u12 Z519 12)⟩,⟨(R u12 Z1430 12),Z5432,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2409 109),Z6408,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3237,(R Z7011 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4869,(R Z7809 u104 104),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5771 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,(R Z7217 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3978 u78 78),(R Z7373 u104 104),(R u12 Z161 12)⟩,⟨Z1140,(R Z5198 u84 84),Z1140,Z1140⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6070 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2809,Z6778,Z2809,Z2809⟩⟩,⟨⟨Z357,(R Z4276 u84 84),Z7559,Z357⟩,⟨Z1343,(R Z5340 u84 84),Z1343,Z1343⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨Z2991,Z6903,Z2991,Z2991⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4712 u60 60) u124 124),(R (R Z7744 u98 98) u104 104),(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),Z5542,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u104 104),Z6440,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3279,Z7054,Z3279,Z3279⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4902 u60 60) u124 124),Z7839,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1796 103),(R (R Z5814 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R Z6620 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,(R Z7254 u98 98),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36655 ok36655)
