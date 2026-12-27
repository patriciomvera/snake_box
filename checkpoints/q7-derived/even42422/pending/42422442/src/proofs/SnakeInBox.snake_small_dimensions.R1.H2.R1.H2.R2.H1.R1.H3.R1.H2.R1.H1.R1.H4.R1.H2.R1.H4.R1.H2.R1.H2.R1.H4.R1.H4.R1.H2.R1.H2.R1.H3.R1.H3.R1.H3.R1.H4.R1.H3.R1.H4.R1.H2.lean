import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s40363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 1098959680724205588) (lf 57349)) (node (lf 11142328850567662002214) (lf 9298023790048298139676) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1044949476249747592) (lf 1130484879725854732) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071986469257216176) (lf 7231862342004387381256) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1138699) (lf 954852741669879836) (lf 936849888569131044) (lf 1138699)) (node (lf 9002857885867424759956) (lf 9150548925446248644652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 138002669142036) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 738668413609869324) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429642899) (lf 1144013272338382900) (lf 9003056034351061729318) (lf 14429642899)) (node (lf 516139) (lf 8265042163909842763828) (lf 516139) (lf 516139)) (node (lf 193520556802136) (lf 1130504673351368752) (lf 193520556802136) (lf 193520556802136)) (node (lf 8523800687) (lf 891789697939456012) (lf 8523800687) (lf 8523800687))) (node (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 9002902928456405270596) (lf 8486322024707295297670)) (node (lf 4362575921) (lf 8265105225299742343240) (lf 4362575921) (lf 4362575921)) (node (lf 15638257831) (lf 138005085552756) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 1044936278150021176) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3244399) (lf 7231916392896497319958) (lf 1335435)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 66528306159669) (lf 9002758780282980319240) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 95118293049477) (lf 783720904101576748) (lf 114360215863332) (lf 95118293049477)) (node (lf 101717107957927) (lf 9297969756748374245422) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 138002669158422) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393817) (lf 8559955859918876213260) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1286299) (lf 900825489529700416) (lf 8560172052492199690288) (lf 1286299)) (node (lf 2056371) (lf 7379562420672666271798) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 1130537658700693552) (lf 1876163) (lf 1876163)) (node (lf 8389402689) (lf 9003056020057410568204) (lf 8389402689) (lf 8389402689))) (node (node (lf 7046733833) (lf 1144050655733727352) (lf 1044943972181147718) (lf 7046733833)) (node (lf 1613893) (lf 9298276022413756923988) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 1130534364192292972) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440955) (lf 134154378395764) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 9002902903167637831702) (lf 10000375941)) (node (lf 1466419) (lf 7084360466799689891884) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 96766553710640) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028021) (lf 8707691939896383438856) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 18254004236) (lf 1144008874291871788) (lf 7231916401692590342182) (lf 18254004236)) (node (lf 9076653869361651925142) (lf 9371810776238875213870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 882795697320525860) (lf 2056415) (lf 2056415)) (node (lf 8120901689) (lf 738667310608580620) (lf 8120901689) (lf 8120901689))) (node (node (lf 1581213) (lf 1135012667535679552) (lf 1107982273275953200) (lf 1581213)) (node (lf 12953559221) (lf 9298122883533751631926) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 1130534360702631992) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 747687707626749988) (lf 3408145) (lf 3408145))) (node (node (lf 26941055082509) (lf 9371720694350722990108) (lf 1099005860212703320) (lf 26941055082509)) (node (lf 127007083520135) (lf 698139315229851656) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726061) (lf 630578720528236552) (lf 15906726061) (lf 15906726061)) (node (lf 3162439) (lf 9002749779680795328532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 774708756574732316) (lf 747687704002871332) (lf 11208302727)) (node (lf 64324987297813) (lf 7822284272944942678060) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 129752775114860) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440148023) (lf 114358336815112) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295408787) (lf 1135014320159031342) (lf 9076626837863919976486) (lf 14295408787)) (node (lf 106115288719541) (lf 9298167915131978907694) (lf 106115288719541) (lf 106115288719541)) (node (lf 1024093) (lf 882796796832153638) (lf 1024093) (lf 1024093)) (node (lf 2089211) (lf 792710506137124876) (lf 2089211) (lf 2089211))) (node (node (lf 1026919682631049378) (lf 963886881576763476) (lf 1044949475108126776) (lf 1026919682631049378)) (node (lf 4228309039) (lf 9371900858127027437632) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 1130538759554515012) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 1071947980309643302) (lf 3490077) (lf 3490077))) (node (node (lf 103915460010125) (lf 9150395794262824747036) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259970569) (lf 114359612276744) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718383) (lf 1098956383531728904) (lf 17114718383) (lf 17114718383)) (node (lf 3424597) (lf 9002839851673342902292) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 7231862349700968775702) (lf 548883)) (node (lf 131403519221927) (lf 9150485866255372320796) (lf 131403519221927) (lf 131403519221927)) (node (lf 7315431437) (lf 1130494775330652172) (lf 7315431437) (lf 7315431437)) (node (lf 1990771) (lf 8560027915313891016712) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 1008895937198424092) (lf 9076626836764408348708) (lf 11476787339)) (node (lf 1499191) (lf 9298167914032467279916) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 1062934734143586324) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310323383) (lf 882783601685987340) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145171) (lf 954863187500105782) (lf 7231952435987167510576) (lf 118209782145171)) (node (lf 11585104751533025017898) (lf 9150539922645040398388) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843877) (lf 1130512369932877872) (lf 843877) (lf 843877)) (node (lf 1148555360443678910) (lf 9076689873965052117004) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7046750245) (lf 1117015863829921888) (lf 1098992671441977412) (lf 7046750245)) (node (lf 12953575601) (lf 9298167929425630068808) (lf 12953575601) (lf 12953575601)) (node (lf 16577781959) (lf 129752774836312) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 891820487888912452) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 7231952421693516349462) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 9372062967922403770396) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 1098963530625744908) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 7305703361494888349704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 94568470126730) (lf 864785697394393132) (lf 1098992669294493732) (lf 94568470126730)) (node (lf 105015777091735) (lf 7822239238048180518958) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601495457864) (lf 1130531059885998102) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121147449) (lf 6124994649384040972300) (lf 8121147449) (lf 8121147449))) (node (node (lf 1279055281468375052) (lf 954870336271843392) (lf 9076680886557006659632) (lf 1279055281468375052)) (node (lf 9224227824150015983770) (lf 9150449851752004452406) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 747678911533727764) (lf 3187075) (lf 3187075))) (node (node (lf 7046897673) (lf 1144052852273938499) (lf 8707908146763358076998) (lf 7046897673)) (node (lf 117111478853765) (lf 9298167937122211463254) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 1130538762238869612) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 130851414065240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 1071939182068957206) (lf 13221666949)) (node (lf 16308936883) (lf 8264952087519248678956) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 107762542559300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 8560172030501967134728) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422740499) (lf 864786796906020910) (lf 8560081975002093977638) (lf 3422740499)) (node (lf 1515577) (lf 9298059828740921819182) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 1044925283906158628) (lf 1728667) (lf 1728667)) (node (lf 136905775456441) (lf 6494001588452941152268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 303139) (lf 1144019866924638272) (lf 936856486981173304) (lf 303139)) (node (lf 12685058221) (lf 9298276005921082507318) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 1130512371275055172) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 891802895702868004) (lf 3195157) (lf 3195157))) (node (node (lf 90671650296583557193433100) (lf 7379481341585722294300) (lf 9076861061328427384936) (lf 90671650296583557193433100)) (node (lf 1035937878814244998) (lf 738675560167014408) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484269) (lf 675618018558132232) (lf 16980484269) (lf 16980484269)) (node (lf 3342663) (lf 747678907909849108) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 783712101566103580) (lf 9076545771971115532324) (lf 13355835527)) (node (lf 93091568025196665124454420) (lf 9298023798844391161900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587159) (lf 138005085012084) (lf 48934106587159) (lf 48934106587159)) (node (lf 113039213253971786519461942) (lf 1107999866670202888) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 14295474325) (lf 864790095440904244) (lf 8707745999584586399782) (lf 14295474325)) (node (lf 136902151184567) (lf 9372080992216517935150) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 138002669289510) (lf 16980386013) (lf 16980386013)) (node (lf 8389566573) (lf 9076590794773249785868) (lf 8389566573) (lf 8389566573))) (node (node (lf 1368103) (lf 1117009266760155220) (lf 1071957873766629432) (lf 1368103)) (node (lf 8523341871) (lf 9371909865326282195008) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 1130531063107223622) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 882802293517877296) (lf 3440927) (lf 3440927))) (node (node (lf 8707709976289488486564) (lf 7379517370382741323804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 1044920334828765192) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960233) (lf 666607517547266056) (lf 16040960233) (lf 16040960233)) (node (lf 3408215) (lf 8560172037099036901396) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 8560027923010472411158) (lf 1204357)) (node (lf 105015105872015) (lf 8265096193911231774748) (lf 105015105872015) (lf 105015105872015)) (node (lf 182526178721804) (lf 891797947766325260) (lf 182526178721804) (lf 182526178721804)) (node (lf 16443662547) (lf 6494001586253917896712) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946263563) (lf 1116978477548462108) (lf 8560172045895129923620) (lf 1946263563)) (node (lf 65424767508503) (lf 9372080991117006307372) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 747682760361295894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363702) (lf 1044913188271620108) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237129) (lf 1008906378532118582) (lf 8560118009296671146032) (lf 1237129)) (node (lf 1548443) (lf 9150548929844295155764) (lf 1548443) (lf 1548443)) (node (lf 827427) (lf 138000521166896) (lf 827427) (lf 827427)) (node (lf 8523849849) (lf 1071971069919608844) (lf 8523849849) (lf 8523849849))) (node (node (lf 3825524745) (lf 1135030262339436640) (lf 1098986069003272260) (lf 3825524745)) (node (lf 869299194305118384) (lf 9372081006510169096264) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032777) (lf 138005219033176) (lf 8121032777) (lf 8121032777)) (node (lf 3424565) (lf 1071964472984059972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3211639) (lf 9076626829067826954262) (lf 4630585349)) (node (lf 401453) (lf 7084333445201925619756) (lf 401453) (lf 401453)) (node (lf 14430134419) (lf 85222218645526) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187076642734132) (lf 8707655911099364409352) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9597698182) (lf 1008900885470511148) (lf 1098968476817227812) (lf 9597698182)) (node (lf 135802102669463) (lf 9297978763947629002798) (lf 135802102669463) (lf 135802102669463)) (node (lf 190223699640402) (lf 1130537656955863062) (lf 190223699640402) (lf 190223699640402)) (node (lf 8121131113) (lf 936831195260567564) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164998020038557708) (lf 963877535526600768) (lf 8707755012281399296048) (lf 10478164998020038557708)) (node (lf 4362575901) (lf 8265042165009354391606) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 138002669436984) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 747680011045355542) (lf 3285391) (lf 3285391))) (node (node (lf 11611234443) (lf 6715389547731715719196) (lf 127557308317784) (lf 11611234443)) (node (lf 1026930679425286276) (lf 9372081014206750490710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 639588122027458568) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 1108015260235645036) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 9076843001849941131286) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 7084369473998944649260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 138001998004294) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513076) (lf 9076680864566774104072) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220629) (lf 954858789453594670) (lf 7231952430489609371686) (lf 1220629)) (node (lf 4362543159) (lf 9150539919346505515054) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1130534359360454692) (lf 1810525) (lf 1810525)) (node (lf 136905708437688) (lf 747674509863337996) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 9002893914660080746552) (lf 1400995)) (node (lf 16980091053) (lf 8265042170506912530496) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 107760394633284) (lf 16443580645) (lf 16443580645)) (node (lf 3211543) (lf 792724803412164646) (lf 3211543) (lf 3211543))) (node (node (lf 97318390292645) (lf 9150368772665060474908) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 792718755695558664) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960495) (lf 828740405889007624) (lf 7449960495) (lf 7449960495)) (node (lf 3490125) (lf 7231916391796985692180) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7305658333200028598407) (lf 819744752848519196) (lf 936845490522554404) (lf 7305658333200028598407)) (node (lf 103916265447589) (lf 9298059827641410191404) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 747682760227078164) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538391) (lf 1098953083654438920) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99516339626117) (lf 954862087988478004) (lf 114360350081062) (lf 99516339626117)) (node (lf 16711622837) (lf 9297978767246163886132) (lf 16711622837) (lf 16711622837)) (node (lf 16980353181) (lf 1130531060959739942) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 8560117989505461846028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 1135023667417153620) (lf 9003056044246666379320) (lf 100617059360903)) (node (lf 17114341567) (lf 9298276011418640646208) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 1130537660177088582) (lf 7449927751) (lf 7449927751)) (node (lf 3195173) (lf 1044931880103510064) (lf 3195173) (lf 3195173))) (node (node (lf 8707709976289488437388) (lf 9150404801462079504412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 1130534357481406472) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927409) (lf 7231799291609604079624) (lf 16040927409) (lf 16040927409)) (node (lf 3211609) (lf 891794095985967124) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 936839992024809494) (lf 1204359)) (node (lf 8781442908838841073806) (lf 8265105201110486532124) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2736238) (lf 85221547114508) (lf 2736238) (lf 2736238)) (node (lf 16309182643) (lf 936839991085285384) (lf 16309182643) (lf 16309182643))) (node (node (lf 237581) (lf 1135014318951071772) (lf 891802892078989348) (lf 237581)) (node (lf 93696104730989123407855638) (lf 7822230230848925761582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 828747553654112278) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372058511608756486326) (lf 6789068428839538032652) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1515669) (lf 1135007172595253302) (lf 9076626843361478115376) (lf 1515669)) (node (lf 1564827) (lf 9371954894725486215220) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 1130533260654116912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523817025) (lf 1062926485121859596) (lf 8523817025) (lf 8523817025))) (node (node (lf 3288637449) (lf 1144037459110920259) (lf 1044949476047650886) (lf 3288637449)) (node (lf 1614019) (lf 9371909876321398472788) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 1099005862830047336) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473719) (lf 1107994369514717254) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3309943) (lf 8707745990788493377558) (lf 9463472261)) (node (lf 11879702701) (lf 8264925065921484406828) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 91269868142630) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576213) (lf 7305739390291907379208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95667109314694) (lf 1116999921515298860) (lf 9076843009546522525732) (lf 95667109314694)) (node (lf 135802505322663) (lf 7896071250339426730030) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 1130494776941264932) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 6493992581253686394892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2342934) (lf 1116998271643877440) (lf 114361021169712) (lf 2342934)) (node (lf 8389107765) (lf 9150539923744552026166) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 1130531062167699512) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 114359276781590) (lf 3482023) (lf 3482023))) (node (node (lf 15771984011) (lf 7895981168451274506268) (lf 135253889826904) (lf 15771984011)) (node (lf 5839069255) (lf 9372081032898448162936) (lf 5839069255) (lf 5839069255)) (node (lf 8389501029) (lf 6493884492663606050824) (lf 8389501029) (lf 8389501029)) (node (lf 3195205) (lf 7231862348601457147924) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 6789149506826970382372) (lf 4764917767)) (node (lf 64324987412517) (lf 9150404810258172526636) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 10403037272) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040562678857908) (lf 8707754990291166740488) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981059645083369476) (lf 1008913530592428078) (lf 8560118003799113007142) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 9150548926545760272430) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321693) (lf 1130500274633703462) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 6789194529629104635916) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044026257412) (lf 1144024267454660680) (lf 8560181064089500958776) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 7896161332227578953792) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 1062957274601717828) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 114360350523430) (lf 3375389) (lf 3375389))) (node (node (lf 103915728511141) (lf 7379508363183486566428) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 882790748243132424) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718443) (lf 78074453098504) (lf 17114718443) (lf 17114718443)) (node (lf 3457359) (lf 7231952420594004721684) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598025) (lf 864776894858919964) (lf 8781442902787499622436) (lf 598025)) (node (lf 134702859460773) (lf 9150539918246993887276) (lf 134702859460773) (lf 134702859460773)) (node (lf 12617969311018801217558) (lf 828747553519894548) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140204444672183) (lf 9003056017858387312648) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1044926379995103270) (lf 1237015)) (node (lf 499763) (lf 9150449850652492824628) (lf 499763) (lf 499763)) (node (lf 17114587351) (lf 1098969578946330662) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054572732) (lf 936856484028383244) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 819750800901554310) (lf 1008923970718318659) (lf 936857587298123844) (lf 819750800901554310)) (node (lf 1144019871287656622) (lf 8265096218100487585864) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6912794663) (lf 138004280246376) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 882806691564388408) (lf 3309863) (lf 3309863))) (node (node (lf 11142112670088899674150) (lf 7822284264148849655836) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 1044949476249747652) (lf 1130538755527983112) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906513073) (lf 8559964864919107715080) (lf 15906513073) (lf 15906513073)) (node (lf 3342681) (lf 1098992668220751892) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 6125057705276382412822) (lf 155653)) (node (lf 97318524510375) (lf 9371810766343270563868) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249731208) (lf 738675560435449868) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857723101360) (lf 7305649318299359805448) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 9597722763) (lf 954848888547205148) (lf 828752497295687716) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 9298122878036193493036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 137998642118676) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 747675612864626700) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282159239) (lf 1144021519816441908) (lf 9076843010646034153510) (lf 12282159239)) (node (lf 1007679) (lf 9298059832039456702516) (lf 1007679) (lf 1007679)) (node (lf 15101321425) (lf 882802294390292528) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544902529086) (lf 8560181039900245147660) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288653861) (lf 1135024762163740739) (lf 114362363347012) (lf 3288653861)) (node (lf 4362543153) (lf 9150548940839411433544) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 138005219770486) (lf 16577847527) (lf 16577847527)) (node (lf 3506477) (lf 1062950676659535928) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7305703369191469744150) (lf 1597579)) (node (lf 3288719405) (lf 9298167905236374257692) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 1062934733606715404) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 9076545756577952743432) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774704907278172292) (lf 878297596391964716) (lf 1044949473765949476) (lf 774704907278172292)) (node (lf 101717107957911) (lf 9371756733043346669614) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 85222218203158) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440393785) (lf 8781316788803793485836) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269907) (lf 900827140743299136) (lf 8707746005082144538672) (lf 1269907)) (node (lf 1400987) (lf 7822284278442500816950) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 1107982275759226928) (lf 1876131) (lf 1876131)) (node (lf 8120967233) (lf 9076842996352382992396) (lf 8120967233) (lf 8120967233))) (node (node (lf 3825606665) (lf 1144050657881211000) (lf 1062958370959065158) (lf 3825606665)) (node (lf 5704851525) (lf 9372062998708729348180) (lf 5704851525) (lf 5704851525)) (node (lf 1925227) (lf 1099008061853302892) (lf 1925227) (lf 1925227)) (node (lf 3473723) (lf 135253890023542) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 114359276339222) (lf 11074117765)) (node (lf 3691421747) (lf 7379508371979579588652) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 138000521609264) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 7305793433487435923464) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 18254004232) (lf 1144021519279570988) (lf 7305703377987562766374) (lf 18254004232)) (node (lf 9076626847213796245654) (lf 7822320302841473335342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 891802896575283236) (lf 1826971) (lf 1826971)) (node (lf 66527500640313) (lf 8560027917512914272268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1843357) (lf 1135014321366990912) (lf 9003056039848619868208) (lf 1843357)) (node (lf 12953559213) (lf 9150593966940080570422) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 1130537659237564472) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 792723703900536868) (lf 3457297) (lf 3457297))) (node (node (lf 59926672416805) (lf 6641611578635998052380) (lf 1108013059601662040) (lf 59926672416805)) (node (lf 127008023044231) (lf 1130484879457419272) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639725) (lf 8559919828922833928200) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211591) (lf 6494001592850987663380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 774704902311346204) (lf 8560036937906308562980) (lf 13355786375)) (node (lf 93089501971846011145191444) (lf 7896071249239915102252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 130852286742638) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 1044949471886901256) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525670547) (lf 1144009973803499566) (lf 7305793449980110340134) (lf 117108525670547)) (node (lf 12416639157) (lf 9371954891426951331886) (lf 12416639157) (lf 12416639157)) (node (lf 761885) (lf 1130511269750145062) (lf 761885) (lf 761885)) (node (lf 2056435) (lf 8560081960708442816524) (lf 2056435) (lf 2056435))) (node (node (lf 1026915284114751620) (lf 1008922875703066708) (lf 1062963873617641528) (lf 1026915284114751620)) (node (lf 516151) (lf 8265105220901695832128) (lf 516151) (lf 516151)) (node (lf 9003074085041038983332) (lf 138002669551686) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522845) (lf 1098969578073915430) (lf 3522845) (lf 3522845))) (node (node (lf 130304812884133) (lf 9297969746852769595420) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 138002669043720) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773485231) (lf 6493920521460625080328) (lf 140203773485231) (lf 140203773485231)) (node (lf 3473749) (lf 7305793440084505690132) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 7305649325995941199894) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 9298059818845317169180) (lf 131403519221903) (lf 131403519221903)) (node (lf 182526178721860) (lf 792718755963994124) (lf 182526178721860) (lf 182526178721860)) (node (lf 7986913395) (lf 8707601867903835865096) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 1008892084880957468) (lf 7305793448880598712356) (lf 13624270987)) (node (lf 31339772796967) (lf 9371954890327439704108) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 1130533258775068692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 891790800940744716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870385950048390) (lf 963870386754863158) (lf 7305739412282139934768) (lf 963870385950048390)) (node (lf 1564861) (lf 9298113875234985246772) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 114361021718576) (lf 876645) (lf 876645)) (node (lf 1148555360443547838) (lf 114358605250572) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3825606695) (lf 1117015860944044099) (lf 1044942872669519940) (lf 3825606695)) (node (lf 12953559225) (lf 9371954905720602493000) (lf 12953559225) (lf 12953559225)) (node (lf 16577781927) (lf 138004547862616) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 114362363789380) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3277173) (lf 7305739397988488773654) (lf 1089541)) (node (lf 401455) (lf 9372080982320913285148) (lf 401455) (lf 401455)) (node (lf 16309199059) (lf 1130537656284774412) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187077582389332) (lf 936845488643506184) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 774704907278172292) (lf 878307491996762156) (lf 1107999868549251108) (lf 774704907278172292)) (node (lf 135802505339063) (lf 7896026214343152943150) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987498056) (lf 1062934734277804054) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440295513) (lf 6493929530858903093260) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1279072873654419468) (lf 963875879145439267) (lf 936857585955946544) (lf 1279072873654419468)) (node (lf 1548349) (lf 9298023804341949300790) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 891813891691561016) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 792714907807514644) (lf 3195139) (lf 3195139))) (node (node (lf 1400875) (lf 1144052856904466556) (lf 9076843028238220197958) (lf 1400875)) (node (lf 125907571875973) (lf 9371954913417183887446) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726091) (lf 1130537662861443182) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 134149948997720) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 1098960780235833366) (lf 13221798021)) (node (lf 12282388627) (lf 9150395803058917769260) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 138001863786564) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 8707745983091911983112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 864786790463569966) (lf 8707655927592038826022) (lf 12013707411)) (node (lf 35737953558581) (lf 9371846805035894243374) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 1130531060825522212) (lf 2056395) (lf 2056395)) (node (lf 136905641238713) (lf 6789149493632830849036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 319523) (lf 1144021520621748288) (lf 882806687940509752) (lf 319523)) (node (lf 12685058205) (lf 9372062982216054931510) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 114362363895876) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 114360216305700) (lf 3277077) (lf 3277077))) (node (node (lf 90673421184014633310388236) (lf 7822203199355556839452) (lf 9076897090125446414440) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 1130493675550572552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590573) (lf 738668413341433864) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375437) (lf 8560036929110215540756) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208417415) (lf 878297595318222876) (lf 6789194542823244169252) (lf 11208417415)) (node (lf 101716973740197) (lf 9371810775139363586092) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 698140415546802196) (lf 65426915254343) (lf 65426915254343)) (node (lf 113038991888536552793096246) (lf 1044909887320686600) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147925125) (lf 864790088998453300) (lf 8781532975879558823974) (lf 12147925125)) (node (lf 16711622839) (lf 7084369478396991160372) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 91269867700262) (lf 15101304989) (lf 15101304989)) (node (lf 8389566525) (lf 7305739392490930634764) (lf 8389566525) (lf 8389566525))) (node (node (lf 3691372583) (lf 1117009268907638868) (lf 1098979471933505592) (lf 3691372583)) (node (lf 1040447) (lf 9150593972437638709312) (lf 1040447) (lf 1040447)) (node (lf 7047274567) (lf 1062958374113345606) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 891809492772634672) (lf 3473695) (lf 3473695))) (node (node (lf 8707655931444491223180) (lf 7822239228152575868956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035271) (lf 1130531058946473992) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960209) (lf 8559955857719852957704) (lf 16040960209) (lf 16040960209)) (node (lf 3424599) (lf 8707745989688981749780) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 9076536757075279380502) (lf 1335429)) (node (lf 131403384938639) (lf 9150539909450900865052) (lf 131403384938639) (lf 131403384938639)) (node (lf 1495254456089477132) (lf 1130512367516958732) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16443662515) (lf 6789149491433807593480) (lf 16443662515) (lf 16443662515))) (node (node (lf 106507) (lf 1116999920441557020) (lf 8707745998485074772004) (lf 106507)) (node (lf 65424633159703) (lf 6715425586424339398702) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 1130494776001740822) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372063017957968232630) (lf 5534689831825006821388) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1515671) (lf 1008913531129298998) (lf 8707691961886615994416) (lf 1515671)) (node (lf 2056381) (lf 9298122882434240004148) (lf 2056381) (lf 2056381)) (node (lf 942183) (lf 1044931880975925296) (lf 942183) (lf 942183)) (node (lf 8523849825) (lf 1098992667683880972) (lf 8523849825) (lf 8523849825))) (node (node (lf 7046897703) (lf 1135030259721961539) (lf 8707908145663846449220) (lf 7046897703)) (node (lf 565315) (lf 8265105231896812109908) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 1062977065811017832) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359031) (lf 114362498007110) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3228023) (lf 7305793441184017317910) (lf 4630618117)) (node (lf 4362477613) (lf 7379481350381815316524) (lf 4362477613) (lf 4362477613)) (node (lf 8929188018558074372242) (lf 137998776778774) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 9002803816279254106120) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95667109314694) (lf 1008900880973979692) (lf 1107975676206186532) (lf 95667109314694)) (node (lf 100617327796375) (lf 9371765740242601426990) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 1107970730551590934) (lf 1827037) (lf 1827037)) (node (lf 8121131097) (lf 675616915825278988) (lf 8121131097) (lf 8121131097))) (node (node (lf 10537312397) (lf 1008911880586788928) (lf 8781541988576371720240) (lf 10537312397)) (node (lf 8389140541) (lf 9150485880549023481910) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 101165472350264) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 792716007319142422) (lf 3318163) (lf 3318163))) (node (node (lf 15772000427) (lf 7084324429206577840156) (lf 129756331606104) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 9298276029010826690656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 5460866824533992112136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 6493929535256949604372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 9076861016248450646038) (lf 2617319431)) (node (lf 1482805) (lf 7822239236948668891180) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 13959913614) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618382004) (lf 936857583271591944) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 46732801187861) (lf 954870335063883822) (lf 7305739406784581795878) (lf 46732801187861)) (node (lf 66524816023607) (lf 9298113871936450363438) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321749) (lf 1130538757407031332) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 8560036924712169029644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1466531) (lf 1117002669690388552) (lf 9076680890955053170744) (lf 1466531)) (node (lf 16980091037) (lf 9150485886046581620800) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 138001863344196) (lf 15638241477) (lf 15638241477)) (node (lf 3277079) (lf 828753600431194150) (lf 3277079) (lf 3277079))) (node (node (lf 97318390292621) (lf 9297942725255005323292) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 1130500272620437512) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 882783601417551880) (lf 7449927727) (lf 7449927727)) (node (lf 3539277) (lf 7305703368091958116372) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122313) (lf 819740898585133084) (lf 792723700276658212) (lf 1122313)) (node (lf 101716973625493) (lf 9371846803936382615596) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 1130494775867523092) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 1107960283043397640) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117108525670533) (lf 954870335466537012) (lf 1044949473900167206) (lf 117108525670533)) (node (lf 16711688377) (lf 7379562419573154644020) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232471708) (lf 1062940781927301158) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527037) (lf 9002839847275296391180) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127005875364007) (lf 1144030864524427348) (lf 9076843020541638803512) (lf 127005875364007)) (node (lf 12819292335) (lf 9372062987713613070400) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 1130538759688732742) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 1062946278613024816) (lf 3309861) (lf 3309861))) (node (node (lf 1433647) (lf 9297978754052024352796) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 1098963530357309448) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040730801) (lf 7305586267904576503816) (lf 16040730801) (lf 16040730801)) (node (lf 3227993) (lf 8560181044298291658772) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 747680007421476886) (lf 1335431)) (node (lf 8781505959783715651726) (lf 9150548916650155622428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 22415261766) (lf 76974069055500) (lf 22415261766) (lf 22415261766)) (node (lf 9224480056519836713138) (lf 747672310840082440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 368653) (lf 1144003926019784732) (lf 8560181053094384680996) (lf 368653)) (node (lf 93696104703966975552176150) (lf 7896017207143898185774) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769431) (lf 1130504671606538262) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 12416360585) (lf 1135014320695902262) (lf 7305793455477668479024) (lf 12416360585)) (node (lf 2056383) (lf 9298276004821570879540) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 1071953478740197424) (lf 1892581) (lf 1892581)) (node (lf 8523620417) (lf 1071933684510818316) (lf 8523620417) (lf 8523620417))) (node (node (lf 7046832165) (lf 1144037463741677664) (lf 1062963874557165638) (lf 7046832165)) (node (lf 1630403) (lf 9150593983432754987092) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 1130537662458789992) (lf 16712016101) (lf 16712016101)) (node (lf 3211577) (lf 13959807064) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000343173) (lf 3342711) (lf 936857584211116054) (lf 10000343173)) (node (lf 12953460911) (lf 9150368781461153497132) (lf 12953460911) (lf 12953460911)) (node (lf 46734814781461) (lf 91268995571750) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 936849886690082824) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3288440841) (lf 1135001675037114412) (lf 9076861023945032040484) (lf 3288440841)) (node (lf 135801968320663) (lf 8265006131814288850990) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 792723704772952100) (lf 1810587) (lf 1810587)) (node (lf 66528305946681) (lf 6789140486433576091660) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 19193643030) (lf 1116998268757762112) (lf 1098992670099800112) (lf 19193643030)) (node (lf 4094009373) (lf 9298113876334496874550) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 1062950677531951160) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 82472902262806) (lf 3514795) (lf 3514795))) (node (node (lf 8633859947400709554314) (lf 8264916049926136627228) (lf 1099005866386817128) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 698134917183275016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 7231754255613330292744) (lf 8389500973) (lf 8389500973)) (node (lf 3227973) (lf 936838892378947604) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 7231871364596804927524) (lf 4765048839)) (node (lf 31339638464533) (lf 9297978762848117375020) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 16845488216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 8781541966586139164680) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156100) (lf 1116988376039227438) (lf 8707691956389057855526) (lf 10182981059645553156100)) (node (lf 8120639541) (lf 9298122879135705120814) (lf 8120639541) (lf 8120639541)) (node (lf 761941) (lf 828753601303609382) (lf 761941) (lf 761941)) (node (lf 1040507) (lf 7231916387398939181068) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499013) (lf 1144024269602144328) (lf 9002902921859335503928) (lf 99517413499013)) (node (lf 4362592303) (lf 8265096213702441074752) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 1130533261996294212) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 91268995285030) (lf 3391773) (lf 3391773))) (node (node (lf 97318390243469) (lf 7822230220953321111580) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 1130511267736879112) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 1044913188003184648) (lf 16040943791) (lf 16040943791)) (node (lf 3539279) (lf 936849887495389204) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13490004103) (lf 878307490923020316) (lf 9002803831672416895012) (lf 13490004103)) (node (lf 134702322458773) (lf 9298113870836938735660) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419557713788950) (lf 1130504671472320532) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775440087) (lf 9076842994153359736840) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5838921751) (lf 1116991674574110772) (lf 1062940778773020710) (lf 5838921751)) (node (lf 499755) (lf 9298023803242437673012) (lf 499755) (lf 499755)) (node (lf 139653010940118) (lf 1130537658029604902) (lf 139653010940118) (lf 139653010940118)) (node (lf 1139548160517701820) (lf 882782498684698636) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1035927981531652258) (lf 1008923977362178134) (lf 891820484265033796) (lf 1035927981531652258)) (node (lf 1581121) (lf 9150539933640156676168) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 129756331991148) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 891813890819145784) (lf 3326247) (lf 3326247))) (node (node (lf 91277957943850287122169894) (lf 7896071240443822080028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 936859236700815496) (lf 85221681758220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638077617) (lf 6125057697579801018376) (lf 15638077617) (lf 15638077617)) (node (lf 3359067) (lf 1044916484390453268) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 6493992586751244533782) (lf 155655)) (node (lf 105015240155303) (lf 7896107269240841109532) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772246155) (lf 1130493675819008012) (lf 15772246155) (lf 15772246155)) (node (lf 130857454665904) (lf 936838891573641224) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 11476770955) (lf 963859940924637212) (lf 8560118002699601379364) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 9371909854331165917228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1044920335634071572) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 792711609138413580) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429642887) (lf 864791194952532022) (lf 9076861025044543668262) (lf 14429642887)) (node (lf 417835) (lf 9371846808334429126708) (lf 417835) (lf 417835)) (node (lf 15101305041) (lf 1130511270421233712) (lf 15101305041) (lf 15101305041)) (node (lf 140204310388927) (lf 8707754992490189996044) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3825524773) (lf 1135024766928781398) (lf 1044949475913433156) (lf 3825524773)) (node (lf 11806208975238779568176) (lf 9298122893429356281928) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 127553751547992) (lf 16040911047) (lf 16040911047)) (node (lf 3522861) (lf 1098979473678565432) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3482023) (lf 792716003695263766) (lf 1335443)) (node (lf 35737416622125) (lf 9371954881531346681884) (lf 35737416622125) (lf 35737416622125)) (node (lf 7718215763) (lf 1130533258238197772) (lf 7718215763) (lf 7718215763)) (node (lf 68727597867061) (lf 6789194527430081380360) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771370446980) (lf 810742501865848876) (lf 1062963872275464228) (lf 85771370446980)) (node (lf 135802102669491) (lf 7084369475098456277038) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769417) (lf 137998776336406) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147497) (lf 9002677717688710758412) (lf 8121147497) (lf 8121147497))) (node (node (lf 1269899) (lf 954868685058244672) (lf 8781532981377116962864) (lf 1269899)) (node (lf 2056363) (lf 7896071254737473241142) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 1130538758212337712) (lf 1925351) (lf 1925351)) (node (lf 1729451534465302624) (lf 9076861010750892507148) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 7046897713) (lf 1144052852273938467) (lf 1071965570348023878) (lf 7046897713)) (node (lf 97926681115941660810297348) (lf 9372081013107238862932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 1130537662727225452) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 127552879132760) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 1107999867609726998) (lf 13221601413)) (node (lf 12282405043) (lf 7822230229749414133804) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 101165472792632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205941) (lf 936856483759947784) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 149536802701320) (lf 810743601377476654) (lf 936845490656772134) (lf 149536802701320)) (node (lf 9076653869361651826838) (lf 7896107279136445759534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1130512369127571492) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 8707601870102859120652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1843393) (lf 1144019866924613667) (lf 9076861030542101807152) (lf 1843393)) (node (lf 12953559197) (lf 9298167919530025418806) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 1130538758749208632) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 828752500919566372) (lf 3490065) (lf 3490065))) (node (node (lf 59926672416781) (lf 6715398554930970476572) (lf 1108015258624950360) (lf 59926672416781)) (node (lf 1035945575462789314) (lf 698140414741495816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16980484325) (lf 9002641686692668473352) (lf 16980484325) (lf 16980484325)) (node (lf 3260743) (lf 7231871355800711905300) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 878296495806578716) (lf 8707610890496253411364) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 8265006130714777223212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 138004682358894) (lf 48934106587207) (lf 48934106587207)) (node (lf 113039213253971786519593046) (lf 1062963870396416008) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10537312389) (lf 1144021519413788718) (lf 882796792335859750) (lf 10537312389)) (node (lf 136901614297269) (lf 9298276001523035996206) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 891803996086911014) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 8707655913298387664908) (lf 2056427) (lf 2056427))) (node (node (lf 1026919682161262724) (lf 1008922871206674499) (lf 1098992670636671032) (lf 1026919682161262724)) (node (lf 8523341879) (lf 9150548936441364922432) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 108862053744710) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 1107976777328672806) (lf 3359007) (lf 3359007))) (node (node (lf 130303739076749) (lf 9371756723147742019612) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 85221278679048) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452463) (lf 7231790284410349322248) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539285) (lf 936856484565254164) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 936838892513165334) (lf 1106053)) (node (lf 96218744414351) (lf 9371846795140289593372) (lf 96218744414351) (lf 96218744414351)) (node (lf 182525104783372) (lf 828747552983023628) (lf 182525104783372) (lf 182525104783372)) (node (lf 111830139851395719213236274) (lf 9002749773083725561864) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7453250302387237781643) (lf 1008913529384468508) (lf 936856485638996004) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 9298276000423524368428) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 1130537656821645332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805189939383) (lf 114358739894284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237141) (lf 963877534855512118) (lf 936849889374437424) (lf 1237141)) (node (lf 1548467) (lf 9371900851529957670964) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 138002669371440) (lf 942181) (lf 942181)) (node (lf 1148555359906676926) (lf 1044949472155336716) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3288653833) (lf 1117015865977405536) (lf 1062957271447437380) (lf 3288653833)) (node (lf 12953559217) (lf 9298276015816687157320) (lf 12953559217) (lf 12953559217)) (node (lf 15503777959) (lf 138004682096728) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 107761669701700) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3309941) (lf 828744800714293270) (lf 872488965)) (node (lf 4362477615) (lf 6641611587432091074604) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 1107970729880502284) (lf 14295916691) (lf 14295916691)) (node (lf 112434676557187077582258228) (lf 792708307113869320) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 94568470126724) (lf 900827139401121836) (lf 1044925280483475492) (lf 94568470126724)) (node (lf 101717107859607) (lf 8264961095818015064110) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 1130533258909286422) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528440295481) (lf 6789077436038792790028) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1279072875734867988) (lf 963875884313002048) (lf 891809489148756016) (lf 1279072875734867988)) (node (lf 4362575925) (lf 9371810780636921724982) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 1130512370469748792) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 828743704826544148) (lf 3219847) (lf 3219847))) (node (node (lf 3154485291) (lf 6420241642551826022428) (lf 9076861042636729712710) (lf 3154485291)) (node (lf 1026937276696404162) (lf 9298276023513268551766) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726059) (lf 1130538762373087342) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 135249460641880) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 1107967979624792086) (lf 7231862348606289805445)) (node (lf 16308953267) (lf 9297969755648862617644) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 108862054187078) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 8781532959386884407304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161191059) (lf 878307492130979886) (lf 9002803832771928522790) (lf 14161191059)) (node (lf 3825655861) (lf 7896161322331974303790) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 1062939682415673380) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 7305658327697637818380) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1351843) (lf 954873085252239432) (lf 8560172056890246201400) (lf 1351843)) (node (lf 16980091061) (lf 9372080996614564446262) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 138002669535300) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 1044925283033743396) (lf 3293461) (lf 3293461))) (node (node (lf 90673421238059478307651596) (lf 7895990175650529263644) (lf 9076897092324469669996) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 747682759421771784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598572) (lf 747675612596191240) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391821) (lf 9002758786880050085908) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 810737553593761820) (lf 7231916400593078714404) (lf 13355901063)) (node (lf 134702591025331) (lf 7896107278036934131756) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 1130485979774369812) (lf 48934106488855) (lf 48934106488855)) (node (lf 113039213253971785714155574) (lf 1062924286098604040) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 14295408773) (lf 878307492533633076) (lf 891803991590617126) (lf 14295408773)) (node (lf 12953526453) (lf 7822239241346715402292) (lf 12953526453) (lf 12953526453)) (node (lf 16980353237) (lf 137999850078246) (lf 16980353237) (lf 16980353237)) (node (lf 8389501021) (lf 936849886958518284) (lf 8389501021) (lf 8389501021))) (node (node (lf 6912663591) (lf 1135023665269669972) (lf 1107986671322464312) (lf 6912663591)) (node (lf 12953575607) (lf 9298167925027583557696) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 1130533262130511942) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 114361021612080) (lf 3490079) (lf 3490079))) (node (node (lf 8707709976289488486540) (lf 7896026204447548293148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 1062934733338279944) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960177) (lf 9002677715489687502856) (lf 16040960177) (lf 16040960177)) (node (lf 3539287) (lf 8781532965983954173972) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 6494001593950499291158) (lf 1597573)) (node (lf 7010555477762724118670) (lf 9298113862040845713436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 22415261766) (lf 114359612309516) (lf 22415261766) (lf 22415261766)) (node (lf 16577880275) (lf 7231871349203642138632) (lf 16577880275) (lf 16577880275))) (node (node (lf 106501) (lf 1134996726765027356) (lf 8781532974780047196196) (lf 106501)) (node (lf 93694038668630720082395158) (lf 7084360467899201519662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603593) (lf 792718756635082774) (lf 48934106603593) (lf 48934106603593)) (node (lf 9150697582724241866934) (lf 6051198665889813790732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416376969) (lf 1116992774085738550) (lf 8781478938181588418608) (lf 12416376969)) (node (lf 1564851) (lf 9150593965840568942644) (lf 1564851) (lf 1564851)) (node (lf 843811) (lf 1130531061630828592) (lf 843811) (lf 843811)) (node (lf 8523849793) (lf 1107999866938638348) (lf 8523849793) (lf 8523849793))) (node (node (lf 7046750217) (lf 1135030264486920288) (lf 9003074065242245660740) (lf 7046750217)) (node (lf 581699) (lf 9150548947436481200212) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 1130533264412213352) (lf 16712016103) (lf 16712016103)) (node (lf 3408183) (lf 108861181329478) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 882787996242837526) (lf 4630683653)) (node (lf 532529) (lf 7822203208151649861676) (lf 532529) (lf 532529)) (node (lf 1744981) (lf 90170356514852) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 9076590792574226530312) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11678113930) (lf 1008913530458210348) (lf 8707908128071660404772) (lf 11678113930)) (node (lf 135801968418983) (lf 7379562416274619760686) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 1130538756467507222) (lf 1810643) (lf 1810643)) (node (lf 8121131065) (lf 8559964867118130970636) (lf 8121131065) (lf 8121131065))) (node (node (lf 8117414155484147122316) (lf 1008911876090257472) (lf 9002902917461288992816) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 7896161326730020814902) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 138001058037816) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 828744804338171926) (lf 3350935) (lf 3350935))) (node (node (lf 11745452171) (lf 7379472334386467536924) (lf 130855843250264) (lf 11745452171)) (node (lf 1026937276495052932) (lf 9372063005305799114848) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 5534653800828964536328) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 936831195797438484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 9076897045045469675542) (lf 4764803079)) (node (lf 31339638579237) (lf 7896026213243641315372) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 13959807099) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 891787498916200456) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10182836931262867980292) (lf 1008901984982138926) (lf 936849888703348774) (lf 10182836931262867980292)) (node (lf 8120639543) (lf 9371900848231422787630) (lf 8120639543) (lf 8120639543)) (node (lf 794717) (lf 792724804284579878) (lf 794717) (lf 794717)) (node (lf 136905708339384) (lf 8707610877302113878028) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1351717) (lf 1117002671837872200) (lf 936857586492817464) (lf 1351717)) (node (lf 9298023808193998979228) (lf 9298059838636526469184) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638241445) (lf 1044942876092203076) (lf 15638241445) (lf 15638241445)) (node (lf 3293463) (lf 882796795959738406) (lf 3293463) (lf 3293463))) (node (node (lf 95119232770189) (lf 9371729701549977747484) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 828747552714588168) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735087) (lf 891790800672309256) (lf 8523735087) (lf 8523735087)) (node (lf 3359055) (lf 792714904183635988) (lf 3359055) (lf 3359055)))) (node (node (node (lf 73735) (lf 878301993364799516) (lf 8560081973902582349860) (lf 73735)) (node (lf 134702591025317) (lf 7896161321232462676012) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 792718756500865044) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672231) (lf 8707908112678497615880) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117110136348821) (lf 1008905283517022260) (lf 1098992669428711462) (lf 117110136348821)) (node (lf 1116998273120780468) (lf 7822284277342989189172) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321431) (lf 1130533259983028262) (lf 15101321431) (lf 15101321431)) (node (lf 1139548161054703836) (lf 9076626823570268815372) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127005338427527) (lf 1144030862041055299) (lf 9076861034940148318264) (lf 127005338427527)) (node (lf 17114325175) (lf 9372081002112122585152) (lf 17114325175) (lf 17114325175)) (node (lf 7986798663) (lf 16846028888) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 1098975075632054320) (lf 3326245) (lf 3326245))) (node (node (lf 61026184060967) (lf 9371765730346996776988) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 1130537656016338952) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709713) (lf 936831194992132104) (lf 15906709713) (lf 15906709713)) (node (lf 3277145) (lf 114359142121492) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 8560036930209727168534) (lf 1597575)) (node (lf 8781505959783715618958) (lf 9298122869240100470812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206729) (lf 137998105247756) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 3020136461) (lf 1144000075715338268) (lf 8707755005684329529380) (lf 3020136461)) (node (lf 93696104730989123407757334) (lf 8264952088618760306734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882121) (lf 882790749182656534) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147509) (lf 936830095748923404) (lf 8121147509) (lf 8121147509))) (node (node (lf 1515657) (lf 1144014371850010678) (lf 936856486444302384) (lf 1515657)) (node (lf 1466539) (lf 9372062981116543303732) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 1130534360165761072) (lf 1925349) (lf 1925349)) (node (lf 8389599329) (lf 1098955282677694476) (lf 8389599329) (lf 8389599329))) (node (node (lf 3825508361) (lf 1135043456478969976) (lf 1098992671576195142) (lf 3825508361)) (node (lf 1663171) (lf 9298167936022699835476) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 1130538761970434152) (lf 15638241481) (lf 15638241481)) (node (lf 3359035) (lf 127557308629096) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 891795195497594902) (lf 11074084997)) (node (lf 12953460909) (lf 9297942734051098345516) (lf 12953460909) (lf 12953460909)) (node (lf 64327403610181) (lf 137999850520614) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028069) (lf 828737104132898824) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 149536802701320) (lf 1135001672419401772) (lf 9076897052742051069988) (lf 149536802701320)) (node (lf 7010591510958326464662) (lf 9150449847353957941294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1130500274499485732) (lf 1827027) (lf 1827027)) (node (lf 8121032793) (lf 7305649320498383061004) (lf 8121032793) (lf 8121032793))) (node (node (lf 2342974) (lf 1116999922857476160) (lf 1044931877553242160) (lf 2342974)) (node (lf 8389107757) (lf 8265105215404137693238) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1130533261190987832) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 1044917586452348950) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 9150359765465805717532) (lf 1108015264664830060) (lf 1417261)) (node (lf 127008023060679) (lf 1130480481410842632) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788191944845590572) (lf 7305541231908302716936) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260741) (lf 738671708655091732) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 3211649) (lf 7305658340891777351716) (lf 9597689991)) (node (lf 64325255864357) (lf 9371765739143089799212) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 127553751859304) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511255) (lf 9002902895471056437256) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10537312403) (lf 1116999921649516590) (lf 8781478932684030279718) (lf 10537312403)) (node (lf 8120705081) (lf 9371909855430677545006) (lf 8120705081) (lf 8120705081)) (node (lf 8389369941) (lf 828753599156125734) (lf 8389369941) (lf 8389369941)) (node (lf 1007731) (lf 7305703363693911605260) (lf 1007731) (lf 1007731))) (node (node (lf 125906229502117) (lf 963886879429279828) (lf 9076689898154307928120) (lf 125906229502117)) (node (lf 532543) (lf 9150539929242110165056) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 1130534361507938372) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 1044926382545371174) (lf 3440925) (lf 3440925))) (node (node (lf 130304007577765) (lf 7896017197248293535772) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 891797947497889800) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718439) (lf 1062927586512699400) (lf 17114718439) (lf 17114718439)) (node (lf 3375445) (lf 828743701202665492) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13490004101) (lf 900809546141335580) (lf 9076590807967389319204) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 9371900847131911159852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 1130511268542185492) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440055) (lf 9076861008551869251592) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10256777044238822162438) (lf 1135006073083625524) (lf 1107976775717814310) (lf 10256777044238822162438)) (node (lf 1007677) (lf 9371810779537410097204) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 1130538757541249062) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 8560172032700990390284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1035923583015338118) (lf 1117010366271782998) (lf 8560181070686570725444) (lf 1035923583015338118)) (node (lf 4362592313) (lf 9298113886230101524552) (lf 4362592313) (lf 4362592313)) (node (lf 16577798375) (lf 138004548681836) (lf 16577798375) (lf 16577798375)) (node (lf 3375405) (lf 114361558483000) (lf 3375405) (lf 3375405))) (node (node (lf 11142328842871013457958) (lf 8265006121918684200988) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8560226109437932765320) (lf 137998239891468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130857723298000) (lf 6493992579054663139336) (lf 130857723298000) (lf 130857723298000)) (node (lf 3391835) (lf 1062930883168370708) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286739) (lf 3375457) (lf 6789140491931134230550) (lf 286739)) (node (lf 97318524477583) (lf 8265042150715703230492) (lf 97318524477583) (lf 97318524477583)) (node (lf 128656485138570) (lf 747682759690207244) (lf 128656485138570) (lf 128656485138570)) (node (lf 129757943038128) (lf 738665111585325064) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 13624254603) (lf 963856087936163868) (lf 9002839860469435924516) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 9150593961442522431532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 1130531059751780372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323415) (lf 828740406157443084) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429905047) (lf 878307492667850806) (lf 9076897053841562697766) (lf 14429905047)) (node (lf 1007659) (lf 8265096207105371308084) (lf 1007659) (lf 1007659)) (node (lf 123709958095056) (lf 891809493645049904) (lf 123709958095056) (lf 123709958095056)) (node (lf 1148555360443678942) (lf 9002902897670079692812) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2617548809) (lf 1144031966183538774) (lf 1062963874422947908) (lf 2617548809)) (node (lf 12953575609) (lf 9150593976835685220424) (lf 12953575609) (lf 12953575609)) (node (lf 16040911015) (lf 138004279394392) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 1107986672933322808) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3359091) (lf 9076590800270807924758) (lf 1597587)) (node (lf 3288719405) (lf 9298275991627431346204) (lf 3288719405) (lf 3288719405)) (node (lf 5704933395) (lf 1071941932861472780) (lf 5704933395) (lf 5704933395)) (node (lf 66528305913909) (lf 7231916385199915925512) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 94567463469188) (lf 819749701120606252) (lf 1071971071530221604) (lf 94567463469188)) (node (lf 105015777091751) (lf 7379517380278345973806) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565960) (lf 1044920335768289302) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8121147481) (lf 6051207673089068548108) (lf 8121147481) (lf 8121147481))) (node (node (lf 1286173) (lf 954868679756505152) (lf 9002893910262034235440) (lf 1286173)) (node (lf 2056347) (lf 8265006136212335362102) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887)) (node (lf 1729450434685042752) (lf 9076897039547911536652) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 7046832137) (lf 1144052854756982908) (lf 1098987168514900038) (lf 7046832137)) (node (lf 125908377215173) (lf 9150593984532266614870) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742763) (lf 1108015261108060268) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 129751902421080) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 1044917583902081046) (lf 11074183301)) (node (lf 12148170899) (lf 7896017206044386557996) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 138001058480184) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641074869) (lf 882780299661443080) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1543675923) (lf 819750800632234030) (lf 792724799788285990) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8265042160611307880494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 90170356072484) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 9002749775282748817420) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15033958556) (lf 1144019869408149568) (lf 7305793459875714990136) (lf 15033958556)) (node (lf 16980123837) (lf 9371954895824997842998) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 891820488761327684) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 882795696448110628) (lf 3522833) (lf 3522833))) (node (node (lf 59926403915789) (lf 7084333436405832597532) (lf 1108019656671527000) (lf 59926403915789)) (node (lf 963880284776317062) (lf 1130485978969063432) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676909) (lf 9076428662987640897544) (lf 15906676909) (lf 15906676909)) (node (lf 3293511) (lf 936839991890591764) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 783715955829489692) (lf 9002758795676143108132) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 9150449846254446313516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254355) (lf 134150821625972) (lf 65426915254355) (lf 65426915254355)) (node (lf 113039213253971786519593014) (lf 1098992667415445512) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12147990677) (lf 819754099167117364) (lf 8560172046994641551398) (lf 12147990677)) (node (lf 12953526455) (lf 9372062977818008420398) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 9002803818478277361676) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 1008922877850550356) (lf 1044936275599753272) (lf 8412526040113556504708)) (node (lf 516143) (lf 9298122889031309770816) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 138001997561926) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 828759097989333040) (lf 3408159) (lf 3408159))) (node (node (lf 6936768500368374268044) (lf 7084369465202851627036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 137997836812296) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983726) (lf 936830095480487944) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3359063) (lf 882786896731209748) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 738672808166719510) (lf 1138821)) (node (lf 131403384971431) (lf 7896161312436369653788) (lf 131403384971431) (lf 131403384971431)) (node (lf 182526178525196) (lf 1130504670935449612) (lf 182526178525196) (lf 182526178525196)) (node (lf 16577896691) (lf 9076536749378697986056) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 1116982328255512604) (lf 882795692824231972) (lf 1155085)) (node (lf 65424767508519) (lf 9372062976718496792620) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 738675561106538518) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968363734) (lf 78074721533964) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10134659209) (lf 1008906383028650038) (lf 828759094365454384) (lf 10134659209)) (node (lf 1548459) (lf 8265105214304626065460) (lf 1548459) (lf 1548459)) (node (lf 827459) (lf 96767425839152) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 1062963870664851468) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046832167) (lf 1135030259721961507) (lf 1071964470836396100) (lf 7046832167)) (node (lf 12953526449) (lf 9372062992111659581512) (lf 12953526449) (lf 12953526449)) (node (lf 1908841) (lf 138005084799064) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 1044942875219787844) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3162487) (lf 8560117995003019984918) (lf 1409359877)) (node (lf 4362477613) (lf 6715398563727063498796) (lf 4362477613) (lf 4362477613)) (node (lf 16309215443) (lf 85222084427796) (lf 16309215443) (lf 16309215443)) (node (lf 112434528969722038816768052) (lf 8560081958509419560968) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95667109314694) (lf 954857689941966892) (lf 1062939679261392932) (lf 95667109314694)) (node (lf 135802102669479) (lf 9150404811357684154414) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 1098963531296833558) (lf 761939) (lf 761939)) (node (lf 66528440164409) (lf 7231799293808627335180) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1279072875734867980) (lf 963875879145463872) (lf 8560181059691454447664) (lf 1279072875734867980)) (node (lf 4362575917) (lf 7896107283534492270646) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 114361558589496) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 738672811790598166) (lf 3260675) (lf 3260675))) (node (node (lf 11745468587) (lf 6641602571436743295004) (lf 9076897071433748742214) (lf 11745468587)) (node (lf 954873085387358340) (lf 9372062999808240975958) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943819) (lf 1130538762775740532) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 1108013061212389480) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3539325) (lf 8707908120375079010326) (lf 1105927)) (node (lf 16308920467) (lf 9371756731943835041836) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 108861181616198) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 9002893888271801679880) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7748434236364146507923) (lf 900827139535339566) (lf 9076590809066900946982) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 8265096203806836424750) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 1130533259848810532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933496) (lf 936839991353720844) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368227) (lf 963880284506996808) (lf 8781532985775163473976) (lf 1368227)) (node (lf 12684992669) (lf 7822320312737077985344) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 107762542116932) (lf 15906709733) (lf 15906709733)) (node (lf 3162391) (lf 1062939681543258148) (lf 3162391) (lf 3162391))) (node (node (lf 90673421238059478307602444) (lf 8264925057125391384604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 1130494775062216712) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 792711608869978120) (lf 1957999) (lf 1957999)) (node (lf 3457357) (lf 6789194534027151147028) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13356032135) (lf 878300893853155356) (lf 7305703376888051138596) (lf 13356032135)) (node (lf 134702322573477) (lf 8265042159511796252716) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 738675560972320788) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672243) (lf 1071931485487562760) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14295670933) (lf 900827139937992756) (lf 8560181054193896308774) (lf 14295670933)) (node (lf 136902151184565) (lf 8264961099116549947444) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832803997) (lf 1044926383417786406) (lf 14832803997) (lf 14832803997)) (node (lf 8389500989) (lf 828739303156154380) (lf 8389500989) (lf 8389500989))) (node (node (lf 88859811120685952352403462) (lf 1135023662652096579) (lf 8707908139066776682552) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 9371954901322555981888) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 1130534361642156102) (lf 7986864231) (lf 7986864231)) (node (lf 3522847) (lf 96766553423920) (lf 3522847) (lf 3522847))) (node (node (lf 8707709974640019669132) (lf 8264961085922410414108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1130533257969762312) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927441) (lf 6051207670890045292552) (lf 16040927441) (lf 16040927441)) (node (lf 3178841) (lf 936857584076898324) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 6789149499130388987926) (lf 1138823)) (node (lf 8781505959783715651750) (lf 9371900838335818137628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2736198) (lf 138002669076492) (lf 2736198) (lf 2736198)) (node (lf 16577880243) (lf 7305658325498614562824) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020136461) (lf 1134992876326379548) (lf 936857585150640164) (lf 3020136461)) (node (lf 93696104730989123407855654) (lf 7379508373079091216430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 1130500273559961622) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372063017957162926262) (lf 6493920523659648335884) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1220745) (lf 1116999922186387510) (lf 9002839867066505691184) (lf 1220745)) (node (lf 1564843) (lf 9298167918430513791028) (lf 1564843) (lf 1564843)) (node (lf 942187) (lf 1062946279485440048) (lf 942187) (lf 942187)) (node (lf 8523817057) (lf 1044912086343942156) (lf 8523817057) (lf 8523817057))) (node (node (lf 3825606693) (lf 1144037461594194016) (lf 114362497564742) (lf 3825606693)) (node (lf 680003) (lf 9298122900026426048596) (lf 680003) (lf 680003)) (node (lf 15638257865) (lf 1130534363923857512) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 1044943974731415622) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3277175) (lf 8560172038198548529174) (lf 4630814725)) (node (lf 106114751783085) (lf 7895990184446622285868) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972369477) (lf 137999716302884) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641320629) (lf 7231952413996934955016) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11678113926) (lf 1116987276527599660) (lf 9003056033251550101540) (lf 11678113926)) (node (lf 105015642742935) (lf 7822284274044454305838) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 747687708499165220) (lf 1810635) (lf 1810635)) (node (lf 66528306077785) (lf 6125057699778824273932) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 19193643030) (lf 1008913531800387648) (lf 9076689893756261417008) (lf 19193643030)) (node (lf 4094074909) (lf 8265096208204882935862) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 1044936279022436408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 891795199121473558) (lf 3449251) (lf 3449251))) (node (node (lf 15772016811) (lf 7822194192156302082076) (lf 134154378182744) (lf 15772016811)) (node (lf 1630279) (lf 9372081019704308629600) (lf 1630279) (lf 1630279)) (node (lf 8389501035) (lf 6124949611188743929864) (lf 8389501035) (lf 8389501035)) (node (lf 3178821) (lf 6493992585651732906004) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 6494001601647080685604) (lf 2617434119)) (node (lf 31339638579221) (lf 8264961094718503436332) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 16846028942) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 8560181037701221892104) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10182981059645553156114) (lf 1008901980485607470) (lf 828753596807315494) (lf 10182981059645553156114)) (node (lf 4362543157) (lf 8265105211006091182126) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 792724802137096230) (lf 8389402717) (lf 8389402717)) (node (lf 136905574121656) (lf 9076545758776975998988) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 3557138469) (lf 1135017070347386952) (lf 891813887195267128) (lf 3557138469)) (node (lf 1564735) (lf 9371846814931498893376) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1130531062973005892) (lf 16443613413) (lf 16443613413)) (node (lf 3326231) (lf 891803995214495782) (lf 3326231) (lf 3326231))) (node (node (lf 130303739125925) (lf 7084360458003596869660) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745223) (lf 1130504670667014152) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584176538450182190) (lf 114358739861512) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3408207) (lf 9002803822876323872788) (lf 3408207) (lf 3408207)))) (node (node (node (lf 73733) (lf 864780749122306076) (lf 8707655926492527198244) (lf 73733)) (node (lf 134702591025301) (lf 8265096202707324796972) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788998) (lf 1130500273425743892) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140204444672215) (lf 8781695088973470040072) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7822230220957683957892) (lf 1008905279020490804) (lf 1107999868683468838) (lf 7822230220957683957892)) (node (lf 516157) (lf 8265006135112823734324) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 1130534359494672422) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703804) (lf 7305793435686459179020) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127005875298439) (lf 1144030866671910996) (lf 9076897063737167347768) (lf 127005875298439)) (node (lf 17114325167) (lf 7896161336625625464904) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 127557308735592) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 1107982274886811696) (lf 3162407) (lf 3162407))) (node (node (lf 61026049810471) (lf 7379562406379015110684) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 1107970729612066824) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709681) (lf 675614716802023432) (lf 15906709681) (lf 15906709681)) (node (lf 3293529) (lf 1044949472692207636) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 6789194535126662774806) (lf 1204363)) (node (lf 8781505959233624260750) (lf 9371909845535072895004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097864) (lf 1044920335097200652) (lf 15034097864) (lf 15034097864)) (node (lf 68727597867123) (lf 8707610875103090622472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95118293049483) (lf 1144021518205829148) (lf 9076689887159191650340) (lf 95118293049483)) (node (lf 93696104730988573316399126) (lf 9150395804158429397038) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 1130511268676403222) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393833) (lf 666609716570521612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101165137297544) (lf 1144021519950659638) (lf 882802289893998640) (lf 101165137297544)) (node (lf 1466523) (lf 9372080995515052818484) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 1098975076504469552) (lf 1990885) (lf 1990885)) (node (lf 8389599297) (lf 1107962482066653196) (lf 8389599297) (lf 8389599297))) (node (node (lf 7046897701) (lf 1135043458626453624) (lf 1107999870830952518) (lf 7046897701)) (node (lf 1728707) (lf 9371954912317672259668) (lf 1728707) (lf 1728707)) (node (lf 16712016073) (lf 1071986464089030764) (lf 16712016073) (lf 16712016073)) (node (lf 3391803) (lf 129756331884652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 8560181045397803286550) (lf 13221568645)) (node (lf 105564995961004) (lf 9371729710346070769708) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972254741) (lf 96767426281520) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028053) (lf 8560117987306438590472) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 18253709320) (lf 1135014320024813612) (lf 6789194543922755797030) (lf 18253709320)) (node (lf 9076653869361651925158) (lf 9298023799943902789678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 828752501791981604) (lf 1827019) (lf 1827019)) (node (lf 8121032761) (lf 936838891842076684) (lf 8121032761) (lf 8121032761))) (node (node (lf 19193643030) (lf 1135012670153392192) (lf 1098975073886994480) (lf 19193643030)) (node (lf 8389107741) (lf 9150548930943806783542) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 1071957876786708536) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 1107967981235650582) (lf 3375377) (lf 3375377))) (node (node (lf 26941055131685) (lf 9297933718055750565916) (lf 1062977062656868440) (lf 26941055131685)) (node (lf 118210990497927) (lf 85221681725448) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 936825697433911304) (lf 16980484331) (lf 16980484331)) (node (lf 3293509) (lf 8560027921910960783380) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 3244417) (lf 936839992964333604) (lf 10134560903)) (node (lf 64325255864341) (lf 7379562415175108132908) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 138004279705704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511223) (lf 9076689871766028861448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147925139) (lf 1135002774548742190) (lf 9002839861568947552294) (lf 12147925139)) (node (lf 11511308769138242404404) (lf 9150593962542034059310) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6241820701) (lf 1130504672680280102) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 936845488911941644) (lf 2072827) (lf 2072827))) (node (node (lf 810742502000967812) (lf 963886874261880899) (lf 114361558040632) (lf 810742502000967812)) (node (lf 8523358271) (lf 9298113881832055013440) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 1062940781054885926) (lf 3473693) (lf 3473693))) (node (node (lf 103915728511117) (lf 8264952078723155656732) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166948361) (lf 1130512367248523272) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 1071934785767456776) (lf 16040911023) (lf 16040911023)) (node (lf 3391829) (lf 8560117993903508357140) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109960357789828) (lf 900827138327379996) (lf 7305739405685070168100) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 8265105209906579554348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1130512368053829652) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775308983) (lf 666610819571810316) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282159251) (lf 1135014320561684532) (lf 8707908129171172032550) (lf 12282159251)) (node (lf 516147) (lf 7822320306140008218676) (lf 516147) (lf 516147)) (node (lf 6510321753) (lf 828759098861748272) (lf 6510321753) (lf 6510321753)) (node (lf 2089087) (lf 936857583540027404) (lf 2089087) (lf 2089087))) (node (node (lf 1035927981061849222) (lf 1117010368419266646) (lf 8707755023276515573828) (lf 1035927981061849222)) (node (lf 4362592305) (lf 9371900862525073948744) (lf 4362592305) (lf 4362592305)) (node (lf 15638257863) (lf 138004682899566) (lf 15638257863) (lf 15638257863)) (node (lf 3391789) (lf 101164599935032) (lf 3391789) (lf 3391789))) (node (node (lf 11142328850567662002218) (lf 9150449837458353291292) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 1044945627757707400) (lf 666609718919331852) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130857723297968) (lf 6789140484234552836104) (lf 130857723297968) (lf 130857723297968)) (node (lf 3440987) (lf 1071938082557329428) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p40363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c96683ba85570e4c17a82530232044c8508fbb201a031c21f921c854b0a9415581d2a64f185c1945325818e03f2991c0bb25b14c861039256a63f0e6c2a7804507ce0ec298ec47d099d4c6e983908d0bee151485253198cde14da98bc05525d54c563098328a6270ad415c8328a6231ea441d530f8bee41c2986c84110261462985c57d0bee41c40d1818d2102417c157882d829e05fa315c031087a4b6c31587bf905a1efa984c83f105d4c1e2bf83e7260b154c2d053038aa64232980c1910346417c96cd071029e1604979817ca50f15fc94383e7211a0e4c01892d8a50f0e6c1e5924b086a4a1a97fc2af02fd4bf6175817ea5f703f406392f982323eea943c43d088242349438fbaa5ef1d143b3466d836e0ca2334c66d0a2619a297ac03125b54bce1038f4aa5e3160492f52ef89621ff4976c84710121402975c3950aea11ac1dd52e98412495a973c049023d4b963e3880510361af42c941df823242020e9c1df03a60ca2970c7c725c2164a971c52d0bcd4b86402881aa5bf4a1440b52dd8a5a193a96dc3930a924b6621e83a4891f4a547a5448d891a12f4247522f80de48ba96bc42909154b56307855d0a6d4b4e08b8fbaa5a310fc1d252cfa5964b3696680fc8f670e643d952cda58a1f12965c57508ea0eea162c58900c60f2a161c2c3062a0b12964c5510d961682963c60f0d8e1a521e2c39b07894b164118752850f01a41e44283850e0c34141520f80de483a961c0e909de116a332c5190cca204c4208830a58312e425983750e154afe33c874c8cb30534021815e8ca7196428f86528e1b0c4c185870ca57b073495dc84b0f0320943c052b98c4a189c5af47858f6a1e1295bc1ad03fd4ad622684cea567020c05152b18c1e1942957c60f0aba1942956c2ab054a0ca28ddc37305791ae635c92ad237646c2956c6b922c146ee35d91baa2cb1afc7d246b9a2ca46dc35c915ea2cb1b0c35b9164a557020c05752a98106029a34bd1f50652185c12846938d26149c34b52a7829e06062c58180a4e70dbc93952a58732139c1da52a390b61e9e18487b50f4d1e5e41e8796a54307a40f881b101494a7e348868f0576122294ec08301494a6e092812101494a66215861aa52f1f0c414c84110514a5604180b0a52705440d88028a523006c29b5177a2ee1ae435b916ca2ef45dc36191c6a51f0e5402d83ba9057208c415528d848a0ca2351c6a30d42459a945c14f0b0e14da92ac01924a94a260d782148fc320f43f0528780920eca942c83f0f814a0e3718611099d4a060d78089015d49fe32686f8815b135420640a98152003c056527d8dc213e4345870aa4f71c24157821ca4f30d9c09e52778c9218e429b46fb8dc20dc427b870b0b060d1c27486fb0b5249ba93ac4f724e149ce0d78237043549c637083710e1911ee23d87370ed149be36f86f90df6183c2ab8536a4db08ec2ff526b829a00f42af827502c949a602483ae8e5b002c396872aa4cf16bc20343cd80da0f32932c6e10cde1c2c25e861a879b0e6c24285890799498e1bb870ea4c3154c1d6525f829e0ab40bf474d86ea1c22399c7330e99113e1a981468897112c22784cea4bb13f40a3525b8b0205fa92cc58b0da9495e0a7858102f90836044820d015d495600f80b0a4a70ac434a5251849a0ca23fac245057d1cc639887f50951493e04c809b13793ebe9278faf1f5a1b0c7c3524fa49e3e943568f7ea49f1abc3558f808e1f1b84387520787320534025802884f309bc13c8328800b0014000920698cb21043a4482d8e6620b2631cc6518c6133a926c56100960ec2903c0d9240e12a23b8c8410ee1492e23184a8a493183c34a524787d61dd62bf92428e6b1cd43ba408d824a0232102c20504060ca290ed21d0749491641187f48117022c05843c787360f1a921c39b079148f60a7923ca45f0e6c9174a718e2629c2920c23b245148fe137855f0c26195a91ec17f0b0216341ff523b951e1c74548522986de0e423b2d2290ec948e609a84b9065148de20b92358e721daa919c4f924631b84386522f8b1a0f22916c58b02fd48ae0a78180a453214440340e381e6038c014522781c203b40145225835e086a911c39b079948861cd858d0799487e0a7858d03011f5642887d4a43b036490dc7bd0e97208c3a5481d906a207290cc60f0c9d485e90484a6a40f481c3a4485f906a217a90ac4e9069a484e36f86faa42321043dc520f8b1a05fa3f3c80710a21f9a3ecc74510111ce639c87d88eff211c3bf47378e6e1faa906c34323e5482e25492098f72481e42087f0a40b1e4441e875c8e131b8438452038f72210440c5201824a02c2424c791107a21228ffc1af042d47f628d8690a3f7475442651f98b061a428fbc31d043d47d60a88153065147ce0d781eca3e30c3c10b51ef80ba01fc00780b08eb71eb43a2c8470eb51cee39d87448f1f211c3c751ed873a0e7c26751eb867a13948e951e9884611ea8f3c26b23bd479603683c8a3c709148ef51e186660cc450551df835e0d241944aa789ca04b2408c35b06b22a9a3d9c55d07651dde41f8776816b02d400b80b68e7b1cf43d947298e52204428c51dd90ae1e2e412878a8f0f21443c351db8852116a422c847108947663d591d790a21d923b6c80d0ed9475639d8760a3a7025c09791d18182473e3ad88470e81) (ReplayFast.packedGroup 6 0x42ae01a92d0a153018c7ddc585248538162ac848e90770dcc8f147618ec20c2440687a4905f018406a417f80a6045c0bf47f985420ca20bfc17f0eaf0474029475385261d5a334c4f924c505fe004908123ca425c004908121420f5c7dd856b072a014c0a780610ff24034063846d0cd20eec85587c50b16208c3a99325051205fa3fcc11100a51d5e07e866b26221d5a3d4c14f057648b2334c395105d077e39687c280a7002470281a92102077c02a8053212d143e3fc80fc83bf077c7028009035242040ca905f0a1e01bc06a90ab21421aac75f900d08de42a4838814f0b1a05f410490a7241e0a2499287570f5220ec334450f801238140d490810226143a96cc14f055e162c0bd450fa01a143c0efcfbb001238140d481de8a1f4b640048e05032a143a96cce05018e002484b83db072a065482f814f03524204854907101aa42ac96584750f8a208c3a980fd05124bcc0bc40d5829e03523efc809108e1f7a968c3930a7e4b4295ac75b0709428e1ca90a2819b0334267445188a24ad21d2c3930749496e1a68328830301ac0a782bb030147960c9905ea15300240d38e049d7f053c75f50a388da0eea029c0532146053c82f50a5829e0abc90747eb88ee12c43f5883d0ffd428e029805120be403475fc2ad241d204e03492228f83111c1e4d2ed0fbd03562c592fe80ef01bc9104009902601dc1e790a30afe0e6c8f283c920e21f04851925b0d9242ac75f82930aee015c36590a90c161a6c850846f0cd620ec3d4875701fa00242f885f7214e42942a180d487933afc85188130afe0e6c03b83cf031a0f2292dd0a3102615fc1cd8077079e496c1e4c3c91c09496e851881324b601da241c4832639496e983925aa59f0e6c96751e5a3ca403290ec39b00da12141e54ebfa146204c2bf839b00ee0f3c75f905e8f83204c851857f00ee0f3c1cd87c10793018c1e447c1a43a1f02967c3cf0791496e84683df2141487685188130afe0e6c03b83cf1d7f01bc1e440d58ade0352409c8131d7e381402e8f4a9d7f425c03b83d92141204e84b807721420f4484683cf07b2204c70248318a92110c3174813807e01fa3cec8510f3a0c2206ac5a50cd620c441d88410f52204c3ab8519000e03f203bc07701aa01a47a547c1a0be496c70240d580ee1f0408e80d49073031c410c43f006a036206ad0a301aa01da3a4c44109511cae1a482848a17183c34740d5a12e142c82f85791c0a1f0406a869b0d921b2c85090ab21524c5c235860b0f8e201441c866b0526487206ac7c10226142c82f87c1009e003480680711c0a425c2bc8395214211b41dd87c510461d4c3e188410e92052c08c8fbb005e031c07e818d051241c41c7872b05ea3afc12980d5024e4a723e0d0971042018482f85792102017c806828d072a013c3e0528784be110c06c525b83224202417c47505224b3a410ce0521020644287d05f0a17019c7a54461869a09f203bd0a300ee381491e80771c0a428c08e81112102425c285900d08c24284236805907ea423492d92d288c30a2414684608a17143c840805900fe004c01f803b211a3eec285869b1042428482f846d0b0205fc144882e8a1701fc01d8fbb007e42340098059072a4284236850b20be0a3492dc6c1105d142e2c0817f0b420a2429c850aa47b0e6c2bf83ef079120fe0a7920e906b19fc1614461a0be053c92d445d88ba12d423048338f7e18ba417c0c7087e03f425487f98eae1ea43fc4821a1020a342bc8059072a1f06850846d07761f14411875301fa031c969474f8cfe12321d9c3990765199e26284bf090d175e29b81b70bb6086a288c03900fd143e088900c8a1700d421f80c7074a03f43db82ab907e1d3a03bd0a300ee0aac287850b0d9642a42a18549214a423498f8ebf01764c3a285c0770afe0aac29c850d0a12142c03985a1260e42348508545214a4c2c2f485f72156429c838818d04561a9c380905f0bae48f44108289106a20cc333450fa102143c03b857f250d143e03b82ab03464c6c838407780ee1a6c84b805521424c0436486cb21561f04854448f873201141d84077a5b2417c0c89081212e42844179071071e01dc02a82ab0a22143c2848113201a11b41dd87c510461d4c2478ebf0e560a2497d52d9a5b220be05d8f4b252a3afa155c2ab0d3601dc98090a10d9642a403a92f9212e1b24855857f25fa41c4974905f243a15dc2378293105d4ba62bf814f24be4ba40bf900d214e0a24237856f105d4bf60c692fd20bd4be636490ab0d9642a4850869b0f834bac23587c1107e1fbc254844125f14c069809080a50f0e6c2cf83c8905f182c3358831105e210441f87b90fde4a1a334c7010cd14a1e94392db26054bf60a792fca43b044c80647c98f7210fc42087f109590aae2478ebf017641c41559307211a17dc20490a48557123c75f80bb20e24c8c82f819121020e3c0a5807700ea425c2bc872b055642ac84b85f1214e1d34380811321421234235877b8d4e2eba155c19121024c2c3bd82aa8e570e5417a82530232044c8508fbb201a11b406383bb0f86210439587490016024406a477b83e615e41ca814b05120ac40b7900d0ef61ea43e483bb08da4282155c57d071e08fc90e82f505560d2408c908d03de0e6418e815103664b54142521d8af20e5414482b1201a04648508fbb08da)) (q (ReplayFast.packedGroup 6 0x4e162aa8160a70705840af851b001a05f29c0c06d078d4dfe04d822726fb04f49bdc0c126f31d0c3b55377887e12b492280350f7a414a905c43f006a482c1d253758aaa4dce01e8162a4c30fbc930525b8caa193c122925a8197032c128537180d23eea968c44325a109e6007808904f2059241bc067106d00be01783df20a54dbe0218162a6b715849ad5175808e45d29b6c00d02c9184e3098250a6d705f441d882ca6d3011c2af827b02c94d9e3f48476a6cb01141d753638ac2012c1da5361810e478a9afc52d0a3a19529aec27502c94d6e02583b2a6b3081c955535783b618029aac06501614d462a983f1091d1ece02487b2a69f104499ac7cf0ff536a62a98da8a393118c91151758aaa45161398164a20b01b43ba50bb8afe4412809c0ef05013ec612282c09e4b01a43ba4e7d8d960bd2138d0131cfa09c47d891c9228a3c9402190bb033245d28a2d0131cfa4cd405d9144a66b3ec49a7510587d60a1a7d8c00d001e404c73e8195034e44148a28fb1237b081c0595175a66a45126d4c3e707610a862c6817c84e3404c73e8da91b4e46f47d89351239206540d481a7034244148ba91452176019c103817902fa0a84153851b02ca058c138935383a20ca29a8d3510bf645129a8d0131cfa36a46d3818d0332441485d806726914d3e99a91c8a69b157c0b2534b848a0dcc160532f8966122a996c34923e54be607791daa39b040406751c5807a01849a451ad8aaa058a829c43f0749404e0888fb120a60174996914500fe00f485d81972025414e7d8805d265a451482991ad07de0fb48e48601031e20dc8825053a38a414c1e7805908da4cbc8e4856b239a4b7c1dd51cda65a45140d2819b22ea42ec93591cd0d6e4be29a4c5810aaa4d1e416817d02ca20ec0b153458ac205929a1c31703d94d0601f83f300fd4cfe2b08162a67b076c0b1523d80c648f2996d32d1f614cee851846d0e631cc43e241df872a077c8515339871e08fa99bc03d02bd4cd62fd91bca667018c3ba533180c60fbc03f532da0264cb48e48193220a081c05a532da65a4cbe1fb91bca65b017403f803d217604748ba819f030a47248389104a02704748ba4837842620da807d00f08da404a851c05921454cae30592db0cd61ffc3de500788da401a994c36d07214c8e3c0879ea6431e8c404531f848a09f298ec58b02f94c6e3528592a62f09348f25311836e14da987c8190b254c2e32386450769427e22a83b48b6316c404281baa017427c80553038f6a480e90185929e5f11b479753018c8e115a924c57d24914bfe21f84a8a5fb49143e252f1a5d611ac97852fb89d21bd297cc53d0b254bce29d8592a5e31f1492284aaa5db161491147c98f921ed2974c6c120d54b562738458a5a70e4418682bca5a315241d252cfa0e611bc83e52cb86160b1a94fc5430dd218c2859c57d0d921682809c4752165403e807846b20254a667a28f4d03263d0293fc4bd0a0d142e2be86c50a1549f612580ce908f211c8429059031e41aa41ec0611079427e236846f213d49ee2a9803f076149a6030807ea15742ac84147b388aa1eca933c063078d49860318824a4bf154c1d8524d89ee141a662ccc3198a133a916c6d70c1e1b528e9c559076142ae85681a520e5214625e845a908f211c83a818b20c5211e0c981a520ad20f610488378b0e05f2413c58d079520962bf83ca9047162c94f40b780ca02da315c3df0c5520561ba927a901b0cec8e9480587324b52401c39525951a8e34f86a290031b7c93f46fb8df649d2378c6d90de105660a4815882df052c0b743bb872a0eea381c6db0e051ed61ee90aa8edf1ed43b747638f6a1d8a3a3c7b50e8d1f4640687d08fef20143fb47c7900a1f1a3aac8050ea91f3e41287ce8e8720943a14791907a1e423d1c8470f451cbe423872e8f9b211c3e6460d90a218323d2c8510f491e4e42887928fff208c41b460d904e183228cc8150a3112c640184b08ffb1ffc25847fb900212c23d2c7fb09611e8e3fe84b086131e9418447a18f420c223cfc7a306111cbe3cf830880171cbc005521f8b0a0f12162c39b058948761ec9316850f0e6c14351e58dc64a62386c4f70e19478e1ce9266a14f0e6493450a18732498284bc06b24bd0836033820c819f048c067461b8dc6186a0ddc15103751c1e37087068e171b84385417d829e05f20bdc14f02f5101e1ce8406826b048409a4167829a059a0b2c14d02c905860a6816082c705340b14179829e05e21d7c399075d0ed61cc83b48b671b942d946f98dbe1be237bc6df0ded1bd636f86f487970e6c1e5425182a60942219c39f0865057e0a6815e8dfb1b7c37e43b187320ec21d6c39907591ea603587a8a11b162490e508180d64bc2838c067264140361ba927c9e9701bc90f4841873249323dcc31d062e0afa3abc0290a5205f2029c429090d00260298111001105fe3078698801300243ab908100a62104806817f1e96016484b858d20e207c6030814f040e05f20bfc75700a62104030817f0f72163496741eb83d60c3c0f848418eae210282fc3dd25a1210682f8009032642023dcc00921024794029817f00c6163492191e302fe014c84083e9211a002429f814f02fe1634029806302fa0824853856721421b0c2c9881910821ee485592d2a41f018c92151e380124204838c1a520e1) (q (ReplayFast.packedGroup 6 0x516e1e783dd23a6340aa2cc03f1a05515e0c48195197600f45e854558916488aa29c1a11975150629f85411a06012c65d545188ea25fa6a5c63f0df118ae2a4862a985b17d42eb48658bae17d468545d786460c440f688650bae345c6058c2d1a0600fc5e8804918ea343c0258cbb038e048426184c9034206740c38d4b1a2633fc66a80d521021604691848b192a20b423789b914ea034c1718a469a9700fc5e8804b1976012425d84c90752116c0d0819d030e344c67f8cd50b024b22616c5d71816102468b45d78bae3032611c3d11b1130369008c609807094c41045d790ca308c2eb8c0d1806102401f8c291a96066c2f78d54981b219461185d718062f842048c290bde066c5f44c03977600fc01e8c030336307c2f78d4a8baf30b46119201034e307c2bd8c1f10ca004c00a8311064607b418c818d0332068c6038c03181a05f42aa852d0bad30b64328c2d034e10246aa804b18c706646644c2d833230b4039946302460494903818d08123382616c1a3184615ec4328311064607b40be8c630bb630b2631c5ef001130b600a8123024a481c2aa928b185a10246934c2d863e132406a8c2c981b0c7c2648c03183e30342aa858101aa14dc616d44f0c3530a6614804b007e2f22614cbd9007a3302611c3230632308c613d2010435308e6118c2718522f24a3181a702fa16046644c29984e308ca318199033605f42c08be880a301449924c279846309c601819b0306307c92b8c06984f2194611803f184e10246604c27807e066c0c184091aaa495c6704c23824a048c9038865007a308c5dd818d180e05f42c081a7183d308e2048bd9031a33840be8581034e3552432c311064607b4a2d945706220c8c0f6812309860c6425d812528c251446318217029e00a44328c23184e515460f92312426230c45f87010e221ba461688b90d8a30a2611c12128b12196a28812110ca02646114c63a8a2049463180af18c1318ea2981250172048c0928c63029e00a41cc945ca8a3519ca288c22a8cf07040e28ccc98c7133426184bb099230e40fa8c62a8c3345ca338c0aa8af515c68b8c0b28c2519e65d8123024a10246858d03073200a40a7852319aa0ec41f99465830e2f42a30cc0b1a2e048c09292070812340aa2dc123024a5182a2bd45b28ae07149008bfaa8c3058c0a685210051515ea2d9457240251726a5cc150812352aa2ecc4908122feaa2bc311064607b4a2b8123024204941cc920700522184a2e946101323052a31d463030606645e65463996e06345e4546187e2517ea2f819b031e32daa2fccc9030633baa2ec12502460e6401485230761516e188832303da515c091812519e6516c014814d28b9516e188832303da515c679945b28bb060c666545b8a42058aa2bc123024a053c014852128ae308ca2d81631999516e09081c128b1515ea2b945b28ba066c60f545da8b617bc60a545b8242070ca2c54578a420484a2b81c528b30264432545586220c8c0f68c0b02460494a2a814f0052066c290945782c6300aa2acc0b031e301aa29c123024a228c4508028a8a3070c601480189da0d34400473188d61cc4975544f84ea0582a26c39f073612229cdc4d5013a04bc9cd943ca89715642ab8456a8930d4c2789423242618cca1d54478dca16be2d784cea88b05440a78214a8871b6c26c87a2a88310a422c543f84f6509aa1ec4d5082150ee2e285bf0a6d50e631d864b0a6d50de293851b0ca950d620183fb0afe488aa19c4d9285d1d1e0608747101d50c611880790189073e26284bf0915072e0e782fb039550be19d942d812e04baa15c4ef0c7e508e1a986f8a72313849c893e2a7c313c49f05065865e0894a114e0b9c1642d40ca9064a85314b432b54278abe059aa12c377043b19dc27c870a8433087418b8218a84706b40e6542188461e92a0fc5e1283150760748458a8371ee410b541986ee48c2a0bc5d503fd50563e7876aa827090c9e654118c4a189c5be540fa22e4e54835540d89d2484aa05c58b02f550263148266a80f10c40675405868e484aa01c4b5091550060338178a7ff039c13e53fd89f249c29fdc08f03914fe62ad8162a7ef190413f53f1a7e207fa9fac55b02c14fce33c870aa7e31db43c653ef82d607e2424c84904c94fb604d8410a7d70c1413253e98f06475409853e782c24f962af855b0df94f8e2dd84e10de14f861a99212a7bf0bfc13253dd8bc24afa9edc6410df14f660b891baa7af1a0c34493d58b8e170429b53c986a24f229e9c67f09154f4627486f8a79f03bc22d53cd86c603ec3308299827e0a649e5c7970ed14f2627493aea78f15741d853c58b0e05ea9e1c5e106ee085c9e0c06704354efe21680cea77b061c86453bb8ec61f929dcc1e7276f156c0b253b581ce0a029d9c42909114ec60b582968f331e2c3cc53af8b92484a9d6d23508311e7e121816b0f3e1e2c0fd52a38db6198c12192a2a75716241e244738db6175420c87d70fb61ce43d1876f10ae04fc2398702a75303ec1dc9237027d4e9e18e81e8a74b10a422b53a3862e07a23f0c7e108894a8e951870284b309643ce53a1866a136c04e939f81a604c29cec58102f54e6e3e7875ea733162490753978fa221329cac55f02c14e4e20384cea723212c9c7c7cf08214e3622d8457271701248e95389808e057a9c3c739082d) (ReplayFast.packedGroup 6 0x417c1ee87b7250a428c69582a1040e31123b9c00d007a01cc0cf8c8f18de30a429f8cc70d860f74905846308da4884661473386220c7c13e8ca7190a34dc6648c1f018e096c6aa854d190a048425d84c908b23614410843f0e66276c3b9809702b123ce08e8123062212ec18f84c9024a308c6428d371956305413e8cc9030a096c677814f00c251c40148d5508b2361421f88f29957047469b8cab1a26062c6774c23823a308c6558cc119aa064c67f4cc1834a063c66d4cab80c2322694d803298c30fe403f4c23823a048c0928c151846067c0c48cdb029e0184a3894750051308e2668123098612ec2648125191e31bc65f8193196e053c030947100521164660839b289a331c21f946b1989305601e8c0d83ba4fe25f6cd7b18460f3c6308d59181a333401b854d182a2fb41fb83ed1b12364c6b5856b033e34ec08a8cab21461f0c90890530236322260acd89182a35ac6308d59181a33342a68c23079e33cc655846d033a34ec0cc8d171b3e51643e19211005e04646444cf3984601cc60a8c6107fe30346668187033a33cc8408d3a982b5154606cc15001a30326d1c6af0e6130566bd8c151b26048409285fb014a00b260ac14d18c235646118d7b0246130c25d84c9024a30545f683ed1b1235ac6d38da308ae10f49ae807b021e00a4655944d28d54d766bd8c23182a2fb46c48da718c235641f68d6b0ad614fc0a683cf02460c4418f8125191200d482987b7250a428c655805f005214840b281150501369e6118d7b182a2fb41f68d6b1b1231846ac853f079e49ac69d86c326d23224905819308d611b46798da70f5232aa60ac58f26ba35ac1cd947718294d7663080730b1e308c945c3b707fd481e2af935c98c335ec61183f317da0fc4091812528f633349038c611829115622a928aa8f735ec61183f317da0fc40d08d9298473034a3e8c2328f6364a611cc231ab2303400684bb099206840d48ccd1a7615840b2935d18ea0ecaa3dcc231ab230340068d7b26a217ec19183111a2e07b40cc91ad1999308e6068c2318c3019c6304c23984651ec68b8cf3031a2fb2a3dd47b1819308e6068c2328fb2fb4a3dc05d18c1308e61183a1181a130c25d84c928f633cc037806b1ad632aca3e8d3b023236242448c8908b211b421f8b76a8fb35ec0d485fb1b2551ee6bd81690bf63052611cc2317da0f7c6c44c23981a018c6118d6aa8f30c8c1888121024a0294054804303d1367e2b885790aea367c6798da704124b62a3bc123024a053c0378028a8cf00e40525455999a061c0d0819d19e6364c6858d3a8417082c05a40b9840e02e2685d0810b02130c264806f28a9340e9ae816518eb09cc22d4c1599e606546c940b9824a019c05c4c0b89860c6491845d78bae17e40164c0780de0a82601c7ad07092eee037858d1d7e5152502c121028d175e09084c30976141c0a345418a8233540d38cee8a8306340ca8d1283bf0bb41c840918bea2f82027c677090d00b6027802d006602445dd8bfb00ce06346034091809e00b405d8bbf005a02ec027803300ce2f840278bcd005a00cc00683230622518c0c78be9235a17d40f6404f805a00cc030805d023a31140c58c38805b00cc6058c3f009e003409084c309920174034806700ca2f446838cd5192a00b40a585791a161504687848907b211b40c88a0519fe024408c81df018e31d22a0cd0f079e15e485181910f8633fc6328195030e04646898cbb18ea15541f88165018e300c68140338bae00cc60a8c2d0a81517e2918028985b156401f83f307611506616854128be00cca3b803d28ce15040d2819b023a32faa3bd46700661504091812500520694a3ac39b098612ec26481170222047422c8c79091232646938d2b1a6610fca35c46d12c1517e0a6814f28bd519ea359467182951ae90083230632086ca358c2d985a3052a2ac0d528a951ce17581070cfe0b02a38c123024a0e6401f8028982b4804629403380662f8460a8540a8df18cc30d546d820e047a613c6330df100cea3383230632309c0198c2d28d7049405c8c5ca8d30b9414054678bd6175aa1fc047287d359600a85369a8f351c1ea83df1ac9351e6a383d91a9d00ce2a081a7006651742a040338066048c092920728ce2f641ee8be4a8cf0494091920728c30f8c1f08d4ea8b714b42e64c1581763052019c541034e2f942a08123024a00cca2d8bd9240e51760cd8bc8a8b7069c2a040338a821af4019545980aa0eea019c1a7034a14fc5dd8bd50066066c0c78bc9179a51643da92db17824da45f9545981aa2fdc2b49202a51709ec07b48658b524a2a2a0c8651a26150467f945903522f42a2cc8651a26150467f9459029a516aa2cc8651a26343c2a08cff0bae5164a2e86c30246049401483990736340c683853f022e044463a8c9508da482aa2ec03d28b7067c65d545987ba5164a2d545787320e6c1ff4541a8ba219468985d71a1e1504a2d8113192a048c092811d28ae00a41cc839b1a0e0ffc236894ea8af515c689545d90ca344c2a081130246130c092944d0052515e0a6814f1976062466a45419a1e219468984c30992515c66a80d51a46517464a848b0a820f3c1eb88271a0d150623786ab0a8204745e845418a82048c09281a11976481c0238d0318ea00bc90492fea8bb048c26184c9055b0ab40858ebf090d)))) (q (q (ReplayFast.packedGroup 6 0x170429b867d1af51e1e6cc8ae30b3e0bc411a86d70c8e2e7c36a869b0db20ccc1e78f9f08c619ec33f84ab02f62d1c3fb82d102d6206c1c290d921b6346c3d590dd0f0e34fa7cfcbab1e77108c6d3d2791b3f1dbc64a4d998b3e0bc436b8647173e137431b86450c3a0ccc4cd89971a7635dc2da86f11b27210c6c4d1d7027935ee1688b469aef17fc11c8a8b013616ec9c84d6b869208e40ae8d59835e07a269fc5cf02d6080269dc5db0bbe14da13cc12504f134be1b193a89a570d9c9bf4c9d86de32725e2c3e31789349e19d939a8f930f743e44cbf8c8e32fa68fc55d0759346e2b392f29a2f10a4a0e4d1386964ed236ec03520a5183636e860c9a1f0cec6624c85869a3212638c33f18e1342e03393589a0f157ca274cff87be4bd267cc03525a133ce19e93e299df15540b2480380b2200a672d1770d3e1ab4355916a853b156c14e4bc18aba2f02670c04b267d336e1a3940c999b13c4a114cc987ea49ea413c06f104d331e9f581c8998b138ca164cc389c64ad4a164cc1908238140f340f381e604d265fc24501ea51a265bc4f706ea1c2a659c32f04660e12657c4df285d30d62718c349833307460c84ce88f711ec09d4cab827a329e9bc80c2993b08ec8f883909933124c8f44c9589b612c2648c4b3097a323e32393ce990b190437b4c7986924e9c13f4c7189ca04ba614c37106ee2ad493c876b0e861d9c3a28c2916a231c40a189f70182089c2718a5f025e4f2419f8b5498e30dc46148b5106e202640a189f698df11ac79d4c6b813227da633c6770da13156271809918a70304622c741187f1f342084c29988a0dc41ab8377156a04f48eb88070ed61ce43a187670f9a13f418b830b016a30a461f850118a616d43e6841f18aa1e8c2058421074210dc5a78c6389de5072629c4fd083e4dfc7468f9f14be10240f788411f1531161b8925c987f1344269813501d22d3a61cc0e9026930d604c812e9853023c5a880c10442107ca1e84190b6a308e2e78602981b0ddc2f0870897ef08ac7b64bf38e161c1c1ab85cf17c34eb409e4bd58cea4c625e8c30506b20a2c1c2430986b208940d6838506120a2e14581f8853b010c0f2816685370a7417f829a979b0ddc05a4bc9a46e04e25e2c53f25ea1adc9014bc18092427a5dfc58b10592dde5bb8bbf034e06547a84bbf9ee206347ae4b779b9a373c0c78dda92bb37340c18dca921b08ac479cf431ea2061c6e74541824604942a04833816a314a418c00d24851dee032810a8ee70444245473380ce4a522d1c01d2521152e1f891d28a83053402180288543183c29b409187ca474a015cbed00560244150854b055a00cc2a080670b46069c62e45a381220a842a0854b055a00cc0338c3e8a97152ca298d128a97069c63142a181220a840168bd117d20ab4a2e4091812200b4156c0430e65024615682a101210ab61508773055a17d400442ad833a066467f85e9055a0c8c18c92d927820352156c319098617a49188d1b210232540a48581029e153c18f84c91a46342c156856f0e02341c2488d1f0c360e5423a860b0a961a7433289870b4614da156cd232102325426184c90d9617a468d8d0f091611bc1564773a8c63354a328cba80572fb42fb802a855b1c043bd40b981f2047a017c04b181900ae5f682a102462ddc3b981550ab630340ee8047289e0034015804b02c2094c01780b918522fa45f28bc117e614fc1ee9053087e1adc3de874b248a20ac41c8831178a182c5fb82b12496042a05cc2ad017220cc0898ca6906706540898c90855b36140ca8cea817302e46428d991aaa152448640b9832a51846388cf910663382017cbed0ee6156c0ee816104a62ddca278c0d0096011c00682a1055a02e406a8bbf005e317462c8c2f18ce3124a30883391e64bd2017cca7193a31ac6518cb3195e1aac29f802f087e182c419490d805e23ce90d88388ee70a844868773054202e45df47738542243447982a1121a1dcc4ae42ad8246130c264806b0f520ab2479c06712b920864798821179123ce5ea88f317d12dde15085f916ed242e4858be9179a064c5ea4b7797c234bc0d48d76921b2ddc4868be88f7f1efc418495d98ba068461a490b921625725e4cd37034232fa410c1a910412dde5bb8cef030e33225bbc195034232da4aecd37032a336a486cbcd03122f22485c1a9032233ba479c19f03522f22410cbe9033a33223b9c12523791cce2ad81e502c50a86088811705421ccc08e877312ba0fdc1fa83ef10420184644907118a5208626184c90912047418c831f057a23cc410818b051a06144868b7708da01ec4854b77899a130c25d84c91a0e3054662490d9a1e3054663490b82460494485890d0051208626484bb08b2048c0928c7119d633944108ce092bb0474399877324d201fc02e8c390316061461f8c15186923ce648818b030a325460a8c8e8ee71dcc6998c791932048c26184bb099204941fa83ef08b2349c2448d2b104310fc236896112ba01ec0144773993234cc26184c900fe018c2448d2b08da1dcc6168d2e8ee734cc63c84bb09921164693843f07a22dda399c00d007217dc01942a1823a23cc01e82a10e6634dc664818519dd1cce399819f032632da399ccbf0312336a150c039007a00fc01587330ee6326463c8d33001a00e4019883d1a7e159c01f8d270056) (q (ReplayFast.packedGroup 6 0x324411c85e1257e0d7433488431096475c3e7948d292f13842dd93ec992308e42f09419257e0d74334859f19221b5c30e86d919e629fca468a770ede52562118c94a927303433a85e1257e167c1bb85ff29261b5c32285cd036e51eaa49cc0d0cea178495f8377292306bca3d548f85a22ab2a46ca5723d229faa45c31d061e0c8c98854898492186a3dfc7bf19f1521e13f8281290b011c0b15483916222d429b5481849218dc93246698cee19a2629c2d112252fde1a491df23ea092429b47b185360df45fb87b118a54fc655d878314c91f4693c836727e11e0e11381ad067a13842dd809b0f261e0c3e8841098a7299427085bb013608c462947b186fa0a6c5fb87b0a8ff1d1486e53e3811e04d23d8c7b128ca4f8a948c6892521315662a8a20a8fb4bd4006803f244610023d8c5e12832051c259833305920d2c073835d026a08d41c2937f0e771cec3d8547b842e4cf410d54778e3e2a1aa3ac1b5043d51c61bb86e10d121a0c988546b84420302988d1f526220ca2a34cadf150e06b43c95465845a08cc51c5463808646b2a16c35b285951861ae813ca8ab01a41ff53cf80ce03529bfc08f01814cf6033882c97ef4dfc99e8bf7044207742fc85f704722aec1b380b51f3a32ac0d0800897ef13842da93cf23ce508c55d92790ece1f3420583a128aa17d45fb5455a4f21dac39c8417076e1d0c11580c300e60ffa9e7c5cf0bc2507455d533da6fe51541358abb28c20d9c93c876b0e861e2c39c93cf016a17f42cf8597267a0dd4593817b27d705ac7ac533d86921b849188709098613e499e82e302324faa9e7cabb04420d242fd80c10186023c04c807313fa105c1718119076e2c9c1ff816b279e07e40d581eea8c309ac55d82210b9e0d9c93c876b0f1608040b582e3164d51569bf826b1576515405a92790ed61d0c2ff860307e208ac7b980c128bb10247b4545584d62aeca29c5cf283b4eb493c537fa6fe507411c822127c70ccc16482f127c5513e2cf8604a85b0d64556541d8b6a0ccc164941d23ce0bc4a11823527c5508e1bb9224a3cf1b8405a8377035e479c9e19294a83b17a42f080b505c60474a06d3c516ed4ffe61a8a10a7f3147c28d8694a7d71a54963824905091e1e3c38284a7c71c7c56f939b06b64cfa9e7c1db26c613bc09a53c18f56475c38f939aa6ff0bc49bf53b5865247d40d98536a5370d2494d539ba4f22b7a9bfc33304d61c7c1648adf26bb08b41ad838526b31eac9a9d1d724f109ae1a486e106ee178411c81af23fe4f0c0f4826b01aa477c261870ea67f47641c2533d869209ac9a95319808a0ed230ac6150a6d4bd620183f900c6488a979c06102f1479e0d783490056479c0f3529b83d209ac1944d3f81ea04d22f2c5e50a6d0a6e1be8b1715ee34fc14d91bca5231a0c29b4d778bc206bc1bb8239043647fc9e186e11aee02c49009295001e4d240f5429b962e2bdc199829b25222a74116835b25362924968c1ad1b124af63be8792a537167c47a88f90b82171c5ea86d4a52316d447a88f9162e0d7409e8c0d0ece19bc33a87cd27aa292427093ec909b10ac22b429b95ee0ccc14d47938b76427a14dcaf706ba167c4269291153a1b5432d86770cf22c3c577816b05a20e143d5879305354a462cf813d1aee1dac524874324f7026c0604d3f962e2bdc1be8d3f237b1c7c58a4d3f85922bdc19988f511f2167c1ae8d3f0cde19d48de93d51492488665991d59b121eaa8decaf705920d7469f867915de19dc587884d1b330e143d591d723d134fe6068d3f153a475c11687ab07090a6e07d829a9aef178411c85fe9a7f303493c8a9c909b088411685ff0bc22a721becb1906fa2edc5b7871f176a167c1788d770dae2edc25c84bb1a7e2a2c11985b506663664425884d109e1e048ea873d21ba28941a5809b039a072c180815519660b448de8b469a7f167c91086d70b8e16d42cf83330c6e3664427873d046a0e1469f86d49aef2edc5b7837d0e3e2ed41788d77028d49a63d68f9f8e8a30d26bbcbb50b3e3e7c54585bb01361b5c2cf83330c3a191431b8d991aee212c571878120c93e7e11a8bb5097612e419992211f3e0e143d591d70b3e1b5c30e86450c6e35dc93c8ae2a49706cc2d94f9f89de2e7c2cf86d906661b5c36a861d0c8a18dc1688d77168e2b8c33f8f9ea4430d6c1ac8ae310762d1a1becbb716de0df490dc71f176947c6021933ca3d303ec09d51bd848a4ffa8bbc0ef08b94376272942ea0e314dc1bf8173057d1e1e18e81ee86fb2edc5b7878705e20df48384d938b5a0ca21bfc6730cfa14da1bec5b50b3e0ccc36b8d9910961e046c9830106b60dfc1be8ae3221e08e4545909f813607326c9c3330b6a167c36b8d931b3141c63c382f10b3e1b5c5b782f120a6167c36c83330c3a191c3228637173e35dc5b78ae31f3e19fc33d8b4702f60b440b590d6a0bf04cc13e50538b3e1b526bbc99b132e34ec6bb4d998c3a191c37884dd173d1e1e2cf8b6f0666266c4cb878706020d6c1bf835915c62d1c17286d70daa187432386450c6e19f45cf8d3b0a6e13746bb85c10b6a2a2c378809b25791e1e2cf8b6f06660bc436b86d50c3a191c3228637173e137411a8d9915c61e1c2da86f110962134427878123aa1cf41c28d3f151606b40e68caf011e28946bdc0e7069604d269fc99b132e) (ReplayFast.packedGroup 6 0x2b7c4868a86a0cb50b45568a57121b41946c4877c84db5194a1694ed04da4884543426da96209b4a75811d267209d448654eda85a488451c490d9ede1a9c7bb92d9121953ae156827c84db09b405a8f670bee53a67c086bd1efd539ea7194e58b924f82a71cbb3285a2d141698ae1045a5386570866926a61eac1c282fb26b34d640fc54df8ece49e2a6ed1ed24dd536e97b813ca9b30344077812d0252137c04b8a76a9af0c5c0f754d58dc21b7c5db54d3866208cc66154d186b22ecc54482d32441533e3d6949b846a0e126bbc331186919a60b58ae086131c5418482e305e20b2419986e704a619a438f8b8716860d6411a8d76a3cf01e4061426b8472178413594230b6a479a184c71506113156917848c973f04141df848c8613051c62a83090dce094c334949b01ce0d2ca678b8b15160d7409e87670ed61f343a18b9f026a023c11980c0a99f17841228d130696039c13e855f240200540b1549b8dce094c334949a973f13bc5cf85bb013652ae1d1840ea9370ccc11a835d027a5284a5540dba93629ba06bc0db0006035aa66c1c902aa0a0a62ac6e704a61c543348309028e1c5438f8c55046a533262ac0e702420d24122837318aa20ec689827d132e266c5da86e30dca157c83854cd8e2a08e4a498b4705a2107c8865493847206bc1bb85e129263032a54c2d1121d0df6204914886130c243738253046a1c541be8ae3171601e4653cca724f152667cf8766a91f0b0c603874ea8ef1b940d98328a4d30d240ae864504fd366654590dd144935de03c873b870a1cec0614c53a4d20e122d8c05d00fd0c266cc8c53061209141ba85d90dc2051c090834b01ce344c19491f504fa16c40dd855f026a008c94892c08613314ca1683091aee28e2184cd9918a651dc05a94650b9e1b9c12986ff0cd2523c18486d50be217bc7b653598f1a1db493c43098cee4d64184548f94ae52060d687d098a71b9c62981d586ea09141a486e1028e048407394a7065219e40ea92c10269314e1a48d990bba176437382530dfe19a40a3812101ce314c46a88d9291e4b4429b824928ff18dc1404c53816a50b41a485dd0bb208b4a3f92d129020c5413e8281029a18dc9e285371226314c0b58f52a9030d2437091f5290214dca4d8950a8ff08b4a4c53fb86920ca413e815b25254ea6322859b0dad4b460ae8645050536666cc92bf25a20dd412293a901ce0d2c13e815502421b8419481ab27525194199871f24622a1c9cd84b30ece04d43bf93faa7531c7ca3f52d19b324afc37394a89b331b9c12986ff0cd23664a32942d0666051c9d48aad25a2295aa63c76702794ea6073834b28ca50b49d48707096604d4047937ca7834deca3053a9a85a4f04a3b8677298e2b1c9d48ad6a98f19dc184c3330db249e43b5876d0f161ce41848a6f298e29fa9e0d42d0f56475c9e0867726b247a456b54cb947243744e754c1a982295aa63c3b9082d36666cc86e704a61bfc33487090e0e0c5425981470692039c09a827d03ca076c20f86029b3308d46cc548f8e3e2b7a6ccd4990cee1b9c12986ff0cd250b41998d99285a4d4c3d5948f29572cc4a4dc0791955523e199949e9b332ab456b948f1b315266a1683330e3e4e6c8eb87ab297e0e12931c429258507de18281f7052d477e091824723bd369e0fc8305053d1c167b39401217d0a6e33489370f620a6c1be87051b4e4fc42f0814724030914090834b01ce344c13e855f28e2058c93180432935369e3348705164e29941b18d77827a210e3b387cd292d1c163d8829b06fa1c1462a94aa8e0b19a43d8829b06fa24cc49b86d90e0a167c36b86d50c8e18dc33b867516b64f545b184231aee369c55d4705964e1b845b582d50e0a0ddc2f08239035e5264a1193c324c6480427c91df16c609049e64705964e0b5455d80b502d63d4c0a3817901ce01ec035811e8cd31ec414d837d0cd2210c38254b78f021d7a382c70528ca531ca3b859f0daa19d405a823f02f652daa3bc3330db251dc38f8adf16864e6c3b591d70eda1e2c3d58308a98f02d411f8f668e0b1b841a494c7297e167c36a86d70cea19bc32281470242039c62994cb0bb21c148fa8536a99704841a486e1299247d491893d50a6e12fc92554c986920c5418b827d029a4f5429b85ff0b66076c25b8134a98f08d4a1694c58666530e8ea8384a98343744f754bf85ba0b445a154bd986a27baa5dcc35139d52e60ad929ca96f3d440c98f70a96b43743b1884f19e552ce08883fea9634aac00692a8a95f182c34f87bea95b16ec04d8ee4a0bf444c374911683ab0d240ea905ea8d31c7c4c64843a956210c38f946506664e6c3b3877f28d152ae42194a9828e529e1a48375048a1b8409080e71a260ca413e815d03aa04d4277864f0a4e1a0c15f82c1294b01ac0be54a380ce05f2a3fd39b150e2884a3f8766a93b193c14048438b3e19e436a4669908619a41be829b293a51dc119835d06661c7c5a1813d2943475c3d5949f85a20e12a4ec5e106ee0d2411c81af284652649e1814724c64a54073949b896604d2a4cc239035e524e8ff948d8b1651ea421c66906fa1ec4421829a98ab09142f083770dc208e40d791df28464f0c900484398aa210c648d1d728c1315637085e12832130c41d824528ee08cc67985bb0e3e18746898c548cd30df43d8829b2926))) (q (ReplayFast.packedGroup 6 0x8ac7a84bf782ee0d5ca77816b02822816a6d89cf067e52ea135c111091907561c4817782ee281413581d527a62dbc502950729dd2816a7f8177140a1b84a768177140a17840bb8bf729fe28140d7948d0e112816a7f8bf727a60754499893702ee28140b98d6b29e928160ea93d3126624dc0bb8a0517ee05dca7f93d303aa2dbc0d794ef28f6162c2c087110daa2daaa83c2f126fd2fde9e981d502ee53fc8ff8933126e28165028bf6a9ff08e40bb54f5a9da1b8c372853683ab0bb40ea47b1848a0af20eac177046e544a0bbd3d302ee075417694fe85370a6c5b541d5a7a653d455d817703aa53bc12982f126fe1ec45a88079023a0b8c9fd8b26a9eb0bb40bb4f3382d63cca9fdc22b02d63842940c5ef07f538c642786f099ab38cc3748e30854302940f3417783aa4f4ca8a8cd5157624cc49b834929ea08ac9408245028e04840738d1328ee09f40ae93fb00d605dc15082c0a7f705f42c0950f04f2541a8eec65b23b94a0655d822b02f650042c0950699ab4f4ca8a8abb03aa33545938245057a24dc088822b2a0a051c08180ff02424fea66ad3d32a2a2aec0ea816b0456051c0738f511f863354032805d0172405266accd519b20d2494092ab0652079c69f826f16b64d8c8668443218154560ea951386920e42a88d50f17ae06945f555079b9e541c7b3550f97a634040d48d14aa1b2b8c32f8f86aa17198488c54f5a5e6018412294f4aa13373c382950783523dc2a82d5051a0109e613c80aeaa0b33640c88bd2aa073d446e781911ecd3cce05a8f509c473d9c799828d1ea107569e981d51c460e3ca7fc2e325b205e4a008b2700d60bc45b5931f16c6198407d8f3e9c47075417181d529de4f4c129838f15762c9c0b594ff16d60474711829b80f22d44388829a9c47386c35e86a70d661c4470e8e231c42540614d857d259153fe17881d5847a0752a7ecdcb1ba2067c6ed54a38b16528aa7dc57d0d2153de02e807f001e02ba91ccc71239f473c05e4f3d8cb61b426f0cde10dd237720ead3d303aa3cf4122814706920484073827d03b6074491c54f582fa162c08882c09e7b2c9c0bd92f302f250042c0806b1e7a03ec98f8b629e7b372479a81a91e7907569e98abb06ce53d45938245057e0af432d80f9026e1db442c81d50baa1c0a0ead3d303aa2dbaa7ad3d3157653dc0a3816b06ce0884a7793d304a6039ca7a8b6f027a1dac3b4878b0f2e080405c87011b4d53d637f94f529f30a6c03c8b50a9ef4f4c55d807306ce53d61108caaa3bb0da48ee537f8e222daa8eec5d526fe477438140f18692056c078827ca9e7091433c82bea9df4f4c5b682ed27a62db41a494ef06da53c611e8390a9df4f4c5b68349168a0d8ca77839106de2b84184813d04561d9c3b587450f1607e417d8141186a288aa77d3d3047a2db2a76c83b29d700ac01694e78b6a51e29fdc34906524fec0759292a9c74f14a058708a9c3018498e54d5843608542c394bf80c220b25fbcd6b0bb6177c69d86e317ed4f4e1bd820e9ad7171c6b5537f8baa080269fc4ef1a7d4c7ea058f4b02f201ac2464669848a49a441d86e329a90c263348b44841f083c1848147263e08cc38c8ccd27c219042e48a86a63f051c0738309069a13c409a820f06be1c6466693e10c821724543832f263e0b24a61531f950e0d7c8ea8cb3297e0ab498f53118db62cdc26d843b0961445605e819103f1427e0d6909e921b0cc46294309841e0d7c1848991132a051c090834b01ce2434544832f0466026c13682f1222a0914689827d0c8a18dc0aa937f15c20dcc83886e50a4a4c429bfc1ad1b121df40e4511586122d14107890d15120d7c65fc2d12441243611a890d028e039c184834b041e0d7c36d9115197e2e7409e876b0ede1d0c9bf8135096a12cc64a84231752041c9e954d5848a20ec1b986e520e144564868309028e083c5a282f101ce4b441a5899513220b44a6a81af04723f3c88a8d1304fa191c9b18b9d221210fc8875115862a092469d9115042e51ec380858b223153565a282d106be5382a68c2fb070952c62da8410a94f10ec74f543195120bc436b859f28622e22900c64701de0a0a486c309041e09b638c8bb2841f09b4486820f0c82529c666864124022a2c5128097069a321437c85b509a235dc9c7d38f0ebd529e13687d1041d4806320834d0df212cca0f420f921a0c24900820f028d48061848b4506b24804544947184664f8e04d937ca673167c200520186122edca49890d84da0bc4184890d048a48043208d13028d48065db8ae106ea19e4116835b057e05a493c876b0f1608042e792be921b09b40a3890d20cb1904666490d86122b841168b45285a0b44a7047d18b923212136c30929aa051c090834b01ce09b412282e31a2609f42af87d11076083c278936f0269083e1228121069653541b983291076039c171827d1a26157c5db899528e20afc10792008fa309b4122814705c6039c1a5827d06121f442788135055a4f823e8c2e3048a039c1a5812129aa2edc5708375294e08b41948a8903560cbc93c87d10ece173c3bf923120ca12cc9f1426d828e0c24486826ca0cb09f4194815503560722486c0e7069624342788135011e08d49e0490d976e2d14a4994d084db051c073834b0612538c278813529ce33349f085b5011e50b4136906505a6) (q (ReplayFast.packedGroup 6 0x20cea5b81c885171d9c3b5872f0f160a2a410c19f21911e363b18e3085bf0dc41c8426f84de0d0416f824506da09f4410878d021a09143d894a305812086137834105be091413e80ef06da03c43708117021a1ec416086890d0619e40be864f002e14742a881bb10420ca23c6c0f105be0db448583670cfa09bc1a0824504fa03bca848117021a1ec41608169029e301c2c5860f02fa00746e88f6510661e347af864f06fe1b143728d930bf93d962fd8f6517820ffa6e8cdcf1ece06747a1490b81e23e0a16fc2df04de03c4a848dd106e2538c05a8e23121653026e8c0b51ba11e362e782010f1a1db409e4f658182030c03c8a6f012e281a7afc5570aa217f2798ce131bf6067c70e4dd185be09bc07895092a2e548c485817b02f21604a05806b25e6146c08f852701de1b54327490b82d6242c7a88f531e823a0c6e682d5033e04447ae8f310bee0a447af8f65038e1b1454342df81e209bc1a082df1ba2091413e80eb0146005c08687b1263a0b026e8c2df011e09bc07895091ba2538c05a8e23298249e43b58743121602f2796d39b02d60b547a94e2395c22ab4a65836329b5374613780f1011e5424a8b952306c219f405e8e23001e00340578dd09c47023c07895092a2e548c1b0867d017a4acc05180171ba305e4485c16b1ea606747a0467d9b121cfa16fc0f104de54241a0831506ae0db413e80eb2566028c00b81792a1a03c41b683712a460e240868e2284df03c42af827b02c6003c006803d2a2a00541378ce1029a02bc6e8867d05be242c0be85870d121c22485c2bf0d064a4432785d924e212f425984588cfb37442af80f102c6003c00680af04f600f4a8a826f19c20d0416f867d02fa149c292864f03761e6c19484c9097611623cdc4c70972116233ec0f10f620afc083860f0d1e142c29281bb121619f462383288cfb242c9f58c3d06510b7e1bd82df02fa495c33e86d485bf1a6c1448253057e1b1416f8f811e5a3de43e48f7e85bf0b7c3cd921124924fae0c981911bb549267948f551eba1ed47ad4f8395c60daca864dd18abe03c40b1800f001a02bc01e80432a2a05e4a818f8327d6546c92494c12a3a3e046e881951ea553065a294c12a4b4d4c3ac52498be249c438484f92491546e4e78aad14722b7c04b82d51d0d4faea8195172a4605ac7a98f590bf654727c1c0f10abe058c01e8043001e0034057827b0022545467081551f060874085811e9f0705e4a8195091f0616d42fc951b27d6548aa8dcae1139e28e4a6580970ebe1e040e54f8382f2545ca91951b2a3a3e0c74384091ef1546e0bc95030bf6546c7be5523968a53045a395218eb2547e1b48d88aa3b05ac7ae81a91b99546e0bc95030bf654667ac81911bad545e5568ae306ca5432a8ac36d02f202bc1c49503aa12540aa89c0971d09543657094db2995542611582311471541e2c586cea9ff1984a76c42308f54aae955800d25394ef6a769075277a38baa76d4ed032a068482b54f9830e3b3a0bbc363195503c607885c927c205daa7ac05d00c20852a78c10327b105de0bb8146a22b30d404c82fb222953be11a822b15754e8e9d18390a9db37f40c48e1082ef0bb41a4817726230dbc11b839082ef0d240bb8a0586e253c2108c3490c96172c37b4177847a05dc07883490b9220041c893e10dee0c5c1ab836d03d207b45568b4702b609ec9b1813d04564a74795876f26223da20bbc28902ee03c40bd93c50b0207562e485fe82ef05dc078412b813204aa0bbc14105120d242e487d124260e4437b84b7062e18ec32581e903da05340ad80a5253a008ca008adf05aa05dc8fc950c82ef180c2ff85b30a6e165c20f40f1a7a605dc0ea836f01e20ddca7640f182ee07541b7814729de05dc0ea836f27a6138418a8d1301ce03c4502821106e620fc1bb8b6f126624dc1ab83170db204f43b387a308421c445b5864716b6108c5b194f500d61ea40808487005212fc04f808ca9eb20fc08f8bbf891a01845df54c9867e30d2502c1d527a653bc0bb835706de0ddc0a38349062a039c13e8d13047224dc4998b6f02ba04f43888b6b0c6e34ec10c864726c61dbc36c8a04a97b068c0d3818d21b1281618a8d130c8e2d6c49b8a0529922d4403c83a3297a389aa64c3151a2618dc1a480e704fa05742cf83ff0daa1624a6454bd80f20e8c71b949583163852502c3151a26191c5ad86370692039c13e815d01e224dc02e807f0b3e532436a867b292a2d8a0ead3d302ee07541b894ef0dfe094c55d94f904560d5c65541d5a9de4f4c0ea94bd02ee4f4c0ea8abb045628141ab8379028e0adc073948d023d2a9e19f8aa6940b07549e98a0529db53bca5ed50716dd28169e981d5140a0884499893702ee0d5c18b831506920de40a380f101ce09f40ed8135096e523408f80ff020600a405a808ca91b01cc6555401845605ac7a84a05a7a6075455d8933126e05dc1ab8317062a0d241bc8147027a0b8c68980e70ed609f43a1815d0456281405a950297ef165436a4a0585c60d240398111017a0b0c047860f03da34fc9ea867d0c9d07560bb838702ee0db45fb816903aa53bc0bd940125e616041b6835702822814115950897ef05dc1b6835729de2fdc09e87670e8a05044f7833f29792fde0bb81d517ee02d41ab94ef0282523450254bb885e19c431b9488a91b) (ReplayFast.packedGroup 6 0x50260699408aa47160499e551d8c861b5aa8bc33709be034c096551582ae3b6432c906aa3d30d8c8f455098a3619429a2c04b2689541e3ae879104c50a6607d8298aa07004412855018aa21942a66cb190e2a2bdaa56d4ad15de0b5c59354ad859a0b4457b4d7b813218c2133d20504cd1e3632185368c63139419f878d18e118b60f681e90bcb010c9a6450d8042004c052420f8086010413e41cda5ee343a078c6310a1a18b206dc5e30bc902e607880b9069a52b40e680db048a0b8c6bd40db81b6083c05c880116b6136ca5693e10b6a07340478b2727d6505aa56c0db028d528e77786bd1de135ee0998d7aa8eb005c00680a6a63b008c00a80a281b7036c1b780b9069a08ec0ef521ba99a00f413e40b981724c74a8a4f3d8a52160ca3a80289a272fd43748bee8173036c05c8373048a4c740a382e31a26083c090834b01ce24dc499866d271e41c4499893724364a446064843877a100214dc359070902e698e820f01722db479e8253053502e698e8f3d028e083c1788073164e039c05c836316da03c45328843027551ae2aa855105053cf698e820f164e3cf41108176a63b3cf411d80da9e7b51ac79e80f104a6083c178811d14ca08c45b58b6d053638b435986bd0d4e4c747198e2f2a0238d2a35c2ed1e7948a629685250d293cf691495152452083ca3592291e7a528c06d80f114ca0d2c1b98121048a19b4073938f04fa53342e6804329593cf691495152a06092418e95092452036c1078f3d0bc2085ca8b951d0bc2541aa8bcb2706c603c4a8b8a64aa3b506438484f92a37162c34a4f3da452083c593836301e22994a81831d2a12036c5b7951b2a2e541c2e794170eda216479e8702aa0f085ca3d85952a0d546e9149358aa2f187409e8767108a33caa81d2292a0654561078b6caa0748a4a81946aaa1b24cc38a8996aa0703c41078b2706c6540aa84d22928d60c541ab820f16da03c4a81c13d0ece211468994b714c948a6a35834b2452036aa6cd11320d6071c76c53cba7960a52399c21b0e66085aa22c0b12889533613e938f02c551aea35820f16da03c453289fd21ba1d7ca63c7cf292d53061b286630e0552de30e8cf2a0e30914322863720e119b6372866c80d74fcc0358214a94703c4107948784622992a35c0db28cb0d04914541786c604f29f9c21b042a4fc62c3882ca6ff0d349ed5359a4364dfa06dc0f127e230fc06d820f05c64d629f8c2ed01b5187e30f8728a6ff2edc136c26d16d9486e98e921aa6b32aec5328b27035a0d9c0b59358a6df183c8fe864e81eb191c27780f49af74e3c9b7827c839b13c46bd40db839a083c9bf80db27c216d440081cd01e22aec5328b5b09b6026c93c93eba82a10429bfc1cd041e4dfa9e9c37527e54e3e13e855f05014dfe0e68b6d01e24fc290dd21b16dd44561b49114a63b1c549bf4c3fa8ca30fc55d52bd95121c5454552498d523dfa07ac0f523b5477613f855b290d3e0e04d85bb0395374642c87028d9f06b43c9426fa6f202f20e6c14101b7073498e826f01b60d3437c84b30dee3e0c06d826f069a1bdc2e280f1039a26ec04d80a9139e089c5128dd10bee521c12289ef02d647743678a210cbe0b5477a4dd181b609bc1a68801039a273c07889bb07220c549248dd0987f08b41138a64839b4af461f80db069a09bc40086f70b6a07349f54c3f81b60d3413788010dee1be42da84b3257a073461f8f8385be17b493841cd8676025c11381ad1f0652dc0e64c3fa57a09bc06d834d0df2134437b85b501e22a2c1b494c7013230fa95ec26f01b60d3437c84d10dee16d440080f11472025c9c78f82a57705a415f40db81b6288c07889bb067a273c0d6822726a64af288ac13d0ed61e2c88a40dba7a6036a796c0971c4706b40e440db81e2036c95d490b8cf20b0206dc34104de03c4485837105be088405a80db1c46505c0d694a328d609148eb94c129c63cb2a0bc0f1282d532e19f9431a93249e2711c26f01e22b8451c94cb1c461d6412291d7294630ee180813c81b709bc07892490482091471194c129c60d840b58c3b1b32036c19d81ad0f3a51aa6ccc59f0dad242e1a0890b28623662a35c097067603c43ac877d29b253326ccc26f01e20d9ca358227035a528c1208d99035a0cec36d872f298d528e04b833b01e209fc140815510665362a35c0f115122a1c3888a8aa863242c1a0826f01e249241b3867d0482505c0d694311b332edca6d8d98a863025c19d80f10db61e743ac90dd2861505e1b38a8927ff04f49cdc33f2931492613f828101d646b436b426f84de492498ec20f13f9492698e864d04de4e6c9f5833b012e089c0d68f830ebe1e040e685b5069a484c2689248a7d703c41078a64a737083c55d531d84de03c410792bb96da2aec53284e52493089c406511586d2505a3c9c33d19e64aec3c94f658b121a4213cc36106d22d1a137c26f04f234ac7b24dd18152089c1b69115144227bc04d82d51ba144561b394db1f070cec65793fe9ecb09e43268341139e2b3c04b8caf0ebe1d0c7b2837128d60e427b2c9cf195e1d648eb8ae31c630dac09e4dd187123b6213cc0f1147226ec054827924f1364e2c5869084f31d9c3a28c3505f61dac3c58743013203c451c83670c961b7ca8480bd03f244540b4816b030e3b647438a571d760e243d8806504f1))))) (q (q (q (ReplayFast.packedGroup 6 0x127c4b04757829e1d5ab2ccd0f14a1091e06f8246a18b38ac0c390c4a92b5254868818d1c6d52560d19494acaf389c8608191221159562ae83b4aca72a44a6489c082bb07ac0ae85a0aca3005c00680a2ac9f163429b564d95a6124c56d564b96be124c5b356499ede591e6ec80bb1d1d59163d48486ac8706840c390f2837306e42d956419c6e0f4c71c563fa29a0f548ac47878f0e0ebab1ed6272c53391cb148e6aac335864735818f1c350f2e28d83caac77089c5355639845a08cc51f563796ae127c5b05635862a0c2c13f401f803e004405356338306066470c54b9869207a4a5c81ecac6313c437e5511832a3362a87d5112a1d34fe1a58d3ea74f02940ad93a7041d5896b039624ac5f10b4085562d89b22032a88d5110346069c69c54bd8a1a079a864d4bd219158ae198812eac4f589c8c583d5234158a61e98e54ac4f0f6c1f0917aac4b443c716819d20e5588e2ad85cc848f10c41235621820e1ec2b0fc841075a429c2ae8282ac3b38ac0c890c4a5bb155c96e85ccac3715442aa827eac3306340d390f8ac2f154c1d9561589ae134c5af56138cbe198c5b256118132280ab07d02d22da0a4c86b478780961e1ab06c65f13d92e66b06849b09422e62b06cbaf09262e8ab05d073218e061c71654bda97a582c0c781a51c25582ea5e8e1d031638faa2dc51f28b558262e283b4ac0f581c70d81831c0d581e0cc818d20c158161d880130a6d580e119822d114158068f4892ca6e7148c29885cca39b156c9b94247848e4732affc31523c957f611a822b15694ed61a493b4abf710bc340848aa2c7135c26c84d314290df61be9162abf3299c68789feabef2cac8f48b66a8bf517c1da55f58e8a343aaf9d19723620f6c73055f18ab20eb298cc559263157be18a830b050957b6a3c8032abd7018caf4c03d00fd418e3b2813a9e6300f42d84e099c124214831818903423cc2842ce090352064c79850639bfe065482c4e099c12418c0c2819d1e61418e86c81871c7d3826842906303223822af3d5e72bd206240d08e1aabd3381c0ca9060abcf42b4735818721f157962ae864e8f0f0d2402280490f0d578e18e830f050931e61a4815d0aa207a463c831d02320a12864d5e3217e43240d48e10abc7578c71781931c49578e0ca81912221574eae98b6509422d62af0c24701be033aaefc5552165577603280670f61576e1138ab8abb308d411582311461575e293851b0c9d5756032805d023d4ec61b093b0aba7126c2498b5caba30a04307949da71e52729c8c5bb067a4e4234ac5330a521a52ae7d5172b9b4bdc8f455cb8032003407b478d8c6a1e32ae4c5330a421952aa1c4ed2a8507ee11181ad03f5553e25d954f0055571e27692770df157163139572ab87090cabf554185965504a0b4205856a0812a74c12129d1564692a95a6a9d313c4a6e54098abe19427d5cfab28122c5a7d5c6252b21345e2778d16841b08349894f859f0a1ad43608faa9f0b3dfc3598f84a2cb53a43609164aa4f55c4a938536aac7558c58b55c189de1162adfd34d02ca156c37b55bd80724a72991c00f264556ee08e93bcab73003c00680b0ab6f059400c851f04a118568f68615099d56d616b82db16d5549e2d18023015d53f6a7e81a92a4d56ce7a28f81034253f2903cf531e8a06247c04d65a40e157c6b255b184a20ca22e5c5cb2b5f18f437b55ada72a4fd437a55aba0e61af483a429986c60b341218298ab530b9c1c855a78c2e0942ad2c65b2b47090cad0c3630531567e2769212a73f0cdc26f939eab3b13b422b42578aae195a12ac647202504c612a82570261566e1b782372ad9566608e83fe81e713bc1a780a101e5565e08e86d4ab2b0624731559386d204f2ac8c623160d563e9ca93f50ded56361a3955f86da557aac5c3471a955626196832f1491561e338842f090d56167168e2f07ae38a2ac1c6710cf64f52ac0c36306d62d1aabfc1ad066a1cbaabec5d5083155ee19c86f0aaf3149c97152bb822e04d227dc4fb099d09063b3876b0e5e1e2c12092bb03f15266a4c813c984f0d44613557785964cfaa22c02100365112abac351065155ce19b955d2a2d55c6010801b015d55be33b92d6a813189c5ce476184861d82902c3372a2e4814a0446198c3210c4128556d85e60e42aadc5c90c5a1bdaaacd55915ee556c5775559aada556caac556d96d60b3c593556b849a0afa132c24304c905fe36a817f0dad55a61289567803e004405255658b6a1874378556385962d12ab0c67f0da95436a868990a99b533458b555f85d20e426a5c4ed1a9555760698266aab70b2c1698b14aab30b645a15541a3ae5502aabc0210026028aaaac30f0e65554e3078690aaa3138c208554f8b6a5012aa6c4ed0df1552e1a386f8aa9318f437a55478afe14daaa2c63f0dad550e31f86f4a6470034059425784b6095c99181c884ab0cd412a4cc584861d8466251d9a3b247a2aa0c7ab196554fe2e785feaa7b173c2da85feaa07185ca8151bda37a2bdaa9dc2cb168d54e61ac8cb2837f06fc3ce42558eb21d7c3ce8781060a09540e455378ab60802a9ac171042954ce0f49531808633baa97c63523c91ee610187b8aa5b475c7185515812e5452100c03d02c907f6100830103f9523e33f8107291d54ae2aa81eaaa5317dc36a5527833a3d32796c1571e59) (q (ReplayFast.packedGroup 6 0x417e0c681a319da420469a4d1d8b46167c2fd82c70aaa0edc25c84c7029a317c22b95051a3a417c2fa8270a0bf1b9419286e309820c6c36f86e1098e15f4348868f104614dca2685f50bde0ac46c58da5042e417aa82c3b70dc6130437084c71a0a3584411818d19c534762da84c70972155462f84570bf60b1c1db86e5064a1b8c260831b0dbe1b840a68d1d0afa1a4434788230a6e51342f782b1042e541482f8cfb031a3482a82cd11031a33b282fc43d12d625c446986bb0456417a68ec5a3098e12e42aa8c5f08ae05346c88daf087a165c37286e30a6e1acc4b54d01898e12e422b84c1076e121c6d28d5b1b1631d41384c5f8dc61b7c9b4879b0c9d1aa62048c188b470b1c35485fb0bea01cc2d185810afa16546808d192a0a349462f96bd1a4134062be8581031a068c67a8cfd19be317cb5e8cfa8b47155462186e50dc60c4c18d86df0dc2053429b85a10b46255c4ad953105e20e4438a89228d5315542f782c718861b9437186df029a17ec68e85f51b4206340d18cf71a82160496485371b561ba44ab45a38aaa1b9419286e30626053429b85f5002a07b40b142c78bea0b1c3548bee858f155437286e306260c6c190803d07ee3cc403f805f2d5a168c2fd857d0b2a0b1c08e83912da2336469296b71a0131d621e86a108d62e52354cbdb0aaa310c37286e309721b7c370814d0bf617bc5f88409177a54c43548bf90afa14dc63a93690a161b14a20864e98eb1b7c5fa8d1312ae167c4cf86b317cd1aa65ed8c4309721b7c37084c70e021aa48ba827508be2f0c5fa8d1308862e92354cbd306260c6c3708bd707221aa41c18b570b3e2dca621c3cf2d72310c42096b498bf1c0436f86e10d3a1ba42ca8bb898875ae401e8c4319de4d1462f96b11ad1317eb5c8c43268a00f46778c5f07a65b3a62fd6b11aad310eb5c83cf18862104b644c43abd20174b5c8c512bd2018462183d718be064c6764c5fad720f3c25c84c72d625acc9ad926b18e9310eaf4805d188617ec62f4c43abd20174030811d18865b4661e818b188d5b3e1e88d86abd30f3caf456c99a9a35d41e88d62ad730f3cb5c95eb2d915b36192831302be05942ad81ecad735b34b6396b91aae0f3c42056cdad720f3c0ca8841245e338ab65c5f91a095b26b5c83cf10822f6ab5cd6b907c20f3c1ee95eb17cd5ae6b6396b917d60f3caf556c7829a1554aa356bb8be65aeab62c6b71a69593e37286e30736593ab61c6e30dc2162c3474f658dc61b847b256c187a633e2b5ec6e30dbe5af2b5fcd710d3e35cab5ec27528115aee372832506361b842c29371042a179aaa3c6e50dc60e6caa3445580961152b5cc3df1b0d5ade14786df0dc21aa45948b490e2a2d2ab5ad6b517ce359c1ea8d52ad6b5ad45ed83d91a915ad61e883df17bd5ace69a83d71a595ac6b5883d307ae354ab58cd6707ba3522b57c11119515aa6696805b19bd4d06674805b1ac51ab635686ab1a694b9637286e3029a0e642b085369dab15ac2b68ce69d5314fc29e8d5e9a0f17bc0548ea91d2217bc75480a9083a341c6e185f3106e02a47698ee31e62060c7614ecd831e36da754cd0701523aa46d88d0701523aa4b54818f106e36da754d341083a42a40548d072d5217ac75490a91d9a21040cd818f1d6d3b3676683d307ae3bea766cef707ba3c02754c0a91d52063c76a4ea99d52063c7664ea98ad614ec0c78ea925ca3b42754c1111da2428c7545341883a42a40548d072d5217acb5693412d5e15ac0cd8ec50a763b0435e8593102e4a1485181111d4d5abeb56819b1d794d0603096af07ae0f749a08ef6ad5f018478083d326823beab56c0612bd15aa62f98db90be610742f58ee50a765aa476488371d095aa6b548ee121523b742b686bd0b26205c94290a302223aaab55d2e121455aa68548edd07ae3b82683c0a90bde17cc68396a91dc6065476456a9834e17bc0548d07031a3b4ab53c55d2ce5341e05485ef0be6107491788371d2206840d381a91db23ae476e8d07108215ac7738edb178a3b82b52c2ef24815a8e23585750cd55a8636292b0ad3f09cc32c4dd186d249e42ea876d1ba14f6e1a684e927b55a7601885450749179613a85e4863f0c7c18c82bcad370a3447354a9a95224cab4cc1db19c15a5e23684a8a51f15e494756958ae21ca201bc03702b15a4e88b843d22115a461dc8e54ad1f1d14553508d86160c34846882705795a360c28e18ad17389c1e88e289c6f38dc1e88e389c2b385c1e88e14ad13034422e56879c020f44701568587aa423ab41c4f527655a06273927f08ad59feb288510acfb01840be567b904e19fc41f53a386864e8ab3cce6d0dd239c2b3bc7d90a0159d61a386f6ace7139c8ed567185e63662b37caa725ee04eab36c24505c6404ab35c3770e1159a60ab8008accf15fc1e255b3866e04b2a7ed4fd2b654db60bd81790a364db2a79c2e529e5075611e81d48257138c09545cb86a2172ab32c323005616d418881ec8f3f0d843cf4cc7866a331a951c365254511ce1b58472a6571a849954cc38676330ab05c3651549581eb03960aacc719fc243566186be0d6c1ac8ab29eb73d6c7d481f51edd1d3e083874eacbf0c2c160545fa8ae517c2014b85acbe2e142498b7cacbf126424f8b96acbb25844a784931299596e2c48698a4030bc490049618932) (ReplayFast.packedGroup 6 0x155457f91f116fb102460b4aff816e180c05b8d7d0aaa310c37283250dc60c4c18d86df0dc205342bd8537002a46b42f88d0d03da2bfc69883910706250c491894b0e222c462cf893c95ff152405b84b90dbe131c8ba85e51902117c6c084430fcf1ba44b8479b8412161c2f345d1828202a22d1c253295d152605b8d4c83bb1b9436f855b03ba1732284c79b0dc61b7c32786570d361b1436582531aea360c698843f0009132e37286e3029a15542cb8536858f039c05440b789960b1c62186e30dbe02dc2848d5717d601542a485a30abe4da43cd8c870cae10fc13a811f0e6234e46ce81910f5233c22d1c549058e14246ab80b717d6132c1db83ff188612e436f84c708ae366c21e8cff16fa1edc3de9285248a4874b4b8d9d19521ea4678818d1a2a17e43748d948a930b1c2848d5709960edc05b83ff188612e436f84c70d36152422b8d9b28221aec21e86a115fe34e46ce82730ba2321a284c0b709960edc37184c10dc2131c284869b0d6e1aac2a48bf51b5e06544118cfa8a93157c62f45098ad602dc2658c430a122f6c0ca81a719c634142f985f91aba356c68d8817250a48748518d610f52327a284c5090ad60b1c26580b70dc61b7c2a485a30eef157c9b486dd84ea1e6c32b45a3858e132c05b856b0a12152429f8c430b46156c2fc905f0dba2fd45e1874ba40633e236ec1a7178a34822d1c4cb098e12e422b82c7016e0edc1ff8c430b461b745fa81a71a411b7636e86a997de069c68c45a3899615ac05b85a31b4a2f145f745a38996131c25c8457058e02dc1db83ff0d521d2c2d18bf48e97310c36ec6df0d5b10f43748b7c8d53132c26384b908ae0b1c1db83ff18861b7c3548bf5087a344c5be46a98d5210246158d0b18d11aa62b58bc48a93543c5eb85f91a7a15245e28d428a93157c8f88409181d14262b582c7099602dc62182c90352064c0d286c32a1e2f6c5e791450a12157c8f88409177914265ed82c9076e0ffc25c84c708ae2fd421e933b16f62f1c3d486d2816f132c1638c43007a15242af936918be49ac0b18509016e1ab463d81a518ee17e40ed8c8b0812300205bcc43058e132c2a493690abe317c93585090ad61a6c69486a9032606946718d05107a357468d8817250a428c64f8c4b040e02da356cc43058e132c2a493690abe317c284856b0d3614fc98145098d36355c643843f022232a4236933b0a12482a002c46b000a368a2a4c4cb058e310c25c84c708ae1ab46ab8d9b0dba5abc69c86bb0a9211b49058117190d1b7621e8549076e310c26086df098e046c64386dd0f7a1d2c9228115091232a423692ff107218945cb46ad8996310c2b58ea90d5a357c3f390a31962045435684cb188615ac7548d5f0fce428c6588d430326069467d8d210f5217e43bb8da48fcf310c3e187c72422206c36e8c8d0236350c0c981a50d8633ec69085f9107a369468d8daa8d5b3aa42b584cb18861adcb5586ad09961adc75487e702221ffe649819319351f9e2b584cb18861f9c08a811b260631b23f3c115193d1ab626586b71d5215ac26384b908ae0b1c62186ad0fce428c3e287ff162210f42208d6118fa182cb518289052252fc694851b20bd2c4623684c1076e131c24386cd17291f9e26083b70996131c25c84571d521ab424386b7058e1f9c08a8cb508d61b3436f8bad172a18a421e8441162209cc63e47e78996131c25c84571d521ab435b82c70da61f9c0d28bfd18651f9e26083b7098e121c6a287e71a5130ce63a8d2497fb0b1c36985f90eee34023f3c46b28991dde01e831306421ddc087828102ca057c28d81db03e22ff42048c4a8eef0c6c19082c11866081c97946ad8ad6132c621882f0b161ea435690a31936069464b81f118651ab626586b70ad6310c97046a99a52356c0d296ca8997132c3548d1d1a6a36440d48193034a2f9c6768d110b1607c462d461f8fce14022e8cd570a92320c678805b0af2052c1ca84b90dbe1b8426380d1088633e422f87b70eee4a14356928f0b06118c6cb8693051205bc2ea85d11746187c5d24c838dc61b842c582af0d211ab637186e10d1e1a4423182af251e33c2354c4cb058e361c6c8856b2636363c6a98d8718861aa43568c8325b22f9a98dc6c72d794b661399389032a069c6768d1104724b62356cd53188649ac6c786a90236320a354c53f19f2484440c85758d62164a265c575058e310c6c38d530a7e132c65288030f8e206c98d44cb9aa60b1c6c386ad2a0a2f9c26584c10972131c0ca81a719da344484b85f90a36362c8f886a88d5b15d416383b71886354c6c38d350d5a14fc0c9859319da205c9428803194a52cc0d496ad17cd54166a9853f0aea310c9358d8f0d3e164c40c881724224a14b6088031906043c652514597de17e45e9505f808e451269ecd3d03522fba68ec2c71b0d1d26352869d1b35168e0ca8cfa858f168c1638555188617ec68e859f18be31d43a48d531b1e417c6419175034634d282fccf90f6e4a14401905f19491d262d185fb1a3a0b1c2cf855518be31d4621846b243a1f0c3e29211248a068ca8286a119fe1d24694917518f954161638d1d0b46196c2fd859f0aaa317c63a81a3243a1f0c9088c431abe350ca829175087e3232a82d69d0bea340263ac4c70972115c26083b70cb6121c6828d1118ea3482a26c43d1729))) (q (ReplayFast.packedGroup 6 0x15265c38517971e1c4c5c6451387e60fc45f381a91b0d0b1e05b85610972131c16380b726c602dc9a283130642404a284c02f1a1912461f492668887182c97592970c5d0b1e82f845b26c503c605b80f126c50ab6200884083eb191c36b41dd89121a4a078c0b70ac2012c25c84c71a0502de05b81dd03ea03c415684911ad10ab6b638bdf07ee15d2078c1f503ba0b1c05b8c430dca1b8c25c86df098e05340788d491ad20e4c2a28555055a45d436e8c7f08be35c467c84430f6e14243f385368a1315942bd857d0b0235bc6b98ce70b4a182c0a58728855b02dc69685fb03463422139cd2d0b02064467340f183ea5b1c6ab80f11a7206446788d872d8e0534b27855f1b3601bc2c68d39188633fc21e86bb0f7a49148e484a881e3077416396c703ea09cc6cb85a51aae151436e8d9b1b0e33fc21e87bb0f7a207441586e90d6616f40788409037a094c32c8c2084e707d4b638d570062077416385450736310c37286e3029a16142f985371a2a157c6cd8d870dd24b6c359862b0f76145c118881d0b7907d60ee80b704e60ab46a48d5d03ea17cc5ed81a71a090ab613981dd0a26163c05b82ad0a1235bc69681a50cd514260fa8bf10be6543a156c50903ea2fc42f98bd30a920ab2284c6dd058e14ec05b8c4317be35c428492111032359c35b85930ad23b544178d728a27163c0ee82c7016e310c03985130ada1b742d1466b8be634222d1cd7109721b7c2638d6707fe115c356456d816e19aa289c27303ba144c36e85a31b561aa467b856d0d3d1aa641f82af1b5a15a434fcbc51b19168e2f98549034e5442289c27303ba144c2f981a91a81144e039858f2a1d09ce0ee858f0a26168c34f950f03ba144c34f82730b46159c16386a90e9248443a581a91a5234d46a187b526d231ea3a5c1dd058e144c139869f0ace168c3548749242206a46948cff1a691d262b3853b1886053440c8593032a06a466f964f0abe5b146a146a9858e14ec6218bd70d5220642c986c317cd1aa65ed82c70b6a20a42048bbd03b647c432c855f17ce094c5fa86c3087a344c078469f84e6168c2b382c718861a7c40c92110d521b742a4874b17b62fd42048cf9177a1d245e1474b8dba48441638c43032a338c67d840919f23024639874983b65a7a36ec6e30dbe1dda354cbd30a92544234fc2c70a76310c2c9869b2d7a1a7c3588bf51b5e06546418cfa8d3f1a6cb5e858f0e9109ce2d18567058e14ec05b8c431a9234245ef866b04e6484440c81950b26339c34d8c832d7a5afa139cc430812304c0ed85e50cb235c41398cf918fd19ae0d48d2c8b470b1c05b8c4303ea35246848d670b4634b43618d1b1032484441484090f6a304c63f81db26d219646b88253087a4a7a2d1c2c7016e310c93585091ae2484435b88191a3515d601e85b118a1152626084c71775144e0ee82c70b1e16d4110953e8a1302dc6a48c4324d635c467c811b18fd0b1e05b8c43058e35246b6855b0bf234242fa8d690a122f7c01e816504a606940c78d2d19ce20bc93582731ae635c4a578c7e8a1317d46b485f9034e3422163c14d2d8e0b1c6ca855b0bf2593c68a8cf1031a12460fa8bea858f0e6c37286e3029a0b1c2c285370ab617cc24884cba45e5aea163c2c70bf2356c6d085670bf207d45f7803118861b94371814d1a7a065467a858d107e425c6b28289055e32b46d282711b1611bc99542c7829a0b1cb27855b245e12461f686a8858f0ab466c819503ea4512156c18f034e2f3c0fac3ed2bd5077605b814d1ac65b1c6bc81f51afa156c0ee964f1a1a063c67441f5855a353405b8d632d8e16d40fa840926ae305a0fac0b71ac65b1c6bc81f5099634c20fac0b71ac65b1c6bc82c71b0207d46a6853f18861244674883f1d7e0a241578ca11b06182c2b48593102e4c24335846f1ae9124605b8d63058e36046a684912d8e35e40ca811b17c51246b638d790ada07d429f8c430e963202163c0b71ac65b1c6bc86e30dbe05342af93692c9e1b7467481931a610ab61568c1709220b1c6be44cb834a06a40c98d0d17c620f467444918dca1b7cb1142c788123532156c0b71ac65b1c6bc8d4d1886010c32c816304a6157c6c081f5058e09cc640853f19f21efc9088513261d07d635b8d74816f02dc2a481f51af214fc2488d81055a132c2848c170cb20b1c1398c812d82484440c856b188615d2163c04302c619641898321058e4e3a284c0b70a9207d46bc84911b020ab42048d7c855b310c156855b03ba34340d381a5031e2f8c6988ce9007a20bc82f96cd1b06168c64044cb8a9202dc6be8b7d016e07d49ab80b70a9207d46bc84911b0214fc2b58c430996305c0ed8d0d034e06940c78be31a6233a441785871b06425c34f8ca10b264b7c40144cb816e07d46bc86e5064a0c4c370808f03da1e6c674819503262f8c08e8d308923157c2488d0d03ba47c45be8d7c8923069c0d28be324d634c20fac549016e310c2aa81f526d2142464041f5816e310c2aa8aff03ba315c37283b70dc61304263814d1b0207d42c08067105a14dc00a816509964f3c84082e51b063284248869d28a1132e6868313063634c41c883830d6a2c4449141f5816e360457f85e91afe0774686854918860c9418d84b9098e33a410b81f5031634c48ba8c8108be110c56188d309952bfe05b8d7d0a92) (q (ReplayFast.packedGroup 6 0x5403f403787360e6416380370ada17ec354862b03321ada315c2c707320e6c01b856d0a4214a42fd86a90c56351cb5a801d002a4d1c36e83d5031a43b236ec399031a439235bc62b006e0e6c1cc968521311aa6315803707360e6434fd11f07aa44b2315c03707be0f641cc839b0ada351c16396b5003a00542fd911b031a06648719349211515b6b1383d907c60f7c8be4037879e14a429080370ada1684315465989f2133a2b6c037079e14a429085a10d5100de34f86e7058e14840138015073219ac2b68e470d5217d42fd85ef27c232147368e2d1cde059407b85450b4a381c6f481c30b7a207c39a8037032e098471e86cb1ce115b634f839b07320b1c29080150c5617d42fd856d190a059436596871c6e19641e881971c4d19660cb8e288c570e6c1cc86590aeb0f441eb8e488adb15d434f866b0c560b1c29485210736007400a8399073e17d464286f502ca12ccb4384870ada1b244168e37030a3852335c63f0cd51a7e163857507361a7c35b898d0dba266c027897b2d2225ec1cd83990e6217bc1dc86588e6325ec1cd8027003a0e6495f8913021603ec6f983d11be11b762ba869f0d6e26344ca8399058e1cc436e83d107ae39242fa85ef1c96393437487011c9e1b1472847318aea1a7c35b898d132a0b1c35485f50bde59e473786c50e0239ca36ec39b0732390c1ee8e570bea17bc72c8e5b0dd21c0472e86c51cbd1ade2ba869f132a0e6c38f8711126e266c35b897b093a5a4235bc39b07320b1c2ba839f201a13e44898487091249c42f085ef03022364354816b1c291a7e1cd8399079e14a4290801d0d3e16843548499094a25fc4cf87210e2624f44d1900d09f220b448b92711c2a17840b588dc8d3f0e6c34f87130e621b7435b89868dbb1cc436e839b0e260b1c01187490d5217d4b3c86c5091a4d546ec47498a520e6c00e839905e61d3c71b882d123e3854166816b1206144c47247318dba0b1c2ba85290a42007400a8371009e1cc431582f30e921b5c36a86470cf205944168e088e930dc400e80230bea17bc38480b10d8a3782398c2c70d5217d42f796790e531b1438446dd87361c4c390894b009e24c435bc4992d211a7e35b89430e3626ac36e84990d3d1b7616386a90bf608d471646b78d6e0b1c35485f51cda0e6472384091b820054011814101491ade294839b003a0e6424c89850e9e0bcc416891b1c6e3854166816b11fe144c47046ad896649c22d1c34105bd0b1e16385a28d530e6c1cc96288d3f013c4c2466b87320e7cace462b92c225ec24a8966809f13e4027457587320e6cb5a8575058e18ac1e883d917b215a232cce430c5f0f7472b462b8aea0b1c1cc839b2d6a18ac5ee85688c5715d4163839907365ad46a385688aeb0e641cd96b50aea168c2b4c39d073e15a22d1ce6107360e648c183d5232d15d61cd83991a8e2f922b6c39b073e598a2b4c5050a06133a163c2c707360e64722856587a2394a163c3df058d152617196208a7b08e4996451386825a9221dc43b0f49013e1cd839f009d142605c88f888871b8427b91ec87cb5254b2b42c787360e641ec9178855b450423a9024854f15a41ee853f0d564c0a13ac2a70ff109ce94085a081e34c645e0813481af1934b3640b788b24f1c22d405f89d2552a017c5891009001605b8659000a03c46988d75016e4b94621802f1af25b1c2be858100bd00be00280f11a6235d405b92e5188600bc6bf85850b0e160c02fcd632682368c6c1402f800a03c4698802f034a3432017c00504e64da4640805f016e4d141298c432d3200bc60b8d7d1a362064632809901ad09ce00280f11a62017c6ba80b725ca4d141298c431b0214f41398d7f04ea346c0d285091af909d60028c43016e4b949a282531aea017c6c0853d062603c419082810b1e159440c88290c5e182c6c185891ac64cec650810f055909ce2c285870b06358c9a084431b05017e0028d75016e4b949a282731a6209d46c086b70d42017a139c6af0d86017e6c1857d1af1001605b8841016e0b1c0028513268a09d41f88574800b02dc2a483e500be09cc2d18513016e4d14163936925ca310c9b18253086a06a40c98bc317be2f3c002858b17f115262b682c7016e4d1462186df0dc24d6c323854880bf09cc05b9345058e09d40258c4309820c6c25c8321098e0fccb5695eb00fe4d6c647805f27660af43ff8b8301f62cca139c56d016e4d1462184b90dbe1b84263827307e64d6c647854884e7168c05b9345058e09d49728561029a18ac13996c72c9e19ac5f5427397be09cc6b4462b8b4602dc9a282c704ea4da497286e306261b7c190862b26b652741f8869f24b233c234fc19117d518ae2d18513016e4d14163936925ca094c62184350c8e18ac1f88c8717d600146ce858b0cd70644678462b8ada310c36f86e10a91168e28980b7268a0b1c13a92e5188618ac5eb85a31a725b1c2be858107e209cc6a296a926b610d4398462b8a2602dc9a282c704ea4b942b2804b18860fccaf5807f26b634b402f84352676326a2d1c0b7268a0b1c13a8561029a2f5c3158d2d2c9e168a315c2c7016e4d1413a8bd70a26310c02a862b1a8a1cc432cc43526c518ae16380b7268a09d4972858b0b47065466f456d8ada02da2bac6c10d7a34e22b6c41d1081144e16380b7268a09d469a85131081) (ReplayFast.packedGroup 6 0x541cc845f023600dc0b2895107fe0fec2fa92a088bf22d44cd876110fe23644bf88f911a614a400e8b83122648ac179898d16fa117c0b58fcc970723e446985290a42007400a82e902ca05f44c6845f16fa3f5c7e681831f812df629085330ca21954599c4ed15ff1724a0248b593361d8443f897f1169117e1cc839f0c3a1894313899508be259a45ac521002a059c45a88d911f214a400e817d02ae088c82b816b05ce244a3b0c7611337088443f88d912fe23e419b88d3047a22d4796809709c64fa23b0caff132a0d1c43f88d912fe23e419b88d30ec21724a0284d1166604b23b0c8b510fe23640d68aff132a0d1c4bf88f9066e0b7c1c8899b06ae0db468786db0ec2244a599c75923ae0b7cac9899a95ff21fc46c88d32a4a2a9a43fc87f133608ec1b78aff07220c3c00e802301622c462f0821a95ff21fc4cd823b0a52007401182e7016220b42f0821890ff0dbc57f823b05e60e441a3887e95ff263457f871113292bfe1a3897f11f2049c4698521002a008c0b292410476261c45a80ab02ae027408c8e94930f17246ac498586e208724bfc2530a1125ee1cc839f2b8125ae1a9813492c30b84994490b848a0dd44854955ac820f6c1f0914688bf13b422f494d84860b3c9e649438cbe0b540b590e0923f41ec833818d1c19234e4698141126e0d74284891b865a0b5c48bc235298523be32a8ccc91bb1cd4a3448d391a6265444680d10a4214cc1cc850904a6034c4b3845d0e6a1942469c88d01a221bc4b380d30a1121fe39a899490eb11d4825486f87320e7c2768458902f0914170836d05791ffe2cf86068e6b00dc39a88171246110c1cd8399073e167c1ff87ff022e11623ffc39b006e1cd440b89230732167c1ff87ff04a61b9c29085330cae20a608e8d98902f20a429080150ffe094c40b816505e60e74b38861d0282223404c8631272216d445a823d274520a641481410a4200543ff8253102e05941798529003a008c437859f0daa02c433c8875105a0b34903486f90520dc429087ff04a6205c373839b0a660e641cf859f2ce20ffc32b811708b212cc918886b8b9e20bea64882b88321f543ac48298a4200543ff8253102e05941cd801d0732008c0a08713113e167c1ff807328ce02c404c8e912472066c740481782820e7401b895109ae0bcc1cd801d004621fc389895b009e253c4148343115a02c498e9433012e3a2c3ac8e8f08da475c09c47ff8e6a0e7401b87ff12a2248c47784d705e60d0440b887f0e26256c414c2df044208f440688ac902f00dc39a87ff0282248a3ffc7350db20e741cc839f0a12135c38987ff088623b44a59301009e24a4498842309264bba3ffc3990736167c1ff807305e6205c41492410ffe207a414c345068221ba40fc14110d5206640487452991205ea64875f013215a23ffc22b194d1d2e32391768e6b0e7439a82530e42142239ac6e70a420e6c2998399073e1cd43a58c630cae36642cf95988e971cd41ce839b07321c84446859f07fe01cca6482350132473a39ac39d006e1c844a846a986ea53ca275c7230e42267a221c39d126e110c43d84f1128613bc49486a90e6a124c498804f09d51cd6221887b09de13c41ce893712861aa436c892909a21404403871312961e94027842312611aa64a1839d126e1c7449e44eb8e26252a221c03712460e6c00a83990046049c221893d0b3e0ffc03980a5013213ac276894329921d7c2b4c743017d13ae259839d126e13441cd839f125213ac249873489d70e642808c1b1df6201c08b94a70f49110e093839d126e12cc00e801500461c744a184ed1252128405280990e2e252ca0f80b31d1d0e76221839d0b3e050c2758145127a0e6c1cc841d07f6045c3548929002a04443a58931092e21ec01180a501323c2a275c39d07360e6420e83fb00e6110c2cf84eb09ee1efca0f856911ba267c4498229066630d43af8743018515a61ce841d09d613dc3df85690e3e0cc4a0f87ff11c20b74401cc3504524ad23ffc35706b648c42f088e08ad31c7c44c44eb873a1074221859f0ad213a49e484eb0a0e13d43ff889f0e32224a3ffc7ff0db61c644bf88b912d6108c687876319291ffe4d188c305ba08bc3fcc35d198515a62b489a30e3e26aa2b4c7150e32267a275c39d07360e6420e87f907f50e762b48443006e00541ce839f004613ac2fd85030bea1ffc26786df06260c94002895703d222b405385bb01363092275c03709d515a601b850509d713ac2b447ff803a005464447f9822e1aa23ddc2372419110e3dd8037088615a60a28922888700dc27587f907360e642218c49189a317462c856b0a7e1af4090844306ba1fe427e887f066221fc1cd8c4d0732312409e93770ece30bc3a2810d025a30c426f933a8887141422185688ff3007401180b08887110c36f895b0e2a255a335c4f5090d13ae01b84eb12b60d7c38a871912ae25549ed866b11de25343f3814310fd1f9ea6d951689d700dc27b850709a213a427584e712ae478443f894d0db21c7c4aa804f129e108c3d2875918691efe274924c8f770e6c1cc841d07f11e6e32b86d68eef066c0c190f8855b0ab4896474b87360e7c3a4c4f509111cd6498811109111cc6898906f038e3b7236ec71312851ade1b792888d530e641cf92d48c5713a4163c4f50a0d00de01b83cf003a)))) (q (q (ReplayFast.packedGroup 6 0x60c0cc8bce8e6b001466c8cbd030e2f4a36ec57d0d1d1ab637186e129f5150628d868e8a6704d422c845b008a4f1a297c01506e606bc122883b23be0494b32820f00525774a9a439d863a0c3c13e41cb82ae072a1cdc0150a8200ca08dc60f2ad5013e8d98f0b0812460a00ac39d0236013c00a403785c64d2a00ac39d023614bc38d8037002a0e7408d839b0a5e0d744a8895a8a5f005429788cf117e0054027839b0dba23e446e452f802a0e740a345298b6a4f82290c4f70e0d0e6e027893c87330dd4918402386e2242a00ec36f046e47fa00ac01d047a0d0c01183990282172400a88cd05da4e9c1cd4015873200742e48141047a0d0c29080150fa205949504399803a08f40a2811b12060e64179804f0e6a24a44d5865b0e263744470439ba6860e421ccc01d0686557c1cc852906de5242013c3470d5a484a00ec1450236135400e8141028a046c027802711261c5c44f4027804e013c45c40278462203200ec39b068e0bcc9208037115a167c294852f0a661484a93801d004e0054011875702c64a64294852f0a661484a93801d004e0054011875702c6481c410c185033e3d721cfc847073e065c0cd818321b10e7e1cf818510410e6e4a5823b0735252e1cc852f0a4217342ff80370e6a167c4ab4929806e414c4bf4903809e25ea461c3710e11045608a848c839b073471848b991861c5c45c439b8e6a0e6a476c325129d2396004963321890e661cc88bf873a046a43dc1990306066c70e43fda0b241ac0c68dfe873f42fc0c4911087330e642e7836b17c10e6e4708d2b117d0e6643d801500460e7c2f683fd0736049c04c80a507310e6e0278141113d0e6643d839f0bd2013c1cd83991dfe3be478683d307f2256a1fec04f002a008c36e894b0b92230c053823301363b7a1cfc04f10f6005401183fd0dba24f49f08c852a86227c0528903073e25dc04c80d31d390ff6027887b002a008c0a0889f014a02641fe88c3047a48344728ede87fb0e6443d804f1df23c3c2dd89ab280a13b44bb83a312b60ff4455c2311dbd0ff61cd801d002a0e642f88c6107f922661a0896090f717cc2f585ef009e226436e93e1127a3214aa186dd127a0e7c27e8521002a008c20f80a512ce05940f5897110f624a447688ab0132034c1188e9692e31c6c44f89771206026406982d71d31259e08e9456927b259c4a587171279259e38d872313452266027852f0a52179c44c85eb280a13b41a3967524820bcc17695c8913317ac027852f0a52179c44c804f0e26148400a802312ce0d0c1a283410156058c461889f120616ec04e81571d89259e027897111fe259a44cc5290a5e013c2f3897112ce17cc44c88ff85e6490244cc521002a008c1a18345068202ac0b188bf113223fc04e898d8462055c75c48e5845623924bfc9570e26256a36ec6dd13561c844a546dd8e361b724bdc96712e31c5c38e89aa92cf268c389899e92ab4b1c385494f800a07a2485c34707211ade11b86b68b470d042d141bb837656c246cd6772a2d13ae07d94ec84e70bac485404f84e613ac02788d906ba00dc4a7895191ba01cc498c23519552366139835d09d6008c00e80b1009e0dec27e814711b21cd449888f912e224de09e84d309261d92498c4fd11ba597420f8f9a91471404437c7cf101513ae45184eb27c217241a984f1002a008c053813501ce21ba275c4eb04e5248e1bb8b10919b0d4444685c92b3e5722451c27306f6497240fc73910161402221c76524f109ce2218023003a02c42948521002a09cc11e823b02c605f411d823d044223340618cab0e820d9c3a288a32866207a466c073119a3d641c789078bf63822466c187032a00242fd8f4c84e7007401180b1003a09cc1b885e1181a2c4410c80d50d2b0c3c16f42738a5214841cd801d073205f446682df05e60474173869504e62dda466c529003a05f4290801506860e2c0b188cd1e863d9c0c28f50919b08c411588a28887008c00e80b108851d1e04d87470a01110e49188cd0bc21b842218937044208e4455927b0e7e1d043a191d70e8a505ca19890710f64afc090893d23da13e4498880b093613542804937888617841bb86e10a52007410d821928460c8c41688ab23da4afc11884f9127a3dbc24d893092470e6c1cc822b24f20d9c3b58cab0e8601cc03c80c11246515c1fd89370bf651747b948cf806e248a34ac37124e21c2427c86948ecb1d9428045a385de0e42170c2e10b4522b64568d2b119d24de1cd839907f617d4a2b4913800a4d1a46cc0e912f522361a885c90ded14261a893ae88bf0d6c1c2412d82ae08bc835411b88be046c096850904a621be66695c901d221ba08dc12d131a223408d89370662142416c8c350e8a1eb41ae88d8825b142422f839b073204b431f8967006e25442cf83ff11f2223408d83372a2e24dc3a2835d05ae533a47cc015004613c41a993e10b92029c95d48d3aa2e4eec224412d88be3334446833711a6138c09687450f5a046c49b835d05ae2366446811b126e0e14110888d023624dc22f852f0a52148400a8533004608b465988d9290606bc1a885c9014a07b246ec59f28ad22d64aa963f1c7d21fe3d68cb28ec30894a40445f88be24dc46e899488bf046c0a0888c873f009c00a8399073e03dc31f959c823722d41a1899b0ec225fc09385210736) (q (ReplayFast.packedGroup 6 0x19440a7814d18d2247a394c38b0682053c0a680a51a3222ec458839f0dd21c4c681891f118217bc3944d19868a004c0108d190146347268cc14f029a071c0e28d189a3b053c0a68d0b03860ff40c58eb69a17053c0a68ec91b72061c75c496d82a2054c67c832891e323c44ce88fd0c4e25b264dc14f029a5892478cd0b11e2188c47d491f923e326c86681871c65346e43d93bc831f41840c790ac9a3337f41fe8d138322415a688c3fd1a1b38940c390be9a17189431489689a0300ac8fa8c5b1a01096e0a7814d00123b3c7768eb104b63a72680d3731a0134260a7814d2779341675c8ec9030a3b62681c14f029a2392680c14f029a41dc865838b030a444a12dc25b2d3533e6009801b00420484678c0a30065338e4c488f50c4a264264dc19903063882649c3b108b10a861a1801302a20534010823d054104a627a8128814b324c11a8c9319c60292094c4e70852476c363848a814b324c05282c9025223f4175832d12320d7464d4cdfa3ae505a649c1291926051449f4c93828a0294474833902860bac6498876814b04a40a78153014a05140868cdf19f224fc11588c9237633c267cc23519bf02940a1810d028a034466f81291a020d7467c4d01829e054c49f8877154e1d648eb813d282e0d5c15e8904814b051466f8129014a24fc67dc35d123533e68ea8cf7865a30c2052c0a5046a088411588c919e20dcca2240a599be0ce4671814310ee02944a38cf586d65262678c14310ee337c19c8c9299d3198cad040a590ee004c0a6802109ee507cab880a501323a0473f825b1d0d339e0a1889a99c70d7466f833905ae530a66fc12911fa050c0a2886d11d232dea648cb586ba536a658c41d289d32b6295801b083a490a133c267154d32a638a889a9943090c9024c9f89ce141a094c143025132369e48c838136218248bc41d0a0d04a66418129122e323264dd417046a4cfa48bc35d065a245a64bc35d23a932360a28877066e32341758c93920a323e1b19498991b21dc009801b004202c405280991d0d2216807900b213104a66418885028a04a45cb821d191a51846474c8d8f7e2e5c0a282c90ece1d146468c89aa8617d4aa24129910a320c9e481451912324c64b887711520cdc0944c9799260cb416588a710e204a604b81290a9754b43ac41298592004c646812901a2152a649c94705962472645c2cd05ae2412644c0130042028c16484e9029e006c0a982bd057e044464486c50dea17d42fb80b1184932261648c7a910b320c1858d4b19120d5c0a28c930f7e2214a6d8c8a910b0c2c6a5835719060cb41658c9706e6526444d888110ce221426d8472992f52644384c938616352c29a8025191210cc27483190dbe14c401085032725323eb00890499130c2c6a582c9029e051441a8c8d0eb2475c6444c8d99160b2c43895171211322e43b9517124932261ab813c990f0e8c4904835820e20d2641c14310da05144748c8186ba31fea6d8d7698fb18fc8ed454b89d2550c31f845d0dae116c2a5927e98f7053c0a68e0898ef13e4ab74c758e2623d2639c153029a24549fb88e6930f08e44c34c6d82421b7c1a991f498d322dc45286251175318627b941e98bf1c644604c5d86160af262dc231046a08ac45488a106de511262cc88f012e22da62bcc51127e1c7449c4c518e421c8c4ce4c4d8cea19bc4a5954298970b2cad14c498b7e312491884b3097e484c18785b298930c2c18b9213096e16ca621c9710e9930ce3438bd698630b5c1c24c2f8bc21c3a326c64d25f130ae2bf8812984b3db46eb80bb1d19308604d8099138115962b695f30aca306e2ba8e42982f005c00680a49827125ca7f4c018e9621049004bfd848a4f625fcc24505c60a025fac6d909ba1e8a415c82b18692fc67ea8fb308da3f4a5f7c22d01812f9e3a187cf0e7202fc206841700e60e84945413781f204da5f1c55124312f865dd870a97bf1a1c340853697bb02d474247df8926108c28087df08912f6e068968e97af13e4383409189d213d428395430c7e59cc9d293b3009202425eac34d0df1234e27b84e90e162eec91841e389be034c46941d783ae078c1944bcf8afa185c29b4bcb85220a348674bc7a04e0a3c80a4bc580fa01ec0144bc38df212cc25d870b23ea25822e1c351184e172c90985c30a6d2eee2c192130b52240a5cbc679196d2e5603483c6970716a42c2853696fb167c3664b119a96550c186830b24ca1c242ee894a93570c8436f8313000a09f432b49a389ea014a4cfd0630a011bf60229319076a157437e40878b56021c2034015802a58124cdc0152769265600a95c68f1b00543c6497f802a560a4bdc01520e1036e00a80da92ef0054a454669802a19a24b8c0152521259e00a93d692c300545ea4865802a21924adc01527a9255e00a8d3a86ff00541bf4951802a489a4a7c0152891252e00a943a927b0054a1c40e3802a038a494c0152525242e00a92768df7005437d4903802a49ba29bc0150a6d00a600a802891f30e54b4a48e1a486149420348dda48e00346d448cf89f219dc38347f585ca1fd2466c03f075d077626086e1098e3d940ee48bf8dc612e436f84c70ca2194c2ae845891731604a5f48ad80aa0f64978489f800a066c0c78cb89127066c0c18cf0908f00145e581c317dd20ee00283250626079c70288ec8eaf) (ReplayFast.packedGroup 6 0x6c0a9814d0d8a167c13f887d00fe0d2403c823f26e63352059c38b112a05340599201110102ce44a8ca9112a0e2c2918013003614d4010886d0cae0bc4390888909ee318436a8707016614342cf85f10bde01fc612486d8716225443682f111030294390888890db1b441c5486187723c2242dc89510b61c7c447485b912a1c8438a8889172e226a423c0fb18251e9e3ac8d0e8f3b178410b47578e2624fa39ac72111f91ca6390871b134d0e2e447871f11290e1e4388861111222541199539191a1ebc3a180c0868b31444c4871f1321077e0a781512c0608cc10b85e118bd071e38c8958837f0e14391942c806713c44b5401598b600cc00a81c70616054c0a682ef04fe09f408681bf029e0964362839e838f06fc00a803306de0db41b8830b0a5614d40a9814d0d22071c46088e3044e077c176810d04f9077e0a782ed04b1071e00a82ed0a6a00cc1b8836d0a561a440df801506de0c2c0a9814d04fa071c0ef425984b20d145e3901e868b0a4c5e590be84b344645e5902683bf053c0a681df11b605ac82b90cf217e0a440ce9015021e38420efc65f05aa44620e3c0330a6a0dc41b6852b0d2206fc1b7814f038e088c4a188b6838f053c0a688db0cbe0b548708183211106fe00a803306da229c1b68371123a094c18581bf0d360bbc63989190e26051448741bf86da0dbc4638223037e0db429a83710a561a4448e814d20fa24540a6871104b21a94380891919b641d42f49078837f0db448a853506e214ac348836f118e088c0a781bf219e1a9c86341bf86da0dbc46382230616054c0a68187030a0e1c13e81171c490056019836f06da148c29a814d002a06fc37381c70ca2077c45388e7118e088c0ab907a83bf00cc1b78371068a24040ef88c0868b148c29a81bf0dce071c328803306e20db42958691002a0dbc0a683451142231446d81570cbe42f21a2c5230a6a1b9c328814f02d6433488382230cbe22da0e3c1bf00660dc405283450e5200cc1b78371038e077c48041c7837e0294019836f07161ca405281bf038e31d2394c0a5037e00cc1b68371123a1c4c487438b8e2623520dfc03306de0db41b881bf1202230448e81df91c6071e0a7814d044605ac0ab9056837f00cc1b7801b004202bc1b68357037e071c0a2814107160964ac982430db61d9cabf8728838f06fc019836f00360084057836d00260504051838b038e229c0ef88708717004c01080a3114a21b40efc2272a25071e36d824303be00cc1b68357071655fcac581c6837f00cc1b780210db60db41ab8013004a053445088df118a231c19a82430e6a562c0a088d101ee219c05181be8e6b0dbc46d8717028a23521c5c9191176570c47e4259922a1c5c487401580660dbc1b6837106ae096400a88bb134e23f448c838b11bd0056019836f06da0dc41ab86d9002a2404460891d11c60ce40d682430e5e537a00ac71304b20054052803306de0db41b883571162265c48788d511ea26440d6824306721b6c3ce875921ba050444442598c3a00546668013004200cc05580252b1603dc1b7836d06e20d5c0e3825912022474471889b12e60cd412181ad27420274069875917fe1e7212cc025002603dc12c8d2b1189096619a86db04b222044688909035a331212cc3350db6053439a88c710e206b49d0809d01a61d6412c8e948e6b0cd436d814d04860e2c43381bfaa2e034c04e87591d2a06fc74b41c780660dbc1b888c1114a228445788612a42545a00ac61d00660dc400a805f038e2304394c8b70e2e22c20e3c01500660dc41b6836f06ae071c47d89a1122a236c1c5c6db048655fc0efc7672b25071e30e805f06e20c2c0e386f909da1c5c480862712e5071e30e88f50c4e55344b14015806631a49b9837106da0dbc1ab81df038e23c430e85310a56148c29a8015274a0e2c4d388fd1232237c4c08335035a1754951438b8a6a14ac34885bb04e21ca44d089150cc625f20efc8f109ce077a0e3c1c7083a077e67181df0715071e29a852b0d22071c2dd82710e52268448a866312fa1c4c1638ce28e531894480865f11cd071e4d3899d11fa246446f86db066a090c32f81ad0f4e216c6118702806705140e380330dc21ca40ef89890e22265a394c033038e051436f86e1134e267438b89908717269c38b899c83bf1c7438989a0838f077c01986df0dc202940e388bb068b230438988b0838f00cc1c5814f029a071c2da811d0e6a1d5c423818d1971071e01981df0716071c36483450dbe1b840a68893134e23f43808728912700cc0ef80a50716071c36483450dc20534449890102ae08c465e4893829a1c4c38088f50e53055c66785e919a10e2e01983130721077e019831303bd0d160a7814d1a4a334c0c18cfc838f053c0a681c71a2a32f40c48cd8838f053c0a6889f1126332a019c01302a2006c0a9802100660d1c6368cf1065100ce0e381510036054c1c58032838f1ca40e3896d117634641a288b692db053c0a6839e868b1c740a288b0838f1ca44b68d01029e05341cf83450682555c0e38d198b3e340e009801b00fd00ce19481212aae00ca0e3c5230a6a05343288d03038e34740e18d191d7534762da814d1a3253620e3c14d038e07148358d198dd21ad44ce4d039a06071c0e2907a9a073b1c0e18ee68e5334044b6834107161ca468c85230a6a))) (q (ReplayFast.packedGroup 6 0x2324482816b0eae0d1449c897b09ee0b54a938f53023a373408c80790e56248448b864e8eaf028c11e88c9120a05ac298852b0a46053c29a814d17b6549c7a0875705e23d4a5edc0a3047a2324482816b029e053444095711e823d4c08e8dcd1eb206842fd8f5c92f72204474893f0a46053c29a89390ca20bd431290de92e704841a791f484b7028c11e81c703be096c45b893f1192315c052814310ee564c178876717b6225212dc1df116e251a0efc7292a19028e298852b0a46053c29a823f071e0e241c680a3024247d4a938c3d12f6061462340a380260084051823f071a0e244b991f503be096a4b9c23f00260084051838f029e077c6048973030a303a62bc27f12721c444a3491789ce245a45bc14310b522be0a188768eaf053c009801b033e06740c28f5d115e37320f7c151029a0d3c0f7434598ae0d1449947298e521d5c4a343fd829e05341fe88b71a19038e3c680e298b33384023845c98a330d451540e389de038c8ed4c4d907e591261bd3c528161c1a2d4c6050b52181a489c061007a157c48942b3856e0acc1944c2f8496501a611c673049a0b02428c50702322142609c4ed0c7e550c2e285bf0df21b34186859523ca14da602c59b2a392ffe27084b097f708e48f94be186a658c25e8c5510a9e1bd25e7c4f709ce245c2d04bcb8c8e36646004bc7a57e0bac33c85d90bba1e343684b11989a18fc588495385ca254a45bc221116d26ae37189aa83af00140eb484786c6211a2bac3d90ae9269e0029348858f139c16349a182a62f3a41ac2eb106926762768c7c932f0d0c988499186ee30ba4c4c4e72749035e1a680d6930f1544b504909862e24224c0c005238908062aa820091db0c4c476497d87da42a24bdc005186d25de0028cbc92e700146024131867604c2145c361051525b636f94dc92d71b7ca7449638b163cf24acc3611b4d0be617c8bd092a70dcc4bd4787abe21e1a4a1c54f18f119a6172866883ef0d840fb491d8592421212ac2f104a92456175956092130c944bb490189f22f7c38548fd89f223be1a3837111dd23d6126861a91df2f8493848e7844e22ea3a5d20119c21d2a449c153029e224a471c24b01fe46ea468c6df2ae923061bb8328916f053c0a6818387fa060c0cc8e1291630d74abb91e88f3b053c0a8879c915f167c03f48a786a2261a452c0991175071e0e3835102a205342e481ef27c21432447c22d1175071e0098021014e071a1c3c11908b1096eab88bfa838f1b7c1c3888f038e051c1c3825b029e053401981191c12226e2fb93e088c30cdc61a425b870e045c01981df023a045c23081110dbe096c447c3470712553c8fa425b829e054c0a6823f237622047658ebb03123bc42fd825a9103322c47482d111cd0e1e00a87f9070e045c08e88610066077a430c14f029a3412230c153029a11821c3c0150ff20e1c2788860870f00543fc838712d621860ef8d0a870f071c1c38119021a00543fc8523029e004c0a68d0b073e326c0ef80e701d20ed404d8015029e22c445488af114a229c16b84a12d26096436288b68ff308d411888a8870f00540e38147029e31b41b980e7023203a408682c3070e1fe43628ccc8ff30054aec8d08870f148c29a88ee838f050c0a293c90a1a0e1c0ef81c7118a148c00980250a6a21dc49c88e90ff2195407b892501a6189c75247f98ff20c440e3850d070e4f2445488e9118a24e40ef84e90dbe14c429585350042101c4408cad083a140c6838921099e1c3421489470d1e24b432e886091030534b3447f9838e21dc9e488a91a1e1d7c3e784e303be13a4a589212870f4f240e384e90dbe0d34909814510ee22a4471833b23ea0d5ca4c41df8132320a0e3d3c9118a053c0a981c706160d340ef838705921fe415f82bd118a14ac29a8111020e1a3c27b92310f7e17bc2f98d088ff3220448a82cb11f50e1e46293c9038e0c2c1c381df844208cc0ef88b6870f071c9e4837b118a0e1c11f8c610ff21c641af888f198622da3fcd3c911361fe4460438786161434462852b0a46053c0a688db288a1684ab8841d184a047446841c7a792143446284e90dbe484c47191f506ae071c62d838706ea0dcc47a87191136230416e94d291eb55c462c8e84870f4f240e38c5b070e0b2416882dd05ae31ca1c3c50d2792071c27e86e711a204741c380991a1523462868ed9013232322b2c4332725071e27492130bf217dc462837b27921be4286852b0a46006c29a814d038e195416387bf0a0e234425e80992446159400488f5116e055c47d48f585ba528a2b2c5230026047408c84011925071e27492130bf217dc462852b0026006c01280211002582447a811d0f7e517c9218565038e254a47ac14f02a6053413e81171c11238e2618cf90bf2141a46dd5bb073d234643b888f0e32226a463c5eb0bf20862462d3db014922ee9bd92789143385c0c48e56913f0baca47479d86ee1e7244ac153029a0d2413e489385d60afa39ac73511e92226a01850691030b6416988e690fb0434246487183de17e40f3486d86ba5262395c153029a1caa433c42303c5216e64080b28717179c2fe427f84fe269c38f89a084ff1c6438a899c816722541bd885b10e20e2c05987210e2a222444d80a518c20bc4433822d04fe31ec0a7801300360b440b5807f083a435213fc8950026) (q (ReplayFast.packedGroup 6 0x1b641c983971205259e465808f013604d41a788b291d70bcc82948bd8f82050407380e912c203a407388ea8f83232c1c983971326135445e80d101d21f044b748bd9196264c26a839312d6140440487cd081a026c45e834f026a13bc4b3896e92d7232c4c984d50726243a4b4c8cb09aa136c4b24961919625944b088f691d71c84475496789a6259c18185011b12201a4b3c4d3124f0e5c97748eb924e2584475496384661ca24b0c6d907260e5c26e86290fc1207e1ca881f0829257627688608dfb0d4c27886fd006601245e083b50ab22f82487c08f114610323f5c7eb1121232e48c8145121e25244ad8c61119524f61cb839512791fae36d8397072a19743f544798db611e24adc367121524061cb839512160c0c480495789c60e4c1cb8099120511e61cb839508f1254e27a92d692a318cc13f494f878a0f1c28d800d0761252e1d8898892730f149d58938928f139c28384bd0c7e550cb40938b08b524fe3b38e30927b23a49b349398bba1482499c7d50fb924b628e840687970ebc1d6800d0795249618c83110e55248627485068fd3189c0f1447991d21fa423c491986ba242e485813c921f38c4485c76b0e7224161ca841692074cd4206468b8d161232480d3870ff51ff61cb83950fdb03ec23c87ed0ede47a23f0c7e10ff91dde9ac87770e421c8c38d8bb88eef4d644808b710e2e2dd20c7c777031d2406389871d16e523f60d7830d049607a45fd8043005123ee0d788f1847218b2477c36102d608ac0fc48e9872e1e8a46fc5970805235609e87670ed61f343a18739081a02fc1ea8416904b01a441248d3ac6a1ec2464ca3f0e3628c2462cfab162a2e6c3148bb2916f06b41139114916311bc235902a915302e45804895836a0232440c31523ed038e815903108d640b2009c01301c521f60098c1290d7004c5884861802623ba42dc01311f9201600989008ff3004c5e3479d8026310a3c6c01317891d5e0098b828ea7004c5ef473580262eea2e1c0130b851cae00988d28a5f004c297402f802600ba37dc0132a8d185600986148cd3004c4ca4577802625aa29bc0130f1914d6009897e8a57004c4b145238026254a06dc01301b51436009866887fb004c4b843e58026259a1bfc01312d90d1600989608543004c4ad427f8026255a0f7c01306fd077e0098950838f004c4a741538026252a0a8c0131279053e0098804829b004c48540b380261bea055c0131205029600985368053004c01440a3a62a1be2012c30d0de6186a00ac37706ea05ea009c1c7002a004a010c95d031a06647a0401581460a8400a401b8316065c6fd40138026006c45b80a302a205343fc822b11921e7413f80a502860d24a5e401b8026006c11480211152235200dc01300360086051879d03bd006e11588c88027009401080a30a46053c009814d073e02cc00d81df0b3e0ec468183e5014a1d5c0778c871249006e05980ab0042006c29580a3029e05341cf859f248619dc43e40b381460d140a1850d0166026443040ab804a14ac00d92230042028c0a7814d073e02ac0a981ef0a6a077c395859f10d60ff229ac59f0eae0ff649083b9125907be051814f029a0e7c29585230026006c1a2827f0b422f3c20e83b5022e50d20a9c0210146045c1fe40ab8146053c0a6906f2186061488540258232008600d80250aee14d401081df0e5602ac185821d021502ae39580a301562204089811107f902ae0a9814d05e209f2010c535014a0bc429a80a502a6053413e88950696216c0518013004202ac0f788608a6b15dc051852b0a46053c0a6834504fe044c1cf87350a6a2f3c47888e920f51cd6051814f029a0e7c29a82828aef15dc0a6814f0146236a2bbc0a3029e05342bb9073218e061c0c28e2d023a443a2bbc0a3029e05342bb8fb71f86061c0c28de3023a3f3a2bbc0a3029a22c480287350aee41ec36585348aef031c295852308821acc2bb86c9118915de0a680a3029e415c02b92cf20fa15dc30587528e6b0534051906b11be1b04141907b04be1cd2458c8b111be053414188e904c21acc39ac735014a23ea46fc0a3029e14d436282c304b2241448c87570e42243a29ac52b0a4614d446f48e98146053c8668185222d22c6051852b0a46053c29a814d023a22c448f86cb11bf0d1413f8bcf0c9d22c6295852304c2110435988b1118b0d1413f8bcf12d122c645882f10eae1cd2458c2f111d11cd639a88e88543050415048af89ea488a454c72111bd1cae1ba872a9127382c44990ff030e39d2449c1a10312387a43bc34d0ca921ae16894a90e42246213fcc5704fe24fa3abc8c5116d1cae33c88928e530cb4458453182ae20ca12dc2d729a502ce059887683df22a404e8876814714c412d81ef014608ec0e381df0e2a216c0938ce68a63096c0f780a3047208ec45489470a6224cc457854b21b914c6051823b04b6071c394425b84b6028a0f7c0a303de096e0a8814f0bc20ddc10f801b004202c20f7c0a3038e08ec49f88b703bd028e05181c7047a096c37081ef06ea25cc0a384f710b648c449f886b10ed07be395835d0eae028c11e822103de1c8419994a9298507be051823d0eae051c395835d0a6a148c298852b2a4e08840e3814f11be24640b5937d1eb2023c2fc81ee8eaf071c45b872b84b6028c11e81c70a6214ac291814f0a6a) (ReplayFast.packedGroup 6 0x1d448c81430e3e286a48cc333172e050c48c89ed139a528493c48fd91fa20744fd48fd828601d647e837b00e923f64b3807511fa25ac05c8b0f06ba0ccc38f8ba70bc24afc09e9577167923f639088fc92cf01d44b38ad7066602e4587835b24f2475c3d58c3092d71c545d5491986b624624b3c72100eb01d447e896712d629fc0a091eb143125ae4b3834312cb23fc5d3820d12c9259e4b3814112d61c7450d962d150125ae3898883143e47ac5424969a57e327433a933c92cf0d0c46bc8ff041a235a495c23705da519247ecb6312562d8c03a890514c6026c47e8c0d0cf24df41b18b24920b24145b149658e222eaa4b0c7452865257e50d960d143d24ae38e8b6483b305ac0fe89590b9e196c46141d1a5ee50ca04ac1d103b20ca203ac075012a05044958ad729962862495c71d15b2229450d44a995b234ac540409585e6050404a8093117624ec4e64095868608f416f809515ae28645d58427aa42532204ac713103a287a049c09b013226e203ac6d916c624ac55c84d724f20d9c45d876b23ae1dbc6558075012a024c39c88070a021c7420c8bff082e174c1ec94590f861f143969245084e12a24aec2c90da9256e04c892e903b026449d45198dc649420dfc81d0a31002e0df800a8a3306fc28c4957837e4c32396c1bf0e5919960df8664929335dc3af874301322fba4a0c715143d24f620e924c84eb0b244cb401d8b6a00ac2a78343132e06bc939801d0b82160499e80a50dc609d2430c34310c1137626e86292af51ffe20e87fe9277474463849359c6224ce9bc80be925f4dec718492787f2162497a491986b22aaa482c90511f9244612193b0921f194c89f48d78e26235a485c23d0b4524161bb85e1047247fc0d7871d181a2d942c5867928f5240611995da91fb1c4c3908b6891ef2d9c474c71b1761235e38e8bae91971c5c3898bac917b08ac1188a3691670a8447e489d89e22bfa395c3510e55225e3b3876b0ed22fcc39787390f2e196c0fb841891230dc457f823d111a12cc011870b2462160c17392c6911708f4ab64887a4f217549d6488386e2178411d8c0d257e55b433a8879861e51ea439c2f125a121a60d783770bc208e460691ff0e66185c2c582a117f508362f08c0b06ee08e48ff9423181a1b841a1820d2925218e0af939518b1218611e955e903f0bcc16f47fd885e02923f5c2e501f23ec2324c4f906160c449189447100916be27c842909da1b7c37a92130c920c2c18888050b5e48c23f2c3470cd11f8e276814d0de906fe0df8303121506fe4ab81be8fc30bac33c92bf06ea30342ee85d90fc61f8405247e38b361b523f0cc23294a55aa3e0c67927a612f438492c1257e17742ec81532a920292384c24d28dd187ea5d8c850c820bc40a9867b0da113fe36f937f190a0d3432084b5096617142df8bc3068a0c5430d87070bba054a23bc2f11795111633d86710149106e2d592128827090c16795c48793176462441bf919606fc4458141123224d21d4c1b303624e4a1cac3a9005106fe0df84ff120108962ab8654837f06fc112871307290e5e27791da872b06fc11283c908260e5438b8141125e250449d8393023222f21cac2250e3606fa112c1bf044a0f221c9c1c70cf62fda112c8cb028224d411283931196050449a835307290e4e4658141126a1b6c1c9839712ca1c544c98ccd0c3a25a43f0439591961c646a5898a844b1c544c941bf8792104c4658395083611dc4c989791332232c4c588cb09e2216c49a84f907260e5ca728529283e25a44598ccd201a259446b832f0c3a2444112844505a61f9439e81be8a534f8466685bf029a11e62ee8c3288ef1354480441b88361c8438e81411275106e465898b02821c7c49a43958792104c465847708f20e5420d892712f2261449a441b930626144a043958a52260c1ca88cf06ba173c20d9235027914a63908333119625e405c84f911ee0d74806941f1222235c165822d298511e620983c908ee26a4465899902821c844a4447787260e5c9f0942b199a071c2da89690c3a11dc22287e30f9e102a23bc95f12ea111e2ee88ce8793104c465888b110e0f2443c871b113a13e4a0f895b10d10f26465888b0826221c1c98397072a0f2444e84f924e2111c4c283710b9e2244385871d0d0e1a0444b8153068e257437b88830c3a111449984148793232c4458393072e1b6c38b87131122225cac58347110613541e484450c3a223437b88630b6a026c9a743c991960f2444544479196222c26884d710c2225a209c4130f8221e42238477113a1b6c3f58479127a23a417980f901f6196c3b3887306da0b04186955f047649e443444778826111c465888b072e0e54294865b0c3e11da294c4130f8221e41b884471196222c29487088f83232c209888b0e421ff444b88730e3622743918891257e19e42e785dd0bc24b0443485c30ec2218a294c5cf103d111e20988cb09aa222a209c8cb0f82243c2098969028224d405c835d11ee111c3d5942b13160b6465994e51165111e4658141192224d2209c4130faa2412209c4f107261f2c3ee844712ce14a4209444791960e4c1cb80d101d2111c4b2490f8f82135445e80e90dfa0e4c1cb85011aa24c8245ec4d50726243c01947c18f8222f4493c4e10db2249a45ec8bd0f821384465896b0172259c277896092d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c9d481350daa111425b85352495316662b8c5898bf23545c88c5b8b3e2f9a62cd46123ae1dac39c8417076e1eac196835d0e421c6c3a78b4d0596526a21dc5370875315e33b84f917e5312604785b517f5311e5018b752c2231c2621c27f0a7930f6a0b8b2c98632d842508b728c9b13b43264c2796460e8c5904c1387f200fc200490189f2507a29ec239035e0d2429e81e9297217fc60b815b1201303e30286030b2a0a82604c5890afa10023c3c3ad0aba1e1a601cc1703d92fde3a98bd6979b10a4243806d25ad10ee33b86cd0b3e2f3220dd27913a90bf626c8c35013204ac17e843b01590dfe20d837e97df13e49e94be189ae13645004bcd885213e433b8c77179a2f5a5efc4d909a627e25edc48b179b121c0828fba97972d8457e951714052f1e58e8ba32a2e28a25e2c5950bde51ea5e1d35b03d52eee9218bb1ab96047a5d7cb4f13ee545c5794bad8cae1b325d5c09913fd2e9e57e846114052e0e199833114552da6308848687570eac1ff4b67859632825b2cb05141a034c5bf4b6388020fec2a983b4967b06cc0f648c18dc206bc4604835869e00a42e18834964b0d3c2e18929106b039409a40cb8cee2e7c2cf80cb02261b52387ce3b21aa063488642479082154c70440cb8cee13e4370834f02422a0c24581cf048e10bc21885c3026a03940148929011a2f3405a870f0652084c41a80ca96232af42508ab6961f49e4a0b8aa48c47188c57c8b710c522d72311d2b915f6188c57a4add8bb216ca128c2510a4e20b256bc74f245e20d252ac1210a1a227a4c9ca551a2d091e1a780e7048e264a541c4b5265d29fe2d980a4872f5104957839694ab4f1c9314a1f99de4d141ff4a1d846a08ac56049fba4d2266a1b4c35f06d2582a4d4c42f0915269e9a2934d08ad2666917937123fd00ee01d80328c3710bc30d4037820e00da4cad417082e2cb41db874e92eb04144ba4993826a170e04f85c2931717245fd4983880e14b4292869092ff06bc11c81e692f70b549d84975820200a2448c63709520d1c2e4888d11222fec92085e5114d25be11e88e986da56a2448c89112ea25b44b7897b0e2e2b6447488a492f72b744bcc22b1149224631b8891095125d631b888d095208f42e483470fa255b418b862c92e70d8c4b8c337293125be50d8717143d25b60a084a889f7021c27d496b8cb630324b4c3fd181925062f58f6c8e1b0d142ee88c2895318dc25493c912821c344b4896b04660d7463f89b892d31c3431b84a927922504049896d06ba25a49e48093125d25b64978b6892d7298c4fd81cd16d1207678887011e291c3631b84a92792250404980a918c2207405a8e850f7e4f242748d070bf21c349094969a7c62a124b3c09b125d259616c8caf2b8a1d1417f8c029283050c25448fd86a2352a254c4a916c618dc47e8c81143123f61ae94e528e229fa208c8fd082123ee1a885c911f6223233cc23326f912a625481468cdf1784624941f0966303433a866f0cf2054caa44901934e086246bc5cb068912a631b84f127c214242e285bf11ae1c8c38d84a912022416119835d27c524065428a81068a3032254c4f10a1220741ae84a920ca4f8c1ae8a85146e291c3e09279065a55dc52a486f89aa127c1d1850110de103a47ec7d30f0a072a46bc63727c216fc2e285b509e21424531809b287a1f2c8eb87d51c62505c20c8b69164a173c3ce48cb894229d233cc3452cd5170e05080288017031c00540db8b96170c61380db0cea59aa005c0fd258a002a31bc6370cf2232c1188a829197235c0a2867911ae18dc47e834311962ea247ec22b15b5235e33c8637046a2d9a45ec58b0d31207648089408cf320740a28637046a207433c8c6111f919e631b82350cf1207631b88d7103a08c453f481d8c6e235c40e871d04622a0240ec637103a235c45e82210e2624141188a84920b23fc18782f30bc230344b4892291af207431b834311ae08ac4b28ad691af20741a188d70e261c7440e83430c6e088447482f305be08ac56e48e984562b6240ec1470c6e207447482330e4229fa474c23114c520764748121035e0d3c48289670e2a2eac37083771039259e390890492b74c4c30b951a920b2414474c63711d219e431b4941946e08b453148e9845a1c8456b467984562ae231bc637028a18dc03a895b00ea250431bc0750c6e2ea433c8a1d09b220345414679828201d45d48b6711d201d431b8a8312ce0d743918c0d175a19e465f8b4092cf01d431b8a8315b606b41ad92790e461dac8eb8bad0f161eac0ff8cb30b9e4afc1688b408c6f18dc0a2863700ea259c4adcbb10286256c50e496780ea18dc4a0c143143a01d45b3833118c22b6c1ad949890e71d7c3a18bee8c6f01d45d48637068621cc465c8ff041a232c5d848f7866e04ba439c63700ea2b6c0a088a5143918de03a8ba916ce23a403a8b670c6e0d7409e87670e8a21cc6bb8a1c90e70ddc37081af02420d3c40ec869065118de03a8ba916ce2b6c47b927923ae201c3d587670e8a0d6c26a8d77111e140450e8723011e2eb431b8cf7162518de1a780e71a7e0bc44398135170a366425b859f0c6e1b5433a834505421764925407580ea051440e4919982e4a5240ec075103a318447e87150286320450f48fd96d20dac0a193ff13f5207640e88fd00ea24640a189409233) (q (ReplayFast.packedGroup 6 0x32a647287131ba22b92472cae712f228a228bc0b509fa107c30286030b8e17242d084d50b0223947ac8f6d0a2e062c08e8f7c91eb554c24348e58e2e1c745c88ae9094a110a28bc51700f223d44724ca1813223da617cbb9299228a24bacae70e262b9247ac71315ca4fec5a448e595ce4fec5a548b397ce1d7a432c8f5091909ae05a82fd002a0d0c63b88e912ea15ec2f488e5116655e42f385ef0a3a06cc0f681e9008630bc0a088650e1e4cc413548e592ea00541a18c7706e20e4408e82ed0d1617bc612953111c925d600a834318ee23a417e8ca1023a0e440888371116625d42464ca1802a0d0c63b88e92819300e250844290cb161c4328c032455326e476834325360e424bec371100925d64be8585161d22ce8fc858325c501360868111009a25d21cdd2130dee13b4a1b417182e222cc1cd8328992705cc6074c8d80220942459c24d02e622ca345cc07263e041c34546598dc21962645c54f2a55320e1de857d0919033e18e80cf125131e628f91fc985f0bb4a984c0f8d1a0b0a47ac42f0d21215e2c49552811b06c40464569863a06cc160868501490c662178318830306042444071877e01c2279d22f27320b0a21cc4b509662a0c9cc84888837170c0998109821230ba18cc68511e90bf600a83432b3600541a18c7705fa31e41c883170fa2556a0c7c18f20e6431c0c4913c85fb13f417e83190b3e107a18cc01518ee0d0c63c955f05fa4c7c1c88317062a0c6429a86c5274607b4a988281022e1c3a18cc2fd0b3e303c00a8c77068631e4aaf931f0e1d0bf600a834318ee31e41c8835706360c6418b83150872261436a85350cf64e8c2ff81ed011e4d8464582fd04aa320a17ec6d50a6a17fc2e7865b09fa13cc9b1848307fe01cc17e87030ad2215a17ec0bf0e7e1d048eb87450f9a106c63882fd1749322e27e8c7718f21b5429a841f0c0d320e64185ff03da07a42f380430a3a0592643d53303d9320e2e085350a6e1b323f5c6d721920e7c03e934c8e1f1c3cb0e81a30fd531f663a86d698f7398478580bb227131e6179801498ef08f400a4c7587f2312420046198daa186436b4c69801231a471d818721a931a60ce968c98b3316421e843f022e3fe262cd189022e11047f24c49807e5952623c009188e067c0c290f2988f45840c490d4987b44142434c33846e06bc1a193b90f7507de26481f6981f0444999848c974f3d2c953848c822b0ef436a811507fd2c3e30285a90bcd295636486068f3748b43cd499595961c4c56449459d9a370a46ccad30e262b523f5c18b1c3118662af84448873050400a42f983da156c0f341f7898e1864194412b8052170c04640cb888a569ca3b40158196005417c81f70b922234284821110024f8431d84bb09a221cc21c8c43025510e638b8a0316c21284280880710121d143e682fc825727fc5ae8b73157a55f43eb873928861d14405812b087214020fbc0cb05f213f43bb84f9283e174c8068b0f0ed61da48eb876f0f161ce43cb88070fd61c7459584d50832140435386c103ee23ba3f5d00d09f22dc459484170db22ffc5f983b70842196c24480f9045605ac4ac42f9802a032c391871b05f21fac44682110c7621cc6408a2890e70f243a980a50bba2f5a3f5c2f90e421c8c27e8777144e13e4a0f8d77013221cc57242f9a9ca1c8439184fd0eee13e4a0f900d15ca2d24116946117e61dac3b491d70cb61e2c3cb87ab05f20b449d8429f866e50c200ac0150b924f8492e401589fa051c06584fd0eee13e400a8bf31a2e4abc931401589fa032c3bb900d09f2507c14f8b0f0ed61ce405a85d30ca6188c378923118660bd400a8f851ec605ac59446f18b9e10622e9cabf0e3a2af2205caf90e3a2bea14fc7230e422d2458d8ae505960cb49ae40cb89fa31a406540f589b2127c46c40cb98b213f426a829f069252ec06586db0e2638c444387670ed6475c55f87cd0f46201c6b5823904fe102c2808c0f086e107c5af859f01ea2f9c212c0991401032e14f80cb18b22dd42128a03188e0cfc3ac949923ae0d5c61e81390cfe1faa212c0cb18b22dd436c829f0692135407a8b6114aa039c61e8b2d0ece475c3e687a3100e140421c843708164c7c56080b502d63ca214fcc59019631cc14f84250e2628042dcc36b12e110965d3875923ae1f544ca429f98b213541a7829f0db61c4c71888870ece475c55f87cd0f46201c280840b074210dc68b8b5e881713540568c4908150a7e1a780cb18b213545ba829f09de03cc0748993026a167c047891517ce1dac61e429f98b20ce45b08629053e2b0411c8425187a16de48a859f15ad109626a87670ed6475c4228739100e1bc420c85010b6a173cb1b859f0bfd0a7e31483390db2251426a869b08c60d9c93c87670ed61da48eb88450f461ce43cb88070de2109420b84190a0216dc2dc83b70ba6127c3a7866512ae2cb43e1824321464a3c14f4849909255ea17dc2fb11dd31ce57e871315f5032e62c84fd028e111c4678c730bb219dc27c80a5085e032c5ed4c73843a13e4a0f80b50cee166c0658c29083e1b3436a8f9b1f3a157408e8c6d87c60f747224c5989fa3164634d4e5028d317e16b935c98b3315c390871b09aa0d7462c8b1f069251843b3876b23ae1d1439c88071aee10642808a2b0b9e03d462f8ba5011e127c5c882f101ce) (ReplayFast.packedGroup 6 0x332c5334f298926126c509465d8cba27c278ac4931611276e4ee849313b53c4638d872115d13c3e38d8ae69e131c845724a0f893612845074ef18e462a7a76ac49315a13b36391872116353b1e3918721144d2b2e5658ad5012e21ba762c4930a013aa6b1689d28c8f1c6c3908b1e84ab0bc432382552cda1b4436b82490b2a1a6264ec5e119393a961b3813e928b25140c681a71da53a764c392b10aae17fa74cd3f5270a17fa74ac1951e8139fe121816b1cdf47a407d93ca9c3f0bac08f4e0d9c3e383485b819520cd398e6368e609c830c349654e21802200340854e1f9c3e06240d08e209c3f44040c38e789b1f39046c781930352387a6c7d0ff032239d2636cc6d1b1d39068b78e41032a436a72dce632be60f5c7294e3780920ec2711d47d2ca938762ab94290b99385e2c180a49c2b13b42844d8781f6198c6c34e13981a17843d0858b043136266c4924298bb0c3462e40e1849603849df4e0b8e5e1e544bd4e079ebe1e726fdc5bf0b8a054c2228d4687fb0f2434183fc9bc71a9c83e4d8186f656d416e8b1482cf0d4c27893e502cd20161a98ccd286e1e861e48c0d283e12cc055479f84861b6c3cf87a10e021e5c9d846f78db6138c21187a30fae1062344c3c91aae21cc40287530c7257fa1fec3c90fc605342e283fd02a511e623c86f68c970f246c092c10d12192a6f0c337273e189caae48d7859609922f1c48d15061d5c90940df8cb603e4a76402981be03ac01440db86ee036c25994190e16178c46b4d578852355a6d7d53b16310ff61fe93168fd3108c24b87e89b5b16541508c869b571784606867528f5369e11a949e9b4b139c22d476d8eda47a26d1c59b0b8e181a114c35b0452527a6d0c62903c536763b7898a9b3718ec0a9487f83960b5c3bf887e9b1b36341e24ce9848633a26cbc1532425326e0d7836f047a0d0c57f85c9111a12ec64d862c9aeb35d43b3497d92fa4ff2419c09d1066343a6c9d5251a1d3646271962a9b1f46148d883df1cc536365ca8d889b170ab45f8843f204211bc8944c1bac7a15b460d4d898b0a48bc10c4d87892a53b26c1c121069e23023ccc6770a4107ee3cc81fa9b030f2467b86838a363602325c68307fa054c3254d818bba1e7234ac23b0bc21a526b7c7d11a591aa61e48509111a172c46b84b31add161e95f86a90b0e09ca502c343140935fe1dc8b209afb2ac438e8aae9af3088c7114815868e507c2598d708d2b248c40a86949a5b0d343208c8505ca09148ee4d01a5ee57e2660cd2d0e26340242cccc114051db63b68859298135d63a288451a3135ce6818717163535c61e489690b8a484a6b7c6330e0e17740524d6d8bc24afca49486990d2230217bc2f7186935ae8f48a509ad34f84278954b0aae1c340e34d67911a2bfc1e48151096617749384d65836a34f26b1c31d061e0a026b0ca371a1e273256dcadb159a562c56c4d5fac2619745944d5d99de07aa297d54310fa17142df81ee857f1b5416082bf0b2a5292286c6330d990c9e28683270a5d35662508cf89aaf13b4a2585ae9aa7354c53587211521354e38d871314d13536a4b8bb89a930e841fd4d47885e51ba6a2c2310395350e69d8721145532f66a18cbd14d5350e38d871714cd350691d87130e2e2a3269ec373251932362ef8c8c82e300140b84d3b94021c4c501452f85ca14ba698ca030e4628a2696ca2b0e2e289a0fdc36102d607ea4bac9750e3a1c5c5744d299a562702692cc711a1e2a42690c08f1a3b5054a1e4d19867e59bc63880d1011e0a04ab281ec9a1b26fc38e89bc9a1727c438e89f296972d3438e8b4a9a13292c38e8a4c9a0b296c38e8a589a072c7438e8b1e9a0328a438e8a2a882b1f548eb8415076e121c246842101f21e94181813a8b0f161ca5242ef868e190464287d10b460bbc18a91dc830306042434c8d8b2e1812494c099013626b2472c23d11c904ae494812a97ff0034646498b8db22ffa479c035250d14ce262853280430084479470d8a4a1c3247dc351131522463e888fa8e13005444846738ce61c225f1c6c517c51f7e26987de8a6712dc2994cfd91da4a6a297c3490a5d33e626c85008aef0d4c2bb46f787920d3467b8151096a1bdc2e281530ea6522221dc43b119d33de1a681510df133c65ab871316a9339e5968713165510ee22385d90875338e595871d1651032e33f80ca99b359644f34cd199a22afa669c09b044e0302668c7131581333e5b0871316bd332e38e8a68998b280438e89fe99871c5c560464b869a192c37b4cc18e2e27fa65fc4d5188932f63918a8e9973026c5184cafac762b02322c23f18491016a5d8645014906e620281b882cf059c0238043006500ee01c803a82e306bc0b84cadab6e4fca654c02b29ce5992495c343047a55b418b955a8d6f33948e042fd913e4c7a11bc5c30266501a0eac841198207a200ac01503aa08dc17e94eb125624044cb836f046e06bc1a192730d6e177c84b88e9107e12340ee93271b2524ae0a095b9123224ac619497d8bb225f263bc9d50e2e274247ac5d9014923961a1811d05bd145e0bd93c50b0217fa135cf7d03223d620eacc77002a09ac9fe82fd068623a40a080b50a2e4c7c4728aff0b9222340ea84b50966180c2cb83eb11e9239665688e519521c4c3808b4915ca05ac7b04cad8e2e1c7457489791455))) (q (ReplayFast.packedGroup 6 0xe8c5a946518aae194208ac67b0229358608c80329ab30cd40ab8d2c9a8720fc9de4d3b81d22672585c493161534b6166826481ff0c2caaa40e181fe03824f2c15713c9040e1758103023d04b616b812c9247248c1878e12819b03dc09180cc9a5303a427792c308b2190c2474d25a08a46e4236919e95732ae44e34d0182ae26b2678c9090b651976331865c990b0b54a854641a0ca051a177cc850c821b5c2fb82ee951b2a343908a66999f34048f44a85950a458a0e8c1d124f12a6e0198a9b1c25148e073834b024209141b9852317f12a160a09614950329f42498a8494c729842498a6291972d2c4658a8098070d346014a1b9ad6298a507cf29141e286a60dc34118070bb492040378cfe00da540cb4b15012efe4db84a113792dee26b84d9137d2d2e249849b14f12d0641f882d0b021002516c83f145a20b256dc57f0b412b6612294f1159600a2569d61b0b412b2e0928d64958b126c24c849316f52a8e03e811e954329842508a66953756e49544575999e1c842ba41f58b3e07d254cc23114b52a4e5a69425168129d6269899e94db20fc5df4a2d8b1612324e6ccf10e421c6c5c847d98fb233e2317cd430e3634ea2bac71b174915b6b1e8c1b0ada15d4317466d9ce637dc23a8e548a4719b429149c3a08611d48cb486590ca122246ccd9d1d491a6628f851b0d311936384861f0c9a01d431b81411002135404988d924f21d9c8eb8745100e242ca198a75150a2b1438b8a6d15021904b38490b9a5626e246cc2ed06820b7c11088ba8c3f193403a861f109e050400a92790ece1d144438c211a4a34a2427c4f928a649c230fc8010c3e11e4443801509aa34ac5478c0314f91f465a587170e262d223d3c7a70e3a1c4c5d147a7974a1c5c5d0474b844e4ada326c4a900ea1934633861f002a34ac6a9464d80ea193439087230e121d2c6958a8c8e9711e420a41819e960602326c075002a105423c8d2b199510566958cbc844706b411193ee84e7166c366407580ea09cc20a8a9505e6193454d874b09aa1404249849915322a5c0a0958b2ce2270c550861d01321c4c3188aa30b7628145164765846258b23a5c075082a2a54139864d1536201c40491d70e8a47a45498861028228b4a1989c28c9b09cc03a8415152a0bcc4c28aa30e260dac55083931386005451684eb8676526220ac27300ea0d74390871b15422a8c43587c11532135454984151536124c7eb44158d5228b44678677088e13e42e781c7082a1e9c4e1427380ea2a7c1398a2d0e1213ac54a8141138613647d9880723ae47a454982e70e2e281455144eb80ea3bc2139c075153e09cc38e8aa084e701d454f8723152a09cc4e184d928661d144048fb3153613ac42d8717154513ae03a84ed1ab22a62139c075153e1c8c0a08a9480eb19341788273068201d43a587d110c208f448580150e12050418a831706ae09547e984eb0e262acc4ea91e901f635d2275cae915625934569866309d51d2e3b286e7109e1d2c46c484f8eca213c3898a3e909f1d944e684d70dce43743a287631012213c5628995296e59c2562c49f0a0127360a089cb8e2627523b2c76509b2272c51e8ae90a9650ba4e5c76502821a6c64286412b16187c69685b52ce22b2c1b589cb15b62b0c24c89cc9397272c4e6c4d9133e33e440487452866358407d8a2e9397124c24f8ac48ecb05044e990650c82187c69689d5157259c44e689c506d6361c4e4407584e619341b8890b04e619341b885a3044205044c2876509ae01d423b858713962b6451a8aa9012e0d8c9be4ad980ea124c78784d71da9272e4e58acd938a124c76a476584e61d943264ab993a6562c4e5476586820bc427f8ad884e7193456684d70e421c4c560847718ce2adc55c827309261d92139c0f901f609cc5524c6785e2111c63388cf0bb21012565cacb147d2b36326847709fa051c32682f120ca2afc7848f11159a2b4c24f964d15922c4633b9052959b140464888068c9b19345668b1105da1b9c7548a0512e93aa617683410dce28ec0a089d1012e25d416f822112752c4638e8acd8c9a2b34176834112ea2b6616f8a05028208847548a3c959b05045888801159a2744568849315b21c2423c8a3b039a2b9a566c49b09422b3423c8cc38e2e2b52588c14105da0d044008fd319863f3428088071012475c3a28b109f9b3f4c38b89d50a0220243a28d0f147e25bc3848ed51565330e40083410c9611e46b382df0442330c4e8962d1475330e7e98cc3146e3b54787d62d145d3b561b18fd6946f58b451b4cc39f9a2732588cfb112de1c248f48aae8c9b330c2e9864d1faa200476a8ad88c9b193423c8b110e463c3a661ccc30ba613547ea8abd15b20d7438d8ae70c962abc7ebc0fb133d3f5640087230e2e2ae455b8ac1108e192c5524cc38ba611e46618f0f1579330e23c872319853f4e26c84d313953f364e5884713893f0e17181070d1a0b0c2c6848c99a33c446684fc193a21c744e947658eca04e2784c4d709a62b4a2e9c5d30e463c227d9c49b0a013ec64e8943314751f663ec94329ec7149ca844f61aa3e201a7afca4f0e2e292a7a9c9e10e2e279278ac49b1e2935ce4f0871d13c52bf657e871715f1340e68187131ae52c161cf933721912c0e582871316053d064f2871313c53cf65268713149d3cb640385009997) (q (ReplayFast.packedGroup 6 0x94c07d91e90ece1d14a198d01059a3d1479a8e2102bd15de4d68973145d119e5028d2b24f2475c4038b7b0a0211942cc8a5a87cb0504145c467201a15dc1f2828b07fa574c34183c904a61d1ca0f8e6f12d21e8425985c506560d4c37a8bdf0a021874403880923ae1d143c79013286627fc7e98d7502791d1e233900d0aee0f9414583fd2ba612a426a88d688cf119c1f2828b0e8e12a4384890114622a94a0b87670e8a1f34a1989c727c216d465c943c8e8f0a2c129857707ca119c3a38e6f0e9a13543f18ccf19b23eca3f1c3e50aee0a2c12984670e8e39bc606865b08c64f8440285b509aa1f8c280480589360a6459447e3900e20248eb87cd27da286a3a6ce6f08c6574c26a8501100a33623a3cabd129a2a92233c4670e1212a41f2857705161a2426a84431a562a82233c3e508c607cc14584fd0e8e119c93c87670f9a051c9f080e90b6a00cc047943c8e8f118c2bb83e505160f2412983510b9214241cd87e309a2574c7eb457787ca0a2c439866f0d5221ac3e084a90aee135455b84931fad15de254846789aa3f5c6958a6287cb119c39183e509521c24480900d06ba15dc5579541147515de1f284a9120202d4233828b04a608b427e8689028e13e41e48ccd27c250dc2bb874717ad0f963918467051613f41f2868307fa1d3449b844f0f4124de1ae893715a11d3614583e509fa07cc11680b5028e1a0c1e484f106a64f84055874d0e8f17b44a043e588ce1c8c145825307ca1d1c557835d027a39bc3b58a590e8608cc93d474786b2119c19687230516094c3a3867512c628ea3a3ce6f29ca52644e8467592d6312a1f2c72308ce07cc14583e51f9a34ac276850914b1119e145887309521f0443586a90cde119c26a8675120a28ba33ac35901f61ca44cf8233092628d2233c28b065a13f40a381c70cea16544ae935c87cb08b4394428b88ce0a2c67d89010c6e507c25e8c0d0cb6094c3a384d70532338c1f28ccb046220340ab8cc518821404404877f1f053106ae992c3255e318a3a3c467051633ec4808637181a196c2f0837704a62dc414c849b05b6338c3a383e519963dfcadc815f1b390f962f08c0d06ee08e40d7942307ca1cccadc8d5d0bfd1d1e1578bdb199608c426a874697b708e48ff47fda3ae1eac2e9c32d05ae526a145c4670ba649e48eb87ab016a1ff45ed85d304a600548068ccb047e576467182f5066a06b47b38c4105152f6e2e98fe50c6d1ff6116845e88cf119c00a94250cee1a2c2ec95d9047e094c54c45d9919e176422384f90b3e166c3fe8bda95331b349ca88da88cf1f84233925c92230b3448848d78a02201c8eb8443027a2adc181942088bf0cb416b845e88cf18dc64a849308ce35b4606941f0cb612f414c88d716562c8c52892c3013618749c848d78e422a6470d487b8bf20022233c49308ce21ec5528b23045622ec07484ef011e34ac09a834f14a1119693c876b0ede119243dc721065a317c558446790f60b348f4876f048656842338e0713162afa43dd1e90ed21e5c3b3878f01f60d8c121849918961ca4165865b2bfa0a542cf81690daa1b3408e861d10f6235a64ac637192a35b4606865b1e130a647848a990e4208c45284f099c362cac52885bb197f026c65f80c09c371c841ae93e314b5351e8eb84d528c23c2214dc32d0535325631b84d50a02201c8eb94611fad0c068d880090342398212dd0f921ca0f8470d412f8b6a0e6a056ca5b0e26297204ec33b09aa0274097875f0f9e1d8c056421d843a0c546a3830b0cee233c2f18a830c7a1be2117c22f04b6055c1808832815b1f640568c949bf7541cad94873888e087418a830b1a8e37ecad78872a02726cca8b8a60a01f124c3ec4ec597be27e466c8ec4804b12f4012500b8926219a7eac30d2cbd3b366b98d0b0b323f0273fc1ad106527d64fa871313e5381e1b38e7e995f27943898fd48cc332bc5b98661165931ce5b0871716b9191e3238c7288173b342054da188463682667c3fd09da2ca42848cce8f3b0dd41e492311c0e1e7425985c50de93fe623184932c9a08a459d4fe59e1e49e424d876b0ede2dc4232c7391316119420b4fd78a02201c8eb91e91e1e2a927eac9bf02ae278a7e9c9b302ae275a66cc8071012475c3a291e919b13f365578b391e23124c7874aeb94a2055c5754f0f89aa110a784d1d708c657dc8f486d928422c8a32ec65d145219844fa49e593ca27024aac2c92b4910de1b8834715fe172444684b307362552056c43701590da61b48ac106c22cb26a4c3b71a913b1e1b1835d165139be1a885c907361e82697cb231a5e2d625edc67717b6233a2ccc16b04860b3473741158b32045256cc2e315b139be1b18e6e9abf0dcca0d4833867620ca662cec7198932be2318d5e97ff58e4657437f897e0dfa4add6c312b52146273885091af0cb446b422386c2088a04ac0050129056e0ad8bfe803b17a400e4ef1868e490230fc4630c3d1a0e29286829a8f19c46a3470d8a361c3254ec07515391936129864c995b0c74656439789de0e5a4b2c33112c93aa61a8955a86ff12dc1bf4569862e15a24adc31d12b5028e37180a29d4b26fc2308a4c9ce738c45474e139c622a426cec15705b6420a6c3d3850dad35d616d93de962743940c9918a96172c2c589406780ce2d026b5c2db02ae08c46634d6596ba) (ReplayFast.packedGroup 6 0x172428493e109a213b4233873d142d216e29884150e121a0c049885b113a3c442ba489d869e12bc047888e90b714c434180930c5e1364233c22d08cd14c620a87090d06024c298888d0b92142430e93e109a213b442d889d09263d84280489d93f2548423048678126216c38b95d313fe219c639485b9406402c5b04531910e1a0c04984150e122dd426bc4d708ca110a20ac683012614c44648cd110b61c6cb1c841513aa4f842da8cbe882b14c442d871b012658e434188c909b250bc3a287ad11162acc66884150a5e227c56a900f0951222e165829a90b7024c341853119a21054560885b285633349f081c70dfa2adc65c863d0b6a16fc2ca886f156a045434a84a9154a124c331829890b7024c34185311192271c56086db19a2105442d809d156d216eaa185b51a4d14c620a853101261a0c6958d532856216c38d832d09aa4d7422182c907262a0242dc0930d0634ac6a98531082a50ac37e81c71e1e21665308a63093e045452f480f8fbe12a2298c5310e361a0c42c89b32bb2203a42cc8b70a63024c3418bff0a622704407c4d908cf0264233453181261a0c5ff8253066a14c404d81ad19a61d043bf89e5039114c60d6833501261a0c5ff84d9285e025c298473d89261404407873d08bd10563418093082a201640287170e362af2402cac10e462b9a20ac0930d0610523f1c8590e3634c2341c2530d061f8c4028b33113a2234384861d1256024c63b900b19862b42402c1410d061f8c05483470126094cac78929100a27544d68815846224ba402c4610eb2475c4028e31147d20164c684610ebe1d0c11080c502ae0e3c3f2c0091d7617ec0d48ec28fc71a0c1a382530fc608f45998aff113a3aa4268831707220054179952508c2283c22147e3828220143f182f324f21d9c3a287e508c234ac4d8822b02d60b3438247e58fc60bcc341958b068e094cac782210fca0bf46538073120e31a2402c7e30d06562c44f87e5853e129448547e382821a0c1a387e304561f9232ec65d12bd1f9693c88a50ed21e5c26a8d2b088626c44de86a712211f8e04988e90442229469587a5937a1c5c4e0474789aa22946958443093626f2341c14101261f8c4ba87470f4a1c2443088050d0647a23d2c0930fc61d1c4ba82f309aa094c05487a502ae50bc04b87e50eba18dc3c8889f100a3564166861d1b0e3aea402cab10e262aca3f2c0930fc61e940ab823109aa25d4129942f012e1d7c3ae87450e861e043c888090e3a26542cf96710c3a4e546638ec3035203123f1c7e30fca1c24430814124f21d9c3a2859909aa024c65089f48fcb0504695809304a649e43b387450fca1c4c75247e5a4f21d9c3a296528fc7024c93c87670e8a1f8c6a09433028233023f1c093068608f438488e90b321f423d2ca3f0e2628f23a6d42f2a2e29ea3a5d42f2a2e29f23a3c9cb13a51c7624c85008d2b0bac2bbc1ef0da912be2778c3889433e8c79c84751f250a661b180fb053111ee06093790271119e8e888f6886f3e8c7cd846b1f250a6623d84af133d0a2e19b825302aa4d14b448dfa83f707ec48840278bf217cc013409385160a64373834708ce10dc4c2958b0cde1aa46b4881f04420dec250809311764df41b18aaa8943135425084a5159a2ae2252c4d50886124c69589b689430a7c25094330eb2475c8f4900f1551128651a95cf145d10de14581410532119c34a857704a60a2c21b84a1094a24049fe89c50b9e4eb4a0b44a5812627b44dc836304624df2250c69504a60a2c21b833708c21d648eb84a1094a505c59f44a1851611843a288090eb2475c3af833709b20f2425084a5a7fa173c41544a18126140425284a1282e2cd459787e50b2e2f9a34ac57704a60a2c21b86950e3a27444f88c0d12aa3bc238ec34704a6253424d89c5181a1e8411d857d0b16563c0c746958aee094c1458437068e136434a809911ee1d648eb91e9155e29643d0812f825e349a34ac4d909360264b3b88f68aef0a2c0a08253051615dc21bc015086d15de93c876b0f161d9c3a28367051615dc230890b10b64ff434484d10b9e110c3a58bbe8aef0a7c2bb924f11ce26f2341c7670e8a118221bc437140915de24d8f0e88cf0a2c14c8815016a0a2c1a388e904420ff41738141140a205480687c108ce1a0c2bb8a368d0702a44e882db12523a1a2bbc3fd0f8258b451d87e91469119e23380931175119e93c91d7100e1d9c3a284d508c23ca428043e58476207c1878daa85770d0c44542998516094c1f284670532403434186370aee1c7460685e104761a5440982e711d2327419582bb1d321d1c26c949908c20c0c3ac91d70faa1e94238c13908e2105a3a3cd0d02ae08c43a3900508da41ba3a3c157046241ca38ec28b07ca119c14c85770e8e0a7c3b2871d14751d1e2bb8fc11a5634322bbc34312dd0a6623383e5051615dc6068901041a196c31b874705321d9468247478532342a2bbc28b08ce0f942bb87470c6e4ff42e7941d1afa3f04a0b87670e8a3ec4a19871d8e3a28f23a3c2531d9a0a7c6be91e9129a1d9c3a28fb08aef0a2c1b894e3016a119c1f282530e1208f450288e51d9a0b24089829f1afa03ecad1865b11862ddc2f78f3888cf1f84145870d06e2119c2f0823b10f2207a233c28b05e60a2c50280b5130a18dc1f284670aee1d1c3b289c48e8f)))) (q (q (ReplayFast.packedGroup 6 0x4749e780f32c0d04be04e806b1e1e03cc384884f148d03ce24d8f151666292a049c09d00d6024c3378d2b00e9024e04e806b068e024c695807512021e8409789dc8127027403583471a5601d43d0839b0b6a1d944f0849b012502761b8806b013a261415d863701e6144c2d1847700ea161c1109163052a076693c876b0ed2475c3c58797100e14042498a5301f6076214ac06b00ea18dc135c1d1094903ce04e8371057601ac441807501e62934a6589ae81e701ac04e888300ea2614079916324f207448eb89db1e5903ce04e837100d61fe469583e500e90276035809d06820bb460d82df140a01d405a822124f21dac3a180c301e6229468640f3a4f21dac3c58367044206b40fc81690322065413585fb1f0102760358d730eca0274106897900e902760358d088127026c117406b81e601ac20a8093013a2244208829527c216d4666861d2856119c38d8a7d060e3484a304467a7c216d4666861d28561bf40e38a6110b20c1c047822e8823026c208842d84664f02208c09300d603cc04e829501364f842da942b0dfa071c2088d1d1c6110465b0822f2c6e124c08a84a881eb045407a4307806635840688393101d0a56079925c84c71f4c3c28d44813b03cc0358093013a32f400a8709111a1724284861d27c213b43f1886720161c6c3918ba2845f1354451943c8427574c38d8b98813b026c26a806b046202749f085b50821027607980930462055c04d81bd00d6094c05487e3286608bc419875f0eba0c1c3a187810f22031404e886304263ae204ec09d18e5084e0e585b502ae06f412984ed10c61bd43f2861d0592331a09cd41728c22cb207ac43309f503ce20a806b19360504054834704a63bc4ac782e711fe08ec07980930f4a024c40a84610e2e1d648eb8e7281e7026c4c6406b89fa024c035877701ea167c079857502721c246a98231042504e6035809301e615d42698493084604e42808235100e20248eb8e3117ea2dd2109c157066a024c26984fd0eee04e431b891502ea090c16694170ece475c3c788071ab2098c22085008273024c26984fd0eee124c28088071016475c3a1941728c238c409c80c302ea2dd407c807305d618a408f80d10fbd07568f4817481eb01ac04989cd012601ac0798575093e134c280880b0e862024422880723ae01e420a80f528c238c405f80c316ea023c11884dd1aa616d41a78bfa81eb024c07a862e831f24cca0b415f942a1c4c50b406b831e105411d836f01e6094c0a088ff05e61a0c186830f03aa18dca39806b24aa56e407b95d502be23ac2cf867b105a2c120afd1630126094c92a95b901ee057c2d8811f01f204e43b387690e8a1e5c1098caf13ea090c166836320d637fc0c682948427024c3a687130e9501ae9f994d500d62ec20eac18f082a08ec47f832b061a050434182f301e6024c129846303aa23ac2cf96710f364e542ab86990aba49b4a7885cf25da0ffc08891bb0426024c129882b195e3d2479790aa83ab050434180f303a90c0e231830283ab118c8b1809303aa0c0e38e850109262e143898b7e83ab201c404880b23ae1d143a18e310e96270411891e71419063e049818f0e12050439e418f81e6024c3d3814119821a0c8078d4082eb339c38d8721169903ce049881908ce10544028709069e12bc04780f309aa13f43bb859f17ce1dac405813d0272140418184690ff503ce27e8093069e12bc04f80f3047206bc074877709de094c4e68d2903aa1264215842d08ba36b441a934d0c5a063c0ba82a0900b201404988191aa6094c431823102ae026c4c69475252a3d0a402c0931032354c27e877708ce1054129822110c6055c42d863724c6187400485fb122a227403c89cd09aa026c5f3892f27221dac402489d995605dc1ae8ce690b7024c40c8d5309fa10540ab82530eee218c233885b0b3e22740498d5309fa055c129877710c63c2432d86d50226221441f811d2bce11bc6f79011032a400a44ec4fd01261ddc2cf80e905d63664916864304fe13f43bb82eb1b32190c2cf86d503de038400485f903721e3470f935529f9216e27e841f001120660a084668f9f29c453944678126119c19687210e3632d462844678126119c341862f17c213f404987770e12118404c875f0e8a202438e8c5b13991a0e20a899705920d0c11c8709012623fc4748cc10fa2253467491e927362ee2233c09308ce18bc6a994330ebe1f3c3ac91d7292e38c45ba446788ce18dc20a809309aa1a0c660889d15ae27d41b1885b0e2626fc40c8a0a90b72704506881981362352341c093082a18dc05484fd066e1a0c40c8713186a1d648eb889d083e216c709489d86de23fc1869473061e0bcc11d88eb180a19c433d827f28f5216e04b823b1155206631b841506de23fc186947301262054a1987590ebe475c3e79497100920564b98a5c900b505c549468381261a0a39eccc10d071d946a0446788ce1c4c2dc89bf01362052233c09309aa119c4e08a2b0a63026c2dd86d9292e4d3c3e587cd23ae202409c84690a01119e26a809308ce14c424c8765152229cca6480990b3e22ca298c7d90a022064548446781263504a19875f0f9e1f6424d8d4c882b024c34184150e12119c4028cd129ca23f4446861d0a621c6c56a900b13a914c64e3900b156d119e20a8709012614c438d822d10b6) (q (ReplayFast.packedGroup 6 0x4aa03ac239035e0dcc28c8bdb02e605c415081e880d753d40814037869e170c8f94023835e0ddc2f082390e65007e2da832f213d005601184fd006e007c3208037003e2004049802300d6135404e8cbd002a22342e485090422084c31d93e10976110c6218074813b026c216803702be4f842da801f1002024c011809b287a08bc3e5952d1861007e01b8093004601ac06f80ad11220274482803702be4f842da806b0126008c06f8ccd0c6618741a9942b09e203c40e38121015a224404e86df09fa2bd404d886f060e2bcc00f80f4813b008c035809c815b01ac049802301be00dc03a80ad11fa1c247878493161a1c6c57a40ad812601ac056807481bf2bf438d872316390276527871b148100de049802300d613f43bb864708ee13542ba8151013a18dc38480371aa605d404d80df093e27342cf8169282d037e011809300d6191c27e877702a2027431b803702ea0d8c3848d530136135417887d90a02267c317880b01f2039c3a1811f00e604ba04ec1510126008c26a806b0c8e13f43bb82f101be02742808d53100e08e48eb832703a90546049802309aa01ac32384fd0eee0bc403a864d01be110a097c23101890276011806b0126191c27e877705e2118c06f87d9013a18bc1ae834b0a4609540ba857501f629d206fc02300d6191c27e87770932124c4e681f50ae90276231802300d6024c32384fd0eee1f64317834b0a4609540ba8a851da9024e06f8c0d0cb6024c6b693dd0046027463384a908ee13fc26a8151092604bc390835d170a29ec09e859f013605a65f3876a825f1354097853114c5054626a80230a02351c403412fac960a6459540df8126027423b84ff09aa01ac03a927923ae1eac3b5878b0046319c254844309261f8406f872116760bec7fc40df88ca592a04ec093004601ac04e86a90cde21ac4398075095249e43b5874309aa110c2498cd314890276049802300d6027431b8709284a233c03a85cf025e29343908a40813b024c035809d00ea4f746b680df0e42293457880f38466026c07d847a81bf008c0358a4115f61354298409d88c601ac04e80df0e4208b444788a5011e13544f18443069e12bc58540df804601ac26b8afa813b01ac04e8721111e026c526409d804601ac6958a408127008c03580df0792027400a94e50a1222342e484a909661344276941f00ea03cc0a885dd0e0e15f42ff82210126110a079c06b1e2a110a04ec09d283e12cc06f8169069a484c2da8c0d079233dc2c4857d1202192c9fc8801004612a432d837701e61bf407380331536007ca3a91f10bf24a541fc852b158a00ec18040f3804612a426a81d116960a64079872314a1074601184a903a2349c79441d189aa008c3ec80f30e463b120b4c023013a2404254941f0966037c03581690136057c1a993e11ae216d4117849b15f23b1c33c409d81be008c035807503a2200423c864b0c9a02740738033011e239c4478a6714c2211c52841d180d601d46958169804601ac5208723149504be113948081bf008c035840b025e0d2406f85e1181621a206fc12f00d601d401192790e120054035840b02d2331426a84430926126c06f808f1a7e574c3908ba082d3475c40387670e8a1c240118cf9093653246bb8b70825f01ac011840b0dc204bc60685e1283e24041bb8c0b097a12cc0af80e7069604d4a3a929502d20ca40da80a7041e011402182e3070e578caeb92c682d3256c440415f80464972097c02300d601d493c91d7100e102c30f812f198a039c1a5815f011e34fc09a84d10a0234ac465415f8046239c4478cca825f008c035807524f2475c403840b0c9a074467c849b151903ce2808299101227c44b08a588127229479440238126008c17682ef0126008c4008c1b02820bb403580750c3e19341a3809d0b9208f41c8831703da023c06fc22b1175027626a8747044e232c221402381260274495806b01260d1c04e88ff00ea008c056cd2b110e293a04ec09300d602740de8c9b0a121c24079807509a2110a04ec1410046027403587651ea502760358f5e8127050404e8023012602b44e08713137d024e049837b068201ac17692410c3e008c06f8255150a01d493c91d7100e1934430823d060623ac2cf806b00ea0d9ca05822b291a4322056c06b01260d04176924100ea49e48eb88070c9a0dec30f802301be0954542871d013a1da439b87cf11d6196c09780ad01f6326453e871314f504be04980df00d60d04176924100ea557c11088a481bf0274035809306820bb4920807524f21da43cb876b0f161d9c422874506ce187c32680231a8208f444c83910d261f440a08315062e03ec66084d91a3208ac0b58c8512b2198c5dc409d80d6024c1a082ed248201d493c876b0f160d9c30f864d0046089c0d681d103f205a40a08cc104aa057c249809d11de27d204ec36d102e037c3fa4093804601ac68182f301263cf4430823d0e12265c0a080751e8249e426c91d7100e1c7458188eb0b3e502c3f54093804601ac04981411e81024e011806b28661d648eb80971c622c7c118893a8047050404e806b012620043258d6705da300c26a80230c9a01d4110826b03b1024e049809d068e01ac09786a90cde261443587c109aa207c03a8a4704420762097c093013a01ac0978075181a1784480823b1de2326c4918a471d32) (ReplayFast.packedGroup 6 0x3f3c88487c9221d024e009802312da02e41a781d1012608e404a8113022204042e1803712fe30942e085f50c3102566c4848c812700540a18169004625b405c801303a22b5c1a783790126044c08681010b8604d425b812b001e52b4a778f670da20d3c25781010242184c68f80950099024e011896d03a202e40098ad702d20de404994e5069e12340e78a8301ba1dd492181350a4e146c0678d290cae047436941d1802653940a1802312da02e41a7800d020a123454183c300de018c20f80cf035e08e410a8c25062a0d5c0478133023e05cc0e8851f0c360594964823511b507461508dad0c0d05ce00a8b6d16a2138446a40cf802a050ca7281690172004c011896d15ae0d3c20f80cf023252b47be40cf802a050c08f81350592023ca7780cf02e905a6011896d18ae02e2065c0791cc501c600a9562802702e41a7802312da004c0d780710cfe032c11c853501cb2fec01b81e9014204cc0728101280d039611c83151959032e0d7800d077e01ec50f82390a6a07a2038c0b901ca008c4b68b9f002606bc1a781cf1506037409a841b046e0c5411c93f28027008c4b680b9069e04840b980710026041c088810d02020de42e18135096e04ac0b484850196166c1d54169802602e4072c11320a5004e00a802312da02e4a7281730286004c04fc65b0cfe52b4a77809f019f0d740b8409f802a2aec6e88b6e81270d3c25a8431164a07da009c015004625b41a780b929ca05cc0388143012612340e78a83097a0ef406e8135011e028404f841b046e170c0678ba7049e167c15080e50b66004ca569053023a53bc0ba81690d9a48fc44940e5804625b405c848d077a0a842cf834f150604d404781430bce147407292631a2e0fa408f82c90bca18b4110889302ea05a60a894610dda05a20bac015125e2dba072c59f1759037607280dd025501c6082807b05fa01c20b9c02312da02e427c8677173e024c0898b108127122c0e78a830862024a09fd24b014902e60a194e50eee02e41a7802312da048446084f9201a08e42f089912b22508a05cc01529ca008c4b68777201a556405c835d027e08b40b8d4c502a3005458b8b45192e0a6a09fc01515be1c7c57040b9802a4034aac84f915762bdc5b68b270db20ce41b38243112e04f2011c0150046050c05c409d81e2027207acd2f169d03ce6138b231afe2c8424a917a8047050c01140df8d62470a011c015003e008c06f80f315de050457b813f16321c5458b94e501e904fe00a8af715de35b407aca49295a4764a9c40f3802a04fc9ee81412999037e00a8023003e2c5406f8aef01ea0054090871f0e322c5c58c835310d203cc52440df802a008c58a801f02822bdc38f8719162e05d458c4023828233ec011406b99e6531c4254023802a008c53280df002a16ec04d94c7109633cc26e861d16b603a422e83a104c6103a011c0150046007c6b68b6f02a2005400f80df004608e40d7834f06e605c4314806b16b505c600a834f0242007c0d783730a32037c01182391b5a35b45b78e3100eb13843b3876b108a1ce4abd953d0831008e06f86e70eee05c400a80df16d618940118a652b6a08c40ab833909c216ec3c983051091008e00f85e102420d3c0d78d83047201d4011824b278600dc00780e1a76e25fa06fc0e101be0d7c48d40df802a038406f8151964e0054a568ce881bf00545b680df027f33349f081c70c7a16fc2ca869481c3005406f801f01c204fc5db801527ba19d45a2413f803e0d7400a866f1122075454540e1802a2db43378b6e81bf038409f801529ca0d4c36d80df0e322a1c1198151095e023c4974151802a2e6c2118d9f28c1037ea728150810f13c40908ccd27c250dc04380de82a300541b58b6b14ca04f43b3877f0f1e333430e809b1ad504fe00a826c81c300540a880e1176a2dbc0e88a8a81c3005409f8173002a556400f817106ba03820eac23327c2026c2da887e81c300541a987a1181a33349f085270a36196c32a85b52b4612bc52b808f01c104fe00a813f16da2ecc54481d186ba0b64910417589e20d4c6b84151802a007c1a781af02a22edc66685c911e105ce5a2894d176505c600a8b27129a2daa0a8c34f003e0484434413f86a613c46b8801f8286007a078c7150e3e2c7204ecb1f0e322c6a00fc015013a05440a08015013a007c05c801515de2bdc1b080fb027e1dac8eb87430f5603c4081c333045103c600a80f119a6292200fc14102060274073801e82bf108c46c401f802a2bdc00f87150fc22c6200fc01515ee49e43b3877f045a2c5ca7293e1003e2922081c015013a040c0a8c0b91539040e0a08103013a039c097c0152379040e04e810301ce03c2081c09d01ce00546958a4881eb050457b40f1802a539458b40e7802a02e206fd28302a5027667d814302820272056c0150159027604e80e7002a037c5b78abb09c211ca06fc0151576037c5ad87f90b322c9a073c01516d6005404e8abb01ce299431282270d9d039e00a809d15760d3c06f8b5b095e023c93c876b0e8653bc06040df802a2aeca6f842317e902760a1801501be0274570835d27c253942da8a3901360386119887e81bf02741ad87fd24f102b60ab8a56813b050400a809d02862db204ec01502862aec93c876b29ca1d0c6698a6480d703a425780e100d6170a049c835001e))) (q (ReplayFast.packedGroup 6 0x4e1499b8d8e804f009c239823d0b7611ea013c23d08f6039c54e8157064205d41c6958f004e0022190c23d08f608844b3427d8642001413e40338066051a27ec5530ab2181a27dc049076913c629a89a90541136612482f128fd07c62c681f089af1b0c24c44d597ae0f12269c3dd0f6a482422144af885213a436f84f5124a16bc6ab84cf0b5619243a986690a4216140294015802a2312256c015115112ae00a88ac894f0054a5644a5802a3eaa24fc0152b01126e00a94ee84f3005413c4309802a0c2224cc0150f91124e00a898e88f7005451c4473802a2b82233c0151765119600a8a22888f00543924443802a129a21dc015095510b600a8726883700542564415802a2e4a208c0151559103e00a89ee8817005457743e5802a2cc21d5c015164d0e6e00a8b42872f00545a24393802a2d1a1c3c01516f10d4e00a8b36869f00545ad434b802a2b3a1a0c01517350c9e00a8b9c860f00545c04305802a2862181c01517510c0600a8b6c85f700545a842ef802a2daa176c01514910a6600a8b06852b005457b426d802a2c52135c015162d098e00a8a5684ab0054544424f802a29da125c015150d08de00a89ba845f00544fe4229802a2892109c015140d084600a89de841f005450841f5802a28820ecc015139d075600a8ade83a300545c441cb802a2eda0ccc015176905d600a8ae282e700545454171802a2e2a0b4c015170d04ce00a8ac6825b0054537412b825604b40998189205e11b48ac4167833e064c8334135a20242dc0c291708267434c2369016825b459c0c490d68257420c803907e80bb0174a2a41218242066c0d08bd282432fac0cc8d14822b1c7c38a8a288203194c30d40e582021c640724101971a1c545c740e98e222d4a072c71f1721038660b8510819f09fc484821a81730ebc9b2803f1b7d029e37186e50149028eae694c8814311b4254408586164d0a038c63f271a550a035c11d0dad00de0a180870026008c4b6803724c634ec00a861d00e229940358b6c80e3005421d835d00e2021438a80a10b3e026c27088d5171501c600a8a89176e08cc4b34037802a028c01b8143002601c45328af716b62d445b68629013616ec6799397295501c6011896d0026021c0a1803701462b5c1ae80710cee50942ec86d503aa0b240b8407186ba01c2051c0370286021c009802312da00540518a6515ee2d6c5b6862900d5028e2cf80a10cee50945f78447173e0754915823f153102861ae891500e301c49108085802a4af2038c01500e21c546d74037802a1bf40428143004625b40438013199a0e4c9f086cb023a358420f85b5006e032c047835d046a29bc43f8b00810b008c4b68087022a071a01dc03b0109021e0a18032810b1adc67291710d5e472a01dc61d0d4633948e186bb22e500ce01d87770066008c4b6900d05e900ee00a80330592004c011896d1ac24f8404785b5010e00ec096835d046a0e143d6877f02661c6458c81cb151500ee095817480670054019802312da0394019803b0eee0054009802312da24040429263118a033a01dc0330eee0054009802312da240401d9263118a0382042c4f90dc2048432984ef01d210a468b844b0aba1924299403b89f21b84090865309de03a42148d17072e0e9c225864917ae4d8409a4033817233349f08557004625b40508111022e00cc01d81d91c0a345a01dc0a1022e00cc047811100764f842da801306a613c4011896d0242021c05380850202088411f8175025a0d741c287ab0f5a475c3bf81330146054c64981668147028c1b981678e3204e2099c015150e351458a4101804625b466693e10aae028408881170066021c0fa835309e204041f483f3091a1cd430241018026008c0fb81d0814333349f08557004625b40b98169021a00cc7028d17286e1684666802312da4f840198e051a2e50dc0438169014217e408040a18026059c011896d014204cc45a4169a7c216fc666855706a613c4011896d0242047c07487b3286e1954055842f039e196420f85a1020305a40804173a7c205cc44d85f5002607dc8864173a7c216fc1a9802312da05cc2fc8843080619a437e41738026059c0b981f7846a04aa043c4f90a52021a0ecd4370caa183c0ec41f58b2e0fbc1fa848d1a2e554c342865483b3483c24641d5802a30fa0e8d10f222244241ee8015221e44448848fcf0f6a10fc90b4173a0d638940d0911082d3398c636916707c2452a099c105248504b600a958882570054a434101802a03745a840e5aab240343bb40e18172033a06ec015170e1c645c540cfabb208fc88b40b9802a36045b582db15ed028600a8b5114de04b4580409f802a2d441168ac6812b00545a88b0105b22e1a049cef91e160f7478640138282004a01bc01501962d42009c02312da02e41a78143002602540d780370a6a08e45fd81e9014204cc94a806900ba575450f80ce806f02540098239004625b4049834f2b72495494a80e1006d025605a801281270414034848c802702e41a7802312da024c33f85350026027c0d7823901c9004e00a80b9004625b4049814329ca19fc29a867100261a6c1a7812100320034ad3809f035e08e45fd8993075e36b447694ad011e04cc1948357012a033e20f8a54812b025411a8172813f00540a194e502d2008c4b680b9013e024a04ac0152222) (q (ReplayFast.packedGroup 6 0x18a43ac875d0b6a475c3c881e905e623fc9d1815504d2090cac9841083d3545c3ac91d70736090cac9957304ea07520efc343047a23a4213801c83af1b54a978dac8397072c11487110039072e24f93ff003906fe19b82668363545c8fd84dc82db06c4078862306ba05b431480870fce289a0b6c1b10c460d740438a1301e22e8419c949881e300540e581bf13c22c6c375801501e213dc0b69498837f00540df81cb828a188a0dfc37b010d06c60a2801482db0d7c1ad8b1d283e2a7a080c1070d0a093496b810082d7186417d401d803a039c05683510b92004c0b6823d1666326cb3a8ea90a2e06ac18b82bb0722046408e81b1037e072c19b81bb081605ac04c8ec925563d420e5c40f1e6607620dfc1b1037e103c10881d903ea05ac1b0824319ae431c3538e0a837f06c40dd81bf08160d4c04c80d31d2e4aac79541bf82d6026476485e5255600820d8c1b1045606ee20881d508262a720d8c22b03b105b600e80e7015a004c0d8816d0442126c0d78ea8836306c414a8331042106c61968337045d05b600e80e7015a004c0b6840b052a08446bb875b0a4505b600e80ad01ce004c0b681b1047208bc0dd85230f56475ca30822e83770eac31784110e8a1eb422f41b18132474461a416d803a039c25380ad002617240d881eb02da4d140dd9113081244220ddc5c906a207b40d981eb268a23ec17a85cb111a56fc991926b0d9618cc61285ff014a107c2c283fe8363129c2e48351182e06ec45381e902f206c4a3393bd111a39f468841bb86a2010cadf416d8b9207ac76c934505ea3b6c2e5888d20be1b2c3638e971dc63ba41538ee0815b19d407380ad05da05040af897304c502b607380ad0282191c05483472b1e263420582110676323a056c67501ce056c36f83470476009cac7954f071e0e24056817902f6005c00c85270a4a06ea056c647015208840568eb702d6103c73f8262815b02b40b58ecb1d0606740cf82d5264636dc76983210b3e16c20adc141006d02b6056840a82a312a4011814681070a5411795cf069d00761cb801d01ce09ac166808302a20504179836f0476119415d8255046254520a8c39701ce09ac1668301046a0542041c01d08e60c2404182f304560e5c1b080e704d60b34121859906061c1417e823d19ba0954090d57f0f12088a041c22b072e039c13582cd02a20c0200ec0e70cea0e5c23382d504d6090c0fd81cb0cbe0cd411e834300261194351836f035e02646f08327024209440ad81e912fe00742e38c1727e6020cade929d03be01140b692b108b905b685c81a71c1d056e33a826b03f60e5c23381cb0cbe0cd400986a3037a119411e81af0132090c16a812104a20dbc19b83650c82124c0ad829d0086059429c851b18f251ec13885cf0e06214c42a878f0e5e1e5c13285a7052e18842de816d037d056e1b7823d2cca1eec61981d7003a54dc0ad894484a306bc1b78343047a25dc12883292cca1eec6198ee92a06075a194c04302ca147c63c8d232ad20ca2128c23d12ee06bc1b7834312fe32ec83e95670d2d04860d7836f068608f40aa81e912fe0074ab38c1719524fccade81210652094468d46a384d60cd40098465066e0e5c23381fb0396197c121847312f63e7c3ca4335872e119c13581fb0396197c1b286410486095419a86a308e606b470546a384d607ec0e5867508ce0e5c11d86a302821192351c26b04aa055c118865f04860b5404b8de1064e218c83995ab20fa1acc4c3907a83f70e5c33a846705aa1a8c12a81fb28260c0a0fdc37109f224049fe870b08e6173c32d81fa8d470dc41cb823d041a02d423994e328011a7e04282148d0708e49124679944e189c50a45418a3e150233bc2db08cd19d60738037028d19be53c81571611198e20e859f07f21b54916965a8173167c20e85850b0631d45be40938c8e02e404946599296195e4c480492ce519363268fe31fe60f747f8464d8c9a3fec1e88fe88c9b0f5c32640e99e2e3bec1e98f0081cb03945aa80e916ad19361e98fe68c9716542cd80a68c37186c17d46478132026c0af46418db61b640e544d3887e134a209c413069518ee14a822f07560d3c20982ee8c5f35dc207462d807e4b9a30fd0a7075e00fc08f461b83a2186638a81708c2712fc28341898312376c7ae81871e9906263098dcd0312372a309c1a11d2917762ee90ef030e426a2eec1a1032a41722ecc399186d170e00496432b2a38622d7ce5b2be60f8c1ec91988b0f161c70181a92135161e0cf819d1cad15d6458915c8a6711ac23690508a63437c0c481348a570c2ca6b4529a6c60a1427dc55909f501b6983806d28690ea6171946c86470c8c1d4452386b2369a048c091021a267228cc4e917a9144e022925e8a231444b458e2c8a231a7c1ef83d922351406ac28501225a0f8c897450187b20f6c89e44818902260c26744ffabe22f0a11bd3eb28c1057e27f89b302be26fc11b89bd0e32270428089af1002192c23c89b71362211c4dc423782be26fc11b93db135e140627f8cfb1365057e27f89b3046e1c7c38a89bd138231845cb89ad136214044d7847718ce26dc4dc80fb02bd140611b8c61135a08b45cb89b1192e222a27fc145046d0e36125815704d90c861cd82cd04d9009e11d823d08f60e3c0738a9d016a055c013832110f63d3a190d38327ea) (ReplayFast.packedGroup 6 0x50fc2b681de843b00bc37380b9003a13a49ed8093088a19ec2df9213061e16cc2628489241e2eea109c3c90689083e107903707a240fa107c49907ae40ca106d4271c1107a637380b9003a1b5c31e93c927b6058437380b9003a1b54315922d0f7e22f462341df833204ac16682d115e500be37380b9003a13a49e48093083a167c49e862b0bfa17142df81df2a8a1b5c36a8c7d005e198a0efc1450c5612a49ed811d0226100c9fa81df076a18fc42841df880201dca3e85892bce077c6fa846f1cd1077e0ef81e9203211bc0d0906883d3440c237901c83bf06540ef846f030e42e20efc1872021075e6e3846f1b69071e0e381d707c60f7c7f441d79bd60f746f241c79ff637a41f08fe6836f0f1c00b80190ac9069e37380b9003a13a404985f50b2a17ec909830b10f102e605c85bf0b8a1a540d384e9017217d42ca815324fe19ca0d3c1a705d202e42e285bf03de54a4ac641a7828e35bc01b40b985d6024c05c85cb034e142425b924b014a16542bb40b9817206dc31e81c70d2906de04981c703ae17f205cc093017212dc2d981b727c214740e380a91ade058432382eb016a3a1c740819f1d2102e69f09405028e024c9099405038e17f405c93e11ade10740ef41e7820636445d741df8a3a06e40b082eb047e0c3c185830d0daa19fc84684a903be081c9aa82bc83bf087c3d480a90c8e077c75e8f03033e3baa0efc1df08da3ad4756819f1d4d077e78b8eef033e3b020e3c1a701724f84049859b0bf6165405281c7047e051c48484e90c2616ca0e3c59b0b2a069c05280b901265014b3a823b07120ba425b86c5057e0c742d941a78c6619cc25a86f48173563433a80930bfe16542cd84e925f6484c31986cb0d8a0c34185830f014a0b0415f821b03724d52049c6e70172007404985f12b1a19d2049c6e70172007404985c50b7e1a52049c0b927c2024c00981468127079c05c86e7003a14bc0d393e105d6245436a93ab0b9e1f040e385af00e659fc04941c782e20e1c08186f7060d069e37380b9003a14bc0f381a705d631f20d3c0b90dce00740d3863d05d61b5a0d3c5850dce02e400e852f03ce069c30381c70c66077c05281e90daa0ba411f83510a1212ec0fd85e305520a8ca3b41fb9c464bd20f4c67f1c46249a0e3c1e70c0e1b9c05c801d111a1b34b3a81ef0bb608fa0d3c6e7017200742df875703de143205cc1e90bda16fc2e281c703ce18ac9e485cf0172251c90f820d034e077c05a814303f5069e2d787bf0c564f6c666805f0d9a1b5c0548647095207bc08981190332069c3b68b64834f2fc475081a71b6508360f481c7041a1bcc035420d838e13a439a9596817307a410688290c7e18cc05c8152841b07a42e281c703ce18ac200840325da1d5c0068633245a2144b0441e9a5f6077c66d81c703ce181c9e4823e838f079c27487bf0c564f249ed859f0b2a17a49c285f1128e487c0e392fb19b6484c36581df0d8a0c34185832b21420afc9e284a9016a07ec08b811103d107ee0548c2483d3576412c8d8b110a2bac4f596612931079e2f593e10dce079c0f4801c83cf17ac9f081e703d34f243238d0683cf17cc2f593e12b1a051a0ebc2eb1b32075a0efc63d12a1075e97d841e83770d740dd8c7f020506ee0a18168826f050c08140f582062e5c4088c7e8167040c9ed80b3172e066407a8c61156a2a5c09b823303634f24519413781662ad444587290f5a12a43a284af2a2e2b0a07ad3db01662e5c0cc887310d612a409b8af32b9e03d209bd3c927b606c411681368363364c5214137972e0664165829b0f56475c1b080b30e5212a409b821c8207084c0a289f706ba040c50481b114164f6c48d89d88207084c0a289f702061c6450641b1842606c40a289f6836306c4081821283631c5450641038376066463089c924f2040c3b58a0b0e8606c20ddcc61139213dc5cb83991412173c0a289f70ec21c7c4da93c91415040e1b3813d23ae1eac3b587390832173c93a810313ed06c69e48cd302bd06660cc8b21028a0f920d5c63d25f506661f28143190227a20bcc3b12d4e0eba0bac6250026050423d94b503b105561a388e881a719dc13540a38422103c4a681f480874ee4042401382820d0c11e88e9003a1b9c00980e709ca05540bc804306e20b7c10688e5103e0b2405a8a9d03760754a718243129a00845bb8637051615444be404382aa05e40738013068608f4474801d0396066417988ff057605d418a831701a6075c60280a327460214021816481471b9c29a80a30c6d0666073801304da16e40cc4179868608f4474841111fe08340e5839a82ab004c1a1823d11d200740d88155084e0e4a0aac343047a23a40d88279039607cc00e8013067e039c115815526da05e460b81e703560c5c15d819904da0c843cf41b186e20d0c11e88e903e6538c073801302aa0a7c205415583e602d411e940080270d0c11e88e901ce05540098229081e0dc410680b529c650040ec41558dfe0d0c11e88e9003a039c00981cb081e07d417988ff0576076418a83172b261d9c3c7884502aa083c0eb865b1ba105561088339047a18a426e85b52746055469640d38dfe0d0c11e88e9024e072c07381b101a609b447f81df153906c609386ff068608f447481cb068223fc0ef834a81a70d0c11e88e9003a0cfca8b81b101a6))))) (q (q (q (ReplayFast.packedGroup 6 0x45440e6915a84cb0f3c2c9425b879e110a12cc3cf087509461e783a4849b0f3c20d4233879e0eea01bc3df006d08be1f0803684470f7401b407980f200da10ec4a3006d084e24e8036841f125401b420d87b600da0f4c3d9006d079e1eb803683bf0f5401b41d187a600da0e6c3d1006d07261f180368273164401b41039c6204e207ac10301e9071e1928322838b4d9427f41c3a83217620e0c4cd06fd037e27680de803f07cc00f41bbacc20da20dbc31304f906c628c80e683570ddc6d541a7814e266a0ccc0a70c2905d60ba87190e2a2b920bacae70e3e2ba20b8d2672cce032a0b5c5531c6d05a62738953085259cc2c48459248600349e34161806e14448508500826f4b5c2148c3c8267484c43b86f4826312a4a028636825b19c44d44127855a11b42359026820714cc82384752385017e8d791a72082123423784a900be18da07dd023055a11bc89b40f5a07e468423791aa80df163403788ae8173443405c8e3a81d34dc430240e58852199c26740df8c722132065c0cb080600da06ec3b9006d036e0ba8472819f1cc40678ebd03863c12067c1c1038a427205cc0bb1dd9027e20085af006d026e61180ce812b15b401b4091874600da038c14102bd00de0388037012a2d5c61482fb09ee48c42e780910206026c4178b548137024401b807105f602545ab84f70f7e30a4635872b01b9025601b8071012a027c5aa80250135027e0388037012231ac081854b18e1025649f8071006e2d3c048810309be0bec3a2942f0172024401b80710e8a2ebc17d810327b62d546358c7081270264aa84071812605142568071012a055c11880910206025c19d8c710eb21d7c8eb87811876072204ac14503a2055400e4093828a01c425681570122040c04b833b004e35e49a9877c8123050401b814305f501c6009812c806f00dc09b8095033201c4049809f0122252406d4091806e4f246bb875f0e86026404f809101be58e406040df824e00dc27b83750f7e03766839230812b0cc4038809306b20b4c401807101260b4c04f80371aee1d1438f87ad159254e40d8407180e2025401b809f01e9036e38f8ac8813f027c038c09100e1027e630803681230d7ca3091d70f56174c0484095828600de073837b006e12b408180950466027c06d81d1004a007404983fd12ca0e1a06dc09f0206025411984ad21ba1c7c3a280930f5a222c0cc80db06b64f7409940db812a08cc256810321ba1d143d6888b03321c7c04984e50db2027c04b8cb302624f740d68132813f0dec04f861a812b037c0e88095013f009406e409581be0744096810306ba0dec06d809f095a0cb40738025012a314a06dc0e701b639ba06fc71f012604b406f819906f61f840b540df895a1c7c049832d059618646b6935d026502ce05986b30d3a037a059c0b323961a9c8e040b38d4a1af48e3409b8166026c05cc6ff01261c6407293c914bd02ce04d8093025a3854059409b812603a43b380fb0e3249e404d82fb004e02e42768347095a094c0de93e70ba2263207dc143039a040a074c7451a1e040c04980e90e32050417d40e98e8a343c09b40b9812602ce38881d08127024c0dd8b52812705140b4409199221d6425681431aee040a038c09116ae01c46408102812305140b84071828605c2026c4b524fd00be27a8888804b1b9c05c801d09d200bc02680710b2a1b2496492fb0df217d40a980250a0d01c6026802f0dce02e400e93c90286047408c80a900e2118c04880e90126071c2b6922f0c8e02cc07d8efd07be370a07dc4d307c636ea059cdc11e2e065412d40938dce02e400e802f00e2024407480930f32118c9e481430152013408c811d27b61a6c32380b31d3e370478d8f1716ca06543808ed11e3e162c363867101e7054c97d40b388761fdc40d80b31d363a8c750853f0ace164a059c43b0fe6217c5b2842d046a24ba038c6e7017200749e4814301520134089811905e600bc34d84a901e60664323807101d203ec75a8eaf1d661264749407181721b9c00e93db009a00bc0a180f301664f2432380a9023a13a44a3954310fa01c443185f9085622f44a288da81e71b9c05c801d09d2013417993c9028602a40798119023a00bc0b089470c7e352caa1887d08ba0c2c18785f92756474c280800d2b724fccaec416189d21b7c07480cb0ada140c1e285270a4a06da079c3110bae484a074c3ad2be206aa026c02f0dce02e400e93c927b6024c0a2814301d2166c2ca93850152077c64485f50bf6069c1d692fb02c218cc36280a50372079c079804d039d079eaec80b51ed257642048f7283bf1b9c05c801d02864f2405480e90b2a166c0a284e90126141c25f816102a617dc31986f906160c3ca3d95d90c8e3b7a0b0c4e925f6484c319830f14fd03ce01785950dce02e400e83c509524f242fa85fb034e4becaec86c51dc23b742358ee881d31b9c05c801d0286051401793c927b6024caa2922d0dae1b5431e80a9075a084c074811101e612a422285bf0372058402640f388c622f4710820c81d31b9c05c801d0daa1b5c31e8213005e55140f483ad0a06050c9e480a9245a05149ed80930d36087425493ab117a077c08f807301d217e458240e98dce00749e485ff0442079c32680f30c8e03a2079c495041e03ec0798aed13d60d744b841e78c8e473c0f341df822e) (q (ReplayFast.packedGroup 6 0x57c12a82ed154e1d648eb952d02e61f84125813d0c4a0b6c17f81be80e319d4110822b01ce06ac19e801d0dce036c1778231003a1b9c00982df00e1028e07380a303ea0c1448081ca867b19d407381ab045608840a0815501b6004c177833b04620b7e07382ed04aa1c440b98901283e17846068637097a12cc74e87e908b6093a0d5c675002608840a081ab0fc2557c195833b046233d40b941ab8cea08ac00981ab046211ea0d5c67504420504073801311fe0c3c0d5849f067608c416f433b8462057a19cc02312d90cde6ed89191b850cd63298f7d0706188c7d0432d8e222afa190cd9b03610bee17d823504620c84194862727922902194d3c914cd0c86118823527922982183cc612bb10bee11a862284e30a6420584230fd9075611a827081b7075406d8a9c85df08d411882ef0026092a02ac05505f60c1c917803111ba00dc0c390c0860f42ec6e742fb85f601541698553091e30949b8860285f701542bf85f505a6381413b42d39c5600dc88e4277850e3092067c2c72be1015602a81e9039a389c2a983b1001e00340588dce80ab0b4c02a8e29006e446c9a88edd04ee1b242fa81eb019e092c0a1924e84ef01542fa9137006e446c9a88031029207ac89880cf0a8e09dc36591350c161ba42f791330ade1694380895710ba111a13bd1370bde092c89985210e022a3a02ac27700a90b4e71581e92255015608e8055259215f416981e90d4e44da169c055259215f43538e3480ab01542a990b305a607a471986a11c690b4e89a86a1226d09de34d857f260e4b24907805580aa00dc359912680ab1acc7194031a0e60c8c6fe80510d3600c40e481e9006e41d4837930720d900c602890731bc6014483992e9064637f402a832120ea014417d83231bfa41cc1f3906d006241ec67f843d0f7a491412d4031864241d41f583e700a21a6c018827717c61efc169850a84ef15442be8bcf09ce142ca2082d304ee261a018c32120ea15f43078551014a0c8c6fe83e720da00c402882fb0d3641cc183843504b61fc490882510a8a41dc07385bf130d0c86028858f2b5501461918dfd00a241ac19081a920e90c96287825886430c8c6fe9073064a41f4255906f064241cc1918dfd064a41f4255906f00a241ac9178d12864b014483583231bfa41cc0c89057064a07a401b906f20da59ec983432586420c8c02a8dfc80a30c8c6fe907300a2072401b907520da154c8598329200a4b3c83e83231bfa41cc02881c920ea00dc836832520de15fc00485ef260e17d4964907920ee41ec26a80250ade16942a186e90c161c044d2866480a30c94837832106460c948378329200a014419692ce80a30c8c6fe81191f6e0c948378329200a41cc12c87ef055601441448d4286530c8c6fe8055064637f419a907506520cd483a83231bfa41cc19b83231bfa0cd483a83e700ab0154837433783d244148374335864637f4839858f277a06a43d4906b20fa3afc255906e864b0c8c02a8dfc86470024192907307ee0fb41f9907520de41b408e906b09ae3edc19a9073064a0fdc83a811d20d61b0c1f9906d07da41bc2b584d71f6e043c802825900b20c8a19ad07308da043c8024325a0e60c9483781e720ea0734664906c864b483c2bf858d20ea415c0c9811d20d50beead5907304260c941f782fb20dd0c968398213064a37f402a906f07ce0ca6194906c864b41cc10990750d560c9483e432da14a4ef2192d5ab20e60c94802846d20de41d419683e920da126408b8fb6865b41cc802846d20de118c03b93bc864b04441928dfc85f711b417d4329a0e600dc190c3eb0011015683981e920e60c8402a846d200a0c963d490570322044c8354309809a1d2202ac30920da015419283f100110c9683990752b5615ac12c8323a5fa08ca190d07305fa41f2126c43d19fe48241264309876e01cc1d083fb083a0edc03983a107fe0c243db859f076e01cc1d083ff20e64a1490e907d0afa0fec02a85ef0bea41e483b85710a8a1694119846308da40143d490570296064447c906b0c12494a184c3b700e60e841ff907319fe41ec184869b0d8a12ac83e4309876e01cc1d083ff20e633fc83d855107f600c42fa90770a8a094421a82fd20fa0c1e30780e70ca90bf635384aa85f7044480242f781ba18da13ad49d0a4e2b4a071c0e304ea455c23a916c84eb11b42ba405f84ea017a169c41d0c5508f636a892703f63124604423b80f2329a0fcc145047a05040fc8647015208ec05a8e81016a02a40739383266e0e3c7418db103223a1a0fcc145047a0504110802701ce0d9c169818703f2057c16fc97105d907e60d6815703f20844afa878885a7009c11e81410c8e088405e93530e7d0b361148d0f02e50b0636b86d50552181215fd19b039a461a15ec33f067a057a15dd2a524990ab611c80850d0509ce2ed85df04fe14dc13942a98c1e385a13ac27510ea471a091c12502461e32153c03f02f10a8e25a8a8327321d2205fc099017e1cfc3a091d70e8a0a7e17b813c853b3fd47da846d1fdd0a6e77f8f0b08da3ac214bc03f016e0eba14ad19d231207348db40b789ce02da145c34903d909f6af0927d05e909e67708eab08da3b720b4c4f502d24eca13ac46d08d64152138c22b156d010e18b830b0085087610e8213082909b68638269a18607348604267a2d6) (ReplayFast.packedGroup 6 0x57c4b88a4080f707dc18395d9007a08841188a6b14d2050c36f815f1c621d9c3a2951714820914171834d159653c456c8345015202c490d841d1849019669289c308de11ac81d404383aa010c23784751f29010e6378f36807b06ac038803d083a010c038803d0442033c08e80652bb2063c9e480a100f613dc48b8f8517c6459203dc065044200f4067811d00e257640c780a1279208d4115832d143901961108043007a033c03d807118c20474068869300ce019410c40678f5228b2032c071019e010c6308221023a00f4068806700f6160c9f895531efa062c87a4043837e06cc0329295008506fe01e8071083a06cc08880ce836701c401e81bf083a06cc05a80a1019e04747d783ef091a128425441d59f323eb42368f3e836701c4630803d083a06fc1108c8d005e12a40d981ab019e047403d94bf2446038c0c590f6837f01c401e841d0b3e06ac36a811d019d06ce11a8660835701c40a189190085063e2cf8cb11b321b546d185a9055105fe85d85ef043103a636b91db02d62622068c02518c232c42cf8d99191a1ffc2ed817f245a101429b8256819f375c038822100e630940df8143182e2d040c68f58814308d41158abc80cf010c01e807b252a0474039861d011e01c406d8221022e019c35c83f508ba0bec6b1828328c60784140831529aa075462c8f9a80cf08d40c78b28808701c406d8143007a107403382350456010c4e34067846a08c403880db028600f4630822100ce057c4f38a032792505c500876b0e72106438885cf196227fa033c071007a1074021c099017e01cc0c68e8d00ce3b3a01ec043014200f403880db009a044491e8749095247bc7cd8f9308da3ce2050c043007a06ac06d80710442309463d80a1019e034472981cd1c8a154c2d0857d1cd211ac25484f500a656e4b0b40d19e4a3092067c0bb006e07a477c93071dfd02860d5803d044201c40218c7b184a033c05d803703d23be40508efe819f010c2cd81ab007a088463d8c25019e4dc472981cd1c8a56e41d840cf808601c40d5803d044231ec61280db0c06034472981cd1c8a033c254846d24aa1dec6fa40d18442165413b40a1904a4dc40678602808700f40d5822100863094074809e808700f4021806300fe00fc8f78f8b1f36088c7ce4043807a47bc17f403d807a01c406d81430356034402181b30bde17d410b826304ea0c6c05a8c610142391c2048e6c814306ac18d952301b60bb4721949502260cdc6f8848d01410cde85986c918f10bb60e684091cb109d6110883f217608641768dd284c7085c03a90bb1b61085e05d8217006e0d4485d8e88842f02ecb238efb21760cda0d9c0d1036602ec10b827504c5085e01b81c91df906ce068821706b20d2c05a81b2869720fc630835b04420d2c1a2435ba6e20a1c2c4835b06be1c0411a961112890d7e73d82231ca10d6e72682231ced0d6641f9618842f085c1318e4703a2395210bc21706a20d6210bc1e7039a085a1acce430446395a1a8c0bb006e07a477b433783be3c0213ac0bb045e3bea131cf17017639aa10bce4901763bf20d9cdd30446376a01ec07102860d1403891ef023a036c0a181ab01a2010c110803d0bd617d40d9833725e60e7a0d9c5f523de57ac177403d80e24f248f7811d044207acaf5803d00fe00642818505022e0bbc0f58201069207b418e81b31ac6071c13a86110866165420240d1842e0d144208221005a20ec0f581c50ab24e2c2fa91d30b82003c00695b9080e5924281844b0cb2034425483c704c637242368dd4866f25fc1858682842f08846168345108207aa021c0430356085c18d8337042e036c03896ad297e22e42c589a3022212a407a819b11090c6e1109649063607a405d8e8a866f085c03884e701b60cdc1a884a908b204343a4435181b610a42548337842e010c0d5833700f2047418d434b918e06bc34f433781ba0cda18dc2212c9237540e68dd2842f010c110883f042e10a4933966716ed085e03880db0356010c10b95d9107e139c110845908ae4da40f585f5022e2dda10bc83f09ce08840168d891b1a086400b84f508522f3426594470113101c241404380e2139c11081ab005a010c41f937100d202d41e380b1011613d42148089099e0c6c10b4043835601c406d8143044202d4adc91ef069608d411880790086026403acdbb1b7a07346e040438286318403c84e702be280c50081af0db638c449a84e10ede12c42108711016e115c5d580ef0c3a010c4eb8bc500e90d2e9e48345846201e405f815e835701c40a1891903550d0e36382f4835701c40a180e103550cf660b807e866f3d5c0c58f7a85ff3e6c7ce81e71f250bbe1778f8d1f2a07447d242ef85de3e241118f9685df07340f38f8e85db02440ea41ab80e2050c0d581bf182e0b6e16d82df85be00dc0f481c91f121dd47c742df9f1a08bc0ef8fa50eea3e5216dd351091e146c92182631f4a08347ca426383d207247cb41bf9f3600dc0f481c91f163e4c0df8f9c835701c40a182211bb206ac6eb41bf808a36a20d5c08f182e06ac6e981cd044637543ba833683574d447028ddb0bfe079c7dd8dd482e73a2474782231d21036e0a2807081a359ccb178da480e319d40a080db003a01c4068867500260cec55382310eb2337c13140db8462088433a80e70282055403880d10026))) (q (ReplayFast.packedGroup 6 0x51a0afc2e3022e2fe4141830b2d5a15220adc1170129023e2d482c080474f24012924e803f007c63081aa803f007c0a18023003e02d4056808f127212a406e8c4f1f2a056c5e4841708d21f5c3ed87a30ede138c93c89c682b7008c04784a9015a037404bd23728c1023e00f809728c21dac39c87670f9a1d143b78c57016a13dc6bb8419082e173c1db923106160c5c0ad94971316057c2108489020a023c38f89d0811f51843b5874306ba02b4116937d0186023c16f884110e1056e00f84f717e61a1c34094610ed61ce420c85cf24620c2c0a387670e8a35dc05689d3045a08ea0a3c4e91b2d025e8068023028e025c4e38aa5157e0d8c23c89711529025e93c876b0e721d9c3e68023003e13dc056941d17e6105c2e7868724620c2c0ad84e9012d056e500842509c602fc0ef840c828f007c8068023016a13dc05686d9034e271c93c84e10f0650743b3876b0f46057c2e787cd0e7210840a39231082e06040ad8f5b011e073420641a7a01a008c19f9431191e2a920adc4f706160c5c04282f90b8217ac3a98706828f088411d4097879202aa011c145003f01c4073815b015a009c0a38013003e47ac11d847a803f02b4011801d07fa403412a84730606089c1b3801f012e009a0a0c0ad273a495c2c08555001a168467782e50281020e1a4966503da17fc18e8595010505460d789990429050612296650bea16043258085294a308c4fd412f8c5a0332041d269034d008e04181410dce078c01181f900e2039c00a890e810704bc0a8402380e2039c0f181410dce04bc31b802306721f8401380830e5236841a9408381ce078c0a086e7025e18dc06e827080471f840a086e7025e18dc10783ab0046020a107c1e302821b9c097863703f21c341e280a283c70504373812f0c6e08741078341067201c43f0802706a6039c8f482990ece1ca43a2834f21ba004c1274141803a1f840d5801d057e04bc16983270c6e0c04233842303f20b8424b84a504d6078c0a0802685a71e7416982e90bda055433a42e98c0e4f840fc814685a717c42f493e102aa051a166c653234d0afe097837b02a104be097900d003904be07386e7025e315c27c941f03f2194c00a80b500e23dd2097d00d18ae056c013812f0c760afc38f8b6707350afe38f8340857b14c4843412780aa38b207dc12701f50aa67138e2903a238ba152c14301ce056a13bc2bf2365098689f9135039a449a12bc26104ad09d66ef8fa9006e3e42131ce3d2296077c8ab426184c2393c0e68e5c84c307a401b918084af46448d381df1ce1090e884910b039a443a120cf6f1ed207347b542318462460c72281e922f108c6118803703be465a118ce53039a39820dfc1bf225908ae6ee80371f4d08a671b84510a3624b400b9242830f40446fc8187203908462dd815e83ef19e44f141e183c207dc0f3820d1cd907de72c81c9234507d627a883f189a1d220f0ce75237e07a48d441d9835a39b472582231ce906b60d6918d0392464a0d6c22f006e46fa0abc1571cb239b40e68e4a82af055c8c681e922fd055e01b81df234503c61be8eec81830cc4197815e810f055c85081ad01e206a409084b3096a021c08381470912122c274898703b20cd406082af05f6247a0ecc57f26e2180c2a785a0835b19fc0838a8282af139c277814681e317dc09084bb097212cc25a90a1010e041c244848b0d0a051c274950102ae1dd4ae5811f018201e40788f9b1cce00246f384410d6619ba0abc4b50966041c792848881e30a9402780f11b7e102473240f19bca380472782610d6603c2090c0e709ce12d408384b309161414171861f0242032c2448157245e15220abc2e30cfe3f0c122815683530b4c89c415786162b4a090c0e7020e0a8a060c4b3096a577c2aa8adb090d028e06e912c804f051c00981210352028c34d815f024207cc01380e7042206a400e807101a2055c03c80c100a104860d4840f03b20d8407382110486007436c80130242057a0d4c1d508ca004c0d681f503f2039c108862502be039c108833b02ae0b9c0d441d583f205520d6c02508ca1b640fc8861057a057c174836d0b4601c42db80d1060a03740ea81d9016a06b41b392791ed64eac12041d5a7ba08a41b58079195506a60189385266e4e54a078e330352450a04bc09726f906fe71681df223d06ce0f481cd1c4d034601280d0835702b420f418f8c8e02a40fc807117b9034e0a381f9031e0074038801305ce039c05486471db2055406880d2831f07e405686e700e2004c07380a90c8e03440c781ab1dce4e54018838d1dc21a9c30389871dd106ae0fc80710026191c37380e701a2063c3748ee4831f039c03886e727ea516c018838d0ca23b9c3598ee081a302b42cf82f32ce2181c2d482c1180a3872060d3f5272a4cdc66a40ad883a039c0c781f901a2004c056859f02820bccb3880a90c8e3b649ca8ee3033e00c2056c18f083a004c0fc80c102aa02b2060c18f083a004c06881f901ce050432380a901823b9c00a88631dc200c4359838c8183107432380a901ce063c0fc80d11d0a030449780b50e821d1416685e11d3a30320c7c41d0ce904fe2d2895681af0a8409f40d1883a01c2067c44b2bc9028611881f7046a050c0af807b057a0c1c67a8a6a80f708d4118807b03ee0c1c01e8a6b14d229840a1836b01ae) (q (ReplayFast.packedGroup 6 0x93c1238261014e153c2fb8181005e078c90c9307019e0a840aac0a9017602843238154819f00bc18c945b0c2e0bd41a4828503ca02ec01e911d18f6033c71541559dc23b6c6dc80cf8d660932053c11d0226093c12380cb0ab2029c04f8261034e046409782a50286099c171883f049202a4a2d85cd19c2175c3ab85ab0b5a033c0aa95ef076a56e410f823f0b5109260a182a1069210bc12582490916554c0aa852884cf0474089824f048e032c2ac80a704c2069c09782a502860bd408082a1014a02a41aa85ad0bae4ab40174261823a044c127824702864ce417582f10b3e13c49fa8255907e170a127c11d049e0344af880ca849f044c2a790b3005d092e0a195fa848f320c42140bba2763c4c05d8e66848b050c225423ba2be45240e69154844f44ac0e6911c844b1624aeb803a843b460c8cb81d1236102265ae8b5905aa005459140138112004a10ac2fb0025008e0118012841f485400941f583ea004a0fbc2a7002507b6b41801283c70c2400941df8652004a0eac2bb0025017e02f801283971d2400940b7816e004a0e0c297002503a60748012837f4b54009406f80de004a0b4c169002506ce6d28012809b0134009417982f2004a0d8c659002500be01780128357327c00941a78c56004a0d1c9210025067649e801283331484009418f9272004a0c1d2fb0025060648b801282eb2144009417398c2004a094c1290025059e4d1801282bf1efc009415b9a0e004a0aad6730025051e9e48012828b4a94009414389ea004a09ec4e7002504d627b8012825f051400941278a0e004a092c50500250486281801281cf13a400940d381a6447c1178e2c81a707241118e2681a30b1c00940958026139c4d340718cd6004a02ec05d252900c61ff8094804f06fc03881b32235006e00d8031004e344200dc1830346006a038c1bf036600dc7144027830a0674708401d848606141364013854a06ac069807100260484092867503f200546c682f72255004e00e80d10026039c24f813d0ece1d1415280270396437412540e78cea06ac00e86e701a2049400981f90bc2230c9fe860327f248a42e640d180e219d40d5801301ce07e40688f6d23de01e47154125854a19d4009818e8243075433a4013802619d2079d3b719de181a066c1c9225d02ae1378e30813b5494638408988621d22023c047154501a68a8917122d6134c7f04033857a059c09a4029abb206a200ac029002a107c019810712a65a0c32b9399015648bc4c482470cb100a60838ad7006600540d58029023a13cc246868d022e057c0398145054a403418c82a701e601a40b686230e3e021e05f81f680d3041c08e84f300e600540198ad704ce01a413085fb010e1b0402082d70139021e8c891a703a24702034c0730706010436086bf238208040cb90b080832eac49a8b72805301a400a8505028a0a940198ad7020e00a40208119019a021c92385fb2142058417d8256810f118c04492430a361a3472080b327a205b403c83ad010e39c2044c09526c657c497d8088819b0abc62a404189ea041c08f8041019a1d2404a84c5098e04ba066d22f181e490a020c107023e13d400a92470e92131426380cd0bf618b402095b906360582014c069002a14140a284f5020e0b8c1d48fc30052490c0928749091a587c26280950bde17ec2fa81b902c206644a180a080d30054282814509ea0a94806803315ae041c00b80690232572c0d88fc317fa02d4b0f8c171f0a04842fd85f52c92049c9278e89006e36c2093cc8b0ad20a2a090c095245e0b0c18f88d308fa001426791e302e62eac13a8175013217545144069801a0514152801500660c6456b81070752047c0348cef0bf617d460b81eb0bf6028403c812680d300341d78463012a0f0c03480f300f23764043c0871bda393c2698e7881133834af380878d6605b200ac107002a022427a8143058e00bc18485070d1a4e640909243010e0034ae581790195022633a8015a01a00cc18c8ad7020e0db41738145002a10a40fc839125a63f5491788230966115c22d84fd1c6d005607381d503f201c400a913a80672b5c044814705c60b9c019414781122b5c0a3867503f2039c0aa8652828f022456b8107028e48bc24693b30d0a1a34259815b1b2e0d1c22741478112041c62e82c30d0a1a340a393b30966365c56b815b820e4ecc25986850852039c957950102b611620a3c10705861a34342831f18ba2b5c279811f01de114c0c086df0382120a044cad7020e13d40d3808925ae4ecc342868d245e490c00680ab023e03bc62e814703035024a808e08815710a408c80b68113069c56b810703020b8c9af943725920224246814f0129022632984e9286e4d7c27a922f0112122c720842f044a484a044d243002e13a436f80ab062202220c0c1a715ae041c08f81430f66060404a922f05861a3492195cb04f638220c0c1df030217d41844181a45e1dd42bf82c32b961a140c08be283bf13d40ef922f0eea0b0cae5921517c5077e2a8848d09121a145f184b50265069e27a8ad7020e0a8c283811d09e61234b41868503be069c5e885f50265069e0ef8107023a13ccb41814315ae187c9e481a683bf041c27a811d09e6122426484c7098a123434296830286045c56b8be3019e194c122949d0692069e05491ef02e645949274181869a) (ReplayFast.packedGroup 6 0x183409f8ffc81e33ef412e8159037a02a43238e9e814f26041244089806a031c07e8751258a319439687c511e614540a482332132244c8d3405d8002044408e811708c6452c81a8fe7018e029c0788a6d002a02248bd805d00b2463c07e8571258a1f1411940f18222000408e914b014e045c7f39035018e04bc23190e500ae03f43aa8779162648f481a8057091a072c8bd857d098a10bc2bc818b02de061488f81f3211e08fc2f8855501ad029e81a8289051a29b48724089800204748a5808907da0054af5883f211e061487240898002460a03ec81b04c901760009183015a0004088811d229600542f78a6d16250006088811d022e118c0538001002a20fc02e807d1fb240a4868808905264e648a9408980ae4c943aa87791ef253dc9b881f301e2453a03ec05d014e000400a883f2bd6045c088846300fa022482d900900ae031c14680fd0eaa1de47a394f726e207cc84a80f18ae605ba044c001002a029c02e883f033e061491e90e680fb3ee40c28fc480bb029c0008015107e57ac08b822300ba01f40448fcb030a3efa044c001014e045c00a805d00fa06fc08e812f08c610fc04493990da9022604482dd05a22ce203ed23d014d0176053923d0002088c0538015107e045c0df8111023a458486c8d371a723f7c8178125006610fc24186d522e61a9c1498b388003029c088811d022e118c1f7807d07da00ac000805d01e63f6a02ec001014e0fb401583ef023a3de402e80f08003029c1f6802b02460fbc088811708c6090c1268001206e031c0d290e7051a015c3608324834b118c08b8111014e0fbc1f6802b0486093409180011f1e0fb41f7883701b307c43004001877a018c23186c304b21fc43f78c650556067c0d290932072031c0c990e9145a244c1449195264a097c220800101b1069629d84630d8609643fb881b04ca06940c98567049e43ac860820b1ea9093e1278f69106e4492127c1f1107a3e42126cfe91fd61b0c29d819304b23f143fb881b04ca06942b38fd1107a3fb2121c0a707da00ac091807d07de0ef403181170222118c07982430d8614fc12c87f12422064c0cf824d04a2316400489131f8d093623186c3032600040018fb51f8e0c941448a2c8487118c08883ef00fa0fb401580f3022e3fda079c43f09a600d412d87f12422319412885390a9a151482782432169029e05380f3049302b41fc42439072094c0b2420586ba24c20f2c441087a3f62079c111014e072c25a814307ee049a053c111039610bc26284b5091a04740978143002a29b4079857d024e17ec2f791ef0432029c2cd80d726ea57641918243030a09a2053c1cb096a050c24681270afa007c43240938126029c8c240f3822e0794088801514da06fc08e82a501c2081407981e721ce45340c290911e620bba102c1cd087e088c81f91591e0643bc146809913d503ce079917c83eb003c00b807e83cb07940e682231fe507967f481e71fc506360a1812681e7451c0c990e28067131401940bb81761b04a5140bb9e2e1afc77740a7839a4662049c21d03ce088c8bc40299c9606348744021812615fc2d08021023a045ca354021802a008463c8029022600ba014d46b021a00ba010c551002a024c41f85550afe050c014963524620a1c2f880208053050c09384bb02e615542a8855300560464af195ef246217c467e80288127029c049946b0226078a049c0a701a200ac0a181a70126049c02681e3096e121c0898be30ea6358c56e4093814e024c06880bb01e615f42d040f3828603ca05dc1a70286165c432811302220fec05d80f3809a121a05dcbe326c60a0a053c10d03c5024e08381e280d3024c3e587d323ae1d8c14f4067817e27fa019c14327321dca015c067005600cc0888143024e00bc0f1858909e2134411085b5054a191c6228068810f191c318406980e6191c06240338056019c088802f182a17dc08b80bb037e069c05385b5054a092414180330d7205b458d8d7b13c100ce15281a7025e019c08b802b182a029c05d81bf022200bc124828303c616240a18127097612e42fb822100e6118c0348101201a0a841aa823f040a021c01986270c4a191c0558ba480d30a0c03994bf00d2021e0b6803280d30a0c0348625006501a6079808700d100ae03381110056055691e81e281e703cc5a482d9165503ce16782cb16e100ae0338117017606fc05381f503ca01f40aa8111034e00bc2d4802b014a17340678617297e03cc1a495d081e703cc1cf402b80ce029c0aa855b00564034a5f839e8057171c15281a7025e019c08b80bb037e029c0fa8111005e09242ad828306aa050c09384b903ca05542da802b18f22c3c084878d036a4c4c1cf42498aae48620fac6d70aae023a0dfc429037d07960338111028610e4093415580ce04440178067022216240f140bb80ce050c01f85590173051409340678172019c06895f080cf02e40538143017617dc1f380d1009a072c2439363020a041c033801a817702e405380d1009a13ec9b1811f020e07d470440b9825e032c2fb80b90b6e167c05d40b9819617dc09780b9002a02ee01e81a8817304bc06582a5014e02e42fb859707f60a84067883f0e1d02e606580d10bee069c05492dd017202ec35a924f02aa06a41c18d651df1033e0838685005d029e09782a50286047408c8113034e)))) (q (q (ReplayFast.packedGroup 6 0xfec1df8047168202d4a8c8f7c808f02b4000804907f60efc097800b0b2e1674015818d019e12dc002817d0e1e17c403f403b815a000402483fb077e002c2cf85970b3a069c015814300962a8c02380eb007604040c684b7000a05f4634403b815a00ea025c0ad000201241fd83b701f22f22024c00b0b3a02b40688001076a4d8c006862d020e00ee5a08c68801700040568143013e032c005811f020e11fc01d804900963134704403b815a027c242847f0196069c0a1855d0ac20e9c6cc803b050605b46268e0c8093050c05680b8801702b400080cb00920134005404997823662005c10d0286122c00080ad019603440248843076a147409f900d001602242f38209015a00ac3034089815a0222005d00d00560a94005838a827f000405680cb01a24d8c63c81730d163822098c55d015a30240a7860f24320f240d3868e81fb03f478e86bd1e4103f635886b31e2d03ce0eb8dc0808b03cc04f807701960f2c34d82a5016659540fd80450b0a575ca1b81990bfa051c17185b501fa191c084ced71b8e065479140fd8d3601a432e40f3813e032c1e5812f26c61a6c01d96550aba2f040fd862d135608942c29437028e068c302834d073a38842618d3d047d03c6190820e81b310ac30781b280d700fc466925f0762190c03540d79142380a069c7b90472087c1aa82b2819b37dc6f882231bf100de06680d31b0a00dc6aa40d3839208bc6a740cd97d22f941118bd8819337e473d8e3f05621a4a063c28105060d249ba408d81ce2f42014c0c7011a00a40f491b2805300a48cd80c780520784014815726a2023401480c71e0a07a478c40c7854a4d442fd884103d6191a046c02903c2055c92f95b91bb900a601483a103b215fc143822b005102062f8800500ff035c11f402980fe02045f6922f011a464c8c385fb0052448a046c94f028602340bc800f001a490c470851b075a112c0d840819b2a356c2a986fa80ff01fc0408e4a814f157468f83b1001e00344a788e10489024e2c493ab011a490c00681788103163c420922f112501fe040807e811b08a48534081839221040d090ae80ff163c0d6407d8c6e039c098406380c6397c0f38e7a80c707a40e491aa80c3018c0304071a45e0542031c06303d20332031ce2903ce38ba030d13d1c5a0834896405d81a6448489e80371c5d016e7218e4708d6394202cd0a1075a23341d7851b1062027a02bc0930439013e1139138806b04bc25440338afa07e42fd804d00e212a401991b900ca467c0f481111cd100ce0fc857d0bf60134038803309520444032403383f215f42fd804d00e212a42c0803308d601e4729403383f212a4009919708ea410c87881130322457a009c0dd1ca9002e1b988e30a9203da002c0a504fe33c2000c001022e07dc088800100060fcc0f14003807e018c1f4807e8003044408e800100ba001400580570026000c0e88033051a47bc7bf4033a05a411c2fd818b2049000e009811d02220004001800b00ae013c0028035051a32946518033207900d6009811d02220004001800b00ae013c0028d351a6600cc8ab401380ae002c002805d0002044408e811708c60fb41fb80130f1a020401a903d051a455a01ac14b00b615e411987c3006a0a3403040359fba40b401a80c70e59015e002800300ba0004088811d08c6406c86b805707da0fdc87690f90ad6016429f86bf04661f1c03e40578002000c005811d21ae044480d829121fa33b4675800500ba0a9401990ed03a243e42fa80e121f610247684033824a00ca005c005000601740008111023a045c152846300163f2480d90d7018e023400a805721f2074487695eb033e4182046c3ed07ee43b487c856b00b20322005c0050002044408e800b205a02341fb8060811b00140008111001604748168003054a005402b80618326411a019c0330905002e002800300020474152800b002a015c8f7806080af01cc2fd85ef23de08647ad80bf1389002e02b814b000a01740008111023a045c23183ed07ee004c3c6808100163f740c98ffa801700d40054005822200140aa8089805617f2027d60f051a0a3c8264005800a00ac00082a528ce013a002c003023a0a940978143000a17c409384b70416022411f808d03b6311a044c895047202a2030cf7f03263e92002c11100c207d2001c11114da0054001883d000a018601581e307de181a002c11114da02b400a4003822e04445368109002a1e34040812305120174000811d08c6000c7ff9169209246d41f6848d234a162c02c808880070444536801500060fbc48a811114da005400183ed005e045c0888a6d021200543c6800307da00ac0dc858d07de06fc08e8685014a018436f8005036e194c2b14061822229b415a8003002a0fb4015811702121e34603837307de048c152814301b2029c003c4b7024d000e0888a6d022e042400a878d02460a24030805d000206fc08e82a5025e118c24681cb0e9e196ca70858b05720ad43428421098a131c05380070006455c7ee80590ae2031c064d2cd0465029e0da88950436074c0544007836a081c81280a126d6234410a86532095000e0da808100c2000c02c8f95040e44b4050936b11a208541664003851202247f8857104661f0c3e292110ee24b1407e8007000603240538fbd0a9a094426d80f12002112492d87dd0aae) (q (ReplayFast.packedGroup 6 0x5cb338021929e032a00bc003023a08c404f8017026a049c09e90a0802f000c08e809f0462000409784a9002e4282001c12f0005006e2c0967d0b4208e464540038042006c98380030002209c1e383c52702003428d811f076603bc2268095188d006e00084a9004200ac00d809e8057000492f9305001e0034316857d0b0215ec0198e211abe02bc21b4021800212a40b88057046208ec088811700ca15f42d08551011a51ac22e829502da0b74311401b822e01340e0400b801600e400083390679005e08c811300ca005606c86dc8017002c1188513013d002e0008339182e0f1a000c2a5002e002c000801502e600ac09783af001a57c485088cd2bb208fc0b08fbb0bfd005600b800b0002347c8508021002a0eb400d8c79016500060058015008204bc00080370076191c017403b8152040c323876b177a307439c81e9082d00de00f80d0805f002c02080a901a210a40108017003600540a1815b005e00ec96b8137022602ea010c01b004201049278036808304f40688429002e002c420801b002a050c0e38041036606c4086851b09124b5c0ee92430126305c18888708083050c214813d038e034442087b30aba02dc247800f10e20c441898649014e03942408168806f008406880a902b600bc01b801f002e002c3d98429003600540a180410076077408981b68083002c00b80011082050c0204037802e002c3d980010852210400d8015028622fc01b803b00834b5c0298137022648bc704403b8f6602dc007813d2aa614942c4857d080e112c60c8c1103ce307a01bc01700361a249578bd6805f04bc214813d002e002c00d8015028606cc0d8938d02d6043428f851b0bfe4b5c3488173047d008600b800b1082006c46690a11a3e429c9b295f103060084015924f005e00dcaf7816c806f00ac919815b00b100be6e28f1d03923c82015d5f126ca21040e2852b246617cc02c4021802e002c68f95f103060eb428d83af001a4284466884100360054010924f0f0e20b40b68e0c8043002c00b83ad0a360ebc00692430016005400b83ad003631e468f95f10306146c9b288cd02862194089961f02da3c9c6e28f1d05fa3c1a00bc04b0016012400b8001006248bc01080e7025e051c01d801b0056017437a9213041e17cca1b830b061e0a1c10f823e802f012c00d803b0082575c0248021001600040928031006e017492185f3002e041403886e104962f5c017864e80e300ec00d80410016575c02480010062490c0828287245e00540a1936f091610bc327855f03110106000800b00920084025805d003607e415285f3006e00c400a812500823d942c484832486005c203852d00e101060cc80b300f20814020404b80160054097803c8093000401085f50076006c0a18049024a012c5e886f50266184430784868097012401d801b0286012c2a88be316d2193a025c021024a04bc00580490bea00a415285fb0076006c12b86e90096108403f8b5f16e2109426d80910d663544481407f8016006c01d80210bea17ec0248125009610bc01482570dd20584152801506ba0e0c1c080550d66098c089848d0afa01c600f869080ab5264513404b8052095c374812f02c200540a1848703961ab4082810d022657b4267808b00960e0c13186b303ca2e82025cf8516e101260058021054a491c60b857f0bf617d400d804902ba491c60b85fb2176012c9238c172176191c10b8db08097191c7424049804204bc00582a5248e441401d801b002a012a010c03b0036002c00a82a5009200041188775220a04bc010804bab960bd408f40498002032a01dc1bf01de04f421484570036002c00a8143007604dc4c3860f0afa1a24348403b827a10a422b81bf0036002c00a8143009200ec00086df0d1200dc267810d10ae073a024c1bf03da043c018403b837e03bc00d813d0852115c7b1800b002a050c9079243006e005c0828bcd03ba4ac4017c92d0905006e012800b002a006c000812f021a00f40179105007604f4600842902ce261c22d403b8286561c2cd800b0056001c0b0402f82261b541e687a900622104704401b8002002c00a812f007a00bc015801a805f00bc08f8143004a002c09e8c0125ae10a407493b301da48bc04a89871c11006e017812f023e050c09682a518ae002c00a861f0076166c00381a902c217bc3ba883f182e572c0bf801b06f2020a00dd4850035001e2ca85fb000e020201dc6d50dae00c4b3d93691c1100be005801505e600f408c8129005e00ae005802b2be217d42fc805c805f002c00a82f3007a0bc40a1812d054a00a401d86c90b2a166c01781cf091a0a1c9218081014a17bc60b964924963a6402a403b80160464094801505e600f41648c57054a009403c803b008e0d74486817713e5011e05f8a0080771bbc01d804706ae06ec024864724720842024c239038a01c41544047808e030ca96873e808f58449be403b86ba1cea005c00b022602b40f183b7031a12dc09780d10002091c01582a50092012c0b9900d049602d47a5804700fe167401d407f815a032c9b181888097105c3eb87db0e8a1dbc0818e3105c62f2a024c00b022602b40f183b7012d011e05686070c06167447a403b82e617c411f924b17ed002e056800b000201241fd83bf008e2d0401d859d00961c3c11c816318d1012e05680010092) (ReplayFast.packedGroup 6 0x4ffc5b84007825e0a944ff84eb03bd00161528017028e02a40018013002e051c11a82a50182003c1ae8007000a0b241c287af0e86044c00e80ad03460314004829b00de53e2003c2a50045001600b8147054a02a400180070222001400980ad0535001e0028003025e005c0a38235001e02b40d184bf054a000404f859d0b2e0034054924f0022043400a8021000e02d432240118006004c1528147015202b41fd809f04f2047c2fb8bc10305003600b8003000a02b404f83fb001a165c078859d028e0a9405483b52b7218b461280f90f5217c41ae8017028e003c00182a5249e02a4056813b0ece1d1440e8bc6801b000c2ce814701ce04bc15280ad000202a41da8011001a56e43168c25021617dc11f83730306046c0994005802e007400180ad034600040378005260e12447044005800602b400b81a3097e051c09782a50002007c06588df286a1674615806d01e200640069651184a047c2fb823f01ee037c002401f802e051c11a800f054a01cc1ae924f0cfa02f200ec14701ce000c05695ad19c2083c07891cd11bd003e0018017028e007c38c80ad034612fc1528001001e56e49598c21003a204c01382dd0b3a001c29680291dde1acc3538ef30a163bd2014c11d16c605340ba401d828e000cadc82a5256602b42cb8c8d0176081c08e8c0902121a943538f16801f000c00b8147003e1c6405681a3097e013409782a5003a009c0548c21112a02ec08e81190226032c04f800f04fa0f041ca40278006005c0a3801f0e3202b40d184bf000251f497a80270aba001c31c83b4804f000c056800125ea51f40a382a5030658240548c2102ea02ea00ec017028e08d400e801e804314b40a691e5061a19a200ec0e70026000400e85f70be2060c909850b06160c3c10f80770086044c01086a7249100867d686c11f0d00767b786b30d4e00747ba401f8e3204bc0008bff016a08fc7b786b30d7a1a9c7ba8f71003b142c7bb4017802e1c64152801700361c541ae805480370cc41998a26802f0a945c18017196a0a946174017846a0d7416e94c28027000401a400f800602b40658001008a04c407e400b847a3662003c1530009000e0018001000e17d403e8003000e002c92f800f001a02c42fd88410bea4d440f580012cce004c06d80a0802703747b5400b8016084c0008003000e599c2fd85ef0bea0ce400d8027003a004c00b82ad042e008200dc01f0006001c097800b04261a6c00096670bf617d419c80e1023a044405180a103d6021400d87b10401007e097800b0426000400180072cce17ec01e80a2803b002c10980010006001cb3385fb0672009c05a831b182e0b7c6ec40138152085c009400b8016000400396670672007c01580b5003a03846e98dd9039a375200ec0030016007c01580070b2a0004b3385fb0bde17d400e81eb028200b4014802700ea102402d86c9292900b604281eb022e047410080830692136200ec12f2bb2009c08e967d26ea0074028402b800e166c2ca80030002599c2fd85ef0bea0ce400b8021043200ac088811d297e0dcc04d402b8636009a010d1ef2b7201d432381eb265a33ba00fc12f0016000400180072cce17ec2f785f50672019c00f8017004247bcadc8027005a028429e8d5c8043000c0008339000e17d42f785fb2cce002c0978067003e005c0b98219055a160492785a100ea15542a885410222045c08e805f08ba0a0c10a80fa803f02d400f822d0481007e05f89d08017000400183390016305c94a82da802f51e405481af0a7a03fc643400b80e6000c00385fb0002599c10b8026800f000419c800b000e499c1e393ab031e4e0460b8017025e007c03c80f300ce008c04c8115144d007e1098b9502723e9200bc001000e253c93384a903f2036c02e4007800200d400b8007003e005c0058001067200fc42083b10aba15040398111022e0474059888500be0a0c071825d017e278200fc01f0005005e0008017095207e406d8060802f037400180311082002c0008079005e161c71c8e551c06395c0cd80610be6048408981c3002e196c01888410a8238dc1d680d90d1e162c01795e7123a079c23681e90191002e000800b00421b5436b93ab006221043d9811f0f523822010c00b0002009431b82f1004200c441383c727560f149c0800d0a360594af3802b08de01e41af402babce03340e4818680430bac17882f30016000401286371082253c01086cd00660ec428d869902e605ec01540338d9a210400680d5005700ac017c5dd01ad00aeaf381e708da07a40898df88043253c42083430aba0ec471080f5110a008410681e70cd9008607a80170342395200bc063039211bc6f9400b823a1b5c005803f278d002e0009267000f47bc17740038002000c00b806b023a001c02b82c50da9001e0018017023a01ac00092610476166c08b811100e6009409784a90672002c2fb8277000e14b4032829d0d8a07bc4d08295018e1ba412f804705a22bc2003c5f70b36165404084bf000d002e0018017023a01ac00092610476166c2ca81170016013c0cb800904024dd41a484d9014a0a8459e40178006005c000812f2cce08c4026833900b2497c0b58841035630040d995b9098618d436586c50c5a3884634859b0b2a192c01294a5056e09cc48480d30435005e0008021013d000e0008003023a))) (q (ReplayFast.packedGroup 4 0x5184212400d8132001e00180050b3e0094056812f0002001c006800f0ece1d142308afb001711dc178800a801f04bc0028025000257dc3f08e3100290036640800780060014012812f054a280411a8007027a06740064007800602b4002859f000e17f42da812f054a00945008a1509b608da003c12f054a00140128a01046a173c00389d302e600364978a2a800f08d41ae92790ed6475c3a1878b0f5602f40fe81ff03225342002c007000602b4002815f054a00340078a27003621b2007c013000e000c0028135030202b40af8173054a003c4e98a1524f2211c3b589f30e721bc41cc400f990200360038003000a02b40af8173025e0a9455f8a01002e49e2003c005000e004c36c8003026a06040b9812f054a00344e38f3b13f100360098003026a06040b9812f0132003c04e8ab6800f1c7c00986d90006001409a818102e60a9465b89d11e76284a002c007000a04bc009800d0022005471880178ece1dac3a287cd0e72138c04c8003025e0a940568017008e10340398d49082d005e61a832b01ce484c2da8068802b04bc5ba84e3028e29ac03d880c80230a94388961118e21d643b191d70faa11c44c5400f98e21d6427286d928410036003812f054a001450187111402051c323807b125d001e002812f054a2dcc4ff836b000e) (q (ReplayFast.packedGroup 3 0xbc49a28003015a047499c82eb0b3e0952003c003000a167c012812f054a02b40008d990daa48b42ae808f00164ce4609812303aa051409384c10012001ca708203117a4c4c11c930b06a90026985934c800f001400180ad1b3215742cf800b1826075499c811100e6023c30e922d0026001c05a8009104204aa003c221000e000c002859f025e0a94056823904fe17f42da8087001a0d74655400d9406191c055400b800a000c2cf8d990daa0a94000807707d216241e69223023e006422a8e08800f000c002859f004a04bc15280ad0002001c212835d001a003c8eb87ab0ba6002c4f1400f825e0a940038005004a) (ReplayFast.packedGroup 0 0xc002859f015a00040038403124e565a003c005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40363 : (runProg 6 (evenMask 217) (s40363,get4 s40363 0) p40363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h15 h20 h38 h39 h64 h72 h76 h79 h80 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u39 (R u38 (R u8 Z2034 8) 38) 39)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s40363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R Z7275 u108 108),(R u1 Z3 1)⟩,⟨(R Z1173 u7 7),Z5146,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z1869 u108 108),Z6036,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2889 120),Z6796,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z194,Z4162,(R Z7514 u40 40),Z194⟩,⟨Z1356,Z5496,Z1356,Z1356⟩,⟨Z2231,(R Z6204 u40 40),Z2231,Z2231⟩,⟨Z3037,(R Z6887 u7 7),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z542 76),Z4466,Z7620,(R u76 Z542 76)⟩,⟨(R u29 Z1474 29),Z5612,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6452,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨(R u64 Z3216 64),(R Z7002 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z988,Z4686,Z7738,Z988⟩,⟨(R u64 Z1621 64),Z5774,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2605 113),(R Z6620 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3531,(R Z7122 u7 7),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,Z7333,(R u65 Z29 65)⟩,⟨Z1201,Z5184,Z1201,Z1201⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2950,Z6815,Z2950,Z2950⟩⟩,⟨⟨Z290,Z4314,(R (R Z7539 u40 40) u108 108),Z290⟩,⟨Z1388,Z5519,Z1388,Z1388⟩,⟨Z2254,(R Z6264 u40 40),Z2254,Z2254⟩,⟨Z3055,Z6911,Z3055,Z3055⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4514,Z7646,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5653,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),Z6484,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3280 64),Z7024,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u20 Z1005 20),Z4726,(R Z7776 u108 108),(R u20 Z1005 20)⟩,⟨Z1712,Z5850,Z1712,Z1712⟩,⟨(R Z2678 u84 84),Z6676,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3593,(R (R Z7149 u7 7) u40 40),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7367,(R u65 Z66 65)⟩,⟨Z1254,Z5432,Z1254,Z1254⟩,⟨Z2152,(R Z6123 u7 7),Z2152,Z2152⟩,⟨Z2985,Z6834,Z2985,Z2985⟩⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),Z4366,Z7568,(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40)⟩,⟨Z1409,Z5541,Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z6362,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3071 64),(R Z6952 u108 108),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4547,(R Z7671 u108 108),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1527 93),Z5696,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),Z6520,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3393,(R Z7082 u7 7),Z3393,Z3393⟩⟩,⟨⟨Z1107,Z5101,(R Z7820 u108 108),Z1107⟩,⟨Z1801,Z5962,Z1801,Z1801⟩,⟨(R u120 Z2764 120),(R Z6724 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3642,Z7212,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R Z7494 u108 108),(R u65 Z117 65)⟩,⟨Z1327,Z5457,Z1327,Z1327⟩,⟨(R Z2188 u108 108),(R Z6150 u7 7),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3009,(R (R Z6856 u40 40) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z489 76),Z4416,Z7586,(R u76 Z489 76)⟩,⟨Z1440,Z5579,Z1440,Z1440⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6410,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6975 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z931 u84 84),Z4652,(R Z7706 u40 40),(R Z931 u84 84)⟩,⟨(R u29 Z1564 29),Z5737,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),Z6564,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,(R Z7103 u7 7),Z3456,Z3456⟩⟩,⟨⟨Z1138,Z5124,Z1138,Z1138⟩,⟨Z1834,(R Z5998 u40 40),Z1834,Z1834⟩,⟨(R u120 Z2822 120),(R Z6745 u7 7),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3710,Z7245,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,Z7310,(R u1 Z16 1)⟩,⟨Z1181,Z5154,Z1181,Z1181⟩,⟨(R u38 Z1943 38),Z6052,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2893,Z6800,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z232 65),Z4170,Z7520,(R u65 Z232 65)⟩,⟨Z1360,Z5501,Z1360,Z1360⟩,⟨(R Z2237 u108 108),Z6214,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3043,(R Z6891 u7 7),Z3043,Z3043⟩⟩,⟨⟨Z554,Z4486,Z7633,Z554⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5635,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2490 49),Z6460,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3259 u128 128),Z7007,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u20 Z993 20),Z4698,(R Z7745 u40 40),(R u20 Z993 20)⟩,⟨(R u80 Z1640 80),Z5781,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2615 113),(R Z6634 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3538,(R Z7128 u7 7),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,Z7343,(R u65 Z34 65)⟩,⟨(R u20 Z1206 20),Z5191,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2110 109),Z6090,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,Z6820,Z2965,Z2965⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4326,(R Z7543 u40 40),(R (R Z297 u72 72) u102 102)⟩,⟨Z1392,Z5525,Z1392,Z1392⟩,⟨(R Z2266 u12 12),Z6272,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 Z3059 64),Z6919,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4528,Z7650,(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1499 93),Z5660,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,(R Z7040 u7 7),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z1009 20),Z4731,Z7782,(R u20 Z1009 20)⟩,⟨Z1753,Z5855,Z1753,Z1753⟩,⟨(R u113 Z2708 113),Z6684,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3613,(R (R Z7154 u7 7) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7379 u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),Z5438,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,(R Z6130 u7 7),Z2159,Z2159⟩,⟨Z2989,Z6842,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z420 1),Z4378,Z7572,(R u1 Z420 1)⟩,⟨Z1413,Z5549,Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6378,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3087,Z6959,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4551,(R Z7689 u40 40),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z5705,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z6536,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3413,(R Z7086 u7 7),Z3413,Z3413⟩⟩,⟨⟨Z1116,Z5105,Z7835,Z1116⟩,⟨(R Z1814 u103 103),Z5974,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2775 120),(R Z6732 u7 7),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3651,(R Z7220 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,Z7499,(R u65 Z127 65)⟩,⟨Z1332,Z5462,Z1332,Z1332⟩,⟨Z2193,(R Z6160 u7 7),Z2193,Z2193⟩,⟨Z3022,(R Z6861 u40 40),Z3022,Z3022⟩⟩,⟨⟨(R u76 Z498 76),Z4426,Z7592,(R u76 Z498 76)⟩,⟨Z1446,Z5586,Z1446,Z1446⟩,⟨(R u109 Z2358 109),(R Z6420 u40 40),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3169 64),Z6980,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z936,Z4662,(R Z7714 u108 108),Z936⟩,⟨(R u29 Z1568 29),Z5742,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z6580,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3463,(R Z7108 u7 7),Z3463,Z3463⟩⟩,⟨⟨Z1143,Z5128,Z1143,Z1143⟩,⟨Z1848,Z6006,Z1848,Z1848⟩,⟨(R u120 Z2867 120),(R Z6757 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3718,Z7251,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,Z7314,(R u65 Z21 65)⟩,⟨Z1191,Z5173,Z1191,Z1191⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u40 40),Z6066,(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40)⟩,⟨(R u113 Z2927 113),Z6806,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4179,Z7525,(R u8 Z249 8)⟩,⟨Z1370,Z5508,Z1370,Z1370⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨Z3047,(R Z6895 u7 7),Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4495,Z7637,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1487 93),Z5640,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2494 49),(R Z6468 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3265 64),(R Z7012 u40 40),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u20 Z997 20),Z4702,(R Z7751 u108 108),(R u20 Z997 20)⟩,⟨(R Z1654 u128 128),Z5788,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u20 Z2648 20),(R Z6648 u108 108),(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3566,(R Z7133 u7 7),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3852,Z7351,(R u1 Z39 1)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5420,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u109 Z2122 109),(R Z6106 u7 7),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2972,Z6824,Z2972,Z2972⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4350,(R Z7549 u108 108),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1396,Z5530,Z1396,Z1396⟩,⟨(R (R u45 (R (R Z2312 u13 13) u37 37) 45) u47 47),Z6284,(R (R u45 (R (R Z2312 u13 13) u37 37) 45) u47 47),(R (R u45 (R (R Z2312 u13 13) u37 37) 45) u47 47)⟩,⟨(R u64 Z3063 64),(R Z6924 u40 40),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z696 u13 13),Z4532,Z7655,(R Z696 u13 13)⟩,⟨(R u29 Z1503 29),Z5667,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2517 113),(R Z6504 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R Z7055 u7 7),Z3324,Z3324⟩⟩,⟨⟨(R u93 Z1076 93),Z5090,(R (R Z7797 u40 40) u108 108),(R u93 Z1076 93)⟩,⟨(R Z1761 u102 102),Z5862,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2720 113),(R Z6713 u7 7),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3618,(R Z7165 u7 7),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,Z7386,(R u1 Z90 1)⟩,⟨Z1304,Z5443,Z1304,Z1304⟩,⟨Z2180,(R Z6136 u7 7),Z2180,Z2180⟩,⟨Z2994,Z6846,Z2994,Z2994⟩⟩,⟨⟨Z459,Z4394,Z7578,Z459⟩,⟨(R u20 Z1418 20),Z5569,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2329,Z6388,Z2329,Z2329⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6964 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4572,Z7694,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5712,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),(R Z6543 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3424,(R Z7095 u7 7),Z3424,Z3424⟩⟩,⟨⟨Z1122,Z5112,Z1122,Z1122⟩,⟨Z1820,Z5982,Z1820,Z1820⟩,⟨(R u39 Z2803 39),(R Z6737 u7 7),(R u39 Z2803 39),(R u39 Z2803 39)⟩,⟨Z3677,Z7228,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z139,Z4142,(R Z7504 u40 40),Z139⟩,⟨Z1344,Z5471,Z1344,Z1344⟩,⟨Z2204,Z6182,Z2204,Z2204⟩,⟨Z3028,(R Z6866 u108 108),Z3028,Z3028⟩⟩,⟨⟨Z502,Z4442,(R (R Z7605 u40 40) u108 108),Z502⟩,⟨(R u76 Z1455 76),Z5596,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2365 109),Z6428,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3183,Z6986,Z3183,Z3183⟩⟩,⟨⟨Z979,Z4668,Z7720,Z979⟩,⟨(R u93 Z1583 93),Z5750,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2587 49),Z6592,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3489,(R Z7112 u7 7),Z3489,Z3489⟩⟩,⟨⟨Z1147,Z5135,Z1147,Z1147⟩,⟨Z1856,Z6016,Z1856,Z1856⟩,⟨(R u120 Z2873 120),Z6769,(R u120 Z2873 120),(R u120 Z2873 120)⟩,⟨Z3726,(R Z7258 u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7324 u40 40),(R u65 Z25 65)⟩,⟨Z1197,Z5178,Z1197,Z1197⟩,⟨(R (R (R u39 (R (R Z2001 u7 7) u37 37) 39) u40 40) u47 47),(R Z6074 u108 108),(R (R (R u39 (R (R Z2001 u7 7) u37 37) 39) u40 40) u47 47),(R (R (R u39 (R (R Z2001 u7 7) u37 37) 39) u40 40) u47 47)⟩,⟨(R u113 Z2939 113),(R Z6810 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z4184,(R Z7532 u108 108),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1383,Z5514,Z1383,Z1383⟩,⟨Z2247,Z6250,Z2247,Z2247⟩,⟨Z3051,Z6906,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4506,Z7641,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1491 93),Z5646,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),Z6476,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3271 64),(R Z7017 u108 108),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u20 Z1001 20),Z4707,(R Z7770 u40 40),(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5842,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2662,Z6662,Z2662,Z2662⟩,⟨Z3577,(R Z7143 u7 7),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3856,Z7357,(R u65 Z62 65)⟩,⟨(R u120 Z1231 120),Z5426,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2140,(R Z6118 u7 7),Z2140,Z2140⟩,⟨Z2978,Z6830,Z2978,Z2978⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4360,Z7555,(R (R Z352 u79 79) u103 103)⟩,⟨Z1404,Z5536,Z1404,Z1404⟩,⟨(R u109 Z2316 109),Z6352,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z6947,Z3067,Z3067⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4542,(R (R Z7660 u40 40) u108 108),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1507 29),Z5690,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z6512,Z2522,Z2522⟩,⟨Z3335,(R (R Z7060 u7 7) u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1088 93),Z5096,(R (R Z7801 u40 40) u108 108),(R u93 Z1088 93)⟩,⟨(R u39 Z1770 39),Z5872,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u38 Z2751 38),Z6719,(R u38 Z2751 38),(R u38 Z2751 38)⟩,⟨Z3633,Z7205,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,Z7490,(R u1 Z103 1)⟩,⟨Z1316,Z5451,Z1316,Z1316⟩,⟨(R Z2184 u108 108),(R (R Z6142 u7 7) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2998,Z6851,Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),Z4404,Z7582,(R Z483 u12 12)⟩,⟨Z1426,Z5574,Z1426,Z1426⟩,⟨(R u45 Z2333 45),Z6404,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6971,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z908,Z4586,Z7699,Z908⟩,⟨(R u29 Z1554 29),Z5732,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),Z6550,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3451,(R (R Z7099 u7 7) u40 40),Z3451,Z3451⟩⟩,⟨⟨Z1132,Z5117,Z1132,Z1132⟩,⟨Z1827,Z5990,Z1827,Z1827⟩,⟨(R u120 Z2815 120),(R (R Z6741 u7 7) u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3684,Z7238,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z4147,Z7508,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1351,Z5491,Z1351,Z1351⟩,⟨(R Z2211 u47 47),Z6190,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3032,Z6871,Z3032,Z3032⟩⟩,⟨⟨Z512,Z4452,(R Z7612 u108 108),Z512⟩,⟨(R u29 Z1469 29),Z5605,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2420 109),Z6438,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3207 u128 128),(R Z6993 u40 40),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4675,(R Z7733 u40 40),(R Z983 u84 84)⟩,⟨(R Z1604 u79 79),Z5769,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2591 49),(R Z6608 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,(R Z7118 u7 7),Z3505,Z3505⟩⟩,⟨⟨(R Z1169 u7 7),Z5141,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R Z1865 u108 108),Z6024,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2882 120),Z6773,(R u120 Z2882 120),(R u120 Z2882 120)⟩,⟨Z3732,(R Z7269 u40 40),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7307,(R u1 Z5 1)⟩,⟨Z1175,Z5147,Z1175,Z1175⟩,⟨(R Z1870 u108 108),Z6046,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6797,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4163,(R Z7515 u108 108),(R u65 Z221 65)⟩,⟨Z1357,Z5497,Z1357,Z1357⟩,⟨Z2232,(R Z6208 u108 108),Z2232,Z2232⟩,⟨Z3038,(R Z6888 u7 7),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z546 76),Z4468,Z7621,(R u76 Z546 76)⟩,⟨(R u29 Z1476 29),Z5615,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2470 80),Z6454,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3237 u47 47),Z7003,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u20 Z990 20),Z4687,(R (R Z7741 u40 40) u108 108),(R u20 Z990 20)⟩,⟨(R u64 Z1624 64),Z5776,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2612 113),(R Z6624 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3533,(R Z7123 u7 7),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7334,(R u65 Z30 65)⟩,⟨(R u20 Z1202 20),Z5185,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2084 45),Z6082,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,Z6816,Z2958,Z2958⟩⟩,⟨⟨(R Z294 u72 72),Z4316,(R Z7540 u40 40),(R Z294 u72 72)⟩,⟨Z1389,Z5520,Z1389,Z1389⟩,⟨Z2256,(R Z6266 u108 108),Z2256,Z2256⟩,⟨Z3056,Z6913,Z3056,Z3056⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4516,Z7647,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5656,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),Z6486,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3283 64),Z7025,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u20 Z1006 20),Z4728,(R Z7777 u108 108),(R u20 Z1006 20)⟩,⟨(R u38 Z1723 38),Z5851,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2681,Z6678,Z2681,Z2681⟩,⟨Z3594,(R (R Z7150 u7 7) u40 40),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R (R Z7370 u40 40) u108 108),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),Z5433,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z6124 u7 7),Z2156,Z2156⟩,⟨Z2986,Z6839,Z2986,Z2986⟩⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),Z4368,Z7569,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40)⟩,⟨Z1410,Z5544,Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z6366,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3072,Z6953,Z3072,Z3072⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4548,Z7675,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1528 93),Z5699,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2527 49),Z6524,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3395,(R Z7083 u7 7),Z3395,Z3395⟩⟩,⟨⟨Z1108,Z5102,(R Z7821 u108 108),Z1108⟩,⟨Z1811,Z5964,Z1811,Z1811⟩,⟨Z2769,Z6725,Z2769,Z2769⟩,⟨Z3644,Z7215,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4131,Z7495,(R u65 Z118 65)⟩,⟨Z1328,Z5458,Z1328,Z1328⟩,⟨Z2189,(R Z6154 u7 7),Z2189,Z2189⟩,⟨Z3018,(R Z6857 u40 40),Z3018,Z3018⟩⟩,⟨⟨Z492,Z4418,Z7588,Z492⟩,⟨(R u76 Z1442 76),Z5580,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6412,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6976,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z932 u84 84),Z4654,(R Z7707 u40 40),(R Z932 u84 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5738,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2574,(R Z6572 u40 40),Z2574,Z2574⟩,⟨Z3458,(R Z7104 u7 7),Z3458,Z3458⟩⟩,⟨⟨Z1139,Z5125,Z1139,Z1139⟩,⟨Z1838,(R Z6000 u40 40),Z1838,Z1838⟩,⟨Z2828,Z6752,Z2828,Z2828⟩,⟨Z3712,Z7248,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,Z7311,(R u1 Z18 1)⟩,⟨Z1184,Z5155,Z1184,Z1184⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u40 40),Z6054,(R (R u38 (R Z1945 u37 37) 38) u40 40),(R (R u38 (R Z1945 u37 37) 38) u40 40)⟩,⟨(R u49 Z2895 49),Z6801,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4171,Z7522,(R u65 Z233 65)⟩,⟨Z1362,Z5502,Z1362,Z1362⟩,⟨(R Z2238 u108 108),Z6216,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3044,(R Z6892 u7 7),Z3044,Z3044⟩⟩,⟨⟨(R Z564 u79 79),Z4490,Z7634,(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),Z5636,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),(R Z6462 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3260 u128 128),(R (R Z7009 u40 40) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u20 Z994 20),Z4699,(R Z7748 u108 108),(R u20 Z994 20)⟩,⟨(R u80 Z1644 80),Z5782,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2616 113),(R Z6636 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3540,(R (R Z7129 u7 7) u40 40),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3847,Z7344,Z35⟩,⟨(R u20 (R u8 Z1207 8) 20),Z5192,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u109 Z2115 109),Z6092,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2967,(R Z6821 u40 40),Z2967,Z2967⟩⟩,⟨⟨(R Z298 u102 102),Z4328,(R Z7544 u40 40),(R Z298 u102 102)⟩,⟨Z1393,Z5526,Z1393,Z1393⟩,⟨(R Z2267 u12 12),Z6274,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3060,Z6920,Z3060,Z3060⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4529,(R Z7652 u40 40),(R (R Z693 u13 13) u16 16)⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨(R u113 Z2514 113),Z6498,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,(R Z7041 u7 7),Z3319,Z3319⟩⟩,⟨⟨Z1042,Z4732,Z7785,Z1042⟩,⟨Z1754,Z5856,Z1754,Z1754⟩,⟨(R u113 Z2713 113),Z6692,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3614,(R (R Z7155 u7 7) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R Z7380 u108 108),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z5440,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,(R Z6132 u7 7),Z2170,Z2170⟩,⟨Z2990,Z6843,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z4379,Z7573,(R u65 Z440 65)⟩,⟨Z1414,Z5550,Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z6380,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,Z6960,Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4552,(R Z7690 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),Z5706,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),(R Z6538 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3417,(R (R Z7087 u7 7) u40 40),Z3417,Z3417⟩⟩,⟨⟨Z1118,Z5108,Z7840,Z1118⟩,⟨Z1815,Z5976,Z1815,Z1815⟩,⟨Z2778,(R Z6734 u7 7),Z2778,Z2778⟩,⟨Z3671,Z7221,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,Z7501,(R u65 Z128 65)⟩,⟨Z1335,Z5463,Z1335,Z1335⟩,⟨Z2197,Z6170,Z2197,Z2197⟩,⟨Z3023,(R Z6863 u108 108),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z499 76),Z4427,Z7593,(R u76 Z499 76)⟩,⟨(R u76 Z1449 76),Z5587,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2359 109),(R Z6422 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3171 64),Z6983,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4664,(R Z7715 u108 108),(R u20 Z941 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5744,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2578 49),Z6582,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3464,(R Z7109 u7 7),Z3464,Z3464⟩⟩,⟨⟨Z1144,Z5131,Z1144,Z1144⟩,⟨Z1850,Z6008,Z1850,Z1850⟩,⟨(R u120 Z2869 120),Z6758,(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3719,Z7252,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,Z7318,(R u65 Z22 65)⟩,⟨Z1193,Z5175,Z1193,Z1193⟩,⟨(R u38 (R Z1949 u37 37) 38),Z6068,(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,⟨(R u113 Z2928 113),Z6807,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u38 (R u8 Z251 8) 38),Z4180,Z7526,(R u38 (R u8 Z251 8) 38)⟩,⟨Z1380,Z5509,Z1380,Z1380⟩,⟨Z2243,Z6244,Z2243,Z2243⟩,⟨Z3048,Z6901,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4496,Z7638,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1488 93),Z5641,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2496 49),Z6470,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3267 64),(R Z7013 u40 40),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u20 Z998 20),Z4703,Z7754,(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5838,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2649 u56 56),Z6654,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3572,(R (R Z7137 u7 7) u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3853,Z7353,(R u1 Z42 1)⟩,⟨(R u8 Z1215 8),Z5421,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2133,(R Z6108 u7 7),Z2133,Z2133⟩,⟨Z2973,Z6826,Z2973,Z2973⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4351,(R Z7550 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,Z5531,Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z6286,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3064 64),(R Z6925 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4534,Z7656,(R u80 Z708 80)⟩,⟨(R u29 Z1504 29),Z5669,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R Z6506 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R Z7056 u7 7),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1077 93),Z5091,(R (R Z7798 u40 40) u108 108),(R u93 Z1077 93)⟩,⟨Z1762,Z5866,Z1762,Z1762⟩,⟨Z2731,Z6714,Z2731,Z2731⟩,⟨Z3619,Z7176,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,Z7390,(R u1 Z91 1)⟩,⟨Z1307,Z5447,Z1307,Z1307⟩,⟨Z2181,(R (R Z6138 u7 7) u40 40),Z2181,Z2181⟩,⟨Z2995,(R Z6848 u40 40),Z2995,Z2995⟩⟩,⟨⟨Z478,Z4396,Z7579,Z478⟩,⟨Z1420,Z5570,Z1420,Z1420⟩,⟨(R u45 Z2330 45),Z6396,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3102 u108 108),Z6965,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4578,Z7695,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5714,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2551 113),(R Z6544 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3427,(R Z7096 u7 7),Z3427,Z3427⟩⟩,⟨⟨Z1124,Z5113,Z1124,Z1124⟩,⟨Z1821,Z5984,Z1821,Z1821⟩,⟨(R u39 Z2806 39),(R Z6738 u7 7),(R u39 Z2806 39),(R u39 Z2806 39)⟩,⟨Z3679,Z7229,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z141,Z4143,(R Z7505 u108 108),Z141⟩,⟨Z1347,Z5472,Z1347,Z1347⟩,⟨Z2205,Z6184,Z2205,Z2205⟩,⟨Z3029,(R Z6867 u108 108),Z3029,Z3029⟩⟩,⟨⟨Z503,Z4444,(R Z7606 u40 40),Z503⟩,⟨(R u76 Z1458 76),Z5598,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R Z2381 u102 102),Z6430,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3202,Z6989,Z3202,Z3202⟩⟩,⟨⟨Z980,Z4670,Z7721,Z980⟩,⟨(R u93 Z1590 93),Z5751,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z6596,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3495,(R Z7113 u7 7),Z3495,Z3495⟩⟩,⟨⟨Z1148,Z5136,Z1148,Z1148⟩,⟨Z1857,Z6018,Z1857,Z1857⟩,⟨(R u120 Z2876 120),Z6770,(R u120 Z2876 120),(R u120 Z2876 120)⟩,⟨Z3727,Z7259,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R Z7325 u108 108),(R u65 Z26 65)⟩,⟨Z1198,Z5180,Z1198,Z1198⟩,⟨(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u47 47),(R Z6075 u108 108),(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u47 47),(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u47 47)⟩,⟨Z2942,(R Z6811 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z4186,Z7533,(R u38 (R u8 Z263 8) 38)⟩,⟨Z1384,Z5515,Z1384,Z1384⟩,⟨Z2248,Z6252,Z2248,Z2248⟩,⟨Z3052,Z6907,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z605 76),Z4508,Z7643,(R u76 Z605 76)⟩,⟨(R u93 Z1492 93),Z5650,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),Z6478,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3274 64),(R Z7018 u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u20 Z1002 20),Z4708,(R Z7771 u40 40),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5844,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2665 120),Z6664,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3582,(R (R (R Z7145 u7 7) u40 40) u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3857,(R Z7362 u40 40),(R u65 Z63 65)⟩,⟨(R u120 Z1236 120),Z5428,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2145,(R Z6119 u7 7),Z2145,Z2145⟩,⟨Z2979,(R Z6831 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R u8 Z365 8),Z4362,Z7559,(R u8 Z365 8)⟩,⟨Z1406,Z5537,Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z6354,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3068,Z6948,Z3068,Z3068⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4543,(R Z7664 u40 40),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1508 29),Z5691,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2523 49),Z6514,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,(R (R Z7061 u7 7) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z1091,Z5097,(R Z7805 u40 40),Z1091⟩,⟨Z1789,Z5954,Z1789,Z1789⟩,⟨(R u38 Z2754 38),Z6721,(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3635,(R Z7207 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,Z7491,(R u1 Z104 1)⟩,⟨Z1321,Z5452,Z1321,Z1321⟩,⟨(R Z2185 u108 108),(R (R Z6144 u7 7) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z6852,Z2999,Z2999⟩⟩,⟨⟨(R Z485 u12 12),Z4410,Z7583,(R Z485 u12 12)⟩,⟨(R u20 Z1428 20),Z5575,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6406,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6972,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z926,Z4588,Z7702,Z926⟩,⟨(R u29 Z1555 29),Z5733,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z6552,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,(R (R Z7100 u7 7) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1133,Z5120,Z1133,Z1133⟩,⟨Z1828,Z5992,Z1828,Z1828⟩,⟨(R u120 Z2817 120),(R Z6742 u7 7),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3688,(R Z7240 u40 40),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4148,Z7509,(R u76 Z176 76)⟩,⟨Z1353,Z5492,Z1353,Z1353⟩,⟨(R Z2212 u47 47),Z6192,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3033,Z6872,Z3033,Z3033⟩⟩,⟨⟨(R u15 Z531 15),Z4458,(R Z7613 u108 108),(R u15 Z531 15)⟩,⟨(R u29 Z1470 29),Z5606,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6440,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R Z3208 u128 128),(R Z6994 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4676,(R Z7734 u108 108),(R Z984 u84 84)⟩,⟨Z1606,Z5771,Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R Z6610 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R Z7119 u7 7),Z3506,Z3506⟩⟩,⟨⟨Z1170,Z5142,Z1170,Z1170⟩,⟨(R Z1866 u108 108),(R Z6030 u7 7),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2885 120),Z6793,(R u120 Z2885 120),(R u120 Z2885 120)⟩,⟨Z3733,(R Z7272 u108 108),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7308,(R u1 Z9 1)⟩,⟨Z1179,Z5151,Z1179,Z1179⟩,⟨(R u109 Z1917 109),Z6048,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6798 u40 40),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z4166,Z7516,(R u65 Z226 65)⟩,⟨Z1358,Z5498,Z1358,Z1358⟩,⟨Z2235,Z6210,Z2235,Z2235⟩,⟨Z3041,(R Z6889 u7 7),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z547 76),Z4470,Z7625,(R u76 Z547 76)⟩,⟨(R u29 Z1477 29),Z5616,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2476 80),Z6456,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3255,Z7004,Z3255,Z3255⟩⟩,⟨⟨(R u20 Z991 20),Z4688,(R Z7742 u40 40),(R u20 Z991 20)⟩,⟨(R Z1627 u16 16),Z5777,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2613 113),(R Z6630 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3534,(R Z7125 u7 7),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7336 u108 108),(R u65 Z31 65)⟩,⟨Z1203,Z5186,Z1203,Z1203⟩,⟨(R u45 Z2089 45),Z6084,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2959,Z6818,Z2959,Z2959⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4318,(R Z7541 u40 40),(R (R Z295 u72 72) u102 102)⟩,⟨Z1390,Z5521,Z1390,Z1390⟩,⟨Z2259,(R Z6268 u108 108),Z2259,Z2259⟩,⟨(R u64 Z3057 64),Z6914,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4526,Z7648,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5657,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),Z6488,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7029,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R u20 Z1007 20),Z4729,(R Z7778 u108 108),(R u20 Z1007 20)⟩,⟨Z1736,Z5852,Z1736,Z1736⟩,⟨(R u49 Z2682 49),Z6680,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3595,(R (R Z7152 u7 7) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R Z7375 u40 40),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),Z5436,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,(R Z6126 u7 7),Z2157,Z2157⟩,⟨Z2987,(R Z6840 u40 40),Z2987,Z2987⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4370,(R Z7570 u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1411,Z5545,Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6368,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,Z6954,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4549,Z7680,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1529 93),Z5700,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),Z6528,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3397,(R Z7084 u7 7),Z3397,Z3397⟩⟩,⟨⟨Z1111,Z5103,(R Z7825 u108 108),Z1111⟩,⟨(R Z1812 u103 103),Z5966,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2771 120),Z6728,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3647,Z7217,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,Z7496,(R u65 Z125 65)⟩,⟨Z1329,Z5459,Z1329,Z1329⟩,⟨Z2191,(R Z6156 u7 7),Z2191,Z2191⟩,⟨Z3020,(R Z6858 u40 40),Z3020,Z3020⟩⟩,⟨⟨(R u76 Z496 76),Z4420,(R Z7590 u108 108),(R u76 Z496 76)⟩,⟨Z1443,Z5584,Z1443,Z1443⟩,⟨(R u45 Z2339 45),Z6414,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6977,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),Z4655,(R Z7709 u40 40),(R Z933 u84 84)⟩,⟨(R u29 Z1566 29),Z5740,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R Z6574 u108 108),Z2575,Z2575⟩,⟨Z3460,(R Z7105 u7 7),Z3460,Z3460⟩⟩,⟨⟨Z1140,Z5126,Z1140,Z1140⟩,⟨Z1845,(R Z6002 u108 108),Z1845,Z1845⟩,⟨Z2831,Z6754,Z2831,Z2831⟩,⟨Z3715,(R Z7249 u40 40),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7312 u40 40),(R u65 Z19 65)⟩,⟨Z1186,Z5156,Z1186,Z1186⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u40 40),Z6058,(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40)⟩,⟨Z2916,Z6803,Z2916,Z2916⟩⟩,⟨⟨Z244,Z4172,(R Z7523 u40 40),Z244⟩,⟨Z1368,Z5506,Z1368,Z1368⟩,⟨(R Z2239 u108 108),Z6224,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3045,(R (R Z6893 u7 7) u40 40),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4492,(R Z7635 u40 40),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1485 93),Z5637,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),(R Z6464 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3261 u128 128),(R Z7010 u40 40),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z995 20),Z4700,(R Z7749 u108 108),(R u20 Z995 20)⟩,⟨(R u80 Z1646 80),Z5786,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2617 113),(R Z6640 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3542,(R (R Z7130 u7 7) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R Z7346 u108 108),(R u1 Z36 1)⟩,⟨(R u8 Z1209 8),Z5418,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2116 109),Z6094,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2969,(R Z6822 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4332,(R Z7546 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1394,Z5527,Z1394,Z1394⟩,⟨(R Z2268 u12 12),Z6276,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3061,Z6921,Z3061,Z3061⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4530,(R Z7653 u108 108),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5662,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z6500,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,(R Z7042 u7 7),Z3320,Z3320⟩⟩,⟨⟨(R u29 Z1044 29),Z5088,Z7789,(R u29 Z1044 29)⟩,⟨(R Z1759 u102 102),Z5860,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2714 113),Z6696,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3615,(R (R Z7156 u7 7) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,Z3878,(R Z7381 u108 108),Z87⟩,⟨(R u93 Z1293 93),Z5441,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,(R Z6134 u7 7),Z2171,Z2171⟩,⟨Z2991,Z6844,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),Z4380,Z7575,(R u65 Z441 65)⟩,⟨(R u20 Z1415 20),Z5566,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6962,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4564,Z7691,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z5707,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),(R Z6540 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3418,(R Z7089 u7 7),Z3418,Z3418⟩⟩,⟨⟨Z1119,Z5109,Z7846,Z1119⟩,⟨(R Z1817 u103 103),Z5978,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2785 u102 102),(R Z6735 u7 7),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3672,Z7224,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,Z7502,(R u65 Z129 65)⟩,⟨Z1337,Z5467,Z1337,Z1337⟩,⟨Z2198,Z6172,Z2198,Z2198⟩,⟨Z3024,(R Z6864 u108 108),Z3024,Z3024⟩⟩,⟨⟨(R u76 Z500 76),Z4428,(R Z7598 u108 108),(R u76 Z500 76)⟩,⟨(R u76 Z1451 76),Z5591,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2361 109),(R Z6424 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3172 64),(R Z6984 u40 40),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u20 Z945 20),Z4666,(R Z7716 u108 108),(R u20 Z945 20)⟩,⟨(R u93 Z1580 93),Z5745,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R (R Z7110 u7 7) u40 40),Z3465,Z3465⟩⟩,⟨⟨Z1145,Z5132,Z1145,Z1145⟩,⟨Z1851,Z6010,Z1851,Z1851⟩,⟨(R u120 Z2870 120),Z6761,(R u120 Z2870 120),(R u120 Z2870 120)⟩,⟨Z3724,Z7253,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,Z7320,(R u65 Z23 65)⟩,⟨Z1195,Z5176,Z1195,Z1195⟩,⟨(R (R (R u39 (R Z1998 u37 37) 39) u40 40) u47 47),(R Z6070 u40 40),(R (R (R u39 (R Z1998 u37 37) 39) u40 40) u47 47),(R (R (R u39 (R Z1998 u37 37) 39) u40 40) u47 47)⟩,⟨(R u113 Z2933 113),Z6808,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u38 (R u8 Z260 8) 38),Z4182,Z7527,(R u38 (R u8 Z260 8) 38)⟩,⟨Z1381,Z5510,Z1381,Z1381⟩,⟨Z2244,Z6246,Z2244,Z2244⟩,⟨Z3049,Z6903,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z599 76),Z4502,Z7639,(R u76 Z599 76)⟩,⟨(R u93 Z1489 93),Z5644,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2498 49),Z6472,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3268 64),(R Z7014 u40 40),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u20 Z999 20),Z4704,Z7760,(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5840,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2659 120),Z6656,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3574,(R (R Z7138 u7 7) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7355 u108 108),(R u1 Z44 1)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5424,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2136,(R Z6114 u7 7),Z2136,Z2136⟩,⟨Z2975,Z6827,Z2975,Z2975⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4352,Z7552,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1401,Z5532,Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z6288,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3065 64),Z6926,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z722,Z4535,Z7657,Z722⟩,⟨(R u29 Z1505 29),Z5687,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R Z6508 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R Z7057 u7 7),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1082 93),Z5092,(R (R Z7799 u40 40) u108 108),(R u93 Z1082 93)⟩,⟨(R Z1763 u102 102),Z5867,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2734,Z6715,Z2734,Z2734⟩,⟨Z3620,(R Z7180 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,Z7395,(R u1 Z92 1)⟩,⟨Z1309,Z5448,Z1309,Z1309⟩,⟨Z2182,(R (R Z6139 u7 7) u40 40),Z2182,Z2182⟩,⟨Z2996,(R Z6849 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R Z480 u12 12),Z4402,(R Z7580 u40 40),(R Z480 u12 12)⟩,⟨(R u20 Z1422 20),Z5571,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6402,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6966,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z883,Z4580,(R Z7697 u40 40),Z883⟩,⟨Z1552,Z5715,Z1552,Z1552⟩,⟨(R u113 Z2552 113),Z6546,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3428,(R Z7097 u7 7),Z3428,Z3428⟩⟩,⟨⟨Z1127,Z5114,Z1127,Z1127⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,⟨(R u39 Z2807 39),(R Z6739 u7 7),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3680,(R Z7231 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),Z4144,Z7506,(R u20 (R u8 Z147 8) 20)⟩,⟨Z1348,Z5488,Z1348,Z1348⟩,⟨Z2209,Z6186,Z2209,Z2209⟩,⟨Z3030,Z6869,Z3030,Z3030⟩⟩,⟨⟨Z504,Z4450,(R Z7609 u40 40),Z504⟩,⟨(R Z1461 u84 84),Z5601,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2409 109),Z6432,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3205 u128 128),Z6990,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z981,Z4671,Z7725,Z981⟩,⟨(R u93 Z1592 93),Z5752,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2589 49),(R (R Z6604 u40 40) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3496,(R Z7115 u7 7),Z3496,Z3496⟩⟩,⟨⟨Z1155,Z5137,Z1155,Z1155⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R u120 Z2878 120),(R Z6771 u40 40),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3729,(R (R Z7265 u40 40) u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,Z7326,(R u65 Z27 65)⟩,⟨Z1199,Z5181,Z1199,Z1199⟩,⟨(R u120 Z2073 120),(R Z6076 u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨(R u38 Z267 38),Z4187,Z7534,(R u38 Z267 38)⟩,⟨Z1385,Z5516,Z1385,Z1385⟩,⟨Z2250,Z6254,Z2250,Z2250⟩,⟨(R u64 Z3053 64),(R Z6909 u40 40),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4510,(R Z7644 u40 40),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1493 93),Z5651,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),Z6480,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3276 64),(R Z7019 u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u20 Z1003 20),Z4722,(R Z7773 u40 40),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5845,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2666 120),Z6668,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3589,(R (R Z7146 u7 7) u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7363 u108 108),(R u65 Z64 65)⟩,⟨(R u120 Z1242 120),Z5429,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2150,(R Z6120 u7 7),Z2150,Z2150⟩,⟨Z2983,(R Z6832 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z4363,Z7564,(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1407,Z5539,Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6356,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3069 64),Z6950,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4544,(R Z7667 u108 108),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1509 29),Z5693,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),Z6516,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,(R Z7062 u7 7),Z3339,Z3339⟩⟩,⟨⟨Z1095,Z5099,(R Z7810 u40 40),Z1095⟩,⟨Z1799,Z5956,Z1799,Z1799⟩,⟨(R Z2756 u56 56),Z6722,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3637,(R Z7208 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3888,Z7492,(R u65 Z115 65)⟩,⟨Z1322,Z5453,Z1322,Z1322⟩,⟨(R Z2186 u108 108),(R Z6146 u7 7),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3005,Z6853,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z486 76),Z4412,Z7584,(R u76 Z486 76)⟩,⟨(R u20 Z1431 20),Z5576,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2335 45),Z6407,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6973,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z927,Z4650,Z7703,Z927⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5735,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2556 113),Z6556,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,(R Z7101 u7 7),Z3454,Z3454⟩⟩,⟨⟨Z1134,Z5121,Z1134,Z1134⟩,⟨Z1832,Z5994,Z1832,Z1832⟩,⟨(R u120 Z2818 120),(R Z6743 u7 7),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3707,(R Z7241 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4150,Z7510,(R u76 Z182 76)⟩,⟨Z1354,Z5493,Z1354,Z1354⟩,⟨Z2229,Z6196,Z2229,Z2229⟩,⟨Z3034,Z6876,Z3034,Z3034⟩⟩,⟨⟨(R Z536 u12 12),Z4462,(R Z7616 u108 108),(R Z536 u12 12)⟩,⟨(R u29 Z1472 29),Z5607,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,Z6444,Z2435,Z2435⟩,⟨Z3209,Z6995,Z3209,Z3209⟩⟩,⟨⟨(R Z985 u84 84),Z4682,Z7735,(R Z985 u84 84)⟩,⟨(R u64 Z1613 64),Z5772,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2603 113),(R Z6612 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3527,(R (R Z7120 u7 7) u40 40),Z3527,Z3527⟩⟩,⟨⟨(R Z1171 u7 7),Z5143,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨Z1867,(R Z6032 u7 7),Z1867,Z1867⟩,⟨(R (R u120 Z2887 120) u128 128),Z6794,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,⟨Z3735,(R Z7273 u108 108),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,Z7309,(R u1 Z15 1)⟩,⟨Z1180,Z5152,Z1180,Z1180⟩,⟨(R (R Z1920 u102 102) u103 103),Z6050,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6799 u108 108),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z4167,Z7519,(R u65 Z227 65)⟩,⟨Z1359,Z5500,Z1359,Z1359⟩,⟨(R Z2236 u108 108),Z6212,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3042,(R Z6890 u7 7),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z548 76),Z4472,Z7630,(R u76 Z548 76)⟩,⟨(R u29 Z1481 29),Z5633,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6458,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3258 u128 128),Z7006,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u20 Z992 20),Z4692,(R Z7743 u40 40),(R u20 Z992 20)⟩,⟨(R u80 Z1638 80),Z5780,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2614 113),(R Z6632 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3536,(R Z7126 u7 7),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7341,(R u65 Z32 65)⟩,⟨(R u8 Z1204 8),Z5190,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z2090 45),Z6086,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2962,Z6819,Z2962,Z2962⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4322,(R Z7542 u40 40),(R (R Z296 u72 72) u102 102)⟩,⟨Z1391,Z5522,Z1391,Z1391⟩,⟨(R Z2264 u12 12),Z6270,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 Z3058 64),Z6918,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z671,Z4527,Z7649,Z671⟩,⟨(R u93 Z1498 93),Z5658,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R Z3290 u56 56) 64),Z7034,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨(R u20 Z1008 20),Z4730,(R Z7779 u108 108),(R u20 Z1008 20)⟩,⟨Z1752,Z5854,Z1752,Z1752⟩,⟨(R u49 Z2688 49),Z6682,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3596,(R (R Z7153 u7 7) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R Z7377 u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),Z5437,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,(R Z6128 u7 7),Z2158,Z2158⟩,⟨Z2988,(R Z6841 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z408 1),Z4374,(R Z7571 u108 108),(R u1 Z408 1)⟩,⟨Z1412,Z5546,Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z6374 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,Z6956,Z3082,Z3082⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4550,Z7688,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1530 93),Z5701,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2529 49),Z6534,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3399,(R Z7085 u7 7),Z3399,Z3399⟩⟩,⟨⟨Z1114,Z5104,(R Z7830 u108 108),Z1114⟩,⟨(R Z1813 u103 103),Z5968,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2773 120),Z6729,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3649,(R Z7219 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,Z7498,(R u65 Z126 65)⟩,⟨Z1330,Z5461,Z1330,Z1330⟩,⟨Z2192,(R Z6158 u7 7),Z2192,Z2192⟩,⟨Z3021,(R Z6860 u40 40),Z3021,Z3021⟩⟩,⟨⟨(R u76 Z497 76),Z4422,Z7591,(R u76 Z497 76)⟩,⟨(R u76 Z1445 76),Z5585,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2356 109),Z6416,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z6979,Z3158,Z3158⟩⟩,⟨⟨Z934,Z4656,(R Z7712 u108 108),Z934⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5741,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2576 49),(R Z6576 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,(R Z7107 u7 7),Z3462,Z3462⟩⟩,⟨⟨Z1142,Z5127,Z1142,Z1142⟩,⟨Z1847,(R Z6004 u108 108),Z1847,Z1847⟩,⟨(R Z2839 u103 103),(R Z6756 u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3716,(R Z7250 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7313 u108 108),(R u65 Z20 65)⟩,⟨Z1187,Z5172,Z1187,Z1187⟩,⟨(R (R u38 (R Z1947 u37 37) 38) u40 40),Z6060,(R (R u38 (R Z1947 u37 37) 38) u40 40),(R (R u38 (R Z1947 u37 37) 38) u40 40)⟩,⟨(R u113 Z2921 113),Z6804,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z247,Z4178,(R Z7524 u108 108),Z247⟩,⟨Z1369,Z5507,Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z6238,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3046,(R (R Z6894 u7 7) u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z593 76),Z4494,(R Z7636 u108 108),(R u76 Z593 76)⟩,⟨(R u93 Z1486 93),Z5638,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2493 49),(R Z6466 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,(R Z7011 u40 40),Z3263,Z3263⟩⟩,⟨⟨(R u20 Z996 20),Z4701,(R Z7750 u108 108),(R u20 Z996 20)⟩,⟨(R u80 Z1649 80),Z5787,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2628,(R Z6644 u108 108),Z2628,Z2628⟩,⟨Z3564,(R Z7131 u7 7),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3850,Z7347,(R u1 Z37 1)⟩,⟨(R u20 Z1212 20),Z5419,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2121 109),(R Z6102 u7 7),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2970,Z6823,Z2970,Z2970⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4342,(R Z7547 u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨Z1395,Z5529,Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z6282,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3062,Z6922,Z3062,Z3062⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4531,Z7654,(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5666,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R Z6502 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3323,(R Z7054 u7 7),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z1070 93),Z5089,Z7794,(R u93 Z1070 93)⟩,⟨(R Z1760 u102 102),Z5861,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2719 113),Z6704,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3617,(R Z7161 u7 7),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7383,Z88⟩,⟨(R u93 Z1299 93),Z5442,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,(R Z6135 u7 7),Z2179,Z2179⟩,⟨Z2993,Z6845,Z2993,Z2993⟩⟩,⟨⟨Z455,Z4384,Z7576,Z455⟩,⟨Z1417,Z5567,Z1417,Z1417⟩,⟨(R u109 Z2328 109),Z6384,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u128 128),(R Z6963 u40 40),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,Z7693,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5710,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R Z6542 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3422,(R Z7090 u7 7),Z3422,Z3422⟩⟩,⟨⟨Z1121,Z5110,Z1121,Z1121⟩,⟨Z1818,Z5980,Z1818,Z1818⟩,⟨Z2787,(R Z6736 u7 7),Z2787,Z2787⟩,⟨Z3675,Z7227,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,Z7503,(R u65 Z130 65)⟩,⟨Z1342,Z5468,Z1342,Z1342⟩,⟨Z2199,Z6178,Z2199,Z2199⟩,⟨Z3026,(R Z6865 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u76 Z501 76),Z4432,Z7599,(R u76 Z501 76)⟩,⟨Z1452,Z5593,Z1452,Z1452⟩,⟨(R u109 Z2362 109),Z6426,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3173 64),(R Z6985 u108 108),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z962,Z4667,Z7718,Z962⟩,⟨(R u93 Z1581 93),Z5746,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),Z6588,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3467,(R (R Z7111 u7 7) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z1146,Z5133,Z1146,Z1146⟩,⟨Z1854,Z6012,Z1854,Z1854⟩,⟨(R u120 Z2872 120),Z6765,(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3725,(R Z7257 u40 40),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z7321,(R u65 Z24 65)⟩,⟨Z1196,Z5177,Z1196,Z1196⟩,⟨(R (R (R u39 (R (R Z1999 u7 7) u37 37) 39) u40 40) u47 47),(R Z6072 u40 40),(R (R (R u39 (R (R Z1999 u7 7) u37 37) 39) u40 40) u47 47),(R (R (R u39 (R (R Z1999 u7 7) u37 37) 39) u40 40) u47 47)⟩,⟨(R u113 Z2934 113),Z6809,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4183,(R Z7531 u40 40),(R u8 Z261 8)⟩,⟨Z1382,Z5511,Z1382,Z1382⟩,⟨Z2245,Z6248,Z2245,Z2245⟩,⟨Z3050,Z6905,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4504,Z7640,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1490 93),Z5645,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2499 49),Z6474,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3270 64),(R Z7016 u108 108),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u20 Z1000 20),Z4706,(R (R Z7769 u40 40) u108 108),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5841,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2660 120),Z6660,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3575,(R Z7139 u7 7),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3855,Z7356,(R u1 Z45 1)⟩,⟨Z1229,Z5425,Z1229,Z1229⟩,⟨Z2138,(R Z6116 u7 7),Z2138,Z2138⟩,⟨Z2976,Z6829,Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4358,Z7554,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1403,Z5535,Z1403,Z1403⟩,⟨(R u109 Z2315 109),Z6350,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3066,Z6946,Z3066,Z3066⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4536,Z7658,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u29 Z1506 29),Z5688,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),Z6510,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,(R Z7059 u7 7),Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1083 93),Z5095,(R (R Z7800 u40 40) u108 108),(R u93 Z1083 93)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R u38 Z2742 38),Z6718,(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3632,Z7203,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,Z7489,(R u1 Z102 1)⟩,⟨Z1310,Z5449,Z1310,Z1310⟩,⟨(R Z2183 u108 108),(R (R Z6140 u7 7) u40 40),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,Z6850,Z2997,Z2997⟩⟩,⟨⟨(R Z482 u12 12),Z4403,(R Z7581 u108 108),(R Z482 u12 12)⟩,⟨(R u20 Z1424 20),Z5572,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2332 45),Z6403,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6969,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z4584,(R Z7698 u108 108),(R u20 Z894 20)⟩,⟨Z1553,Z5716,Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z6548,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3430,(R Z7098 u7 7),Z3430,Z3430⟩⟩,⟨⟨Z1128,Z5116,Z1128,Z1128⟩,⟨Z1826,Z5988,Z1826,Z1826⟩,⟨(R Z2809 u56 56),(R (R Z6740 u7 7) u40 40),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3682,Z7235,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z153 8) 20),Z4146,Z7507,(R u20 (R u8 Z153 8) 20)⟩,⟨Z1349,Z5489,Z1349,Z1349⟩,⟨(R Z2210 u47 47),Z6188,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3031,Z6870,Z3031,Z3031⟩⟩,⟨⟨Z510,Z4451,(R Z7610 u40 40),Z510⟩,⟨(R u29 Z1468 29),Z5603,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z6436,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3206 u128 128),Z6992,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z982,Z4672,Z7730,Z982⟩,⟨(R u93 Z1594 93),Z5768,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),(R Z6606 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,(R Z7116 u7 7),Z3498,Z3498⟩⟩,⟨⟨Z1161,Z5138,Z1161,Z1161⟩,⟨Z1863,Z6022,Z1863,Z1863⟩,⟨(R u120 Z2879 120),(R Z6772 u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩,⟨Z3730,(R Z7266 u40 40),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,Z7332,(R u65 Z28 65)⟩,⟨Z1200,Z5182,Z1200,Z1200⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6078,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2947,Z6813,Z2947,Z2947⟩⟩,⟨⟨Z281,Z4188,Z7537,Z281⟩,⟨Z1386,Z5518,Z1386,Z1386⟩,⟨Z2253,Z6256,Z2253,Z2253⟩,⟨Z3054,(R Z6910 u108 108),Z3054,Z3054⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4512,(R Z7645 u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1494 93),Z5652,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),Z6482,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3277 64),(R Z7020 u108 108),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u20 Z1004 20),Z4724,(R Z7774 u40 40),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5846,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2671 120),Z6674,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3591,(R (R Z7147 u7 7) u40 40),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7364,(R u65 Z65 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5430,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2151,(R Z6122 u7 7),Z2151,Z2151⟩,⟨Z2984,Z6833,Z2984,Z2984⟩⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),Z4364,Z7567,(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨Z1408,Z5540,Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z6358,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3070 64),(R Z6951 u40 40),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4546,(R Z7670 u108 108),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u29 Z1510 29),Z5695,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2525 49),Z6518,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3392,(R Z7066 u7 7),Z3392,Z3392⟩⟩,⟨⟨Z1096,Z5100,(R Z7818 u108 108),Z1096⟩,⟨Z1800,(R Z5958 u7 7),Z1800,Z1800⟩,⟨(R u120 Z2762 120),(R Z6723 u40 40),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3639,Z7209,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3889,(R Z7493 u40 40),(R u65 Z116 65)⟩,⟨Z1323,Z5454,Z1323,Z1323⟩,⟨Z2187,(R Z6148 u7 7),Z2187,Z2187⟩,⟨Z3006,Z6854,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z488 76),Z4414,Z7585,(R u76 Z488 76)⟩,⟨(R Z1436 u12 12),Z5578,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2336 45),Z6408,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6974 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z930 u84 84),Z4651,(R (R Z7705 u40 40) u108 108),(R Z930 u84 84)⟩,⟨(R u29 Z1557 29),Z5736,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,(R Z7102 u7 7),Z3455,Z3455⟩⟩,⟨⟨Z1135,Z5122,Z1135,Z1135⟩,⟨Z1833,Z5996,Z1833,Z1833⟩,⟨(R u120 Z2820 120),(R Z6744 u7 7),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3708,Z7242,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4152,Z7513,(R (R Z190 u72 72) u84 84)⟩,⟨Z1355,Z5494,Z1355,Z1355⟩,⟨Z2230,Z6200,Z2230,Z2230⟩,⟨Z3035,(R Z6884 u7 7),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z541 76),Z4464,Z7618,(R u76 Z541 76)⟩,⟨(R u29 Z1473 29),Z5610,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u64 Z2447 64),Z6450,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3211,(R Z7001 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R Z986 u84 84),Z4684,Z7736,(R Z986 u84 84)⟩,⟨(R u64 Z1615 64),Z5773,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2604 113),(R Z6616 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3528,(R (R Z7121 u7 7) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R Z1172 u7 7),Z5145,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R Z1868 u108 108),Z6035,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6795,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,⟨Z3737,(R Z7274 u108 108),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40363 ok40363)
