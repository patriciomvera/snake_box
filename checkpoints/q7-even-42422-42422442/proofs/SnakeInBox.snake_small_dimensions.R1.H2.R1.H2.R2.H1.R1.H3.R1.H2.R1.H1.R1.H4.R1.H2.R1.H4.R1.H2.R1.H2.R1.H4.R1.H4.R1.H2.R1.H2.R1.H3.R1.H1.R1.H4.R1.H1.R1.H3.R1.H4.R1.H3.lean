import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s43726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9335178535360133824700) (lf 972859988790083606) (lf 57349)) (node (lf 128105521160357) (lf 819749701120606252) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 9150485872852442087464) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1130517865612050452) (lf 16443580645) (lf 16443580645))) (node (node (lf 7305658333200028598407) (lf 3260709) (lf 891803990382477350) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 100062001127478) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323533) (lf 6715425586424339398702) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501035) (lf 1107993268728021060) (lf 8389501035) (lf 8389501035))) (node (node (lf 3422724115) (lf 3162451) (lf 891820490707484740) (lf 3422724115)) (node (lf 135802102669491) (lf 138546787385411) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 9298122882434240004148) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896979) (lf 738665108900970504) (lf 7986896979) (lf 7986896979))) (node (node (lf 88255274414891845003001860) (lf 3473791) (lf 1153051261475323992) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 117653516058652) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 963882476886474828) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 8560226075896518934540) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335435) (lf 141304291885304) (lf 9002758795676143108132) (lf 1335435)) (node (lf 11745452171) (lf 1144008871808360492) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 6641611587432091074604) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927719) (lf 138001058676774) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3408175) (lf 7969930279830390702118) (lf 9597722763)) (node (lf 3691405331) (lf 117660831105088) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407054918) (lf 900815587818078254) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104127590573) (lf 1107994368239648838) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925125) (lf 3408225) (lf 140753327554668) (lf 12147925125)) (node (lf 136901614297257) (lf 819747494782369820) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804250415303) (lf 9298059833138968330294) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936103172250566708) (lf 936823494652854280) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 8412526040113556504708) (lf 107214463729692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 1117010363385823260) (lf 1597507) (lf 1597507)) (node (lf 778327) (lf 1144050653250650208) (lf 778327) (lf 778327)) (node (lf 1693419988130267224) (lf 8781388847497343172622) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 1062950678135930916) (lf 9463472261)) (node (lf 130303739125901) (lf 1135002774548742190) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 9371756731943835041836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274569) (lf 108856349163547) (lf 7047274569) (lf 7047274569))) (node (node (lf 11610988683) (lf 3473723) (lf 129754720993328) (lf 11610988683)) (node (lf 11363716799950764785684) (lf 963880284506996808) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14027432137) (lf 9150548926545760272430) (lf 14027432137) (lf 14027432137)) (node (lf 8523735147) (lf 1130534362850115672) (lf 8523735147) (lf 8523735147))) (node (node (lf 5972860937) (lf 3285391) (lf 1153049061109858372) (lf 5972860937)) (node (lf 417835) (lf 94564442800156) (lf 417835) (lf 417835)) (node (lf 6510288983) (lf 918844280247222336) (lf 6510288983) (lf 6510288983)) (node (lf 16443547829) (lf 8560181037701221892104) (lf 16443547829) (lf 16443547829))) (node (node (lf 127005875314855) (lf 10939531292) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 9150359772062875484200) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 1130537656016338952) (lf 843843) (lf 843843)) (node (lf 141303956185305) (lf 1153030365788028942) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1543626759) (lf 3211535) (lf 8707800041680603316260) (lf 1543626759)) (node (lf 61026049810471) (lf 98966986031156) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 7896107278036934131756) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 138004548485228) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433743) (lf 3342661) (lf 972891874627551280) (lf 1433743)) (node (lf 9002857885867424759956) (lf 1135019269370642508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14161584277) (lf 900818886352961588) (lf 14161584277) (lf 14161584277)) (node (lf 7449944145) (lf 1130538762238869612) (lf 7449944145) (lf 7449944145))) (node (node (lf 1827007) (lf 3424633) (lf 9076861042636729712710) (lf 1827007)) (node (lf 4362575917) (lf 918833285130780700) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 138546787385408) (lf 1007709) (lf 1007709)) (node (lf 65427854778423) (lf 7305649320498383061004) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 57727112241161) (lf 900812295390167080) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 9297969753449839362088) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 140754333827084) (lf 1925283) (lf 1925283)) (node (lf 2056427) (lf 972858889278455828) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 548875) (lf 14093884496544902398014) (lf 7969930271034297679894) (lf 548875)) (node (lf 1044936279962468516) (lf 900827139401121836) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 918826689403387944) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 137998776008726) (lf 15906676933) (lf 15906676933))) (node (node (lf 4899282953) (lf 3211559) (lf 1062940778772693030) (lf 4899282953)) (node (lf 3288719405) (lf 1116999922186387510) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 7896017207143898185774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 140754334285892) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 3408215) (lf 1062957276547874884) (lf 12013707411)) (node (lf 135802102669463) (lf 139646433230915) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 1144013269855109172) (lf 65426781003847) (lf 65426781003847)) (node (lf 16309182643) (lf 9002749773083725561864) (lf 16309182643) (lf 16309182643))) (node (node (lf 125905692598437) (lf 109964249595939) (lf 1153051262549065832) (lf 125905692598437)) (node (lf 12819292335) (lf 139646432968732) (lf 12819292335) (lf 12819292335)) (node (lf 8389402717) (lf 1117004865827766348) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968232630) (lf 9076861010750892507148) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 7158066364012550996100) (lf 17249059064) (lf 891802890870849572) (lf 7158066364012550996100)) (node (lf 1417261) (lf 95668450885678) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 7895990184446622285868) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 1130522264866586662) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3309875) (lf 1153040263003439142) (lf 13624270987)) (node (lf 12148170899) (lf 13087014976) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407022094) (lf 1116988373153087534) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1135037413930598572) (lf 972891876976427088) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838659591) (lf 3514795) (lf 7674737355146901635140) (lf 5838659591)) (node (lf 1116994424628740264) (lf 963862685005709340) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 135804116164759) (lf 9150503894947532996662) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549875) (lf 882806691161735176) (lf 16980549875) (lf 16980549875))) (node (node (lf 56627600613383) (lf 4295254044) (lf 56627600613383) (lf 56627600613383)) (node (lf 680003) (lf 138546787385372) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 1130481580922486792) (lf 1827031) (lf 1827031)) (node (lf 141303956300009) (lf 747675606690611214) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 7969876235535350530084) (lf 10000375941)) (node (lf 130304812884109) (lf 1144021519413788718) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769480) (lf 819749696624312364) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121032777) (lf 138004279394352) (lf 8121032777) (lf 8121032777))) (node (node (lf 13758472325) (lf 3375425) (lf 17181376560) (lf 13758472325)) (node (lf 99517816152213) (lf 109964249792584) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 1135002771931267118) (lf 5839151123) (lf 5839151123)) (node (lf 8523735087) (lf 1130538760896692312) (lf 8523735087) (lf 8523735087))) (node (node (lf 153937533648904) (lf 3482023) (lf 7969930297422576746566) (lf 153937533648904)) (node (lf 1548467) (lf 810743593928343580) (lf 1548467) (lf 1548467)) (node (lf 6510288969) (lf 1135017065582231616) (lf 6510288969) (lf 6510288969)) (node (lf 66528440377431) (lf 8560226073697495678984) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 127005338427527) (lf 136347495456796) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758931077) (lf 6715398561528040243240) (lf 13758931077) (lf 13758931077)) (node (lf 106994141370981130044981282) (lf 1130484879725854732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445854497302812360920) (lf 1153049057485979662) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 1153035864822644772) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 1116999922052169780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 9150503889449974857772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129196200) (lf 17181925560) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1171597) (lf 3260743) (lf 1107999865461932080) (lf 1171597)) (node (lf 1499191) (lf 117660831187030) (lf 1499191) (lf 1499191)) (node (lf 14564237461) (lf 1116991671687970868) (lf 14564237461) (lf 14564237461)) (node (lf 7315726385) (lf 140754334629998) (lf 7315726385) (lf 7315726385))) (node (node (lf 303139) (lf 3219847) (lf 8560262142076933308496) (lf 303139)) (node (lf 4094074909) (lf 1135006070465789980) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 1144052852273938496) (lf 680011) (lf 680011)) (node (lf 140204444672243) (lf 101164465389580) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 57727649128457) (lf 918841537642201128) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 7896026211044618059816) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1130511268139532302) (lf 1876069) (lf 1876069)) (node (lf 14020088513050138345532) (lf 1107966880112836628) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204357) (lf 141304358953183) (lf 9076861016248450646038) (lf 1204357)) (node (lf 1400875) (lf 94568939520044) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 963862685677174824) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 1130534358420930582) (lf 15369543845) (lf 15369543845))) (node (node (lf 11342520453) (lf 3326247) (lf 140748628820006) (lf 11342520453)) (node (lf 35737416605737) (lf 1144021519950659638) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854107422429315212) (lf 9371756733043346669614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 1130522267014070342) (lf 7315497005) (lf 7315497005))) (node (node (lf 945853788350218387) (lf 3293529) (lf 1044943977549987910) (lf 945853788350218387)) (node (lf 7010591510958326464662) (lf 1144050653250650179) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 918834384642506806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306159669) (lf 7231871349203642138632) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 99517413499013) (lf 107213658325020) (lf 9076897092324469669996) (lf 99517413499013)) (node (lf 17114325167) (lf 1135017065582231580) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 9372081008709192351820) (lf 8389369885) (lf 8389369885)) (node (lf 2039929) (lf 738668407435853838) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 1071946878650023972) (lf 2483101701)) (node (lf 26941055082509) (lf 963865988708352046) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 9371729710346070769708) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1098969576798847014) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 3506485) (lf 1153051258119880742) (lf 42333143932939)) (node (lf 16308920467) (lf 138546787147840) (lf 16308920467) (lf 16308920467)) (node (lf 6510223437) (lf 900815589428756526) (lf 6510223437) (lf 6510223437)) (node (lf 1135037413527748780) (lf 1130534362313244752) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429642899) (lf 3260771) (lf 7969930296323065118788) (lf 14429642899)) (node (lf 499763) (lf 1144006672784883740) (lf 499763) (lf 499763)) (node (lf 8191327264458147414166) (lf 9150548930943806783542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 7305793433487435923464) (lf 16980582645) (lf 16980582645))) (node (node (lf 88859811120685952419553314) (lf 109955995164700) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 1144052852273938460) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 138001058430984) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775456441) (lf 1044913185855242254) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13221666949) (lf 3260681) (lf 7969885242734605287460) (lf 13221666949)) (node (lf 1062952877763674252) (lf 98960543318068) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 614411) (lf 900814488306450476) (lf 614411) (lf 614411)) (node (lf 108807751456828358694338600) (lf 138005084799024) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 3506497) (lf 1044942872669356080) (lf 1171471)) (node (lf 134702859493557) (lf 1144024267454660680) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728659) (lf 9372080992216517935150) (lf 1728659) (lf 1728659)) (node (lf 1144045712696983726) (lf 1130534363923857512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478164980977407000588) (lf 3228021) (lf 1153035867104346182) (lf 10478164980977407000588)) (node (lf 1564843) (lf 918829986595848220) (lf 1564843) (lf 1564843)) (node (lf 14564384969) (lf 1117004865827602496) (lf 14564384969) (lf 14564384969)) (node (lf 66528440279127) (lf 8707836055084459556872) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 8486322021408760414342) (lf 138551552344092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839069255) (lf 783718700582027304) (lf 5839069255) (lf 5839069255)) (node (lf 1876163) (lf 1130512367516958732) (lf 1876163) (lf 1876163)) (node (lf 9445854496202495295672) (lf 675621311187435540) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 9003056033251550101540) (lf 11208302727)) (node (lf 131403384971431) (lf 1144013269854871604) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 9150548925446248644652) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261412394) (lf 972885279906660420) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1712271) (lf 3457353) (lf 140751984590896) (lf 1712271)) (node (lf 65424633159703) (lf 1144031964036055126) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443285653) (lf 9150485879449511854132) (lf 16443285653) (lf 16443285653)) (node (lf 1657385143260479536) (lf 7674476113383164837896) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1351843) (lf 3441021) (lf 1153049061915164752) (lf 1351843)) (node (lf 8389107741) (lf 918834384642424860) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 9298122893429356281928) (lf 1810643) (lf 1810643)) (node (lf 140204444672215) (lf 1062950676525318156) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10920940892388331913224) (lf 1116985077504344104) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 48933703852103) (lf 963862685005905960) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 1130534357884059662) (lf 7047258149) (lf 7047258149)) (node (lf 141304224719037) (lf 9076861015148939018260) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204359) (lf 9445881521099733975230) (lf 828753601907441700) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1116987273641484332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 1116985074618466344) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 1130517866685792292) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3375405) (lf 1107986674543935526) (lf 1138699)) (node (lf 1466419) (lf 112161125400640) (lf 1466419) (lf 1466419)) (node (lf 5436399631) (lf 819750796135940142) (lf 5436399631) (lf 5436399631)) (node (lf 139104127639757) (lf 1071965571220619334) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946329093) (lf 3473755) (lf 140751448506448) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 1144052856904466556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 1135007169977516086) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306044981) (lf 1153012773199069192) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 6641602578041397330052) (lf 95668450738204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028284) (lf 1117004865827602460) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826911) (lf 9298276023513268551766) (lf 1826911) (lf 1826911)) (node (lf 66528306077785) (lf 7674584203072756809742) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 891813892295540772) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 107214061436974) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668971721) (lf 7896017206044386557996) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 12348424219) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217674757) (lf 3506487) (lf 108863999754288) (lf 42334217674757)) (node (lf 64324987412517) (lf 139646432993344) (lf 64324987412517) (lf 64324987412517)) (node (lf 794705) (lf 9150503890549486485550) (lf 794705) (lf 794705)) (node (lf 909415) (lf 1044953869060997208) (lf 909415) (lf 909415))) (node (node (lf 963870385950048390) (lf 3211625) (lf 9076734940747651481668) (lf 963870385950048390)) (node (lf 516147) (lf 94562295316508) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 1144014369366736950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 9076680864566774104072) (lf 16712114357) (lf 16712114357))) (node (node (lf 100617059377319) (lf 117658683621404) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 7379472340983537303592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 1130522262853320712) (lf 843877) (lf 843877)) (node (lf 141303956283577) (lf 7674728318260832927758) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 9076689887159191650340) (lf 1006706695)) (node (lf 26941189316623) (lf 918841538447507508) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 1116987273641459756) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 138001998348358) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171595) (lf 3195205) (lf 972886377069330480) (lf 1171595)) (node (lf 103915996881045) (lf 112161125564492) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564352197) (lf 819754094670823476) (lf 14564352197) (lf 14564352197)) (node (lf 1144045712696983726) (lf 1130534364192292972) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1564823) (lf 3252619) (lf 8707908146763358076998) (lf 1564823)) (node (lf 2056363) (lf 1135002771930857500) (lf 2056363) (lf 2056363)) (node (lf 136354006221000) (lf 1117010363385823296) (lf 136354006221000) (lf 136354006221000)) (node (lf 69826975260727) (lf 9076861008551869251592) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 22542605918217) (lf 774711505823563816) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 810740296198815784) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1130533258238197772) (lf 1892547) (lf 1892547)) (node (lf 1007723) (lf 7674584206371291693076) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 1153055656032239652) (lf 13355835527)) (node (lf 855780147877691534) (lf 900827140072210486) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510062301381) (lf 1135001672419639340) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 1130533261996294212) (lf 16040943819) (lf 16040943819))) (node (node (lf 1712265) (lf 3359055) (lf 140753326932016) (lf 1712265)) (node (lf 11437512780695877238806) (lf 136347495694403) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098997070428668052) (lf 9298077846437966217268) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1990771) (lf 7674485120582419595272) (lf 1990771) (lf 1990771))) (node (node (lf 1351717) (lf 3359103) (lf 1153052360450097232) (lf 1351717)) (node (lf 138551150149804) (lf 1135007169977434140) (lf 138551150149804) (lf 138551150149804)) (node (lf 1827019) (lf 1144024264971386952) (lf 1827019) (lf 1827019)) (node (lf 136905775308983) (lf 7674737324360576057356) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 101716168335497) (lf 783720896249823267) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964745) (lf 1144006672785080360) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 137998641790996) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513900345131228) (lf 7674584207470803320854) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 90117) (lf 2089087) (lf 1071939182068629526) (lf 90117)) (node (lf 128104447385737) (lf 94562295316515) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 9298059825442386935848) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1130531059751780372) (lf 15638241477) (lf 15638241477))) (node (node (lf 1122313) (lf 3309861) (lf 936839987327270950) (lf 1122313)) (node (lf 8781505959233624260750) (lf 107214598307894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 810743594733699118) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742765) (lf 1130538759554515012) (lf 7315742765) (lf 7315742765))) (node (node (lf 5570207763) (lf 3277139) (lf 936856486981271620) (lf 5570207763)) (node (lf 135802505339063) (lf 138551552344160) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254343) (lf 9371909858729212428340) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 828752500516749320) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274414894044026257412) (lf 3506559) (lf 1153052360986968152) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 6442975260) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967398977738) (lf 9150548943038434689100) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204310192311) (lf 8707800028486463782924) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597579) (lf 141304291885304) (lf 9076545771971115532324) (lf 1597579)) (node (lf 15772016811) (lf 1144021519279570988) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 6715398563727063498796) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 1130511269750145062) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3457327) (lf 8560226090190170095654) (lf 11476770955)) (node (lf 7717969971) (lf 6442975267) (lf 7717969971) (lf 7717969971)) (node (lf 12322848423588385046542) (lf 918829986595995694) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 130307497500845) (lf 1130538759688732742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 98966046916740) (lf 3440993) (lf 140753461772398) (lf 98966046916740)) (node (lf 136901614280873) (lf 92363272028188) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441649815) (lf 9371846809433940754486) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028083) (lf 972852292208689160) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368103) (lf 100066497314844) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1135024762163740700) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 1144052852273938528) (lf 8523604055) (lf 8523604055)) (node (lf 141303956300021) (lf 9002749776382260445198) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 140749837729828) (lf 10000343173)) (node (lf 103915460010125) (lf 1135014320159031342) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 819749694476828716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500754985) (lf 138001997414448) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13758472331) (lf 3506491) (lf 130854232637488) (lf 13758472331)) (node (lf 101716973740197) (lf 109957605818403) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027423944) (lf 9298122879135705120814) (lf 14027423944) (lf 14027423944)) (node (lf 7449960495) (lf 1098997064589541464) (lf 7449960495) (lf 7449960495))) (node (node (lf 153933104447496) (lf 3375473) (lf 9076861041537218084932) (lf 153933104447496)) (node (lf 1007667) (lf 1116987273641295900) (lf 1007667) (lf 1007667)) (node (lf 66526426882121) (lf 963880277192015936) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298276040563618513076) (lf 8707754990291166740488) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127004935774343) (lf 6442999836) (lf 127004935774343) (lf 127004935774343)) (node (lf 112713432342661) (lf 9297933724652820332584) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 1130538755527983112) (lf 876611) (lf 876611)) (node (lf 141303956185273) (lf 7969930266636251168782) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 8781587017975575740452) (lf 2617368583)) (node (lf 34637770711055) (lf 98962489499700) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 900814489917128748) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425576) (lf 138004682702958) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222795) (lf 3162439) (lf 1044949469739221040) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 1144026463994478659) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482329) (lf 918833285130879028) (lf 16443482329) (lf 16443482329)) (node (lf 7449944113) (lf 140754334613612) (lf 7449944113) (lf 7449944113))) (node (node (lf 14966513807) (lf 3449251) (lf 1153051260267364422) (lf 14966513807)) (node (lf 4362575901) (lf 963869282075574300) (lf 4362575901) (lf 4362575901)) (node (lf 761883) (lf 139646433230912) (lf 761883) (lf 761883)) (node (lf 113039213253971786519593046) (lf 7674584201973245181964) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 26940786647049) (lf 900827139132686376) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 9371756729744811786280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1130494775464869902) (lf 1990851) (lf 1990851)) (node (lf 2072701) (lf 1044916484390125588) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544365527102) (lf 8781587010278994346006) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 918841537910636588) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852041) (lf 9150503887250951602216) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 138001058545686) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152082650513412) (lf 3227943) (lf 1071947978161651750) (lf 9740205152082650513412)) (node (lf 35737416622121) (lf 1135007169977540662) (lf 35737416622121) (lf 35737416622121)) (node (lf 8117504253868195217548) (lf 810743596881182766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 936857582399258694) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 3424599) (lf 140750643200068) (lf 14161191059)) (node (lf 100617327796375) (lf 139651063988320) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 9372062981116543303732) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 1153011673687425032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517145063557) (lf 112163272884259) (lf 1153052362060709992) (lf 99517145063557)) (node (lf 1564855) (lf 963880277192015900) (lf 1564855) (lf 1564855)) (node (lf 6510321693) (lf 1135019264605683788) (lf 6510321693) (lf 6510321693)) (node (lf 9150697582724241866934) (lf 1153051256375050252) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1089541) (lf 17249042680) (lf 936838887815643172) (lf 1089541)) (node (lf 26941055131685) (lf 107214061174830) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 783720899605282860) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1130531060959739942) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820592747806859) (lf 3375413) (lf 9003056034351061729318) (lf 909820592747806859)) (node (lf 16308936883) (lf 136350381572160) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879004368910) (lf 1135002771931004974) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1067481769849749676) (lf 1130522267685158992) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838921751) (lf 3539297) (lf 7969885260326791331908) (lf 5838921751)) (node (lf 136351858475176) (lf 92365419511836) (lf 136351858475176) (lf 136351858475176)) (node (lf 122609976533143) (lf 9298077847537477845046) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576181) (lf 891813890416492552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30239724199943) (lf 10939269148) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 139646433230876) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 1130485978969063432) (lf 2089183) (lf 2089183)) (node (lf 141303956299993) (lf 8560036925811680657422) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 9076680879959936892964) (lf 11074117765)) (node (lf 846771849111306380) (lf 819754099167117364) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 9150404810258172526636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032745) (lf 138004547862576) (lf 8121032745) (lf 8121032745))) (node (node (lf 13758734477) (lf 3408193) (lf 891820483057057840) (lf 13758734477)) (node (lf 134702322573477) (lf 1117002669690388552) (lf 134702322573477) (lf 134702322573477)) (node (lf 12470512451469747699730) (lf 1144009971320225838) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140203773485231) (lf 140751984877656) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 153937533632520) (lf 3506545) (lf 8560226107782356140102) (lf 153937533632520)) (node (lf 1548459) (lf 819750793317302300) (lf 1548459) (lf 1548459)) (node (lf 8120967257) (lf 1144024264971190336) (lf 8120967257) (lf 8120967257)) (node (lf 66528440377399) (lf 8781587002582412951560) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 6715398561535624495238) (lf 136352529055772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840311429) (lf 783718698434543656) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 1130494775330652172) (lf 1892581) (lf 1892581)) (node (lf 9445854497302812360888) (lf 9076861011850404134926) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 8560262117887677497380) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 1135006073083625524) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947084) (lf 9298077842039919706156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020815994978472) (lf 891820486613844036) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14026924173) (lf 3293511) (lf 140751447654448) (lf 14026924173)) (node (lf 30239992635415) (lf 1117010363385823299) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443449493) (lf 1135006070465888308) (lf 16443449493) (lf 16443449493)) (node (lf 7315529777) (lf 140754334679156) (lf 7315529777) (lf 7315529777))) (node (node (lf 319523) (lf 3375485) (lf 8707836094666878156880) (lf 319523)) (node (lf 8389107765) (lf 1144013269854748700) (lf 8389107765) (lf 8389107765)) (node (lf 1007699) (lf 918844281589432392) (lf 1007699) (lf 1007699)) (node (lf 136905775538391) (lf 891789696731316236) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10920688686960707141640) (lf 963862690173468712) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 48933166964805) (lf 9297978760649094119464) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 1130512367651176462) (lf 7315726437) (lf 7315726437)) (node (lf 114852565098911132447113276) (lf 140747420860436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 141304358887647) (lf 1153051257046138902) (lf 1335429)) (node (lf 3154485291) (lf 94564442988588) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 9150548923247225389096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 140754333909014) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490004101) (lf 3424553) (lf 936849888703545382) (lf 13490004101)) (node (lf 3288703017) (lf 109955995164736) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 819750793988456494) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429645) (lf 1044943973456347206) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1220629) (lf 3359067) (lf 140750777417798) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1144050657881211000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 963870381587300406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 7969741112153366380552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229502117) (lf 94568939094044) (lf 1153056760375722092) (lf 125906229502117)) (node (lf 2089151) (lf 1144024264971190300) (lf 2089151) (lf 2089151)) (node (lf 1810637) (lf 1117010363385905238) (lf 1810637) (lf 1810637)) (node (lf 66528440393833) (lf 828752500919402510) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 1098968476816900132) (lf 4630585349)) (node (lf 59926672416805) (lf 95663954444323) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906181) (lf 6715425585324827770924) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 1130537658029604902) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217674763) (lf 3359031) (lf 1153052357631524902) (lf 42334217674763)) (node (lf 8929043885775664726162) (lf 138551552344128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 663629) (lf 9150485876150976970798) (lf 663629) (lf 663629)) (node (lf 1957999) (lf 1130537660848177232) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 3309923) (lf 8560226106682844512324) (lf 12282159239)) (node (lf 499755) (lf 783720896249823260) (lf 499755) (lf 499755)) (node (lf 9076798002144061571222) (lf 9371909859828724056118) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028021) (lf 7674728314962298044424) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811084653856798556166) (lf 109964249595932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 6420241649148895789096) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 1130511267736879112) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775325369) (lf 1062927584633159694) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 13221798021) (lf 3293449) (lf 8560181053094384680996) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 900818892459933748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 918828887084367916) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 138005219033136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3154239499) (lf 3522881) (lf 1071964470836232240) (lf 3154239499)) (node (lf 101716973625493) (lf 1144024269602144328) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 819754092523339828) (lf 16309215443) (lf 16309215443)) (node (lf 131407344877742) (lf 1130537662458789992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10478164998020038606868) (lf 3277173) (lf 8560262136579375169606) (lf 10478164998020038606868)) (node (lf 2056383) (lf 963865983540641820) (lf 2056383) (lf 2056383)) (node (lf 16711885015) (lf 1135019264605519936) (lf 16711885015) (lf 16711885015)) (node (lf 66528440279095) (lf 1153040260990173192) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 8486322024707295297670) (lf 139648916504604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912925767) (lf 9150368779262130241576) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 1130517865075179532) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 828744804740546580) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 1153049058962374692) (lf 13355786375)) (node (lf 131403384971407) (lf 1144021519816441908) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 9298122878036193493036) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1130522266879852612) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155209) (lf 3391821) (lf 1099005860212703280) (lf 1155209)) (node (lf 11437260579116744491030) (lf 1144031961552699459) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098999269854691524) (lf 7896125296833490157620) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1657385143260282928) (lf 8559919828922833928200) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1368227) (lf 3473789) (lf 8781713142954398154832) (lf 1368227)) (node (lf 12685058221) (lf 963870381587218460) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 9371909869724328706120) (lf 1810635) (lf 1810635)) (node (lf 140204444672183) (lf 140749837533196) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 101716168335525) (lf 1134999476013858856) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 92365419708456) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 140754333843470) (lf 7852630117) (lf 7852630117)) (node (lf 141304224653533) (lf 1153051256911921172) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1335431) (lf 9445881521099197104318) (lf 7305658340891777351716) (lf 1335431)) (node (lf 11745468587) (lf 1135001675037114412) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 1134999473396383784) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 1130531060825522212) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3391789) (lf 140749837746214) (lf 1006739467)) (node (lf 3691421747) (lf 112163272884288) (lf 3691421747) (lf 3691421747)) (node (lf 7449747471) (lf 9150404811357684154414) (lf 7449747471) (lf 7449747471)) (node (lf 139104127639725) (lf 1130534361642156102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3557007381) (lf 3490139) (lf 1044953873154637912) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 774711497837576220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 1144014369366474806) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936103172250681396) (lf 101164196954120) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 8412526040113757855906) (lf 95662008287260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702576) (lf 1135019264605519900) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338135) (lf 9372062999808240975958) (lf 6510338135) (lf 6510338135)) (node (lf 1693419988264583256) (lf 7969732108252646506510) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 936849888569327652) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 1116988376039227438) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311039013001) (lf 810742497369554988) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 12349038640) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 3359035) (lf 114361557975088) (lf 42334217805837)) (node (lf 64324987297813) (lf 139651063988288) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 9298077843139431333934) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040495) (lf 1130531064315183192) (lf 1040495) (lf 1040495))) (node (node (lf 1543675913) (lf 3309929) (lf 1153035866970128452) (lf 1543675913)) (node (lf 516139) (lf 900814488306286620) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 9298276005921082507318) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 1153029265873731592) (lf 16980549861) (lf 16980549861))) (node (node (lf 96218610196615) (lf 117653516083228) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940559313576148996) (lf 7527046293573482151976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942181) (lf 1130531058946473992) (lf 942181) (lf 942181)) (node (lf 136905641238745) (lf 8560172033800502018062) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 1153030367264423972) (lf 1543577607)) (node (lf 61026184060967) (lf 963869287243235380) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921869) (lf 1135001672419377196) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899561) (lf 138002669437008) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745222795) (lf 3227973) (lf 1044943972181000240) (lf 11745222795)) (node (lf 134702322458773) (lf 112156629106755) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443449555) (lf 9150404814656219037748) (lf 16443449555) (lf 16443449555)) (node (lf 7449976937) (lf 1130537662727225452) (lf 7449976937) (lf 7449976937))) (node (node (lf 1826967) (lf 3277175) (lf 8781695123058330501190) (lf 1826967)) (node (lf 1126004373065187498) (lf 1144009971319816220) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778333) (lf 1135024762163740736) (lf 778333) (lf 778333)) (node (lf 65428660084791) (lf 1153051256106614792) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 57727112241189) (lf 783718705078321192) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 7527082322370501181480) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892515) (lf 1130534357749841932) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 747678905225494548) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 1153056755543883812) (lf 11208417415)) (node (lf 1071961176664260774) (lf 963877534855512118) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323589) (lf 1144008871808598060) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 1130534361507938372) (lf 16040943787) (lf 16040943787))) (node (node (lf 114358739894408) (lf 3457359) (lf 140753461166128) (lf 114358739894408)) (node (lf 11437512784544503480342) (lf 136352529055840) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098999269451923604) (lf 9371864822732938641460) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986913395) (lf 8559928836122088685576) (lf 7986913395) (lf 7986913395))) (node (node (lf 29140078370853) (lf 3383707) (lf 1153056758496673872) (lf 29140078370853)) (node (lf 1564735) (lf 1144014369366392860) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 9298276015816687157320) (lf 2056415) (lf 2056415)) (node (lf 140204310421719) (lf 8560181039900245147660) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 128105521160359) (lf 783720904101576748) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 7527172394363048755240) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 138001058529300) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345131196) (lf 1153011674626949142) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 548869) (lf 14093884496544902529118) (lf 140747555078166) (lf 548869)) (node (lf 128105521160329) (lf 94568939257900) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 9371846801737359360040) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 1130534358286712852) (lf 15638241445) (lf 15638241445))) (node (node (lf 2751537159) (lf 3326245) (lf 972868784883105830) (lf 2751537159)) (node (lf 26941189365801) (lf 1116992774085738550) (lf 26941189365801) (lf 26941189365801)) (node (lf 121509793800333) (lf 7379508373079091216430) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478797) (lf 140750642249755) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 82814444134824463330082835) (lf 3293523) (lf 972885284000301124) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 139646433230883) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1116991671688233012) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 7674584199774221926408) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517413531813) (lf 3539327) (lf 1153056759033544792) (lf 99517413531813)) (node (lf 8523341879) (lf 136347495432220) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 9298122895628379537484) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968363734) (lf 1153040261258608652) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1335443) (lf 141304291885304) (lf 1153012775078117412) (lf 1335443)) (node (lf 15771984011) (lf 810743601377476654) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 783720897457799212) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 1130512369261789222) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3506479) (lf 8560262118987189125158) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 10939531328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322920481182422974478) (lf 963865983540789294) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104127393965) (lf 140750776918086) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 3473761) (lf 140753864425588) (lf 1237015)) (node (lf 101717040857256) (lf 900812289282998300) (lf 101717040857256) (lf 101717040857256)) (node (lf 135804250415255) (lf 7896125297933001785398) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114419) (lf 1044909887320358920) (lf 16712114419) (lf 16712114419))) (node (node (lf 30239724216359) (lf 100060054863900) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 1144031961552699420) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 9372081032898448162936) (lf 1040479) (lf 1040479)) (node (lf 136905775554793) (lf 9076536752677232869390) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 7305793448880598712356) (lf 11074084997)) (node (lf 130304812884133) (lf 1144009971319816227) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 7527091331768779194412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121032805) (lf 138002668585008) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552835723) (lf 3522875) (lf 134152767569968) (lf 112711552835723)) (node (lf 101716973740181) (lf 109962102308936) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 9371909855430677545006) (lf 1728595) (lf 1728595)) (node (lf 8523735143) (lf 1130537661385048152) (lf 8523735143) (lf 8523735143))) (node (node (lf 1261056275651919880) (lf 3408241) (lf 1153051260133146692) (lf 1261056275651919880)) (node (lf 94905178124558540946620442) (lf 1135001672419213340) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401673) (lf 109957605818432) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 1153030365385375752) (lf 2023543) (lf 2023543))) (node (node (lf 100617059360903) (lf 13087014940) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495621) (lf 9371720700947792756776) (lf 13490495621) (lf 13490495621)) (node (lf 942147) (lf 140754333794312) (lf 942147) (lf 942147)) (node (lf 141303956054201) (lf 1153035863346249742) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 4764852231) (lf 3424531) (lf 9002947946860493013028) (lf 4764852231)) (node (lf 61026049777679) (lf 107214464090164) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 7896125292435443646508) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 138005085356148) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745222791) (lf 3211591) (lf 1062963868517138480) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 1144026468625399884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832836757) (lf 963869282075672628) (lf 14832836757) (lf 14832836757)) (node (lf 7449747505) (lf 1130537662861443182) (lf 7449747505) (lf 7449747505))) (node (node (lf 122058542596238) (lf 3539321) (lf 1153052359779008582) (lf 122058542596238)) (node (lf 8389140541) (lf 98962489376796) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 1135043453861691456) (lf 778315) (lf 778315)) (node (lf 113038991888536552793096246) (lf 747674507178983436) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 57727649128485) (lf 918826688060915747) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 819747495453573160) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 137998239137806) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347516) (lf 1071938082557001748) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 8781623039076013375510) (lf 1106053)) (node (lf 1044936279962468488) (lf 963864889196724268) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 9298077839840896450600) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 1130511268676403222) (lf 16443547845) (lf 16443547845))) (node (node (lf 11342520455) (lf 3260711) (lf 1098969576328527910) (lf 11342520455)) (node (lf 3288719401) (lf 1135014320695902262) (lf 3288719401) (lf 3288719401)) (node (lf 8707800064226900869260) (lf 9150395804158429397038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 1130517868967493702) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 3490135) (lf 936857586492899398) (lf 12013723795)) (node (lf 135801968418967) (lf 1135043456478969976) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 9372080995515052818484) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 747672308155727880) (lf 2007157) (lf 2007157))) (node (node (lf 125906229469349) (lf 136350381572163) (lf 9076870070726705397868) (lf 125906229469349)) (node (lf 17114325175) (lf 109957605818396) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 1144026463994642508) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957162926262) (lf 6051207674188580175886) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 872488965) (lf 3162371) (lf 972867685371478052) (lf 872488965)) (node (lf 24741897609229) (lf 918829992434565166) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 9150368781461153497132) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3391797) (lf 1153049059096592422) (lf 1155085)) (node (lf 12282388627) (lf 136347495456832) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1144009971319963694) (lf 1712209) (lf 1712209)) (node (lf 1135037413930401964) (lf 1130531063778312272) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47832446984211) (lf 3162467) (lf 8560181070686570725444) (lf 47832446984211)) (node (lf 136351858458792) (lf 1116985074618007580) (lf 136351858458792) (lf 136351858458792)) (node (lf 135804116066455) (lf 9371864823832450269238) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662517) (lf 1044936277747367944) (lf 16443662517) (lf 16443662517))) (node (node (lf 56628540203047) (lf 4496818204) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 1135043453861691420) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1130494775062216712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956299961) (lf 1153012773601722382) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 1153029267752779812) (lf 13221601413)) (node (lf 1062952877763674276) (lf 98960341893155) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 9297978762848117375020) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 130850138996784) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552835717) (lf 3440961) (lf 936856480001851440) (lf 112711552835717)) (node (lf 103916265447589) (lf 1117002671837872200) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761491) (lf 9298276001523035996206) (lf 1761491) (lf 1761491)) (node (lf 140203773452463) (lf 140754334449752) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 237595) (lf 3178869) (lf 8707800060372300988486) (lf 237595)) (node (lf 2056381) (lf 95661806960668) (lf 2056381) (lf 2056381)) (node (lf 8120901705) (lf 963882476215304256) (lf 8120901705) (lf 8120901705)) (node (lf 69827109511255) (lf 1153035862943596552) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8486322024707362447522) (lf 138549404860444) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 7379481348182792060968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 137998104920076) (lf 1925349) (lf 1925349)) (node (lf 9445854497302812229816) (lf 1153051256509267982) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 1153040262869221412) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 1135014320561684532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 9371864818334892130348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 1130512371275055172) (lf 1925227) (lf 1925227))) (node (node (lf 1171593) (lf 3342663) (lf 1044953867785797680) (lf 1171593)) (node (lf 65424633258023) (lf 1117010368419266646) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482309) (lf 1144013269854847028) (lf 16443482309) (lf 16443482309)) (node (lf 7047094321) (lf 140754334695542) (lf 7047094321) (lf 7047094321))) (node (node (lf 352291) (lf 3391869) (lf 9002983999846767853648) (lf 352291)) (node (lf 4094009373) (lf 100059853537308) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 963880277863219272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775538359) (lf 936825693676109836) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10920940888539839889416) (lf 92369916264488) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729259987013) (lf 900812289283194920) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 1130517865209397262) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719085) (lf 140749837598740) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597573) (lf 9445881521099734106334) (lf 9076870023447705403414) (lf 1597573)) (node (lf 3154468875) (lf 107213927219244) (lf 3154468875) (lf 3154468875)) (node (lf 99135754527527676485877768) (lf 9298122875837170237480) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455))) (node (node (lf 13490266249) (lf 3457321) (lf 972878685722574886) (lf 13490266249)) (node (lf 4362477613) (lf 109964249595968) (lf 4362477613) (lf 4362477613)) (node (lf 5436432399) (lf 7527091332868290822190) (lf 5436432399) (lf 5436432399)) (node (lf 68726792429613) (lf 1130531063107223622) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1946329107) (lf 3391835) (lf 972891881070067792) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 1144052854756982908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 100062001102902) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867109) (lf 8560036922513145774088) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 125905692565637) (lf 94562496643100) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702576) (lf 963882476215304220) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2072797) (lf 1135024762163822678) (lf 2072797) (lf 2072797)) (node (lf 66528440393817) (lf 7231862345302922264590) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 1107975676205858852) (lf 1409392645)) (node (lf 59926672416781) (lf 95668451147822) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502109321) (lf 810742495222071340) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 1130538757541249062) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888517) (lf 3408183) (lf 1153055656166457382) (lf 24740957888517)) (node (lf 1482805) (lf 139646432968739) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 9371846805035894243374) (lf 6510223433) (lf 6510223433)) (node (lf 909419) (lf 1130538760359821392) (lf 909419) (lf 909419))) (node (node (lf 14429642887) (lf 3342691) (lf 8707800059272789360708) (lf 14429642887)) (node (lf 499739) (lf 810742494416699420) (lf 499739) (lf 499739)) (node (lf 9076770979996205891734) (lf 1116992771199860790) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 7969876220142187741192) (lf 16712114405) (lf 16712114405))) (node (node (lf 88859811120682653817520134) (lf 112155286855708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512800755778) (lf 6641602578033813061672) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1585320401457315920) (lf 1130512367248523272) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956283625) (lf 140747018207246) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 7231862348606289805445) (lf 3326217) (lf 8707755005684329529380) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 900827139937992756) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 963864884029161516) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 17181925424) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3154239495) (lf 3547567) (lf 140750642249776) (lf 3154239495)) (node (lf 134702591025317) (lf 963882483530252364) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 7527091336166825705524) (lf 14430134419) (lf 14430134419)) (node (lf 139654017663150) (lf 1130538761970434152) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10478164998020038606860) (lf 3309941) (lf 8707836089169320017990) (lf 10478164998020038606860)) (node (lf 1466539) (lf 95663954444316) (lf 1466539) (lf 1466539)) (node (lf 136903762043081) (lf 1144026463994478656) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440148023) (lf 9003056017858387312648) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1384489) (lf 139646432993308) (lf 1384489) (lf 1384489)) (node (lf 5839052807) (lf 9297942731852075089960) (lf 5839052807) (lf 5839052807)) (node (lf 1925351) (lf 1130522263121756172) (lf 1925351) (lf 1925351)) (node (lf 1040507) (lf 738671705970737172) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 9076861023945032040484) (lf 10134610055)) (node (lf 131404458746023) (lf 100066497396790) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 9371909854331165917228) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1044942873944719428) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026907785) (lf 3457357) (lf 140753058463792) (lf 14026907785)) (node (lf 11437512784544503578662) (lf 1144031966183538774) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990910679371776148) (lf 918833286473154612) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1657385142991847472) (lf 6124958618387998687240) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1400995) (lf 3506557) (lf 9076861048134287851600) (lf 1400995)) (node (lf 16980091061) (lf 100062001020956) (lf 16980091061) (lf 16980091061)) (node (lf 2056413) (lf 1117002666804510792) (lf 2056413) (lf 2056413)) (node (lf 136905775440087) (lf 7674728317161321299980) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 92919941079177) (lf 1135014319756378152) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 1116985074618204200) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 1130494775867523092) (lf 7315693637) (lf 7315693637)) (node (lf 141304224653501) (lf 1153056754470141972) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1597575) (lf 9408965512754617893054) (lf 7674593222366639472676) (lf 1597575)) (node (lf 11611234443) (lf 1135014320024813612) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 1144006672785342504) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 140754334023716) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3457325) (lf 1153029267886997542) (lf 5033271307)) (node (lf 3557187603) (lf 117658683621440) (lf 3557187603) (lf 3557187603)) (node (lf 6375923727) (lf 9297978763947629002798) (lf 6375923727) (lf 6375923727)) (node (lf 130307900154029) (lf 1098987168984891462) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3556941829) (lf 3318163) (lf 140751985377368) (lf 3556941829)) (node (lf 101717107974313) (lf 783718697226534940) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881991) (lf 7896107283534492270646) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724918087124272316468) (lf 882780298319101960) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 8412490009117514285188) (lf 107214061027356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028272) (lf 1144026463994478620) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 9372081014206750490710) (lf 794719) (lf 794719)) (node (lf 13872496543863466164312) (lf 8560027918612425900046) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 972878685588357156) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 1116988373153112110) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 9150395803058917769260) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 16845832240) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474035109892) (lf 3391803) (lf 118759604551728) (lf 9887797112474035109892)) (node (lf 11363464594523139899412) (lf 918844288233209928) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510223437) (lf 9371864819434403758126) (lf 6510223437) (lf 6510223437)) (node (lf 8523735087) (lf 1130533263338471512) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972877333) (lf 3342697) (lf 8560262135479863541828) (lf 5972877333)) (node (lf 516123) (lf 918828887084204060) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 9372062982216054931510) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461493) (lf 7674737322161552801800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 127005338443943) (lf 117660831105052) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940561512599404548) (lf 7895981175048344272936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 827459) (lf 1130533257969762312) (lf 827459) (lf 827459)) (node (lf 136905641238713) (lf 1153029266276384782) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 7969930278730879074340) (lf 2617319431)) (node (lf 61026184060943) (lf 963877534721294388) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710733) (lf 1144008871808335916) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 138003206307928) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171591) (lf 3260741) (lf 1062958370958917680) (lf 1171591)) (node (lf 6936804533563976614036) (lf 112163273048140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564352149) (lf 9297978767246163886132) (lf 14564352149) (lf 14564352149)) (node (lf 7449976913) (lf 1108015258624950299) (lf 7449976913) (lf 7449976913))) (node (node (lf 1564815) (lf 3309943) (lf 9076843028238220197958) (lf 1564815)) (node (lf 1548349) (lf 819754091852234780) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 1144031961552699456) (lf 761939) (lf 761939)) (node (lf 69826975162455) (lf 1153052355618258952) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 26940786663433) (lf 810740302842593320) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575462789314) (lf 7896017203845363302440) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 1130537656284774412) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 101165002260500) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 101166210220070) (lf 13355901063)) (node (lf 1071952929991475342) (lf 100062001020963) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724033677) (lf 9372062976718496792620) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 1098986069473263684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3490127) (lf 140753863868464) (lf 1204243)) (node (lf 101717107957927) (lf 138546787385379) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854576788) (lf 963869282746941492) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852679251) (lf 666607514862911496) (lf 7852679251) (lf 7852679251))) (node (node (lf 88253503491431971867082756) (lf 3408255) (lf 1153049062452035672) (lf 88253503491431971867082756)) (node (lf 4362592311) (lf 109955995140124) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 9372062992111659581512) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 1153030365653811212) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 128104447402121) (lf 810742501865848876) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852101) (lf 7896107275837910876200) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 1130511268542185492) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345000124) (lf 747680004737122326) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 548871) (lf 14093884496544902529086) (lf 140749837615126) (lf 548871)) (node (lf 828755251310133384) (lf 107213926957100) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 7896125290236420390952) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 140754333892628) (lf 16443613413) (lf 16443613413))) (node (node (lf 4899020805) (lf 3162407) (lf 1044926379994775590) (lf 4899020805)) (node (lf 35737416622125) (lf 1116992771199623222) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 7527082325669036064814) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478765) (lf 140750642700356) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 3359063) (lf 1044942878038360132) (lf 10134659219)) (node (lf 135802102669479) (lf 139648916504672) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1135006070466150452) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 7969732104954111623176) (lf 16577880243) (lf 16577880243))) (node (node (lf 95119098552453) (lf 10939293760) (lf 9076861061328427384936) (lf 95119098552453)) (node (lf 8523341871) (lf 138546787123228) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 9371909871923351961676) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363702) (lf 1153049057351761932) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1597587) (lf 17249059068) (lf 101166076002340) (lf 1597587)) (node (lf 8633859947400709554314) (lf 819750800632234030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 7527055302971760164908) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 1130517866820010022) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3522863) (lf 8781623047872106397734) (lf 11476787339)) (node (lf 12282405043) (lf 6442999872) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407054862) (lf 95663954591790) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1135037413930598604) (lf 140754334302278) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5838659603) (lf 3490145) (lf 140753998643318) (lf 5838659603)) (node (lf 136351858475188) (lf 918826688060915740) (lf 136351858475188) (lf 136351858475188)) (node (lf 118211661586583) (lf 918834385984782390) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 140746615554056) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 56628003282983) (lf 107214597963804) (lf 56628003282983) (lf 56628003282983)) (node (lf 614467) (lf 136347495694364) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 1130480481410842632) (lf 17114587351) (lf 17114587351)) (node (lf 136905775554745) (lf 1153011674090078222) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7674728330355460833316) (lf 13221568645)) (node (lf 130303739076749) (lf 1144009973803499566) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 7896026213243641315372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258153) (lf 138003205521456) (lf 7047258153) (lf 7047258153))) (node (node (lf 11610988677) (lf 3350935) (lf 135252279214128) (lf 11610988677)) (node (lf 134702591025331) (lf 109957605818435) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718232147) (lf 1116988373153349678) (lf 7718232147) (lf 7718232147)) (node (lf 7449927727) (lf 1108004263844298840) (lf 7449927727) (lf 7449927727))) (node (node (lf 153937533648916) (lf 3457393) (lf 1153052359644790852) (lf 153937533648916)) (node (lf 1564861) (lf 1144008871808172060) (lf 1564861) (lf 1564861)) (node (lf 8120901719) (lf 1117002666804314176) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511283) (lf 7969930263337716285448) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 127005875364007) (lf 136350381572124) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369609413) (lf 6641611585233067819048) (lf 15369609413) (lf 15369609413)) (node (lf 548899) (lf 1130481581190922252) (lf 548899) (lf 548899)) (node (lf 136904835801273) (lf 1153040261392826382) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2617434119) (lf 3375385) (lf 9076734923155465437220) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 1116991674574110772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 918828888426643500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 138005219573878) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722761) (lf 3227975) (lf 1098992666072973360) (lf 9597722761)) (node (lf 9002857885867424645268) (lf 117654187327555) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449541) (lf 98962489475124) (lf 16443449541) (lf 16443449541)) (node (lf 7315726417) (lf 1130538762373087342) (lf 7315726417) (lf 7315726417))) (node (node (lf 1335331) (lf 3187075) (lf 1153055658313941062) (lf 1335331)) (node (lf 4094074925) (lf 1116991671687872540) (lf 4094074925) (lf 4094074925)) (node (lf 778267) (lf 1144050653250650176) (lf 778267) (lf 778267)) (node (lf 113039213249465437307715638) (lf 8560036924712169029644) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 57727112224777) (lf 918826693899681832) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 7379517376979811090472) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 138001058480142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675216444) (lf 1098959680723877908) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138821) (lf 141304358953199) (lf 1153040261929697302) (lf 1138821)) (node (lf 1044936279962452104) (lf 94564442800163) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745161) (lf 9371864816135868874792) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 1130531059885998102) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004103) (lf 3309863) (lf 1107976775717486630) (lf 13490004103)) (node (lf 4362477615) (lf 1144014371850010678) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 9297969756748374245422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 972886379418288198) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 3539287) (lf 972886383511928902) (lf 14161207443)) (node (lf 135801968320663) (lf 1135043458626453624) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 900819985864589366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867123) (lf 828753600028393480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 125905424130181) (lf 92369915805724) (lf 1153052362329145452) (lf 125905424130181)) (node (lf 1564847) (lf 1117002666804314140) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 9298276018015710412876) (lf 6241755165) (lf 6241755165)) (node (lf 9372058511608756486326) (lf 6125057700878335901710) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1044925280483147812) (lf 1409359877)) (node (lf 33538393350181) (lf 918841538044854318) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035269) (lf 9297942734051098345516) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888523) (lf 3424565) (lf 9076861025044543668262) (lf 24740957888523)) (node (lf 16308953267) (lf 138549404860480) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 7896107279136445759534) (lf 5436448841) (lf 5436448841)) (node (lf 9298226494919463764140) (lf 1130533262801600592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12282159251) (lf 3195235) (lf 1153030369411907652) (lf 12282159251)) (node (lf 516157) (lf 1134999473395925020) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 963870382258569270) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028069) (lf 140749837500424) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88858040197222780681601030) (lf 13086752796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 1144050653250650140) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 137997836484616) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775456473) (lf 101164599607310) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 7674737337554715590692) (lf 11074183301)) (node (lf 1062944631225090188) (lf 98966985769012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 630859) (lf 9371765739143089799212) (lf 630859) (lf 630859)) (node (lf 66527500509225) (lf 138004682096688) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891447050372) (lf 3473729) (lf 972885277557686320) (lf 918828891447050372)) (node (lf 103916265447573) (lf 1135017070347386952) (lf 103916265447573) (lf 103916265447573)) (node (lf 1990867) (lf 9372062977818008420398) (lf 1990867) (lf 1990867)) (node (lf 139654017663206) (lf 1130533264412213352) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10478020865789331144716) (lf 3195253) (lf 8781587036667273412678) (lf 10478020865789331144716)) (node (lf 1564851) (lf 900815587817930780) (lf 1564851) (lf 1564851)) (node (lf 12691900407449987498056) (lf 112156629106752) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69827109511223) (lf 8560262102494514708488) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8486285992611741450374) (lf 138546787147804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 7895990182247599030312) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 138001058463756) (lf 1990885) (lf 1990885)) (node (lf 9187586568371679461560) (lf 1153052356020912142) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 8781695104366632828964) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 1144013272338382900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082885) (lf 963864884700430380) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 1130517868833275972) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026924169) (lf 3424585) (lf 1071975465952673840) (lf 14026924169)) (node (lf 34638307581975) (lf 1135024766928781398) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832672917) (lf 900818887963639860) (lf 14832672917) (lf 14832672917)) (node (lf 1657385143260479568) (lf 6124949611188743929864) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 417827) (lf 3416479) (lf 1153040265822011472) (lf 417827)) (node (lf 8389107757) (lf 900819985864507420) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 9150548940839411433544) (lf 1827037) (lf 1827037)) (node (lf 140204444672231) (lf 140746883989516) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10920940892388331929608) (lf 107213658783784) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 40136939708425) (lf 918826688061112360) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 1130531059349127182) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719069) (lf 1153029266679037972) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138823) (lf 9445881521099734106302) (lf 747687701318516772) (lf 1138823)) (node (lf 7181033515) (lf 1116987276527599660) (lf 7181033515) (lf 7181033515)) (node (lf 99135754527527676485861384) (lf 9371909852132142661672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 137999715532836) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812293645844612) (lf 3309867) (lf 1044936279760633894) (lf 900812293645844612)) (node (lf 4362477609) (lf 112155286831139) (lf 4362477609) (lf 4362477609)) (node (lf 7449747527) (lf 7896026214343152943150) (lf 7449747527) (lf 7449747527)) (node (lf 68726792233005) (lf 1130533262130511942) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3556941843) (lf 3440987) (lf 1044949475108126800) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 1144052852273938499) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 1116992771199598646) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867061) (lf 9002758780282980319240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229436549) (lf 107213926793244) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 112156629106716) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980353229) (lf 1144031961552781398) (lf 16980353229) (lf 16980353229)) (node (lf 66528440295513) (lf 7305649321597894688782) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 140748494602276) (lf 2483134469)) (node (lf 59926403915789) (lf 95663954616366) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 7527082324569524437036) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 140754334040102) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932933) (lf 3424567) (lf 107764488110128) (lf 42333143932933)) (node (lf 29140480991253) (lf 139648916504640) (lf 29140480991253) (lf 29140480991253)) (node (lf 663625) (lf 918829987938271278) (lf 663625) (lf 663625)) (node (lf 7449960495) (lf 140754334384208) (lf 7449960495) (lf 7449960495))) (node (node (lf 14429905047) (lf 3178857) (lf 8781587035567761784900) (lf 14429905047)) (node (lf 1007677) (lf 819749693805658140) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061472918) (lf 1135007169977778230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641205941) (lf 8560172030501967134728) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88859811120685952352403462) (lf 112163272884252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953832472922519257092) (lf 774711499179786280) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585320401323098192) (lf 1130517864806744072) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956283609) (lf 140749837549582) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1105927) (lf 3457291) (lf 8781541981979301953572) (lf 1105927)) (node (lf 1433647) (lf 918833290969448500) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 94564442964012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108608430249) (lf 138001864130628) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1215997189164187654) (lf 3178821) (lf 936857579513495600) (lf 1215997189164187654)) (node (lf 134702591025301) (lf 112156629106723) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 7896026217641687826484) (lf 16309182611) (lf 16309182611)) (node (lf 139654017630382) (lf 140754334580840) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1237135) (lf 3211639) (lf 1153040265150922822) (lf 1237135)) (node (lf 2056371) (lf 1116988373152940060) (lf 2056371) (lf 2056371)) (node (lf 16711885001) (lf 117654187327552) (lf 16711885001) (lf 16711885001)) (node (lf 69826975260759) (lf 1153049057083326472) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 26940786663461) (lf 139651063988252) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821732469624815622) (lf 9371729708147047514152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1130531059214909452) (lf 1990887) (lf 1990887)) (node (lf 1007731) (lf 828752501322055700) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 1153051257985663012) (lf 11208351879)) (node (lf 131403384938639) (lf 107214598045750) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1116987273641721900) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 1130531062973005892) (lf 15906726059) (lf 15906726059))) (node (node (lf 1712269) (lf 3490125) (lf 1108015258624950320) (lf 1712269)) (node (lf 11437512784544503578646) (lf 136350381572192) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098999269854691476) (lf 9150503893848021368884) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1657384043480219696) (lf 639585917098639368) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1466531) (lf 3539325) (lf 1153051260938453072) (lf 1466531)) (node (lf 16980091053) (lf 1116992771199516700) (lf 16980091053) (lf 16980091053)) (node (lf 1827027) (lf 1135017065582428232) (lf 1827027) (lf 1827027)) (node (lf 136905775440055) (lf 1153029266142167052) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 128104447402149) (lf 1144006675268616232) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745223) (lf 1134999473396121640) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 81372115238932) (lf 7315693605) (lf 7315693605)) (node (lf 141304224522429) (lf 738672805482364950) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1204363) (lf 141304359002361) (lf 7969741127546529169444) (lf 1204363)) (node (lf 15772000427) (lf 1144008874291871788) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 9372080988917983051816) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 137999849750566) (lf 7449927751) (lf 7449927751))) (node (node (lf 80396297311661228071944203) (lf 3359023) (lf 8560181054193896308774) (lf 80396297311661228071944203)) (node (lf 7717953587) (lf 117653516083264) (lf 7717953587) (lf 7717953587)) (node (lf 7449665551) (lf 9371765740242601426990) (lf 7449665551) (lf 7449665551)) (node (lf 139104127590605) (lf 1130537660177088582) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147925139) (lf 3375457) (lf 1108015263054217324) (lf 12147925139)) (node (lf 136901614297269) (lf 810740295393411100) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110881943) (lf 900819987475267638) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724936101522781798452) (lf 891787497708060680) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 8412526037914533249156) (lf 98960543219740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223011888) (lf 117654187327516) (lf 175926223011888) (lf 175926223011888)) (node (lf 8523620447) (lf 1135043453861691488) (lf 8523620447) (lf 8523620447)) (node (lf 1693419988264484952) (lf 8707601871202370748430) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1044936279626416164) (lf 4630814725)) (node (lf 130303739125925) (lf 1135002771930857507) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 9297969755648862617644) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 138001863180336) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 3440955) (lf 127555697705008) (lf 9887797121270128132100)) (node (lf 11363716799950764785700) (lf 963880282359513160) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510223433) (lf 963865984212058158) (lf 6510223433) (lf 6510223433)) (node (lf 909359) (lf 1071975466825269336) (lf 909359) (lf 909359))) (node (node (lf 5972877321) (lf 3457387) (lf 1153040265016705092) (lf 5972877321)) (node (lf 1007679) (lf 963864884028997660) (lf 1007679) (lf 1007679)) (node (lf 66526963769431) (lf 9372080996614564446262) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549813) (lf 7969885227341442498568) (lf 16980549813) (lf 16980549813))) (node (node (lf 100616656707719) (lf 6442737692) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758963909) (lf 774711501327269928) (lf 13758963909) (lf 13758963909)) (node (lf 827427) (lf 1130534357481406472) (lf 827427) (lf 827427)) (node (lf 136905641107641) (lf 8560181040999756775438) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 8560226089090658467876) (lf 4764803079)) (node (lf 25841409253391) (lf 98962489376803) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 7527172396562072010796) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 138004280049768) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11745222791) (lf 3293509) (lf 140750776483888) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 1117004870861127756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443400389) (lf 9371765743541136310324) (lf 16443400389) (lf 16443400389)) (node (lf 7449976881) (lf 1108015258960576620) (lf 7449976881) (lf 7449976881))) (node (node (lf 1826959) (lf 3342711) (lf 1153049061244076102) (lf 1826959)) (node (lf 4362575925) (lf 98960341893148) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 136347495694400) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 6051171644292049518604) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 57727649128487) (lf 92369916002344) (lf 57727649128487) (lf 57727649128487)) (node (lf 963880284776317062) (lf 810740298346299432) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 1130538755796418572) (lf 1925315) (lf 1925315)) (node (lf 2056435) (lf 891794094777827348) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 882796790993518630) (lf 13356032135)) (node (lf 1071961176664260750) (lf 100066497658934) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960662733) (lf 9372080991117006307372) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3539279) (lf 140753998102576) (lf 1543675923)) (node (lf 101717107957911) (lf 138549404860512) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 9150548929844295155764) (lf 1761367) (lf 1761367)) (node (lf 7852679219) (lf 675614714117668872) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274378863047984037892) (lf 3441023) (lf 9076861052532334362712) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 112155286831132) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 9372081006510169096264) (lf 2056403) (lf 2056403)) (node (lf 140204310323415) (lf 7969930265536739541004) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 101716168319113) (lf 878300894926897196) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 900812290893873192) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1130512368053829652) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513899808129212) (lf 101165136478230) (lf 9445872513899808129212) (lf 9445872513899808129212)))))))
set_option maxRecDepth 524288 in
private def p43726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14de3c386cb0bcd14d629a85770a6d48c603f9230a63b1334299531b85e24c2298cc3e7083619442f79046a62f00c40168f62a62b188c28683d6a5a3012400f80a325a20d6a989c91d10a54c460378096863318dc03983e2862f0c5c1a78318a61f18043dd8666a61b18043de8666a617018404d800aa61305ac97f476392ba223c0b585bb0c8e1d8c0d98803260f095c36a530582d609640d980d711164c0e4ac8862a603148c1f152ff8c3a019c0da52fd8e061e9c3c543dd875a0f7297dc07907c10b9e0c5812105c70b9c1a482e2a41b01fc90652f98a420f724abc5c90ec624bc4b48956a5ef10bc97ac6030cc14bce9798ceb06de30d2979c36506be0d8461f52f18aea15bc1c68818a5df05c402581988d63041c09146ad8d621734356489d92922272976c61b0ca14bae109826ca5d318440d052e789c2160a181c60d0e850c06181830106b54b961c48310a35709b43ea91aaa5c7231c49e417f82d200dc11b817ea5c3041c05080288f1b1f743ed88248f131e242eb878ca5bf18e40e948c5930a0d1446a88c4a5bb0bdc96dc97f116f258c45b52d98c62203c3c352d78f0e1e141878530a5ab133c38552d391ca253e4b4894ea1cf439c87152d1858a048a967c175043a00a2966c2570da54b2e00d85e6a593213c04552c7874a01ac1eb52c59102254e4a08952a5870a9c1ad52c182e618d42f352bf8dae213295ac3f525694af60fc863500e2073a43ec08b10fa4aee4b4884ea5731b5c49b52b5a55e4ad404552b78116238c95ac96710994ace20683f31b69469e10d8278a1d31f4c8d350e7a1ce1e4c87452b18bce1f7c3828582a55f0e940b5888711c606d43aa83d6a55b10cc33052ab8c52198a954c345119225ec45d52a782d2480c0c1496d86fe0e5a420c96d108224842d852a586fe0e62951c363073125864b8879b1087210c4b047e586ca1f92950c3a307714a7e43d929d92ce238a94dc16902fd1f963e987e4a53318a43305297874617bc1ff83b890ff217443f52958bde100c32852938e7e1ff2948c44f0b0e11a2947c5ab0726206a940d2810b614a362c983bf09154a2e3ee85a70f06206292dc37f24b54a2639d87290bcd4a1e3ea874d10094a161b786970fd14a0e2d99281873649fe493892911a149f63ed85950e62200293dc58d0d1a469a3ffc5970ffd49e625c86bb22f149de3ed87fd0ffe1c0c30385e6a4eb05c4022860f05aa07fc0cf4833801620cc41852738cf2115a935c07d24d549c63ee8769103215dc385526f8b66202c936d1a3123d21ae4b1886aa4d70eb4296863707c949a61c8881ca4cf18140fb8664a4cb05cc18281fb03a148fe2f8817ea47b0eb491f44ed89be13b42c14007800e000491e5263855e0d6a930c593091d497e39c87cea4bb0a9c189525b86ca0e6a92cc52307c9495e4b38936a4ab041c09c481d8fba20721efc3ad07bd494e1d5817100a600a2928c4cd0b05493e20e9240907720ec4aa524d9be2160a925d2451271492630880530799491e48e88dea48b25a443e43df8a4610841ef5243884649063169238a47f148c21083e2910b04241ad483f907e221291ec5ef0ca247fc1dd523b875a0f7a91cc3ad07c148de3f6882aa4630eb491851ad8c161aaa47dd1ad11f548d633986cea4671f740e986350c722072918c63b07c148be31c81d0a45b05cc0e948f991f225ec48f522b8bba1d0a914c21b04fd489e2c984f4909716742c584a3109623e2912c3ad07c9488e90485b2a4430eb490fc63b07c948760b9863b03a5486e33f86f2a433207c6b05217899a13ea90ac8db10bb256442e521392f623e2908c7db0ffd483e4b488d8a41b18ec0e8490792f6241a905c8711241211642288fa913725bc44d484b9096247c2d95209a34a2482486c9291219481e421890aa40b243449488b8a407237c48e8882a40322bc4b18872902f1f7440b51ff91b225a449c51fd8e2e0dac3f351fb8ce61aa24bcc9790de547e6457896312e147de31886ce8cd7086c13d46698cd2172c33551f58bae177436751f38b96173436751f1908e25d28f7c0ad0cfe47728f6c6310f0d25e64bc897b128547ae09083c909f947a68df868f12e6479e3798947908a251a8dfc36d237d47968d1896aa3c71f542d286bb100947561b491d4a3c30cc417b51df82ea05dc1ad51dd843609428cec7d50d7646728edc88712ce235a8ecc7db06ee1a9440051d78c961bd28d7c7d3235d47563e985910e2e1f9a8e9c37d236147468da8398a39f232c438c96f10e147368da8396a3970dcc10d81852392120412651c9830a0dcc12551c78582232c456c96f115947161d783b10b05470e089870d09ed470603e83e0a37f164434787e8a37b0a9c8ddc21b06e60d6a8dcc14d0b22054a8dbc113028d46d68d288caa367212c4838512a3630a6c17b51af8b221f9a496c87b0daf259c44346d58daa175436b48d3872e212642488d2914f2124453482f905e24b42e451aba356202a8d6c949130146ae4c088a39292228a44fc97b113d46a626684f6a34f1bcc3f48945234b25bc4b651a392f625e28d0c0ad04a1467e1b9824ca33b0e042d2880b23370e6c43bc97912f62322423c84710ed0e7e25c839d8b3a16ca197c39f065e0e728ccc14d0b160d8c0a95197851e1afc37a45b788a612222dac5b70ab616d28cac37d0739) (q (ReplayFast.packedGroup 6 0x1a41d281730c5e07441839067262a23944b488d926464e5e83282d706594e560348205074a025c009802b008e010c02090471fb23d8c07f80ed20563e64418901d0c5e074433383070bd2419c99f9314a67701ac076902b1f320964195862702d60ba418481b720ce224499d934aa727256443180d6906301ac0b583a501360964985883112d2218406b5391874a22244b488d926c613a401c9046a71f1734369538d8afa15e4297538981da3e629c2c43727114e061848138a6ab0eac0269354a69f23ac9a787648cdb13a4275866d208d4dfe167832ca6fb0c241955379865a0cac1c5936d859e0b141ad536589fe1e22980c62d075a109c9805357874a0bc498a936726734ce44755355890e0f32242c48508ea160a9a8c60327014c9e1d2888909c325a446c83ba81fb417c07e937309c24df427081d50bd24ab6317866289c34dcc270466d8bf241922dfc7690bcd14ae02f934a89c316fc2dc866d09c24d4482e852b0cda1384316937e8a57407402e852a89c316fc2dc904f00be4ab431786290c56407483184e126ba022c429891d111e4de40d952ada09e19b4956932709c24dfc80e532780be19b49ae808b264e40749ab902aa64f419c02f85bd26ba022c42a88c711da4c549b28ff8a55b413c33685e9255a41749aa901d0cc6017c2dc902b26ae022c09f93271ff14d5e2df85b910a6247444781b304ae4e12956c05f0bd24d74045885510a6231c48e88ed111e4d5480e93570e0641942fc92ad208d19b683085f5208e0eac336862d26d919b683085f5208e17cc832904f0cda18bc315901d09ce1382336c05f20c217d482385f320ca139c82e937510aa231c476934b20ce1c0c3365375811604fc0a0802b20763fe47ec82d70d6119b62de85b910aa214c463891d11da223c1eb935709fe14149ba901c81fb417c33680fca71725a449785c8a70f188c1d293150a1a23ac3b3934f923a257246fc17303a120ee41d88de8cdb4df43369387269d4e263018666a70f4d44336d04f03aa40ec336937da03a49960ee902a8cdb017c1d281730c5e49940e88ff9060e419c98a88e512d223643369361827e4172336c3a526ba04ec9b18fd881fb417c07e866d26c24dce9b9903aa6c34d4482e862d26c2419c81d937d203a05ac02e86250a5714ac429891d111e06cc12b862d20564e1612d86f920c54df62ff937ca6df19cc3555361a6a2417431683ad26c2407402e852b109e25a446c937726dd4e0620e8660a6c318b49aac173207607ec9a4c30703a119b682f9381203a19b49b4934909c11be633986d28cdb413c313805f207619b49ae905d09c24d5409f8ff9264e0caa336c62702d6017c1d2808b109e21544298969118e247449788ed111e0f5c9b381b304ae1be4833875b0b9219b436193608df3189c0b581b304ae0e9437c538389fe0ba409c5381a0be18bc9c0903b0f8e49949a6905ca703417c31780fd26ff17fc9be903a8df318ac9ab85dd0df2172436186d320c54df60fd8662a6f7149492a53758f160c3c7fc40fda0be03f49a8905d26ea407402e852b109e25a446c9241083a4ddc823537984b640aa9bbc3a326ed14ae31683ad1c32022c09f8141005600cc98b8ff91fb2411c20e8603079a0f8c26684ef08ea14ac2c1537780660eea9bad351269f4174316934ea6e71f0c834537184460d6a9b7d04726db10741f052bba57623629b5c03326454d4631683ad084e0f8207ed06120be413c07e9350a6cf05ac31381b4a6b318bc932531fa63e418a07ec05f26ba022c42a88c711da0e9407e901d26b2419c98a93671ff14da63e09068a6cf18bc9b2d26520754d8e27483bb208d4d6602f935d0116215446380fd203a23b43d79359060e40ea9acc62f205641a49ac93630c3e418c40791f4a6c70e941eb84ff0f12203c36f906281fb017c9ae808b01fa4d8a9aec033005e4d729b1d0670c4e05ac1d2884f10aa214c4b488c7123a24bc476888f07ae06d40d9875b04ae1724336866f26c3418c990c6290da503f6313816b00be1ebc07e8ff926be214c990891d05d2223c0da535f811604ec019935d9fb24d4e2749046a64318ac9a940fd8c4e05ac02f83a50a4a40ec184813901fa041c7ec802f0116213c4298969123a20c4447800b0366034c990535b84b206ca9acc3a50f164b6427f90630c3e0f5a9abc3a502d6189c0da83d705d213fc3c55351a0ba418481d934d209e4d4480e84e10f620c2419583090f6218ac313805f26a64c9c04553538c4e05ac1d2884f10aa214c4b488c7123a24bc476888f07ae06cc27f825726a61e2a270d04f0c4e05ac82e805f20ce4d2c47588e3123a259c447884d036a022c17482f1028200cc7fc8fd9208e041c09c815b09c214ba9aac30926994d4e2ee86f90da617243379062a6a34174317934fa07649949a6c13f1ff14d2e1d286230a060f5a9a4c7a920d14d1e37d8764a68b1e442928558a68705047ec534182560f5a99fc3bb267b483c472533b918e23b299cc91d111d4cde3e29068a66b15e4244532f8c62203c99792d8a66700cc1dc53318c621e3c997c5dd0db1146e28f851b0b054cb694e8936a657127c831532980f6407403e904f0c4e01d47cc800300024c12993c00303aa40ec0fd902b203a055c9828f98a64b096c0d95323874617e41dd532182ae3e6298fc80f20d1) (ReplayFast.packedGroup 6 0x3c1407e81e9209e0fec0e9903b0f661efc833906526a224ec48e885320be1e44336526fa6b63e62336c05f01fa0fec0f484e90cda411c9b092ec83a73c14827805f01fa0fec30d83a50a3e07a40e9901d207649bc27f83d711d62474447935d26cd49be81d904f01fa3c141fd851f03d218fc9b18ff924de3f640178559088a4df4833934926a2139c83253518bda1e4c976534980be03f41fd9350a4df03f431f926e83a703f428f81732076074c7fc807b060a074431a91c18dc6418a0e9d04f1e0a017c0e9813b1fb215448e0451b8c724d220e9d03b209e3c1407e863f26c63fe428d81d308894d8e78280fd0c7e04ec7ec926fa4de15629a2c0fd0dd21b8c830906920c64966339880f0d9d48de33a85828a3f03f431f820f266e147a82fd3451fb1147e07e863f041648dc7fc807b0a3e0eb431d92588a3f03f431f820f246e3fe41058f05209e146c222855103a7146c02f830500f605cc70c8139003e0044083810d1fb24d14426815902ae259c7cc885f093e418c31a81d304ae035c04d8f63064e46ec1df80ce8a37017c07e83fb0c360e9403d81730ab213fc1eb88e312ce21349a28fd9020e147c02f8e1909ca146c8e2905f00564c5c0528028a68b017c07e83fb03d200bc04552e3a68a419a91bc0fd0c7e082c78281e900b64b8c03f863b24720f9c20d904724421484833861926c24c643c986e920d2419491b9060a6c300cc07e935183d24c0649d92f5923a214c045522180fe4882971cf0502763f6402d80fd0c7e4704937c4e9088947062ac91c124cb00cc9a951c181fa413c30d83a507f613fc1eb88e312ce21340f4808aa0bf03f430d83a507f6156427f936307ad223607e861926321e4c37486e320d24194830906310c7181c33987ed0d4d1d9e971885481fb218c07e83e720be18b41d691c12076417c3b387bd20ca1ec483386fb24de18943e3905d0f2205ac43180fd07ce019c28382f10eca256c4a0888d036a075409e8fd924ca3c1403988baa4cb40ec82f93510ecf417c431862d075a03f41f3876727423c123b3d26f24ca417c431862d075a03f41f391c10ece49bc178936120cd257e44885c9118e24d2497c07d26011d9e07e905f20564e9c3019047074617fc830860120ca17a4937805d02d6218c31683e725ea01e47cc8259035e22244488969118e24bc4af936920ce189437d85c90cde418c1ee84ff0ece200c8f944dd89ba160a9b4d05f274e180c82380fd080a4da482e539f875a4e7a8e0d1c11ff14e9e07e83e720be218c3168660a6c34da49b053a5875a01f429683e2a6d3417c431862d075a4da407e526fa0be218c31683ad01fa0f9c937901ca747164c27b53a180e60f829cfc3e707c14da61f392f8a5eb218c07e83e72482417a937c07f07c125662cf926e90c7417c827886300ae25643c892f51e0a01bc038806d1ff240747cc816b0c4e40ec3e387b10f7a417483390650a0a0bc437d876512b6250444681b704b240aa97ac959209e03f482f83f926d241724acd2f51e0a40ec4ac905ea5eb218c82780fd20be0fe41f7905d208e13a47ec92f50c52418c09d8ff900ea4e6e24f8f98a5eb4bd48274863a09e03f41f3905f10c640ec3e3939aa73b17e438e4863a09e03f41f3905f2076218c9cdd05d07f20fac7829047040a4e560238096a723259c42f4863a0be218c4acc20501fa0f9c334905e90c73c1482f80fd07de411c2748fd9272a18bc80e902b03ba04ec7fc861500be05ac314906304b606cc445895910c6180c1f39391009a3d8c0ab8f990136035a9c8c3ab1c320f342c9939108e61b7c83053959e0a4bd682f80fd07ce0fbc97a9046a723146c2ac535f89d23f649a7c13b1ff122ee0218096906325ec45d834481fb417c07e934f10614d463e39360a69f01e47cc80731e0a01f47fc807f203a015c00e93612056109c31681dd26be214c48e888f26b6189497c9066a65318b49a8483181fa015c82f904f20764ca403780711ff2407441886270f221f1c3d887bd20ba419c832850526961bec178934e906301c480e806d1f3240ac12c805700de3fe4313816b040a0e94418905d0a0a0f5c47288eb12d2247446c888f036e0ba4178832920ce18ac9c29047027a3f6416b9065264600e40798f62906301c480e806d1f3240ac12c805700de3fe4313816b040a03cc7b188311fb219b49c881b726bb0ba4195483181fe00d44185329a0be03f48279395203a189c782935d205601d47cc805703ba4d6c4438967109a4ca4045535b82d607749ad535d9e0a3fe409f905d26ba4e54827901d00ae49940458627074a215442988c7123a23b444783d702564d9a9ccc7030f094e56782807b1ff24d8403d8ff9207607ec827805726ba1f1c09d8fd906560e941839067262a4d8e472896911b219b49b153938bba1b4a99dc3ad267513f609e8ff881fb03f4782905f09fa4dce1d6862d267710ac1f048e782e6483227ed05f26e6239a27cc4f90ae213f2995c7790a69239e82780fd1e0a417c81d820511ce3fe49ac901d265610fc99d905ca657239c7fc9359203a081404b8047208e00ac102862700d605ac19580ed05d240ac7cc8259036e4c9c2f486670c524caa473c205074a01a49ca843f086e4174823813d0a0a3f640798f63007203b48158f9901364e6480e862704b20f5c9c988e6a733))) (q (ReplayFast.packedGroup 6 0x74249ec00309c2417432780711ff201a482788918c7610a491c44e180063fe4270806127111386001864f03f201c47fc81d1027a3f6445d83e7083e1382327cff9000603f480e816b00ce0744039864f20ba40ac0ef921f25fe2244463893d238203f40ef81d10c3a000c20f9047252a1e5c83390692689487e07e800300ce0744039902b03be193c82e861d02d60ba417890670c6e4ae47cc825903662244463893d2472000c07e841f243e4a5482351c1a47241a693280fc8c9f019c32744e1a08e000c0e88073207607e40798f6301da3e6404d803901fa17bc1d181730c76073c12b80d709c22182830c0732471218e01e83ba8c9f000c0e880fd25ce10a41dcc073063318cc91c42fd88520eb4290831883a303f482781d105fa0ee41f383f707da417482384e720ca1e4c97143b985fa07443c880fd20760ee482e87970f32419c832906906121c0c97c43b9a0560bf40e8903b26863f649ae80fd209e186c1d2864f20ce1e4c834906509ce411c01e91c1203a077c37192af20c6259c46b83b90dd211644319060a45f19cc35351c185fa074481d93431fb203f43c9906509ce411c01e935d209e0e9499f922e8c9f40ec17e81d10f2203f429283090f121b8c98f42fd83a21e4407e904f0c360e940018ff923823f6407f813d2076417417e83ed0c9e411c27390650f26419c834934f203a05ac07680f31f323d8c01a930b107240ac48e888f25a10bf68158ff923823f6409e905d2076495c17e901ca38340ac82780fd23820fdc1f6935320b947067fc91c1203a495e82780fd03be4d5c9a69066a383074481d8791000607e49a7935120cd46f630d933724ae4bb20e8c1d120553866304935483a3000c07e904f03a2077c30d80f301da3d8c7cc809b2609238e0b5861b074a4bb449b8967110e238c9a081b492bb0e248de41d181fa413c001901d00e207441f383ed208e011c04b81f920751d96086813883a3000c80e80fd209e186c0e88fd920764d3c917906711d624744ae931720ba140c70c902b00064d3c83381f900e205cc07e90690f72419437d87650dc60ba499390629c3340ac00181f901fa38649bf92bd23814c5e00181f901fa386483487c526fe4b9c95ec1f900e205cc95e863504e209d498b44fd820e4c920e8c003203a01c40b980fd207607e49af905d09fa074431a92e6a6bf407481582fda0d21f1400181f900e205cc07e8e190dd21b8c8309063257a18d4138827503a20bf41ad87f5105548be001934f20ce07e40388173209e0e9498a8ff9060a07440e58635245e418a9aec0fd0bda17bc83284e7208d4b4607e930905d24b429a7c07103f2146a9a6c0fd0dc6418c3189344a693231c4485343800603f403784eb20ca1e4c833830926f54cde0b583a5110e238c0da938307ad4c9e31a81d0a64b0c3c09c531983be40aa98bc1d105fa0d6a97cc0fd25b24b9e83192df8dc640aa968c16b0366095c12d932f20c54ae60768002a4df011c21a931089fb0c1427e522f81c24e6a906c03d264d3c1695c8650922f05cc187922e8a3705cc28d485f8c6e4be2429c07f24710eee1d185ef07751d8e8e7839489df0e9493743e589de4b9a001c00320550b3e1d183ba83a705ac0da409980f605cc18792de80073c1407e81e903a6103c1f284ff241a413c81d8099122e0b3c80e861d027e3fe429690670f2e1d8c0ab8f99260a000c045476381fa18740f4885510a6231c48e893d0ca21b8c3b19062859f19b49a64099a0763c140e983e509fe483482783ad01fa103c0f4863f1c32082c0b9807f027e3fe4296830520ce487430c879704ae05047ec810702b2055c7cc80590132022c015931700524b4416786b0813303f442a884d118e259c49e885f252a035c823809900a200a290fc0fd0f221e6483290690e064b648e0520d81fa103c0f483a50c36017c1eb88eb11c624744b3893b109a22349ba9064911b17b43cc92ec87cb03f478281d3081e07a498c903b243e245c09f8ff900fa19b480e861d07ca2244463893d02823f6492a830920ce1e5c94a8651208e17b427890648cdb05cc90643e581fa18741d681e90cda22341f2521fa6320eb407e863f041601fc90f531981fa3c140e9853b0c7e112481d9319041603f40f4840f17fa15045ff5319a68604fc7fc807b060a4952937c50507ad074e82e81d3266e40ea446c63b0c664074831851f82d64c920e9c1d320ba3c1407e851f080e411c446852326bd223682e851f07ce1562336c0fd00fe01e480e905f1f31147e0e9905d1e0a19b47ec851f0a464d3a28fcf0520ba147c0e9866d1fb240ec48b802f01fa07a409d8ff90ab24df4833888d0115245e02e934902e64072446c84f10aa25a446388d9127a2232485c56d1216258c48b466d83a6417428f8f0501fa07a481d866d0a42148c8338ff90c32016c9a88c0124de4c629a8c0fd0f264e5a336d05d2076074c28f8f0501fa07a43368ff900fa041c09c82e9060a0c2480e906702d6187402e81b5111222444b488c711b224f44468c0109d61e4c832488d81fa07a420d888d208e1164999c3a30bde4cca336c0fd00b6488480e866d24cb18cc8e0466d81fa07a4932866d011549be9b0841b208d19b607e861d10a62474447866d24dd4d2602e805b203a3fe4906c3052419417e30e935a8cdb01e491241d3a0ba) (q (ReplayFast.packedGroup 6 0x1ce4279496f8bea026c01c823507c302fc90a92a080830004020851b07c2415c4b7902920721bac82a905b0f863e6a1f0c42b00e63e9437683e09f4b01cc81786e11ebe40c27d1d1f325553e6e31485ff0cc53e5e9c880d69f2b0e341ad4f8fa3ea1e3a7c6c6090d4d3d7e319922491d32304437451b812a01021f0c49b244a18cc837404180020f848e088e900e20f8c9428f8d1f2e01a47cd80970056011c02080431f2a3d7c230851b1f3a18bc7c7930f1f263e8c9a785f91f4a0ef499e89288a3701a4832850d1f4a146c7c94f9b83f23e4a7c7c62f03fa3e3c98684f89f1f3f5c09e903c9207047c08848e9a3820f8400091e912d24a147c68f8f1f2e414431492671f264c347d188e924ca3e6a474c62700ce14141eb88e9120619a43c887b11f4a0bc49a35285800212648f4896900024a1481c905b0f8619a2942c499040a25a481c51e9800247a48348001093225ba93dd02d0a0e40d2939c2590365499e1028f92a4cb1f1c3345257808e180c1e652498c561ec4333523f8c561e949cc503fa07e40640ef9026a0cb00e430d9065243f4cf41eb521d89ea47f62be848aa3d70a548ce50578936126482b506980e648ea4b4c07312d141362d58164a08b11540554f6186aa0c6a4bdc839111d0f86000806f23fa00440158047008247ac4bd813905d248747b084991ebe3e547c88461209a0f847c7862720a218a48348f93261a3e8c2fc92a111ae1b5c822506983a6222482cd20f076d41367828f92a08b0a340db501b88c24a827b0d21d23fa0044037813912f647ac4b48041008e00ac0008f971ec2411404d84612052406c31783b711b6217405f823520aa17fc332501ba0523e5c7b0809b05d2406c81c806304b20c2406b90592606189490f497b80de47ac4b491fd008e00044bd90690002416c1f4904ca47b1eec27d523397fe12f45fd521f911606da90ec09123fb01bc000923b23d6025c1028f93093240e28f5c06f247600044b7849923d33e743768f90a03b23241cc40a5814a11d480e51d99272483c16751c1896e00028dfc06304b218740d951afa672411a834c7c10ab1419e2ff8660a0cb118494b50638c120f3282fc65b0f5e1eec38585e6a0bb47d43c250518932125c7d050498c6a073a4bdc97b20a20fa4824497b87fa0fc4822496fa0521bb482943e38c760f8a4b4c62d07c5259e31292b48a6f18c429b49638c724b5a4adc7d324f525263e991e8928301a49c3493f82e648ca12ac3ab04a913f603d84fc911b0fdc446493580b2417a499c05d26b524c6035935692530e9498a492782d248fa48ec7d32509246e3ed92929233168c943491589624a42489c59323d5054e0a681528fd71f4c3f5418382d2060a0bec16902f906060b4818082ab05340aa414f829a053a0a8c14d02a10ed61d183b4876f0e8c1db43bd87460ef20dbc16b036d06be0b581ae87af0e941eb41b382d606ca0d8c16b0361201e3ea8806901b1f5440648098faa2022402c7d5100924463e991be91ab1f4c8fe47e78fa61f9a3f4c7d30fd1202e3ea880a90c7100c431487991aa21e245fc929117d23f6494892691ef24a447e48c7925223da436c92910d920f6463883c90ab231c42a48a9923a22a241cc91d1071241648e891091d724744754671929219c204fc949013d23d64a488f491e32524478489592922252082c963020923be4b188ee915f258c457489392c6224a45ec96f117920de4b7883691e725bc47948c192f62302459c97b1165225e4a08896920725044ad485b92d2216a265c967099520b64b3882c8ce324fc33845c9926a1722480c9330b91230e49885c88adb24642b648c1922615b245fc91b0ad922f648a856c8997240426548a9920a132a44bc90309950d16461834490cb22fc1a2485791820d1241bc8bd06890a9645482a48433225c10c410590ca041204fc857013d002e41b800a906b20d4005482d905a002a41cc839001520f641e800aa09f1774354504780d64d9a295c3f90a5540ee1d692faa05705c497445f78fbe4b520bfc5f702fd40761d792728fff1f6c3ff43df80fa0f7a7fcc07d24793f6631792668e171f7c385422782ea089a40ac7dd102920663ee881890371f7440d41cf82e6073a0e6c1730399115e1d78456834305c40d0419f82e2067a0cdc171033506760b8819c839705cc0e5467d8fc219f23fec7db0ff91fee3ed87fa8ff31f6c3fc43e3875a0f8a159c177056506660b8819890031f6c4004f9986e246ba1e6c3ab0799245e03d89169ec718dc9d24f0580f64d6249ec38d251523663ee928e910f01fc90e44e18756492223ec59723b10f86032806b1f1d095623e83cc83a30d541a883128003000482781d100ca3f6207ec0290bb2073a001c4cd0a5d0006001825500021e44270905d08523c12000c00304aa0004327903a8003407407e931900010eee06b939111ad000607e800307c2107c823842920ba0f9c80e861d02d64a5449c893712d2259c46c88870776000401c81b31ec640ac12c80e71f310f861d6800304aa01bc1f08633127a418a7ecd2b91f313c162918558927b4b7c07e489190521cc4413464f83f219b2270c25501fa1e5c3cc903b20ce4194296863706124bf21ddc3bb01f906d630e816b1e0a06d212ac4e12075093e127834b04a91386001864f00e2138482e893d1122) (ReplayFast.packedGroup 6 0xc4429d29320e90b6e80d863500c2214c7ac401980320b5c88f40199f9643dc1f0827520ea0b6c00c812285b701847ac81e9009201447c4914326d2101c441931326bd09d6027860f05b6067a00cc3e1203618d400c8109039e237c13a831505ae0cb43dc919287c301847ac9287228600cc80d863507c2458403f939f0bde3f2c02c90f703d24c9a943c3e122c243dc03f924ba50e1bb420c917487c301847ac934322fe4d9c8a1936307c217b492543e180c23d641fd861b1f96016487b81e90116213494e83d709fe12648ba842d262624ec1f092eca6cf01847ac83fb21ee07a47e5805926cd4d0e0308f5907f6186c7e5805926e6213494e84ef202201ec1eb84ff223e0c1492a9342a6e707540308f5901164d8e0189362a6d317c497c5367806617bc9935363a6b241d29b0c67b044d4c7e0308f5907ce0fbc98f866490a70f9c1fd885322c14d7e0168059011519b60f9866c8a33147428c8582a6bb4994030808b1eb1463609f917ea037463480d91870dc643da9adc0611eb204ec992535983e6447a9abc26509254d5620c8254a6a7041c1698122a68b13c48bf888d23214d0e0a08ff0a633180c2178254a5170fd4945524383f6447a12ac04d04a9406e8c6901b22c2490c24b928b81e245d280dc0611eb2406c927c05b00ba4a2c808501ba632490c211917500f201847ac903d203600cc9279142a07b01847ac840b080240f48bf501ba1ee4634921842322ea01e493280611eb2022c427884d241e1b5c28f90af20364d0c7c4501ba68a013c02890752036450a9a2cee1248210748a1901b20ea47060fb91c08a3f188428f534381d2490e87b918d00c23d647e593450dae4d0c857849b093e45d48b0807f24854d1688f935100c23d6487b805924ca4634426885910f6022c9428f8901364d147f892fd093e45829a2d2851f120f9c0308f59268a450c1f7840522c245fc27591910bf24be49209075001a4d329a2d3510c0601449a683cd20ea116411880bea50b0f9c0308f59250a458497e8ff100924d4c8a184e922fe102c3019344a6a701847ac840101ee45d29a8c0611eb200ac018802f20ea3fc49a6c2010c0a4d1e169819ea68b09548ba53438c4224ca9a0c6010f6a198299fc07d2481108e3168422a03717f480d53398f7a464233ec4530cf94cde1538314a64f0b3c470885501154a160308f59250a0fbc0269142a64b055c808531f8c06450a98cd2fd1fe14a3e95f81b2a4cb4994947918700c23d6487b81dd03c642bc88f90751e0a013c98bd05120214c160a0917ea5ff1f1c21c86688847108c81d52fd80c23d6409d8141202224bc8bf52d58f8e198a95ec13b20214a4e0308f590276447c1698ff0a51f01847ac81e921ed49960308f5924ca41d40f190f6a50b01847ac83e707ea0fbc942526580c23d6488f9265215e077487b526583aa01847ac90f703d2461c3028f05033e4044169905182763fc2030c0f300c10f863c8855880c301840ea911f03f242bc87b928f2022019c10291870c3a07fc83a8f89006e08c4493887b0dae49cc97e4061a5260f8487b905100c24af404b406180c23e2487b8047008a450c83a824f04624c12828c07300da41448b04061a1ee0f8488f8061008e10d404b8071215e077c932918680c33e24947901122860e8c01c846125fe03b47e5809b00c24c5c03992d4a62f4a3c8088f8921ee22ec04b8ff1008a03fc83a816904624c56416930b90b202fa97fc3e121ee4af621f92bca51f0f8487b928f087610fc95e9174a51f3e241f092ff24de450c87b9311008a41d4127928f04624a4c982c4ad08c212345dd52ffa23e43dc0ea81ff040a07e483a9187215e17c497c887b0dae46fc97ecfcb01de47a297dc4ff0ab14be601b823125354ad621f804504064c42925c4e723214156307819ea07300fc1f6818124964bb21f0d2b507c2109482a9038a5bf172c91c43e1a56a01cc96f83e120ea4ba60228096a5cf0dcc8ee5055a0aa4ad2971c0cb09194b7e1f0907503fe447a96bc071012d4b5624c9160a5a318a433252b98c0a067295ad29322c203b4828c4991f950f860769293256a40447e583e100de4ae424c849b20a2458295ac0f325694ae687b843725794ad607c83e102f243dc7c4824f04624ad48ba92b900e6011c87b911f012e081495ec6ed230d4ae6092917f22c214d428283f118c14ad687b8f89046205e4127812507c245fc20f8437012a458429a91870a0a07945de43e1a28600fc2fe917f21ee03b407c80f31f9645d47c483fd0462118404d83e0a55f238441f8180a52f081404b529381f245d2948c06b0c4e147a947c1e503ae461c945d0af1e0a447a943c6e320a14a168ba91430c06095281cd039230d499e28283f107ad48562fe929b24060b3a8f4c6ed22e94706317860520df237c0e7819f12ba0672832c611033d41761a88250a0af18440ce505580e64dca828c319231941260399240a07b13a48a15039a2ea1bb487b4fa7807e0b3a249c61d03c206ca246c48d0ae6124a13bc2770c6a48b27d0c27720913e7e1c5831489bb139426e44ef80d213ba051c2410cee028a7cec5b1117a24827cdc2af0bed3e4e11185e68a370b4419640a38146089a020c0410002146c7c886ed0dd61b947ce8f9f1f4e3e847cd87c31f253f5e318905c8083000424c80409f4b)))) (q (q (ReplayFast.packedGroup 6 0x3d6495e93132496450c966c03301154af68c38105207a41d40f990af0c3a0b4c932888f03a60ba4193410982120aca949d03d20ea461c80d8633003201e49cf810524ca4a16328861d26b242ba429c0611eb24a14019802f22863fc494991870c3601847ac83fb250a00cc8a1802f1fe24af41eb89370dae214a949d293230d4af68c388eb12764a4e93284e926894a160308f59230e0fec30d935d109a1b5c94e885307ad47a69b0835a84ef01dc13b485389fe40f483a810523d24a14808935924ca0064857904705d249544295285820a4994095911f208e07cc85751e9a4ca006403b8075215e40440959046a07b461c81e916123d23e240308f5924ca017c1fd90f7006221f49b451e9a30e006487b80eb23d140f600c903d01d23e228c9d26500c23d648c8c05b011540f68c3901b0c66006403c939f00c23d640188179020a499487b9369041e082c441827726260c14045805b2021041608290f68a3b09b44518856820b14740308f592036006408090af00ba499408290750062022c4279245207a238c7e58f8925f24da42fe9187083a450a81ed161207a406c00c8101215e189c28e80611eb2041483a803100ba499406886b31dba3b7c045884f109a491436b929b0302411c0d9836705360e0c109883711420a24136503d820a41d42f89187203617a42fd9191232618a43da86629f9703a400c451d8032406c0308f5907ce238c8b083fb0a3a461a471c0790631147680d8629263d041680d80611eb2041428e83e7063245841fd91870c521814332451d820a406c28e91610c660c6491285511f963fc413a919100c23d6480d8019020242bc47191870bda1874027926522fe1e643288939241e4dac8a18611033e0b4c88f4fcb820a14748b0901b0c6648940308f59028245fc7d0c5232579147628e8ff1126b4d6c00c451d8a3a461c471c04f269a447a28ed11f0032147416988528b734bd4447451d8032147480885b910a74d6c7f84767a59a06ca2dcc10502e20064027810705b6067c0cc85d100524b3c05082508a3b01847ac901b00320404857805d24ca04ec7f8804f0a3904160308f592036006408090af00ba4994006807900ea45848088105230e0fec88f92930a3b067c2f488e30f220cb2272c611085a0952082c01900ea404400686052526067a080c0771f4100660308f59003242bc080810503b21d9c0279074820b13940308f591f96016408291430066022c42686d7003242bc28e84e500c23d647e58059020a450c019808b109e483c2dc82ce8a3b49cc87b44e5820a450c0308f5907de4584202917f2036101c8c3862907ce0f7428e88530202006488f87c70cc213942e691f30da60e4440c8279105621961a58800820b04040288767020a13a48bf47678202006485780611eb207640f09075223e4d348c34105820a3e240808865230e4c648ba903d0ecd21960308f59081e1d9e3b3810100a201847ac8fcb00b2022c09f80312022447c9a990748ecf006485780611eb23f2c42686d70ece461c49a90f68ecf04147c48fcb00c23d6498c91750932458420e9284820b040400c90af1f9601847ac8105230e078430e84f1232217b4432917f081e1e649af87670ca1219627481008baf175c9c941059f964bf48b08105085e12648ba4105820213a48bf80611eb24bf48b083f9003242bc31383a50c06406c3148fcb013600b4028811302d6016476e8edf079a116433281d526be213c426885b10661b5c94e80bf017a06cc82384ef07ae0db412f8263054214040828864a5fb040420e84e922fe01847ac9285a48201f409f90108203040488f520580960672080c1011fe141468bf806102823d62080c0611eb24c140308f5902763f2c828918700c23d640178059003242bc0f092850116213436b849302d6187429d81d304c604048b0901b0c66404403e85232449040601780590116213494e884f074a0f5c24e80d3106603fc081810105ee4814289528580c23d6480d840d07f645d48b086331ff24af2828c0611eb200bc00c90af1f96016480d862920a241d40ec92fd028245848bf86270f8e43dc939888f2626022c1fa83ef22ea4bdc8a15051a1ee0804302901b0c5201847ac802f003242bc7e5805903ba4bf40a0916122fe189c3e389330cce223c1f392f4803301847ac8019230e447c782901120a200648c3911f1e0a43dc0308f5926ce41d40f19285262e450a9b3c04f26994c5e80880611eb213a48c652858032461c88f81fb26a201847ac8fcb00b24a14441931301160f9c20286690f8e45fa942d01b0032461c88f9317232217ec9a880611eb23f2c87b805925f23e249429326a6c7450c9a1c5fd1f4d4c5e30081fb0f7a4aaa429c60100c23d641f384050cc21eec8bf43e1839e257446f401987c2406c31a885300c23d6400c9316a50f01ec18288de80330f8480d86350032214e03d88df060a447a16dc04f05b21ac200cc2db07c201847ac8fcb21ee0164808801910a64a1c0158031006641d48329142a50f01847ac8fcb00b243dc16d81e90116213c922928720ea4da47c480f723d14a1e16d80611eb23f2c02c90f703d2022c427920f07c2404400c8853232217b4027819f0c220b3c8a14853a32217b40308f5903d20ad49a1884f248a4a1c0c08852a50f01849438f58a68701847ac808b250f) (q (ReplayFast.packedGroup 6 0x4a6aa2cc1d90115515e2c883710fd151563df8558a8a7232c1ca54518b221fa2a27c89d119d5136270847b04a1512e3b8852ea88b00fc2fe9445020951262999068a853182402384312851511e2ef85d109821aaaa22d20325414c863399320a887207c3fe5441a6ce49d427d52bf81164afc28f543fa4fe0e7a915d22b0d5150f621c84f290ff21fc05f52b780be4adc295543b8c521b3a9b7c60926dd49663189258a6d307949b4405180a21ac29b7c47b26dd50e602f83d6a86f19cc960543587560eb422354338c1250a2a18c6190f2e1942a17c5d50d5550b60c8824aa8571824216942988f60f32a13c84d011541660459059109d50962ff84390cc1508e21987c70ccd508630784faa54f4a9c950541f808e010c27a541d813602faa0dc6010f7619824b7c46512dd506631781cea82f025422254158aa614baa09c0950415504640682ed04d1246e2ca83751235503e05d8154a81b0ec41d68530a81712c42c380bb02aa3b849f654098c12181c27954078b1247443f454058b521de409b8532a8070df41798399280322dc46653ff8fc24ff633c8582a7f705d40b98278a7f3162c8a153f78e7213e29fac131026a00a29f9c59f0faa05342c588bca7e3070410553ef87560ebc24453ed8b0e4e7a9f5c72b0e7a179a9f4c59f1f964f9e93685b0a7cb166c2cf8d5ca7c7112c221862d24493f2e1c28fcaa7c3482c2d953df872620a27a4d1331e920fbc8a553dd88020ffc7ab53dba2763cec2069140a7b306e413e48bf8fa622fa9ebc31b062a06e419653d186c20a1c9e852f586960d1c0dd92f4a7ab183c0d053d38ee20a062d3881884fb0a041a8827ca7a3084c11e53cf83720c5a45fc8bf0fd14f361c481b903a209ea9ccc68f052a4e629e5c4b327314f261c8881aa78f21dc40453c58c7207329e1c58911a94f0626a8110a77f069413453bd852643d29ddc64b0f414ee686087ed2189229e13688a7094d492e089924aa76f16343f453b58e0e04229d9c33105e54ec603d81caa75f182c0cd53ad852605ec11d8341057d4eae35e8806a7530d2c1a38349037209ec4078312a74f08ec0ed86f09f97167c7e553a584260a2411e53a1a3464af248ec58d12394e7e227846aa7371ccc3fe539987021aec2d28978a72f0714972539390722402949c5a325254e261c08808a57b169495e53879dbe144a9c1c3cf0a5d4dd60639374a6ff086c1c8827ea6f7061416e5375818200a29b9c185040d4d8e15382e0a6bb15e424748bf917e25d23cec7450c7e1e728e6d1cd0fcd06fe0df8310a6b71a349acc39726a746d43f453518d7625e29a6c4f70afa123a9a2c68d089e4ce63f488c7918e119a96dc2f725b62022992c44f08cd0bd60d182f4a23f0dac88f87e6a63f18d40e653178966465a982d1a310154bf60ec9086a5eb037c13c49659092259295ec6bb10154a4e3a68808a5170dc42c8867f0fd14a163f6824ca4cf061416f5265928e1bd2927c4cd0a61492e38682e0a487113c25351f980ee00a28c9c6bd12f145fe065825092f325e44054f8f8c623e3a81ec7d50ebe0a6c81e51758a7e16d247dc8fb09414586364880aa287046c0a9511fa3f20b0287bc2e5215f0d5412650638aca11aa828c4c5117940f6462880c89b7136c2c1501b8ebe2022808c12b05ed3fc61c28fcb8e9e20227d0c29b10613e26070827e9eb347cc96848a7914e23fa770c8f510e93b7e48689829dbb18dc83048c7918e25d24b4c4570b0524d64b988f508d5215e1d9846690a713cc228c05120c50bbe0278198845f04943a28314845706e413c41638c0a066a096c07d247504162fe92f8814b181404fc0450339018621589688033406c00c810510a63f2c471916100c2189c92190ae80c345fc8ba90512286406c00c8fcb11c645847d08853020a499406880611eb23b7476f80a5202243dc8c3911f03f642bc0458169074a213c42692450dae4a7494d904707ae08bc11582ef05d604b442b883308a2027a052d0f72036006481e884f241e24d47f8917f22ea41448a18fa124ca01847ac8ee1230e3e240b19363014a0f9281ed175228640f28bfd11f20a23f2c80d88530c5217a42fd93390cc145d680d80191f96238c8b0806125163d62828c85320a204127e5c3e71f4249940308f591f96022c8a1c85326a2447a7e5c8531f9610748b0884d253a10bc8ba843322fe3e840828019223e07ec857862724ce4c9283ac62703653f2e7e590f6a07b3e849ae4fcb80c23d649328fa107ce450c019903d20ea17f48c38fcb1f11463695b83d6a30f21f497c503d90a640f40825051a0ea40f6100911e9f43214c030924f1eb1214e0308f59207a41d4429805b00ba017c80890af22c219b488f485390a645848c38ff1203618cc00c807900c23d649128fa1230e41447f8518790a6458480d8633003201e49cf80611eb24af48c68f89005a461c989935ca30f461c8c991430bde214c8b092bd203618cc00c8079273e40f483a810524ca24ec942519390a645848c3801900f2492c87b518da07a41d4027901b003201e447183ad02e201847ac80a10052041c80891932286106c8c65193a07a41d40278171075a006403c80a10052041c808901b230e18cc9cf80611eb200cc2f79193262624ec94952bd8f22447c8c390f710a6458480d8633003201e49cf926500c2) (ReplayFast.packedGroup 6 0x15340a454db80de536aa7dc37129f555f6056957cab1f3c9c7f5813b200954d61b885912a691fae4bb87eaab1b18ac40e558b86aa092aac4c663255618ac40b55878c561e1aaa2c6b32a89561632486f4ab070e1c949558185920d6aabfc8b310dd55f64239484aaf70a9c3b98312aab7556cabcc06f027155de45b82f8aaeb064c857557380e2237aab8c299237555be08982e4837f04cc0df54ff872253faab6c773291555ae2d19478aad30e3c8dd55678ef2559609b8314aac7163423187e8a9530a9ca97895d0fbe52a2ab0c37d073153ee8dc8f99022653eaaafc12b0ebe0be29a6c593269955762c991a8a58b4b1438e40778b560e4c03b555b8552041c16e5541aa8234daaacc35505c9555e1b287e6aaab1e0c40e5553834609f2aa8c36306c22d029d5c74f275507ae0d281eaa9530a9c4ae83890fc252a2aa7c6310f1d1dde1b9877705b955360c2824ea9ff1b3436594fea5e3207c3b992f10ff9552e39b818d05c54f469e883611136514aaa4c60b05c9551e32487a0aa8b1d1440e5543a38a49da13bc3910d9a09ec31c94c480ef01dc13b94c48d6f085c35b826caa83306c0d28cc8aa7f1acca9ec745298945862d29160aa770f442a190d8aa7352dc4c245718ae215f4248553782ee540aa9ac7e923e25212a99d1a510e21644a4287e9015a19fc973535d8ade4d72a98c7e1043e0d6aa97c37303261cdc16f45678ace09a2a96c63f041954ae0c28208aa5346943f45525855246ea072c59106e254940a940e381ca038aa93c783062954968f88f98913b227443a552381a24132a90cb55034a2caaa8fc6fb0f2620eaa8ec07b039d534e2c994d2927f19cc126409986e60d54164824a80ef026449f807720994e3e2e5938e84ef09dc49f807b02c9546e0958146a95b1a8ca565519834a41f2a8bc35506963e4aa8ac35506960b7a071c0e30051544e224847b088d5446155870a907720eca4e550f85be0b84027819caa1b251c467550b942228542f3486d90da2342a84c68f18cd541e155872724e154162c68591172d540e1548028a4cb499446755018e6e1f2aa7fc3732376477c15585e6a95f164c1df94af09e553f61ad94f70b0553ee38682e4a97f1e04a5f54f98376039413e54f788a6115411354f5877e11127c9d1df1f260d6aa76c37f29d953ce09281a305f153c68e7832ea9df061410554ed86fa3262a75c2ab06b553a62e785cb0f15539e3bb82e4a99b0dcca6654e580f624faa71d1c5259d538600f8138a9bf1c142f354dda8b6522aa6dc06d20995366225844100e64892a6bc071039553561a08268a9a70efc24454d1814e089aa67d48b28b62362a66c24d29970b0c1ad54c9929a1c72a63c6b3298b16ac1c9881ca9871b342f354c18586094aa5fc77d0bcd52f626784f2a977087c33e54ab8aae52aaa5cc37d23a152de4248398a96b3e64089870d09f152ce365867ca9630e2c1ad54af8afa12229dbc68d276d52b61e08612a9570efc27c54a98bce1db40e38312a94f0a9c933477786aa094a3b6c76d0eee179aa52c29905c13e7e1538f9ea947061410754a1843609328c3c1e3230d25663ea895885f70fb417d547b8f6e51eaa03c365280d502e1b6940aa56f0fe495b50398bfa40e2a3cc38722c151de2f69478a84717eca3b53ed89624fb29abc6032845450e1b49142a4cf0dcc933527380ba4d5a28dc7b90a35485601f92149153018c9394897875222a2265c3a909951f661d48896854b05bc15246718fb219c210cc16d0431527e1b6940ea0370e1480d548986ea5222a42c371290941d60359074a6d710149b5549d807a4c8a8dfc1df237d217e1d6885e925301a449451d98c16476282bc05320ad029610180a4a4af10dc92b43e380fe0f8a815c0532055526e2c39499897a16caa07c58f281d525e2c78399239e503a9a8c59f09724d42a4ac58b06d2152c2d8920b27f1492e1b8859110e246940a9924b1f314b960dc92e4a037168c80d53c78b460e043a693c7065d524e2cf85b0a923166c2c585b0a91f12e4a464dd59baa160a2b3d1a31016201c2b382ed106152362a085b4901316c4936880884570e24115548b8b560e4c40c54898e661fea8fcc27b04fe02848fc50af86e642bc16f548786e60c8c0c290af24cd52162c88154a43f1a943ff45bf8ede16fa826c393209947660258247034111ce23984830b054126303943685f7186c01985ef05f64bb42a3921f059d0bee01991d885f30bec19c82f89f631f5c3ec882e892701742494faba41e4d0a7d4c43720913bee31587af0ccd3bde03792549deb3bd477b81e903c23ea277bcfb103ba3eaa77acef51dee077c77d54838a9a152c2a38d6ca90314843c4547f8ce651f631986cea8f71fb441054798c321e4c328547785760602a3ac3bf089551ce3cc8650a8e31cc43fe546f88f61a9a901c5fd24054abe2fe803f255d51b606586a6a40700fc90152afa6460aec95747678c4e01ac36b8766a5ab18bc0fd92d4a8d700fc2fe929aa0b300cc82c52cb803a4b2a901d2a124064a6aa19c42f286551a62f792a0a8cf1064a325223a4461fa2a32c47b09c1518e31986d2a8bb012ca2e54618f86198aa2fc487019d4e763c1831a907720ec9ce47bb88721eec334545d8c16091c0ce545b8c621b4a993c05f00664c9a2dcc5b9126521f62fe803f10fa))) (q (ReplayFast.packedGroup 6 0x2ec348889c850b0a14b68430d861a0592b68c21304d15b3e0bd82931fa94bbe82b93af25de1232b46c59525121ff2a28c37110e24694a429451015a5a328f2d47923ca4edab66c5912c562442b65c5ff23f55b263078742a3d30c840dc81d104550c36186835a803f007c15691e8aa970c8caa556c78dce43aab62c3932ada4f4c09c56c386120c9a186c30d2d8558de1be9636a9bf4714a6f85828e5f1a8439787fa8fff1f748ef87fead87043438382b2ad8305ec60e56bf8b2a13ca8cdd19b20355af68da896ca07b084c81e56bb8b225a72b5cc1e1212157961c295e4ad6f16a498e56b584ca4242b59c32721915ac61af82c0ad5f187431086f0ad5b0d943f456ab9e463c941fb8f1ea56318dc95856a981a2129ab53c9070a215a961098367106d5a8e0418148ad430c84972569f913620dc15c823aaa1354246c5869118f154263469508a43f0ddc90f569da9e2450ab4dd56128020be2391c3770e461ff2b4cc37706b55a5e1908312ad2b182c35356938d361a84a5f554387261f748ef954324215a46ac69340acd71dc4b35568f8ee62072b34d669062d550e34d954288eb164c2c1847509f55a3633f824e9f430e0c7d0551b822613ea458c5472a3522ae1b4814d115622c441888470ac2450ab45c179053258b61b4811b2c5a450ab44c6d329895a1e02481228e131c2426a82b2ad0b589c3fd5683855e0c4a335c1b9071219aaa9cc3812a71135e26b870aad030e14af2875f02564b72b3fc7ab2cfd500e14d9402acff1edc385567d871e176c2f086cf2be559ee2ed85e10d9d51d632f855728e959561af9666abcb168caf251b9a3723e640899654acf30dac9db5677ab4e450ab34c0d12cd159d60b88173041151c62ca9470ac9f0d0414c964eace71c343fd56718d761afc66540cd830e0334127566f82565922b36c2ad062959ae2a9931cacd3068c135566787020e62b32c8c923464a4ab31c75523a525ee1d2897aacc30df41c08d38acbf55542df565d88e613caaaac5972aa94f5610493d50419555634f872f0ff11c661c695548e231c4438c85c8acb718b42f3426f8e1a09bab2cc7310ff156ce40f956ca81f0e2cad9489da74a2274a0742b7856e08e2af1c1b9045609f41aa95e292f701ac4bd9074acaf197c1065653aca608aab2ac70d2351594e1aa92e4aca35724439427389a2133c15940a784e6029a81ec3830d7a168c81e53d5808a4f52b27c313034609a2b1ed63d2c7159360dc81d1279e055c115564b83460bca17ac74505e959261c2875f25ba406a915c60724550c2e1858278ac8f0ab41ad42bf8e4a17da137c179057d09ae137833b04d5591635e86d52245590e1e3960aac831814127563f8cfe1232afcd5f90afa4a32b1ec87912ee4752b1dc7a90f4616fc1e38612ac6f58dc8e947358e6a1c94a6156398b22450ab1bd401072958d64659560a3df0dc42c88871234a52148f787e8ac670e1495e5631a03633f2b17c05320c958b643988af0579480690082c0ac5725d44239142ac531cd42f347eb8b220dc43f59484ac4f0944126905580964152b12c3b1075613ca390c7211b421d546cb47218e9e1d7c6c9471b8d7616943a691a3100916ee39085bb0e35588e1c092bcac430d8411d54c38d96530ab0fc1332099587636694c4ac3718d4367561986ea3ecc400561786ea00549f5961585c2013c16f56138086081ab08c3750e7e583e2ca8800ac1b0f240909226ac17164c248857d09f5582635d8b0aac0f011c24656058aee0592b01c5451aad5806302860105c557fe1088282abfb126486f45dd8bba17543c555fb8aa21334afcc3bf244d4e5e0999396abef181c35455f5832e0b8aa9cd5391015578e40795e2abe705d40b9827aabe3251c37855efa182409c11b8f68abdb0b74ae3819cabd747cc0ce55e98c161aa2af3c1bd04f957963af880ca6e31f849b855e384e20c4aaf0c4cd0aa2577e2c983bf09e557762ff86630baa1aa2aedc133025e00a2aecd4432baf01ec13c55d58b2646a2a75c7df29d5574e024804b05c5510e13f82790c6a237a9b0c3750e66510a928c59324a1029e05393608fff165c3ff86992a8557460929522aa4f0e4c09b9526a0231d5480855cf899a13ec27b85511c313b7e76f850eab9b0d841cd55cb82260512ae4c86b028d559e1c5956695b32b6456e8028a40b571c90282dcab8f0b7430782e0ab8b01f409c41bf871606faa58c2a72961570e16f835b02f2084411d4fb385be182ca874f919f6608dc7c8423d913a08f2adad5b50fd1159e1c3889f0acd57061c0839a835b06b40d59392a353154c8d455bf8b520592adec773062956ee8da8f98aacb0a9cab255b98b261222adbc6490ded56d62ad880aab6716a409b8164ab6318dc3c355af908e260a3f5c8790fd556b62bf857509e956ae0928146ab5316ac8e2558d8c525632ad3d1cf07314bf637d883a9e033c0481792fd1e493c0678081e103ce405aa71c15b026604bca7142cb86aa0b2c12655438fb6522c46c85ab0c62550a9d5c38327555696793909103b240da780cf0103b63c32ad1c5d90bbe1b3aad0c64b212d567e0f481dd212d56761b891b8ab371c3416f559989a61dac3939510ab2f2364a6295958f5a20aa785cf5703ca3c2a9d0c3852741564e1f68f3c9e333c6479381df1ead54ce1b89532ab23) (q (ReplayFast.packedGroup 6 0x3fb62c991251fda4e8c8d493f909a204e443d82e90dae411a9cac06f086e4e52282c7a90f620ed470c8f2f1f52444c90187af223a1e9489284370c56199428281d5040607f482190c9213617ec31392c711ca23b4922934925f222a47b980e71f6d38663d787a90f62447448583b50f621ea470c9113083a3d8a70cc7a90f62017c70c977b213538661da87b10f4a1ea489289170cbe07dc86490430bf600c48c38f732632386488c86eb22415dee1da87b10f525e1442686d70c4e1ec43d4977aaf0b017cbc2911926323dcc8649779805a5de2bc2c49902ae3edabbdc1571f6e516649990c8a67700c4a2c43b58f521ec4864910b0f5e44743d29125076a3cbc9b588e110aa00ccbbd977d21364cec02f805b2226401c7b1865f122d4cee04581d526755df602e977983ba022a485c13f200d145e4858516a67704fc48b9006876b1ea43d890c92ef61ec43d287a9224a442c2fc862b2ef244640798f7308c20ed446b88e1253a20fcbbe97852f12444c039933aaf131b9489192c721360404bc3c4991f6d4b1e31392c6af0b13fc0309113093203b47db577d83aa080c97c9042aef3480c315843d0cca5dec3d487b1221607541019043242a08c4bbc577b8f621ea488587af223a18ac1f3977aaee344341f59102ad0f44ec1f59150a54f095c83a410b8f521ebc3d8911d0216180c3d887a92ee23cba901d77d02153cae8879101080a3caa085c5ff0cb21ea408592032cb23522901c10b0cb617fc32c87a9240659646015203852e1ec43d490c882171ea43d886050bfe180c085910b2242410c346868f2405042e3d487af0f4a1ec432c86050bfe180c953810b052e4322085cce1224a4484821868d057635047f685730b2613cc248810b2d0d4a9e15a85e922164484821868d0d1e00fc95357838ec64662bc0d35318c15dfe2c98490adc3167cb709388aefb1ea43d787b10c061964885862b223a5dee1f584051e5e4184889577981ea3dca78fcf1d07d63c7abbbc11309f15dd60bd90268ae715f42b984f2aee7164c2795771880a442abb7c0cb049d539e1b9818529cd53061b9835529815db62c885ad24123e62b1fc92110e24694a429457015a58fabb5c29b2cdd5da614a95ccaecf0e04bb185b2aecb0d94a499763a96e24aa4b0c9612aad4d4e1b282950d1e4d4cae657618e665cc2bafc6f3128e2492b2fc81f2cb2522c34c965eaebb152c2da575b87325b6446848178722205a977d2ef02f60002bacd27f2ccd5d5e2ab865308815d5634c867caea75c9c8ba57518d3e1cec400574f86be0e62462c7d504262314a3c574d8b3614fc2d8571f86d2054a868d0d1080e0fec865557b863e55ea17dc05f05f554161b1971e8e5f0ddc39754b3844652caa11c5892a0945861c39160a7f300eca1144d786d24fe2158c2b109ad46f603591bca3f357cc8fc48bf86ca22fa9d6c3672759417e32a905e92cf01ac4b352238b12488aba5d08503c243b21e2c3c5120600a2b9cc38519255c1e1b19738a14707940eb90a29e0f3c1cb8357498a822ca2ba3c37d280d55d63009574a60b167c98285b0ae8b0e041bf837d193d5bc6b8996f11e6a0ffc7a750ef8a96150463850a7a14e43bc842574386de1f9aba0c5890b162742b9fc36d02a95cf648e8b38ae3f0db4b8f40fd82e603f2b9dd49f18855ce6ad381549e43433479083ef21ad5cde27382e0ae6b47c448e51a1a49652141aa91a0ae2b18ec2f34f299e520fb479550d1a1a20fbc86d5107a20e0fbc888570fae263cd4b8a8f4e9e275c3c7a781df1e253c967928f1d07da3c7ab99c57d0ae613dab98c37510015b86b708982a60b4c1448f572f8b3e4e22b96c34f068e0b7ab95c59f07024a0ab94c5b52e4f49fc1975725855617dab8cc1712e310f0622283ab0782179ab91cf01059a39246d781e11c3d5c861c08958adcf5b9c71e571f86e2316ab8ec0110552047caf6490389a2240ab7ec2ab2df9525e1b69496adcf36c40f48e5eab3f567cb73571b86c60552b89d713227a0fbc8a9571982ea0932b8bd7131e6a5c561f68f3eae270fec203912aab830d94ae04f83846608c47c157118c02181416f570f83ba07a4852570d8e9e1d7c6ac570b86c60d845a142cb86e60b2ab84c37527d62002404c59f10115c1e816908503b23c8aacfd59f2e0e077c7875707ab3e3cb2783d7071e26075c783570783c6077480f56f582e25bd2b82c37f14855c0e064802892070aa4481409f8c16027ab80c74105bd5bfe2c4858b0b0e2e6ab7ec72d0bed5bee2a585410a9235bab7cc72d2a1d136e27184daadef354462c949f17095bd60b98206ade721c4a4f56f1a29245a41fd8f46a1ef0dcc87b5683871a1df4b414c5f88ca317ab77c36507315bb61b1836106ca2d12a65d4bf10390b3616694ca9f2b1f741538f94add75bacb7681db03ce3c4ab76cf0703c2407ab75d06b1e9e076485256e986aa0d2c17256e7a0fa3c6c0f090beadcb0df4b6856e38b12161c6a95503a3be540c1ad56e191fa16cab6fd1b5065d429e12e8259214d43be13290eea39b0d948e656dd83be41d2b6dc37d19353f868008f2302763f82b6cc8fd0b695b5e2a5879eadab42f478d81411fb95b4e2cd850ea9c315042a58d58802f005ca7056298bc617643c547258e4a58a2b68d49f239e57323ffc3930ffd59662ca9658913b) (ReplayFast.packedGroup 6 0xc6c76a82f10d76327a454c7e106b20d4c3ee863311c609e436c41a187ce5ea410081ff1b7638ac72481d50c225e54270861508b206844548e9507f20fd475d8ead09d20954a328dd71b923b3c11a888b01e237ba454d7a9040215d42bf97bb20560b5416997b109ed0686bd4820103fe36ec70788a91d2a5eec81582d3034122a610081ff1b760fe475d84e9034304ec70140a1af52080471581ff1b760d641a683230142383c0d088a91cee014c81597bb1d2a0fe41fa8ebb1d5a3fe6272942b04a122a69988dba83430c8c10081ff1b76017472481d50fc21f7c0b881a11cee00cc045884f109a483c36b851f1da222a474a83ad1ff122a6498813f1daa1ecc75d41a1a0565eec74a89312f7e3b52050d7a906420c8c1008e2b03fe36ec72481d5014239dc01988a92f820684bbe83ad03fe36ec02e81d50fc21f7c0b8884f109a483c36b851f1da23fe631985e70bd24dda0d0c401080a3ab475d85231ff257142e5801103415f060ea81ff2f5208041908dbb0646028445483ad1cee00cc715805d1c921f843ef81710312179c3198ed10a3e223c989977d2663101476b87c51d7522a66dd8e77006638ac7248e952f0e189c95f93311bde22a444793132ef94cc6313803300ba1f7403a977d109e213490786d7253a06cc963825709fe4cc492a8ed51c0614aca4e8ebb0f7e3b4a95fce2b00ba392495f8ed0814340ac05097bf8f5a3b5a050ce2b2f763a54bca805306b20d3476a863d0142375c128802d256e3aeca158ead09325ef60ab8dee81435eec74a97950c2a014c1d5817101ee01743ee8ead07ea12646f78075014200a40838e03005e022c42686d7260e06cabddd7951c9218cc76897bb1bae091c36f8eceaf775e543198ed11c920d641a680ad04a2519c3728eacaf731f7c3ee87850f0e13fc17491aeaf6f1d3477651afa35e4b1ab2dc7e10fbe0eb4b2d4dc9805a00bc6e457b58c5a0832bd5c7932f36139c73257a9af56395cbca97a91cbe1954bd9c78d1cd15ebe3ed87dd0f222082bd5c1ff041a07fc6d897ab1cb20fbc710835906a61f740b886051c7a5ebc32b862904f6398c65ac25b0d7632d2bd7ce3d1c421f841ac87df06a61f742f397af04f6398c12d86bb14915ebe3ee95a2af571f843ef8171075a5ea472f86052cb55ea60ff952caf431194950579d9c4e388c71294671c595e2e3f087dd28f951267488e731d8218ccbca4edd9d76483c9b54e0b8a421e3a6f3cebb07f636e2548cea715133a241f78dc494f72a4453d874d15110bf617e8db91d220fbc73942fd85fa36cc1fc8e6c85fb0fac2028db483ff07fc6f383e72f42382c76e979d008a0d341ab82fd2f56184427384e905c2068472c82fd2f560f9c1ac834d07e65e2c72d867f2f4d382ebd497a11bce07fc0fa94492f3a382cbd5ce5907da395a705c57b0afe14e427384e91cce0d341ab82e106a60c447108e0b1cb237ec178850d19ae046c5b9579daf563962a24d7a91bce0f9c2bd857f28925ea4bd08de703fe07d407c8073075a01143f083590b020d4c3ee83570afe05c407980ed04f202ac014811109d25eccbce97aeaf670ffc72d57af9cde37a424d8e7aaf53379c1f397a92f5e5ec6291812caf5f07fc72e8de703fe5e8420480f91cb5208e3ed87dd10465e8abd6c7971ccd5ea6bd08de703fe5eb407c97a91d22102474657adaf5e13a4bd657af81f25ebc1f983ff1cd95ebe74683ed1cdd5eb61f3804506b20d341ab8611079a139c17081a10196094433f8e5907e65e2abd5c3f71cb95ea61fb83f301f23aaabd3c25504a15e9607c8eb6af471b8c77457a183fe080c72f579f8fc21f74bce4de783fe080c6f38e5eaf1f03b46f54de781da07d40ff978f1c7a1b5c71091bf1bcd5e7631986d8af371e5c72e578f83fe5e3c71e57998dc2390c3198e4eaf1f24dc0ff820303aa5e3c72f57978c621b62bcac7e10fbe05c41d586110bcd5e3ebc797938fc21f74371947d1cc55e463718ed8af1f5e34bc787db0fba396472b96870f222084734578f8fc21f7c0b883ab0c22179c318978f1cce50c42f586ed2f155e3e72e8e6709ce51dc732578d8dc6398abc5ce612852396abc4d7890dc637c2bc4c6d7237e38bc24f8e24af0f3a5473b83ef1b755e162f785ed1cfd24b631381d7115224b4a35577b897a5d963469222ad0f17bc1f692eca9ff18a431a820a82130b2408454cb8c3a19429cac59323fb47f427d430b86aa0c2a92bd27f2ac1480e1c085892ec944fe35e8958a24b0dbc3479222a0ab1f74a7f50078712532a0c1c03b0bf6060a7f6c2d520a93ea61b991bb2a621b4a485c06f11751e963d2890b1e89222e454941d10ba222a70cce191f52455c1fa916e9f530fe420591509c333d4c7a683f11e8914162829151225e0ff48ab490ba25e10148ab47a58f4a3d4c1f7913e8f4b0fac1fc8f3a8a0b141489f83e922dd14161e783f12d0d0ed6901862b0a0a0f9c3328505076a1ec43d487af223a0f9c3d28f2f07f2444c7b1890a8f4b07547d4820303fa444c82190c921360fc4313911928524c648908f7302fe21ec36b88a901de3eda282c3b50f621e943d491250f5e386479792571f52444c282900700de4e540ea820303fa410c864909b0bf63fb4083977b1ee64be443d86d7253a411c96382e909fe55e2bbdcfa922264c6407397872231))))) (q (q (q (ReplayFast.packedGroup 6 0x188631082e906124c246d546218fbe1f74a4091ed1b6a4a446df41d383fe01d46d780a103a636cc30885b883431f7c3ed81a08b731f843ed86ed0dd236dca378dbc83a707fc03a8daf014218740ea85ef03a65a1c3288db507ce1b8c4548dbe83a71e443c68dc481d718dc290878480eb0284bd480751112483c2dc92bf014201d436b893701d60fec0ea97a90b72074c374888f26260174bbc87e10fb65e1431094771bba208c76d4621814201d436b893703aa03ac1fd92ed0f220174bd485b903a61b8c374888f26265de447592c709fe1f7431089330f1218c418e979123b2376a499c7e10fb600646ef8823848e57a2310c7e10fba1b3cbdc8ee683a70fec71f81d3104516e605080eb07f601d436b89372f5207542dc8621104724cc7284621af52028403a888f26261b5c49b80eb07f616e447592c709fe01740ea97790dd2208c4468ddd0c423fe2411c0a10b0215ec2ba857f104647fc6e98ebd23b237528ffc7912f2a0f3c05097a904021f7418e81850c421e243c9863d0dda00649b78eb49ba747fc3768dd29ff3476476d4dd39d5e47646e9482381425ea40ea92ed0bda1bb4762862123fe3aca2dcc7df0fb60b54b64893b09e21ee49668ecc81d701d436b89371112483c05097a903aa03ac2dc8ff910454b360a08e069ff33fe4bca45b98b72208e95f88231c7e391c9b58e5090475e1496688231cfe1e6473952cda996103c20386e328914afe3ef87db05aa5b243dc8e891bfb17bc41145b9895a1f7c3ed8dfd0b7237a26fec7df0fb64afc2dcc2d52d9216e43dc8dfca57f1874966885f257e106472152cda8ce519474f8e9107ce51ca95fc85f08321ba474b485f8c220d641a685750afe095427b825110bd03ae05080eb00a65e547fc842d28564cc43748e9711525e427fccff90dda5e627fcce451d1a18cc3718eb081d701d44479313014207540758ff9081a101c7374ff99ff249ce71f86ed1cdd3fe602e92cc81d75ea449d8075111e4c4c444920f00ba02843f087db01d60f9c2108e431cda5de4374803328d2374474b84590c16091c35740ebaf0a03ac411c40726ed03ae71f8e6d11521b8c73d407580ba0284bd481d500ea0f9c206840f080e0fec07592bf03160c8c4118e3f1cda147c939482380ba208c72291bf0a3e3fe2411c49304ae1f74a1593310daa208a998ce431c9622a436d8e4ea57f4afc71f91ff1c894afe8df851f1ff247fc7369273915239ea8ffce0d20553fe67588e8d11c637b2706c05306b20d347fc4dfdaf465e2c7534de98bd617b476d8eb328ce3a7a49dc7df0fb60b543df96c881d7391c28f944880eb0284bd481d50fbe1f6c075807505aa5b243dc8e8903a700cc272407583aa5ea405080eb23fe49cc49d9313257e01740ea97a9014203ac8ff893b262624dc94e851f237e18740e982e90926095c73d8de926624c6c70680752f3e39b496384ff24aa022c0178dfca66339ec3f087dd2f2e3a0a939d78503aa017428f861d03a60ba424982570ca21e449399477266200ccbbe884f241e4dda998c7df0fba3a0c8f68e7aa4e71f7436a8ee4a3ff187402e81d305d21f7471f80330bde13947288e090ca251dc3c887991ca6391ca4089331c853826019930089cb17bc3ef87db05aa5b243c882cf23fe532a075c0a12f5207543f085810fbe15ec2ba87db02e20eac30880eb09ca38249588e5328ee394416a96c90f723952704c4e51c8624cc2dc8e5092671f6c3ee85ed25da1e444108e548b7313c42738df90282391a272d795126e24ec94e93130b72393c31986311c86394c98d852b1c12391c0ab8de509324d7c72284e51b9916e69398de512764c4c02e808b005a03a46e640eb80ba02840ea851f01d616e43768eb08c4318443f087db05aa061476d8ddd090e1aba2dcc5b90141068616a96c881d7075405091bf00ba147c0d0893b26265de407585b98926095c3ee86d481d737c40758dda8343075402e851f2f2a184402983ab01425ea410081ff0fc216043ef857b0aea1f6c0b886e9034218c49588ed91d3650ac23d8ec10d5e2234a778ee50f4e5b220d0c6e900ba147cbca85b90c6606822dcd7950c7a519c76c41a1af2a124c12b87dd0daa18f2050d7a9040207fc0ea8e491b7638ac0d080a10c4216e4bca86150c6618c474a8ed51262383c998888f12665ef2998c05d262623acbbc852b1bae139475d45b98c420684bd4820103fe36ec715805d1c9207543f0835906a61f7473b8033266209e46f786d90c2a16e2998c0f101414b8647688552ef9188605081a12f5208040ff8dbb1c56017472481d51da2147c44793130c4239dc95fc0332ef91886715805d1c923b4428f888f26265de46eb804b11d618840b883ab0c2213949aa8ebb1d2a127c2778def1c1e4b8495f40a1af5208047248ead01421b94768485f85a640aa050d7a904023ab40d080a11c561f843ee885f28fa080472481ff03aa3a54ae297952f724cc476a55c584023a540ea86311daa24c40ab8e0ea5c301d4016802f1bae4b8470153319d2a189c6dd8ead00ba1f7473b844500665df44b3884d1afa1b5c94e81d30ebe4b1a42fc7e106b20d4c3ee82791bde1b6424c86331d290686bd4820103fe36ec7158e4906b20d4c1f381a11cee5e1c20084051d5a3aec454827b1da2096c71583530fba0d5c1ef885f1c1e) (q (ReplayFast.packedGroup 6 0x37923ddc49f1bc6077412d8bcc85fb03e417e461d86b20d344af42fd800e15d42bf82fd0c3a50f4334461d8aea15fc6e287c109e50bf600382750f7656b203ac3e700ea18744bd8a9109c20bf46d58da9151136ce3f087db0d4d36ae30e83e71522138403a897b05fa3a9c6d4c7db0fba36a2244c0070b0215d4245945d091136a63e088209523187403a8da905fa25ec00383e70cd21f045484da99b5625ec003804f0c0a067430e807507ce0d641a684e91b5236cc6da8e8d08163a426d5c97b07ce001c6d586689b6736cc6db83f11b7136ce1fa83f91d5536ae4bd861d00ea001c2ba857f193e58bc91e82fc993f0d342ba83570afe1ce427b87c705c125ee4bd861d00ea5e1c6dd8e9507f20fd46f389331d5925ee03a861d193e0f9c0038359069a25ec17e905709c236a6065944c993f4acc6db83fb1d1925ee03a861d256625ec1fd83ed1b6624cc6db497b80ea18749598db51d1a101c4998e6c92bf03d4128461d81f2187403a835306b201b403882790fba1b544a88e8d1c861b9474d495186a60d6413c87dd0daa25446f2849f1c9d25463ee86d512a237b43728df092a31f7436a849f09323ac2499c0071c1a415a30ec3e70c390f6e0b5897a80eb0f9c03a80eb07b506660038359069a06640cf860b04a103ae003893280eb01d447580eb1cee208e47580072f76415a310c71d001325344a8882f10ba002405f40eb80ea0f9c206840f104603ac31081e903c2257c9188e2292bf05c430881ff1c3d03ae003879101d6415c4af87932f5606847598e0d1d89257e2bd83ad02e215d43f085810c224ac400390571d92383475a40eb8f221f7c3ee8e7312be03ac741495f8f221e4c72b81a11cfd18861d683cf000e1f842c0857b0aea05c44af86112c5e5e540ff92b1056a18cc64f86211d623b0477384e71dca1bec38e894d0dae4c6c1ef8e108c43184436d86e30c41327ebce86db1c5d257e4af8e2300fe0c64447495f834622a4447ce7b0dc638fa411c075079e1f742f588231ce65e1473c947b1d11208e003962f1bd20b542738e5c87b701d46d997950c6636fc1f388eb1b761b846db800720ae18441ac834d28ce5e9a03ac3ad0fc20d642c087df0af60d4c2ba87dd06ae05c41d188230bde101c03a81ff2562179c30a8633111e015c03e807900e60f6c6d5831b050636a46d68dc31b7e0bc4132816b192e327c0db86c10eae257a447c823080e05c403a81ff07ce100c1ff861d1b5a1f7c3f083ad0bce18cc2bd85750b024ac46e18db71b72001c1a9835707be36ac18d82f11b7e36b41ac835304f636bc0ef888e8c3b001c97440759046100c20383e70c1e182c2e585ef07460d4c1ab903b25be015c03e807f00e636ac6d68db91b7a37046d4861d115236fc33782651baa370c0e9831100e937560b586fb05e217249a481b69ba7001c04b4823800e23ac4118dbb07ce24ce03992e891d705c4302965a9047101420083e7000e0d641a98ead1d76397c0e98ed507be383c41188e71c560bc44548ed11c9209ec0ee888f84b62f22411c1d306a60d5c918831a80eb1f7c3ee86371c15001e03a800703e6396400381f31c7a05c400381ff0c1618ec3f087dd111e001c0fb8822911f1ba437186cf1db107fe3f087df075a5c5203ac00703e607fc03a8db090bf13a4b9b4075800e07dc03a882383e6397a310c7e10fb6392ca378e448a571bb43708e4e80eb001c03a87e10fbe18441d592c103e60beebc68e3c80eb0fec02f800703e6075472b8e0900ea5a1a033c7df0fba019a050c5ed25da01d63c897b280cf18e43c2400783fe0754bd480a1000e387c6d680751c46019c71282fb1c5214ac71a87b30fb61f744108e368a570bec714893b1c66101c2954067880e019c714893b1c66074c71a852b836251da0e9c7df0fba1ecc0754067875a1f842c0857b0aea05c40e98e352562182c03341d3880e17bca1881b19272483c6fe4075800e387c050979500ea389431981b080eb001c70f80a100ea1bb47134075800e07540508e1f03fe36b403a8e29079e5e540e9802f1bea13c4719888d126e4a742958e350c6203c4bc441d3800e07540508e1f03fe36b403a8e292f2a4adc71a863103631b8c71740758dda389c216946500cf1ba4716400780ea07fc05081d503a624dc36b8daf000e36d4035851f1b7e41d412b80670c62370c98d8dab237e055c6d440678fc21f7436c4007904601d40ff80a103a624dc36b861d03aa019c0d886332f3e5e5412b8db3000e06ca0d8c07503fe36fc0ff80751b5e1b8c050406780ea07fcbd48daf0142074c49b86d7237e36a403c81b1064607541f388e31b7e147c0338dab0c4236e4291923a8c430f9c1ac834d080610246d98db70c224d54a26902a836307540ff80a10c3a01d4bd48daf03a624dc36b81b105d2208c94e81a10c4236e44758db5111e0f9c20184091b6636dca32885e911f15d42bf888f2f2a13ca447c2e91266370c6d7835906a618cc13d8dbf111e096c1ec8cb292671f7c3ee95b091d71f7403583f726964b1c9b28dc28c4302840ff80752f5207546d781d3126e1b5c8df8da90c42370c98d81571b55223e6d7835906a61f7413d8dbf04b6333c3af8cc0836306c4823825704b636d4bcf8dbe9047074c49b86d703fe5ea403a8daf014207543c881a11b821e4c3cc8dc31b72) (ReplayFast.packedGroup 6 0x7fc2f38e49007238ac30a86331da2096c27280f91b7513960ee805d251e5df20d8c7e10fba51f40d842fda46222a20d8c171036213940ff860b2462109417e44e589ca387c0f080f91b5d13960ef81e901f236b20d8c88f075a01d400387e10b0215ec2ba8171036217bcbc886e328ba182c6ed81ff256200e471797931dce1394a3b8ee48bdf17bc03a8e4f0c2e1944bd78e54836301d40038939241e06c4725945d1b9a00e4a3484591ba906c649b86d71272483c1d68075000e1f842c0857b0aea05c43718ed928ba182c6ed81ff256200e47178ee7263638441ef8ec110c64c8c3dd41a18fc21f6c244882101423a34475895e833324ecad640a1834202840d886390eb23ab44f28eb31b9601d4003945d0c1639140f481df1b6e396c7138045269e18f40cc8eb50e8e38026e5c63903423abc3ac895f92be3ab24f2ce4503d236dc93a8e5a8eb3068424486051b66181431c80a103421f843ef85750afe05c43ac85e70c5e389c72281dd1b6e510472d4759800e005495c863903420d641a685750afe094472d93670eb118e63f087dd0c7250ec0d084891baa279476786eb1c9127960d084891baa18e4050800706b20d343ee8dc713ca02b41288dcb008a57aa6e5c6e705f9371e3f0835906a61f7436786d50c6a09e24f2c0a1000e04044f28dc71c3e07a40738dac9b8f02840f081df01ce36ba4f2cdcd03be372a31cc639034212246ea8ed90dd6393a31cc1a1091218e436e8dd50dc23b3a3accfed09f51d1e15a951e8ca718f46e746398c0a1f843ed86a70dba1b9472541b1834212243f087db0c7239dc30281b10c7239dc0d08e6f0fc21f7436e943b1cf518e60d0927283631a9c73c40a18342028424487e10fb606c4b4a8e78836306840508e6f0dd638fa050c1a109120e9403a80070fc21f7c3ed87dd02e2028401e81b10bea1d64302863908be2fec60689e913ca303c95085e711ae185432986290c56302c36e86811dce1d1c41746398142044c0d086392b5a24ec72d47598142044c2ba857f284206c42fa80a1007a068424483a500ea001c3f087df0fb61f740b88dc71d5a117c60689e913ca303c95086810bce235c36e86150dae3b4441792c10c6238ac76a8759208d371e0d886e7036206844afc6e91c8906c60d084890fc21f6c0d88821ad2a3aba0d8c0a1022656b405081130342122403a80070aea15fc27d860f0362257c4108dc717f6155c6054dc7800e01d44af88210962370e5ff85571831257e2a892329043001c3ee882112be370c2588c109b871f743a684b11839257e607874d180d208630787e10fb61a9c3ee8ecf247e00620d8c7e10fb61bb43538e4a8143068424480070362028423084b9181102860d8800712be09d42bf857509e6068424480750fb61f746e380a108be2fec2ab86e710423b5a050c0071b8e028431e860b1d9e369e3768e4a8143001c13a8ddd1b8e370c7308075000e51746d380a11bad37760038edb28ba37726e3c00704ea377c6f28dc71bc651742fc8eda9bcb001c2bd8353087e4ad445d806d02c9378e03a80071b8e51749938dbc9bbf181403a80070fc21f7c3ed87dd02e2117c5fd89e9181e155c2a885e71816301c315874d10423bb20d8c95f034206c475693671cb506c60d084891c8a37543748eae814306c40504dd980725e826eac7e10fb65a526e3c6050fc21f6c3538dd89b8703cc6e7495f8aea15fc27d95ad127637ea21dc0f9088d06860d0853b000e257c0d0853b15210bf66de81e91c9506860d08e5d05fa068421d878d0f56399a17ece690343068421d82fd1b723bb217ec2fd034118e62ba857f2a350ca63ef87dd0c720c1c3c342fd8f661e3449d85750afe13ec3d982fd00ea001c31e82d305de172c3058329060e18746e18dbb1c565ee40ee8e489b87371471b81e12f71068621d85750afe3b2427987a7034110ee6d4843a9b731f143c64da98fb61f74413443b88760bf476b8ee91d1236a46d5cee30dd239526d4c5ef00ea001c3f087db0fba517430586a72bd2378472a8459045200e495088d711b61b5c42e941d1be6040436a8e3704ae5b7221dcdab087620ee3718e548c7b013c9a3443b9b5636a46d587450d660bf41e7883b0c7a172c3c68dd50f221f14bc2843b0db6371a21dc2fd00ea001c3f087db0d4e36e4022843b25ad36e622c96e725da24e490786e31b5e4ccc71f4dab85fa3aec76b8db90f1920ee17e8dab1bbe20ec6e18ed71bab1edc3c64dc39276375241dc00702e21f7c3f085e7002a067c96582fd107601d417e8dc3056a375416986e31bf238fc97e8e509bab1b8c71e483b9b86001c00a819f056a01d43f087db1cee3b4c37d883b1c060b4c6f18dd51d9e1a9cb7384c113c5378e21d80969bbf0bf43058dc70db6375636f8e489b8f0bf476786e31c95370e3c8878d1b833b5c3c98eea9b731f1472f4dab85fa3aec6d4c6e31c8d0bf617e843912f725ec548c57f0aea13ca4bdc00712bf09d4ad647bb9dca09d470242fd81e203dc003860525a20bf46ed849f1b8d0bf6003860525a20d4c1ac827f05fa01d42c0834d0af615d42bf895f04a24ae400694190f76393c9268e7b12de3b624afc02d000e1814968835306b209fc03a87e10b0215ec2ba87db0afe36cc33295e91fb2116430a82290f76393c717924d03ba222a3ddc7bb093e))) (q (ReplayFast.packedGroup 6 0x6a47884497892e13962ce8ac8892f13942568497159113962c883ab159258fc2d84497875616d4bb689210e1a21c48d2959d290a515c08980ad0cfe582a244c3af07564fbc245867f087b02b4a9a4435875e0eac1d8859309e656e4245870d0cfe02b43f5440b875a0eac20583f9225110c62be95b8885f1ef43a1442981f203cc212cf7f000208c487044218ce619dc13f42fb8b9650ba0ffc071117506868688f2481d70dbc34785890fd101d6230944480db17d46ec4033806630643268d748067192c3248bfe80330a348c94007803201d472d806d000e00ccb1786110aea15fc21e40a58eea14ba050c921073d01d60508007006658bc03a82d504ea37ec05280070066415ca14861c814b05046d840a1800e01d403680332c5e0b5472e407f971e35d46be8d7b0b3e5db203ac007006601b403a86110c7a15d42bf84f680eb01b40199795000e58bc15a807500fe10c421784191b62397c72e8e651cb21e642f6805f0342399c31882fa80ff001c019834d0c22415c1ac94652f4d01b600380332c5e0d341ab885f1b72006475b893300650066019800700a602840758019086a025c0368dc70a5500660199795003218c431b80a51cb2125c7314019814a03ac31f80332f2a001cb1780750af615fc92f801900fe07fc6098c0107b214ba0ffd79b2f5a3b2203fc03301d60294050979503fe01fc31d80ed0842396220fc37123a2515a0ffc0a501d600ccbca863500ff109471e4019814a03ac0199795003201fc20f8019014a03ac019861102e207fa20fc4ff0b7213920ffc4891c9e07fc212407f8c6618d42128428803303ac05285ef2f5a001c019962f0c7e497c050807f00ea300420f83bf1baa00622f7ce5d014b02840198611000e15d42bf80a48b730284019841f20d1006674b850300311396050849709365e3a244ce9b1dce140c76044299c86394c2818e46884b077c71041b180d6068637d934b25a61c72075c0a10066001c30885750afe03ac21a81a1014b49d405241a1814200cc07584371cbd03ae05080eb0066001c02981a11cb212b404b806d00e225420d0c033014203ac003962f0c22014c31e809700da371c0d08e951bde127c76841a1993e19a2075c033083e03aa050c0330c22001c05084250c7a06c4214882300665e5430a80751d2a37fc314862f005e390c74d81a11c4910a605084290dda390a214c0332f2a18cc29541b180660284bca8db511d618cc0d844259b6202840199795084a18ec72c4425814201fc0038e6128ba396401997950c2a01d431984251c7a398c0d08e20814300ccbca861107561f843ef80a10c5e4b04214443d85aa0292214c52b092e3b420d8c52b1b75028601997950c2202846d785b90dca36ec3148dbe814301fc019979500ea001c05086ed0dca10f47688ed91c5e06c4315945d08523b9c01692b712ce12e46e18ec0887b00ccbca861500ea001c3ee843c8143017c03f80332f2a001cb1780750fba392c70f945d1b9a00b42448e490a560284045884d0dae4a9c36a44898c52125c727443d8c523b3c715945d084a4c1c2724429892e376a212c0330c22001c01686531b91108624c84971be106c672781dd1c5d03bead79160814b18f427b407f8066001c03f90570cfe0d641a6825101d2371a050c08306b20d4cb7381e92e4501fe37586dd1c9d00ce050803300fe18ec47580ef010602942569231244a154422541998a96480a019c199014223ac07780a500ea1b9c73b8e491c5600cc2fa845f0bde4a820ccc199014223ac7678da70149068612d84e4814303bc04180a5095a12240508075000e39b40d08e95088a06c474b945d1ba2390c23081e917f506c60508e6d03423a5405284ad01de020c222848900ea001c22f8bfb03d2390a0d0c0ef014239b404180a5095a122403a80070fc21f7c0b8860503323a5c22f86dd1d3618a42f38abd25563a9c3e0844281df028407788eb0c7103be07780a1014a3a540cc86e71d2d066605284ad09123752077c0a5095a122407781991baa36f20ccc97b00e60114003819881df01d407781a11cee03b46f780f31c9225bc6eb41a18dce02920ccc429012d03be05286e71b75029605081a101de19fc21e8199014a3a542128dba814b23ac6da861d0149066621e81a101de028403a8007036239b474a83a30bea181430b9367033237fc74f949d11ae1084a308ea688431854314862b0c5e3a6c7518e250cde1bec0b5882e836323ac21e8e5f034210f432888eb1c925e2c7688e7700ea001c1ac8353033206c47698e2b04f6017412d851f179a22242108edc8ca323ac72480832dce07740d88e2a887b028421e86398c2e06645488db91d4d185e0508e58887b10f4bc58da91dd110f621e81a08333001c13a8198884b011403984251ba510f636d80ee8363001c2bd857f0c76239c03f866d060e48e491284210a6503be05081b11cda3a5c00386171b6a027c114945d1ba200e421e8e9500ea375422c946911b62174a0e80ef1bd5185e003945d1ba200e421e8e951c8601d43f087dd0dc63a6c6ea961b08b23894a3485efa5765df221ece430c1601d46d9843d1b6a17bc71284c11fb117be3f087dd03ba0174bbe884d0dae147ca1d8e9a887b001c21e86691d4e1f0c72c41b180ea001c3f087df02e20eb447581b11cee3b3ca2e860b1bae) (q (ReplayFast.packedGroup 6 0x515c386867f092e2994a4389112a15125eace887912ee3e643868371004e007400a83ab0762008c15a812309f6164c24b45b988d216e439c811b14c916e608985df0bb21744013801d002a178c1d583b1004613ec2c98ad90236299419182e3030a542c265d735293d11a603683e7098611a449091a528ae19fc07b846b875e0eacbbf4469895a01b42a485b488b724842da443b8996532221ac16d02de20da1cec28f24b5040e2c888c728ad03f64a386ee80db00f40368b0b08d2116c07e8027003a005401181030b262b6404e8945073a10d400a80270046007456c8b0b0fc6177c2e880f92b461a9c34686bb22e510d6a1a863f0d1a1aec377439d88d200540138023003a00f42c98ad9013a25f42ba806d16160e7407e855715f615447f88ae91506560c21a8a38820700f40368b0b073a03f4081843b12fa155c57d855115d21d349c48aa880db16ac07e803d00da155c57d85b912ea211ca4280ad0bea1f7423591c48beb0ebc1d585930982122a2dcc0fd075e0eaca2b867f0b721304adc45b9807a0dc4013801d002a008c24bd3b715b111ae00a80270046007401e8ad906e211ac43c8977276d11ae2348015004e008c00e803d15b20274465963d14ca0dc42ef85d90ba2178ca4f866d2a1510d62c885df0bb217442f1846b12ea211ca4f9143086911ae2ef85d90ba2178c48e88d5086b542c4ae8a6480db00f41b883ab0b72232c21d856f086a01b4574443b87560ec424b443589fe00540138023003a00f42808ad908b603f41b885910fc6177c2ec85d1075a178c1d58435089e1a9c9db868d12e625d447a884708d65674a4f80ad0226542c27c87430bea5534331843a8beb17642e8801d0756536430b93e28a030eac1d8922703521d6221ac3ab007a03f41b88591004e007400a8023086a130456c93b712ea211cace811309f21ce48a18a64886b00f41ce845b06e216440a687e30fa6177c2e883ad091210d422786a7276e1a344b5914d22d61404460439d8bea0e72328c3ad0762512a2fac03d01fa15442fa439d807a0dc41d585b911960e742fac5a115d10e762cc806da81a04dc5419561155100f622d8591073a01b401e80fd0756248443891a5290a515c056867f09821232036c46900da248404ec871234a5214232945680db116c2c8839c807b116c2c8803d104216cc2cc8652807b262c234845b01fa16440a687d307420eac48f89211246484c4838871234a210cace94851f32515c01e806d0bf217d42dc88d711b62b7c29d855110ba1c3c56a81150b36194405f809b013a128c25388c10db614243cf4653875a0ec42da85b30a76166c2cf8ad528962b92234c74708d2116c07e8591075617d4490839d0ca51d662c996248e8f11a422d80fd075a0eac1d8913b22521d1c2ab913108821ea489c850315d214bc2d38b0b2b461aec89b474788d2116c07e859107561d1c2fac5570b7111a622d8591075e0eac2fa87590f76521443a887110f223d449089770b66515c2b2867f08d256e441047bb88b617d43ac80ad0fd61eec1d683ab225203f42c883a10b3a16cc490892b10e24694424959d1f32515c46a8113006a1c342f9870f0cfe12344c58a590b72154456a811507a60f544318a0b015e1a1c9c948638756123473794e713d2440c1958a9b12ba0cbc1458a2e8f7716441d58adf0f7612323f5c45b0fd617d23acc7e310561d6242fc6bf10470a348eb4821aeba2b7a3f5c3710b225dec9db868d0aca231a3ddc67f28ae25d43ccc8fd07391d661d5845b0bea03f42c887e30bbe174426086a721aa45143749141087216e43a3c921073917d622d80fd0bea194e1b88591004e007400a802309824d1456c45f588b61f8c1d5882b2275116e07e86530bea12e42ab845b095a122222dc5f5097214ac57d8551119614ec1b88591029a1f4c2ef85d90ba20eb42f183ab07622ba4337896b12ea211cace9485293e450c089845b2a1629942d088c10cda13ec3868aa92ac20e644b08a8306f60dfc28482a7147239b48dd466d955215d4336466f86e24eda336d56107322a0c1bf895d1471194e25684e509721222328c0af0d0e20b4417812907aa1d4428a46398a761872244cadd0b26122230ec59d0b6117d625683ab075a110422185d90ba217d430bc0950cc517d625c84ad07560eb422084ad0fc6177c2e88027003a00541d58023086a1a9c56c84e50d1a45143e191088bdf152c2a08aec8a570dc443891a52ac6521207ecac901fa16441d683b10a5617bc2da85b30b32166c2cf8ac115a614bc3b8854b159917be07e83ab124216e643891a5296a5672295cac901fa12b425884351579125e24b84f289cb118422f9534899347c4a2b449789ea06a6386811301c9040e1d583b110e24694ace8f9902261c3427d40fd820613fc29d8497157a13942c8814d0fa62b242d8892110e24694ace9485293e3e64a2b8113006a02b422e80b1141219fc23286930d0a22f426484c70e1a26241d08027003a00541d580230ab2450c3c88a550e3a539c973894d13c603f404b882f035220b2081c53b092e2af427289890b2205343e983a1004e007400a83ab00462b242d8892110e24694ace9485293e3e64a2b8113006a02b422e80b114121c3433f84650d261a1445e86fd02061f64461800b22862954a7392e713c603f404b81a9810a) (ReplayFast.packedGroup 6 0x189420b81a107ce0eb41d584e32202102e2ec85d10f750ff620b81a107ce007400a83eb07fa194c20580968f7708143e186668eb301b458146258ca60eb41d5850489c70eb41d584e3225a102489444e387ee0fc489944178756105c32986250342138c102910507d244523a3c23328d519b63d188d8882f0eb41d5912b0c4a0684329914907fe105a329c0f9034119461c695e28c4b06841f3801d002a025a271c4e322620fb48b444e387e60fa489e41a189c60682280d0cf07de4362272c7b12915068627281a1075a0eac88783ef220913961d583ad03420fe479584e387560eb40d084af07ce17442ec86610f861e92257d71307f2103c202912c88d3169c2c1442987d60fdc79b41af8e6212ba0d0c3e70bb20eb41d581a1035e5c5c2348f4e835f06840d783ab075a0f9c2ec83eb080611a47a041a1835e177c2e883ad085206841f5853d0eb212bc56e86a716061a347a141a18eb20f9c26181a0895f0eac1d896be885317442ec83e709c60eac1d697171e9e19842ef83b10eb213cc2b785950d4e3d44257842889c706bc2ef85d1075a0eac1d883eb09c61d6427985950d4e10a47a144e38ba217641f383ad035e0fac2018f410cc20eac1d884f30ade12be1da852e88d34d043d2442995aa1a3457741af875617442ec83e71e6a0eb479883f71e6e19843d28f1d035e0ed49a08f390a0615241d683b115522ba414a852f142a169c413847d098510362d386508407100c7a041a1875a0eac0d08f351e7e0fa47a341a1875a0eac0d083f5080244aa0d0c3ad075644c41f79148813b03ac4cb406d80da0eb41d581a108d202740d7820308160ff4204912d040a4402205c1af075a0eac894840322960814886420380da06bc1d583f107d60fdc8998205220506be20583ad075619b204ec46900da0f9c3f185d90ba20eb4206809d080213941f483ff085206bc7a287471e8106be1ff83e903aa177c2e883ad01e603b428084af040607d47df8f7b22be427c24d803922b606bc11482350d5245620d7c25900c617641d685e311165074312885922ba1b5c40787ab035e0ba43c344af87d20ffc27184af0a030eb486f87bb21b5138e1d690530f76416a257c0ed01e60ffc1f481d5075a00fc2fe84af040a3efc7bd809b046221fc97c44af875a44443dd911288531034036809d07fe0fa42008469075a3cfc20bd153040a443a04ec40d08d2068403683ad013a105c8a483ef07da3d1c8b4820303fa000485090e101da10a44968fc2882f068403683e70ba20eb41d5841701e612247a484af07de3d343e092991e9603a424f8ef8895f02b4a42887912ee515c03683e701e606842e883ad075645443e09299229e1b7c7904489880e564a20bc1a108d201b42ef85d90ba20eb42f18489082e21e44bb9457123a19fc232950b1ef20fbc1f6824f1de2080c7c0441783421224234806d07ce16442ef85d90ba2178cace949f0226542c8a18a65030a0dcc32991c909c60d541ac91c505ba16a4a2a409d83aa01b41d683ab0b6a248443891a5013a5674a428f9928ae00d405685f90cfe12341de88e1107e05fc000963914b20614505823521ae3c841f6820321c510360d083ab081a44ec1d69129226201b41f385d1082e03cc0748f331f720fec89987c12532127c89b441787560684206913b075a44a4898806d07ce17642e884171e660fec3a39132882f0eac20681a1219a020c03684af226a140420b88748a030eac0d0840d095e44d40368083219a3dd411a84690b22450c28085b5124a105e47884168a03177c2ec85d10bc6542caa68a64882f1ba420b44af8fc6177c2e8867f0d4e515c22c897511fa16d4244440d834201b43f185df0ba20eb41d783ab0a022084896840d1e6203cc25787eb0d4d12be1d581a100da123425748218a020eac1d6806d22561eec897450180da0eac1fa85011e7603b424c8fbc8a0301b41f983f50756140479b80ed09323eea3f5c5930915140603684690a021eee2e883e70bb21d1e3e08660895f009c00e8015004612bc25a8ad88a030fcc1fa83ab1e6a44f4102910488d301b41f3801d002a025c0d0806d075a0eac28084690cdb125c79883f11e65125e1fe83eb1e7911a61f385d90ba20eb41d584691e8e3ccc7a68f3d07da125a234c3e70bb217441d6866d07d20ffc79f8f4508d23d02336c3e70bb217441d683ab1e763cd479883f308d23cda280c1a100da0f9c2ec85d1075a0eac33685011242102c2da840107ea1034897912b08d244b2205c4050815140603683ab10e24694280948528ae02b433f848d011227a2336c06d011227ba280c06d07ce17642e883ad075614ac04e840b227644a41fd9131092f3d24234c7c10ccd0686234849701f201b44f783e70bb217441d683ab0cca068414b8aa8892f03e4234806d07ce1f8c2ef85d90ba200741d783ab092e2becb1e8a6501ee194c3868f9912ea211c3a38add0b261404248941b0d5253bca5191cb0cd91d1e2ef85d90ba2178c22c949f2a161a9caa6466d863a48b2329c5df0bb21744013801d002a178c011865315b219b44ba88472b3a527c089950b06e60614aac91c88cdb177c2ec85d10bc6515c48e867f2a9a542a329c3af07560ec42c984fb0922044c33f84c9899256722dcc2a706e64dea24bc4690bbe17642e885e30b72567443c89771f32)))) (q (q (ReplayFast.packedGroup 6 0x22761b6889c8db3185c2ef85d901ee1b624f7cb1900da275a30bc19f0bb217441d683ab2b460fc430b81a1152a568c0d0819f07e22b344f7892110e226cc0cf81a100da466456784bb822612ea4f7c4b92eb9185e2218617088127a6348940a92f712f44ac440d804e00541d583b11f4a048a1f8c3f112f6068420683930b56177c2ec83ad004e00741d589e90da62364a62881f0ee61ea409c816501da03c4222841693d3236c2c28027003a038482696c5103e0e7c4908871234a164c1d589e51296466439c977692f7236c2ca87af081a236c1c985ab0fba12e42c2853b0c3a24848d283af0b26136c2ab89e5082e073c4f4816501e203b44bd49e98f6e1f1400e8027027216141d78871234a13742c989e500da0d8c4a5815515c20a9c05d82e106e628724f2c9d1136e0d949db49e386be55824e5c58b125927162a09280881b154c20649a786ca166cbbd49a1933a01b4521498b91b21eaca62497b875a0eac4bd8f4907da26261fd8f328f5f1f043d7948a92f70eb41d591290912452a4b7c8f51249259e4b3854b0b61259e1b2976292c35bcc490495180da0d8c2a594950b6229b4490892b10e221240aa8951015a17d24afc9cb00da2c3a4a8c06d06c60554570956101762a3450e839912ba5c124a5c06d2332046c536493b87264f4a49aca5913fe527c4d04933924a16ba1f8c8db0b2a0fc2496c5af1253482c26b48f7a0f243f40eb90b491d705ec14d962c91cf046c0a348e18b16161c4db48dd8966113c49a48db8fba56a23acc6af220e3cb234bd11f12ee0ce4a5b419f833e2712329c4b3273d067e0cf8afb155201b458183630eb20ebc1d586531196233c438894702a6053c2c2858f015a2b74248848b0cfe1a942568a15288e0a54adb8ac88ca7177c2ec85d10bc64a94ab08399065e28e4541837b052e0a544f7950b01c206e48d3419f955201b4581836307560ec446d819f16160e043298a652cee161439884fa833f236c0368b03033e207c34b48db80da2c0c46d8595035e4d842a98ae91616168c554838106c60e6446491a32c12202a0cfc19f11b6246c3e281ae8d2f1d64013801d072655b4b6293d315063f4c0958ae88ca7067c2e885df15521d647ee8297051e0a544f78a39142a06141b9821b05c609348e4873328d9067e55483630eb2067c191831f13de2a0c14b837d072a232c438959d0d2e2c0a0cfca65033e0c8454186530f8a1ecc3df88dd29162c2a46ecaa906fa0d8cb3b976b0b0a46a45744653875a0eac0d08ac90cbe194a0cfc5d1155200544f7819f052e27bc3ac85d9075a00747ea8fdf11ba3f8c32681db03ce2b247ed8efd269e237c9438fe91fa214345748555265523761d587bd0f8e13e246dc027002a048a3acc1130eb118e61c086388eb3271408d8a650d2e1d62463c73311530dd4170488f854e0e34ade46af9e520fec20391008d2f0eac1d8873f0b2a13ea31cc35f2cca599a25dc3ab0762165427a41b7a39e054a067c53b036e16142ca8593039e27144e880230976033c31c892b1092267495289ae819f0d944d74023936e27442ef85d1002a0eac01180cf0d5e265c48e869712ea45147c588fd08c216d225dc593136e16544e889c50a7616141d683ab111e26841b587171396155c2a98417137a12ec2da8921234a1fa41e89151225e03dc2328f7c911f26dc4e2857512ba269c4d786c386fa1a34a03445f86ca55820e7c53b0b2a164c2ba83af09ba177c2e8806d16061a9c0e743e186c64a920e7c45b00da2b841d681cf22c63fcc08d8a6d07c23e2c07480f71f9a12648bb43e1875645142ba85d9003a02b423094e722ee0f844fa80f9216243e40ee8f5a839f116c0368ae10bb200741d5845f015a118c2328fef2276046c0788a6d25ce43547de94e71486073c12c909c88bf1614361806d0b0a05541b18ab288b701b457085df0ba200541d58023019e1abc50e80bb293e3ddc7c5887108be116a445c323030a0b8a42ed20b0b6920febac94928db3477436946c390e217e6490861c836f06dc8e243a1870220220dbd62510ba0eac74480071c3a00fc2fc83ad1d4e0d343ee83570bb2009c00e85e3036e0ad416f83a107ce15447d3878511ae23744708eed253a254c41f86fb1252060438e8e131b8204e4182843f1c6e07646e243a18fb6105c1d68ea707563a2400e801507da2a2494b8ed6836f06dc1d08551111629521d0c7dd14e629a42ec85e30f0a5edc52e41b7800e38740b483ab1d1217e41d68ea70fba177c2ec83a1004e00742f18e69111e0f9c2a88fa70f0a235c9238eed0dae4a7431186fb125224047098139060a0ba471b806b036e095c36186d91dd1223e3ed888b159e1c5c566485d87563a242fc80071c3a0eb475387dd003a00541d8879109f6155c2a9885d11163e9c5698ac114aa483c49c8e692ed61f1c53c8ed706424bb40f380971b89222e1d68ea70756218e74483e92f4a2a2242ec791000e38741a68357056a0b7c3e3832311763b5c6e281e7207120864d389d7203626f23f5c69728151eee1c6957a8ca7025422345ada4da16b201ec9af1552068401e8595156518961b1919c89c723dc4a54417959e01b44d9440b83ca075c85243fda1ba40a411b8f6a87e326bc0368ab28343105c0d083e7075a0eac31283fd0f760fc432984e308165dc23ddc65307fa) (q (ReplayFast.packedGroup 6 0xec3ef87db03024fe415a8eeb0f7e0c0a01fc0611d9a3a2407380731b8a016c01f83df1c2500fe1de80071c3a00fc8c843bd800e38742fe884f0773483c7d3405b80e6371407380071c3a3a240308ecd1caa0ec476b892f1c26016c43e82331dc601847668e690f8e18b483343b19d6e1bb472a407380e60ee476b4075800e387403a83b081cf3a240738ed7080e37141dcc3b903a720ec77440e7800e387474485fd007e01847668e690c5a1f1c0398dc508023adca128ee31caa1d1c4419247077a119407b8de080e718b40308ecd1cd215d42bf8073040a22ec98784fa80c3074c776857b06a60d5c2bf853b01ce3a242048e130a66141c1f18e3706360bc468e8403080a3b5c0308dc48813039c0e98eed08124cfc76b4409800e387474486190f2e100c94a8fab1271039e27a862d1dae039c20784092f4a3712073c1d309ea18ec316846b000e387476b85f101ce3bb2235ceed1dae1e5c71b853b0af60d4c1ab857f1c2614cc18d850705e234c409e846b0f9113d629d81d31dda001c70e857b0afe13d476b85f10b0a50c449b86d70ba2384c299931b07c638da2e8c1d31dda13d476b80071c3a17c42c280e7a86224dc36b8939248a039c6e280071c3a3bb476b85f1286224e4922803103020ad40a080511c0d039e73480071c3a193c71b8e55237e4da46f980e71bc1161627a8ed7081e10246e28eb700e60c64a148ee90b031b6c77144f58fc21f7c30192cb2471074e31b81d320c237120e9cf631c2639a40e9813f1d99136e9188e3688d713c470344178fbe1f74ac3440d81ea37821f8c01502e61f843ef83f707d63b5c744862f0c06179a1d8c0f31bc10ebe1da92f6875b18c43ef87dd23da1e3c27f83d707ee0ed476b43ab9caa07540038e1d03c6075c6e281ff1c6d094e7448ee3000e38741ac8581069a15d46f08253092208dc62f429186aa0d2c16e405380a6415c9739064835f00540619702833f0054305943682bf0054b4194c2813b1a445a0406d909200f61b19560804720a448d401d8b16524c93f8a8c802b00740cf83f10b3a005404e853b0aae154c01e80e1071e48a40af858b00da16c448f8921234621c40118ab30e62281a011c19f002a0fc42ce809d0a76155c2a9803d01c200741c7922902be162c2d8892110e2008c1d583b12332044c27d87390e62252a0afc01d135e275c4d98997070212d42da891f1256468c42488212b9a0a449ec8990807b005404e85570a76067c1f8803d133a26cc4c184b52db100f604e853b033e16742c593e70079027600a802307560ec420684f4807b067c2c5801500460fc41d583b1134206bc398853b0aa613ec0138113124221c48cc8a06802b008c0cf83f1007a1f6c8e285a90bde009c48f892b002a468c424899d013a2aec1f08a48813b45845468a2a804f12e42da4015803a008c01e87db238a05840af922907e217642f185a90f0a17441d68027002a0eac1d88921125621c442488291236048c27a8559013a17d4260827d01e6111495692d503722384893409d93ea288cb2a8616807b067c1f8859d003a5d044af854b0b62247c49091a310e246944d080e1071e48a4ba085df0ba2027435489d108d62872011c19f07e2167400e85850b2a164c46d803d12be152c2d88023123e468c4d080cf81c20e3c914403d87e2067c2ca89ef0b0a033c01e81cf870212e435d8958819f236c2ca85750ade0eb41d784db0aae154c06781cf082e459c1e889bc91b7165441383f1833e007446c83f111b52a862c4836515375d8c2d84a9587025bba548c3870d924c1253bc38f1f11281e0368027002a0eac1d88aa115762acc3ed859509f6044c091901b02a655ac53b836d1456257450349a1934227ba546c3632ccd26868b089a08e371c6c48f4a838b3e51e253dc54b10b929e61c3913e94e73ed4b5a90fa94db03e41064a698b5a3f2a532c11302a511aea4f973f15c202b42354a5d8b125d0a50ad03f142a07940eb9096918b0e1c462499d93ae45844ce4a59846e08c48724a2393ae2b94a4f8a22908321043f44a5580be21f222dc35908b523864708a7b16261d7c5764a4383c6075c0f28f149473001c1254a2fa032409c0ee8f02942b41f40ed90be94170384a074a09a06e41cc0ef902493ff0e144ac485d90ba135a4a8cf3b12a23d120d0c0e1288500764ff801d2b46068429d819f11b6164c504409d80da0272504c8db0b2a008a4ffd5a311b6067c1f8c3f10b2a20aa4fac9af140e527c54d49e5852a24d24a8c3ed1ead0ace3b3887b0e8d0076ad187dd0342177c2ec85d1004e007400a85e3033e0fc446d83930da6086c0708279209a2544a45882b06ee1fcc126835b20de061418582b292a314941879628926b5d7c2da48e194f61d3c3aa8af488b7001c126402388b6008a36cd3dd27b5054608980ad02a1185e2ef85d10d56584449a44bb86ea4e6a0d0c5df0bb21b3c46d819f0976185c25681a10b0a00f420b859d0b6624848d284c10db201b44f246d9833e0fc44af87dd12a2274225dc4bb0b2e236a25dc6170986238430b80f9286a18fc0cf858b095a1acc1cf8921124a21c44a386ef0dea19fc4db86d9097526de1b6823502a912ee0cf8a0709764662470c61701f212b40cf81a10d6626cc260943511c226dc31f839f124a251c377867f0d22265c36cc3770db1) (ReplayFast.packedGroup 6 0x18cc0be4465891a40ac00044178e061e8c3c5440d8f163e543c24015802a597a204c015200d0f1600a83c488030054b8443f3802a54da1f8c0152a050fae00a968c87d3005439243e3802a5a4a1efc0152bb50ef600a94c287730054b1d43b1802a1cd2071c01501c50eb600a9054875700547c94357802a545a1a9c01529510ca600a94be860f00548fc4303802a16fa17ec015286d0ace00a904884ab00543b64253802a4fd2102c01527d507fe00a937483fb005482f41fb802a14da0e9c015259d06ce00a92c083430054944417f802a49da0bec0150bcd00a600a802882d3013c8e0410b8b12167c4204105a346458207ac3652972555a073c98500eb2124ab0407380e61a3c3468c3680e733e43488c3e80df17fc35440698c5e07f4ab9405d80ba4cea033c00703ca077c70a403f9b5200fa030c1f925ad016e0f281d71c55011e079824a807f016c76b8e69007e01841d581d5000e38742ba857f1caa075c71b862f261a13ea01fc06103aa016c76b8e69000e387401f93570c5e019a01fc015007e3a9c02d8ed700c20754734860324923bb41d58e07000e38743f087df0af615fc766852f0a0601a455f85e70c5e38dc0ec8dc5008e4c4409e8e1280d33b34030803f1d4e001c70e83f100cf38dc0eb8e5480c3016c76b803f1d4e39a42bd857f00c2019c3d887c701ce14bc766806f07f20fac6e28e89040a011c988406780c2016c76b803f1d4e39a40038e1d0af615fc033862b0652105c0348e3705d20c2431390470a62222403a92451df64d5c2ff8e8915123b8c1f4817f081a3ada033c06100b63b5c01f8ea71cd215ec2bf8eed0c46019c039852f0a7238dc03a886324de37141fa92ff1d6d01d601f8ea700d6018402d8ed71cd2001c70e87dd040a37145448e5500620fd430184e91d6e09547038de1046201d443d86d70366147c12b86d51dd101d60038e1d0fbe1f6c9fc817d1dd60ad4217406f9c263bb41a9835707f20fc46e28e37063608141788be880cf019c030805b1dae19a402d8ed7007e3a9c73480071c3a0d641a68357040a37145448e5507f20fd43018ecd1d6e139c27482551dd6381c1728de104960aec1188c3880d31f7c3ee862b0f09019e01f8ea707a2018602d8ed7007e3a9c73487dd00c213fc07380691c6e07ec0338c052f6e3002034c0151cd200fc753805b1dae018407387e10fbe1f740348ee90c52395403785e700ea2b42073c7b10f8e3bb42818ecc80eb13fc3ef87dd0f0a5edc565406f8c52001c70e87e10c0617fc74482b31dc501a635981a306b20d4c3ee8e5504f632d2030c05b1dae00fc7538e6900de0184774861f00d223b49a480731c6e01ac28f8e5480e715ec2bf8f050a7214c43d9832880d34b1c1eb8e3700d23c147094061802a01bc02d8ed7007e3a9c73480071c3a1f843ef857b0afe18a403089e1261a179c77585e90c063a249578e07077223949638e371e0a07fc29c810b0651018600380611c3901be02d8ed7007e3a9c73480071c3a2ff4030c1fb040a38dc6e28e55258e00c4970405b83a600fc753805b1d9a0fdc30d8e69000e38743ef857b0fba15fc0308e370c6a01bc4b18307269e1e9c3c78dc51dd613fc0f39439265a2232037c0150fc200fc753805b1d9a018471b863502e60fdc31f857b0afe3bb429785030f2e35bc39287c880c30fdc0038e1d0be2076c03580611dda50c4996934a80c301ac0038e1d03b60fdc30d85f10c625ee43c894cb036a24dc174929d0759016e01f8ea700de371402d83ed07e63a2475b94291b55016e734805b0f660ca471b8061007e3a9cbdc863103a501be734805b0f660ca471b8061007e3a9c30d80071c3a00c41fd97b90b9618c4774806f25f650e2037c0071c3a1f843ed88e5248a249c11486db0d523b8a02dc03f1d4e016c6e283fb000e38740188eed00c2186c2f8863f074a05a43ed87dd00e638dc03792ed1b82039c1748075208e46bc771888926921d343a492450b9235fc343892681cf00fc75383fb000e3874018861b0be21f7407381050eaa03d4a1c929f253504168d7874d1a4503d6114863f1b821e441fd80071c3a00c430d85f1074a05a43ed87550e9650e447292452716060434382b524563b8a073c7db0fba35fc3a78d2080eb001c70e87e10fb657dc11484e7242a3a22039c03f1d4e395400a83fb000e38742f8863f0fbe01bc9768dc10dc61ba477490491dc501be1fd80071c3a017c018930080b73bb40308e6906b20d4c039806f00b607e418281a129ad016e01f8ea71c6e39a403080071c3a1f841ac834d1caa039c3718ee900b63a2403a8eb701ea37841258253288a041422c887b05f61d9a02dc06f000e38742f8863f09ce3bac6e09477237a24e4083924500b6381a073c03f1d4e0fb41f98e891d6e50a43748ee280e73bb401f8ea7000e38741ac834d0af60d4c1ab857f1c2614e428680731c6e0c6c49882f107da0fcc7448eb7285239541268ee30466311a039c03f1d4e39a40fc807117fa025c1f680471d1101860038e1d03ca395201fc0071c3a00fc0308ed703b6136a030c03f0756075473485750afe18b498684fb0aea15fc9ab84f6807f39a40308ecd007e01cc76b862d125e13a49ab8e131c0e081409d8dc480e70ec401f82fd1dd201cc3f087db0db63e34771407388f6160202dc0071c3a))) (q (q (ReplayFast.packedGroup 6 0xc841b68591149e29d48a1811b05364802132c1670e1a09742e985e50f2209943a1831d05a20bb2441d5bb2ac10bb617689ab155e29d44f78591154a2adc3f8c54b27d10bb6b7689ef05da264c508879d143d0bb61769561119646943f889cd14ba27023f8cf9915fe2c543cec54b00390d162a387550f3509963c881670e1a09740b9817702e22a3c1328a0513562a94514854b068a0c741c58a4f09ae046c439886b1086051c0a5812501060c6c3ce820a84cb2a3c0b385e10bb609944f783930b561fc4369881a84cb09740b38265151e1f6c0098175004a05dc176831d0716048c1ad87f1110628444e08a3514c20a1c08d8fea91072a242a589b310c61872176ca7f0a96268a132c79105d21cfc19341679566059c1328a89002600940b88a8f142229844e08123146a046c0a6837f050e084c7ea8df71fce0e5415c92a884cb059c559888304ba05c418e8a8f142229fc4e08a3529da0d840a6828704260cbc46488cb10e20bb457f87d3083e5214418867f046e099481b42ed8fb60dd448d93df23bd059e17687db02ce0dd48ef888327be246a0b3c88304ba0c9c5598a8902ce05cc0bb817107162a3c431898d136624e409b940f063603b43a2820b0c7e152c503837f13e926ce2c589931332274c082c287065e0414464498d9512218c41289390b16523c4dc4939ae9a1a52431c921125621c4424839906fe28ac5124825871605cc0bb813727391a564dc8a5b141a28c4143969c85db220c12e8013004a0bb4193812306f20e2c4f791df104a381c4d9886285db2a3c0b38ab304ba0c7449c96ed0732234447e82ed139a152c2c4861c85db0e6446888fd0b16152c30e426582e605c480b85e505d60bb47fb903502ae4b647c882652061059e559888304ba05cc0b3817702e2285c4c68361151e2bdc4e38a3b0b160534143821306fe0e5446488cb10e246948cc815509ae044c08c8115015e299c18e82e5150a0dd458687d3280e555c41886950d0e08dc37f8a2295833fac87e82bb206d2afe14a832e957b1a3ca034abb8b1216c2559c88304ba2814555817302ee05c45478aa5135628a42a58345063a0e2c52784d7023621cc43588430296051c041812504160c6c31f8aa98e8a5b5a1a2c58b1556152c53a832727d22adc4f78375155e0d144c3c8fd0c390d163e9858b0706084c1b6814d130e05cc0b3817112ea0d14a2b82a305421a54343861d124221c40a9973f136e00d40578237144706b480b488384ba0c8c1908883140a293c53a8aa506ce0a6c4d5814d09ae211c5478a2904260e0c1a287d50fa62adc5118aae951f05cc0ba838f135d2a261af836113f9220e12e83230642220c50089fd132628441be8a478b16236a441c88304ba288c1918321148d29262cf880a948f0d844e8967d14c2270453f8b072cc228d4ba7814d05361f5410992a8944705cc00d802502e2207cb62948b209a1ec4076820a93a30d84b3e974513a20e6446488cb234621c45118a2b1506135c4e94a2b89ae2662511ca4b14de159c5124883804a09740098323024617842e9817106f227bc35488272cfa274487e8feb206e43e415d8882943b29844e08aff0bce2c1a2b3c7d504261af42b34a1b8f66522a504c59d250125963cd8965065d27be3ee839323bd09764f796f52cea176c2e9825c93472a3c53f801d1345281e51a8a47003a26624fac39912ca1e7a4f7d6f502e605d44f789d101da09e413e83912cf527beb3a865f2dea03e485d84b709722b124ebc29521f127464e889fb052a28a24e8c289051e28124ded0c71ffe0bc483e425d812a198212dc6b314e6097412d8fac9367174c2f287db0e8615d42bf801302e2008470e8e55046208cc6f08ee328be13ea033c5db0ba6198a02dc17302e2016c7248e1703b6387a02dc17302e2019c02d8e1a91ef05cc0b888f68dbb202c36e85b2935f038413c49a1a03e077c835499d82e605c45044997a08243041188f7093233c6c0ec907c92df1644b15945692c71a941bb971892bf12dc9cc494ba8a258d249cc37d06fe289a49bd45112f924c61be88da925f05cc0bb838b026e1de418d49278642197c3e748e5852e4672470c7312351236e1b496768a6314bc2988745024a4b6a446c5a72cd5220e3478a6a90fb20a4908462b8c560cba38bca1713fa1c5c50d486393fa046c4c948418f52198a41dc4b3248520860dc925c902b09fc17e8278892f12bcb7884970f2f10a479842b3854e25743ef800708b60acc16f4785aca256723b6c1f52ae51d9e1bf82872da112a61e884a88e97088cbaa4747919e0cba39ac4c509f51c96143896c8e0f15042d8453389aa04c429946d78efe1dec0be464f8a82524231dc235065d18ae93f85b08c3f0e0494988771519186e1b29358833f086c0cf4617843648a40cfc27923ba067c12546038cfe58420dbc363036e2a322fec871234a46e2028c4f700a213ca2fac96f08cd17be2d388148bcf0e042f1c35f0b2259da2efc5690a21176643891a52b3a470c3f345d1847e09141ad45c98c561c1c0be45bf8c4e4b84a1c45858966256a167c7fd0ade20648ef8302807300e41674581846a02fa2bdc73f2b9e584204fd057013e123229bc1af2c85147e82b960a8a0f0ddc391872f24221a6c0be417f8c624844339817e89eb046ca78814e89b701e491d446b8ce6) (ReplayFast.packedGroup 6 0x841cd88cb28a2263a537c68f097216248744a6b8e625782533c3750659297604d887e8db34f6c36c9171080e3d3252dc37d26a529662c6861a94a717842ed86d2949f1b4cacb4a4b86e63e52520c8f3128a1bca517c8cd0a7657224e6c38f12f526460b98171145e27344c84a3b8312528251ac597100128c60c883f2808b08340228208945b0ab49e0463d83e618f2515c62925ed1f463e683b50fa128a626694048e2f0f3423cc47908de13642c140118022003409c4617808a4b5a16dc36f052a5b7c3f442b38b3e54e2121c38927f6086c13c922905661acc50e822b281e090c2cc87170c2e0b6a38bcb2316560e0444197492609185e2c8861717b22f7c5ee83810a824c1230bc5910bce450c5f9871717e116665f18b31183a289c60b42db97ee2f845978c1b183e0e042cc4243a81e0e249fd821b04f2071430b8a1f04860d6c91482b3143a08ac826812f122e522c41582db17c22cbc60d8c15144f1504512c4b910b90b6e1ae8a25165612e42ce92232ef619fc59383b10bee093c1de82db0a6d28961ae8591144a2f7c25c839f0b3a488c490977b0cfe51445ed83b12c5e0b6cb054a25824a2894608811b0f0a0ec42fb853b0a8a0ef43e7865917fd28962c88a2392520e7a2ccc88311b5090e1c493fb043609e40e28617143e0d6c121835d018e030406580ad24521acc50e822b14460f7c826831502ca1d142cc8a25181a2cbc60d8c1f0b1e12f4b904a25944a2c9cbbd8b2a944b5144a9a897d100a1a346074a2397ee2fbc591868d2a69287e1c487df0fba48a43f0821b04f247cc0d9461787120d2415682af03fe185a50ec389043609e40e287db06ee2874b2381fe943b0ddc3ed83890436498c30b42b386e60aca502c363250123862d38771103e0e4440c45d194b23db213ac6a508fa09d4127457b850e2812244c0070ba110a62ca857a82d3001c0b443ff87f210a21a7c3ff09110c2e1a7830a8b9305dc2e4488f8b2a2382299c5a90a65012602486b088b70c7c44743578b2e5d420c1c2bb03050d461a88356869b0d3422d4a178d3a52ea508c3672d3d28361b891b8835b05ac0d64a098672593a503c367207928161bf93d093c30d7cb1b49ab86be500a4d1c0132c2d0d4e18f8352933300dc8c3496f8bfe55d2166c0070599258e1bb954286af0d641ab494b8b4e49a43a586d691ff169c36b881891a7207ca3848a7905624f2441c5890b162cba132c37f0ab6157c25388a711fe0ccc469425b86ee1a948bf424984b63f3c12c90b280432a3c4f0817502e20924b8c824f233e0ddc0108171049e02b4b8c89ab06ee2abca42887912ee05d48cf80cb085e164446a8aab1f321c3443a88f528a2248454c8aa51356004c01281230c9e2a742a984f907662452010c42f015a220c132837f01960082132c88302e2290451a894b0b225214513887904ca25dc46a8a3a84932a3c4f0817502e219fc12489a3068e0dec12580ad12de258c1478a2d03ca26624d1c67f02ea05dc4b7897b8fb65a624b7c99d06e610bc1478883148228d4a2b8975108e28aa124c67f151e27844b780ad04922abca9a89aa849309240ba81770fb6258c1ad8a9906f626ac2c789ef154a268c4bd8ab692df19fc4f0817502e2092c1bb8373155e26ac4b78a4e93fb0e441ad40218026006c01280212e0e07942c58ad892970d8c4a549e1940a059c14b89d893a71b8c36d861a933b17842e9817502e2092ca36971890ff00dc43f929a83cb163cb8341d782e626740eb909103b643d20ebc1d703ca42b24e8c5db0ba651824e6c17302e228bc0eb81e31e1d271e2cf93e093830d8cbc142f182e6424480290ff14e60bc451349b9877e536227ac36309e926ce32489f4934728a435e8ab69327162430d498d86c6163c0a9442f885e293a497c59b06e216241cd9783239a4a0494188cb02261c3429d853d10e2469427c89e1290a0efcab189e6904b0dc41cc4265885e220c49782650bce135c578871790e224843274265925e0e2c217888302e605dc3b989ef04ca0c6c1bc81250e2e24ac41282d1119520962c5836302e20e64197833928a221a408d864f2c5a050c0f189ea8e2f21e426b442f910605c45308a6b0e2e10bc490892b10922a3453789ef28a20de2217c42f0c9e24bc52d442f94960df42c58363085e558420f97070e1a232c468867f015a21c447e91990226209452b85932c160efc2fe8a5314b614f4a48482586c605c4265894b13f91c5e5308a6b1106162c1b18a67104a292c1be87170a962822412ca671106298453581710a96480c537882514b627bca48837928a2248238bc59106c605c41cc842f083e5c1c465823528a21c5a49cc2952dbe2442410c31d1041220e441828f151e2662441c9cd13821624431d43f065d1e9e904974c8d2b1f143e0967485db1ed43dc967485a321c426b426582e605dc1c6969684bb1624aab416782ce099412e82d1142e1cfc55589c714ce0d845478af71476135c1bf82870ec50b4612e873102cd09760b3825d05a2174c2f2831d06421d0a168c25d02ce1c3413282d12dda0bb419189c7161a220c542442fab760e62176c25d02ce1c3413282d12dda174c0b985e502e21d0c21783790f4e1efc1058095151e27bc50e803f10c6477c0ac96b705da27444c942ed8b16193c34a42d1955628144d58aaf0646)) (q (ReplayFast.packedGroup 6 0x23dc09589a5024a270c2cd84ff07520e941d3892f1392138c82680d101c2266c1bf894b139e0cd42c389b511f60e644649213120e12aca9f96d291f70d7c1b0899f0f7a265219ac3a9074e16c447d891f066e0cd4460492f8bb6275422d95b3133e273c2c4892e929716241b288fa8bb712e42ed47a78b121e9c46a494587460ea41d38e871d0a3e72497c35f11f5242646888fd291d23fe352847d09e24b8a47dc3a9074e2a6c19e833f1f3923de4e1859b074a0ea428892071246523a3dfc7bf0f8a1ff2474c31f085d235e0d282f89177114c01246a7ab3a1644474461787520e9430b44e393aa1a9c4dd44a5874a0e9c32484b70d7e465c27184a4915354fc250484187460e9432484b708211ef639f847c8bb716941d283a70bb51ec62c788da8ba30ea41d385d08f0f5da4a8686f68b1b0e8c1d3858c8ec70a54a78949e8e870d8c3b191428ccf0a3c1b284b30ccd1b7635d95388ccf1afc4ad458d86ca163433346d782562782353c3810d4d1b4619890108d4f0ea41d285a30e9a3b7c9494695854e559a333c68d26710f8e1df83e30e1a52bc2b9867f087a4a3230bc409121214422f2c70d0fd219fca5745e182261cfcb9945dbac461aec47d45d3812a51d22e8c58d0d1a22fa29bd5df1369146e2d4924e8a0f0dd439992f0845f051c117879a8817102c4d044ef8e1a469412e448381c60592235c54b2e5110fe14b832e886f10dc8a083ef22bd10de20383fb225d10be15388a88857450cabf91b088130e9c1d488bc88030d7c08d83ebab4e053a1f4c37124450f8e2c980e51f32044c4ba957d24390f7e7c185d087af19540c2919f12de42bc10f872700490f1600893108783234447e88c923460e042cf85890dba264a1dec0e104f903f607e89728773250c4a291a3234a56d21dac68d14b10ec6962818086a707d430b401380262872194c01311fd0c0e009894a85e3004c23542ed80261b5a0bfc01302fd0b5e009850684ab004c29b41af802606ba0afc01302bd0056009801484a7004c204420580260f120ffc013080107f600983c083f7004ca6f41d780260faa0d8c01307d1068600983e282fb004c1ef417780260ef20bac013077105ce00983b081c7004c071417180260d4a0b0c01306510576009830282b3004c12a40978026094a033c0130409016e00981fe808f004c0fe403b802607ea014c01303410096009817c8043004c014401b89120672009c021007605740ea89d1003605740ea801302e205dc0b98f01012e016c02380210076009407680f903ae0e2ca0791df0082146c16b8067063e048c0d882bb2956298425e8a5680cf008401d815d03aa299c415404782ba00ec01081d506561f0c192817302ea05c40bb8f0100ce0dcc023406782b2057403382ed02e605dc4fd8a01034a1afc8454159803605740ea801302e200ec010832b0f8605cc0bb8f01012e019c3d687c5064a17842ed85d304520bc4a6283b501f205840ac9611263a26e435543b5904e00ea178c15d03aa00ec010832b0f86019c02d87ad064a53148ef8375104d0bb61c795f280cf2a3c529402182ba00840b9815d02e2285401d80670f820bb40ea80130036264485e902720fa431c04b843708560f9c85b90b9268601ac99e934a80cf05cc0ae8171142a075403342ed82e605740b88a15007607542ed85d310810b5e0ae817302e240cc84681db21e5075e0ae817302e2438c00081db210506c60ae817302e23f547ed81db1fc500ee01d817782ba008614980208077432401d815d03aa05d40bb8e5526f105de01d8013004a05dc18f812282ef00ec0ae81d5064a0b5c15a879102ba07540b9801b02e240dc84881d72b4a0ed447b85fb0f8e22ec21590ff21e20f9c0d890de82cf04f40a08efe807705740ea81730026006c0b88feb206e075c86495a50076059c3c887bd0f6223dc87f82bb0bf61bec38e8955248e025c1f38437264643520b3c15d02e605c4ad290c903ae424481b81d50bb6174c00d80250cce4e141f3843f0856435487890df268601ac31388d7253a13bc1eb934b200a13fc9c090fe82bb0bb44ed892f02ce17842ed81750bca05dc5478483085e0ddc4bd89ef071605640ae86d10f0e0bc2217c48305da276c4978167002600944ce837302463fac0b890370ba617943a189df085d120e176882b125e059c0ba817727be25ea176c9db125e059c2f085d302e6004c0ba801b004a05dc0b889dd2392093c1258123068e0ddc4f38209040e03b435390c905da1ea441386952d2e413424191a902711a56497817502ce27748e48013004a048c34a82ed09f1279e0b8892f02e6004c012817502ce27748e4812304960ddc21789e7041603b41278a8f0bc2176c2e986a708b227ac3d69689104d27ae4ed892f02ce08a40b890f51ede40dc7da85f114b9279e4ed81710f861ef456049df857643f24eec92f02ce174c0b98013004a05c407980cb040e082c191865f0f8e1ef409183cd09f1276e4978167045200824ecc7712989263e1c391aa925f277c4ee89f313da276454789db131e0dfc2ce892e93bb277c54789e713b627b44c7837f0b16236c4ee837513de27dc2cf8a9b036e152c2a0811313e2223c4f549e786c6263a4ecc295004124be2c88a7513b2132c4f38365239a24bcbc192810e1a27ac089853b2ab929d61b281710452) (ReplayFast.packedGroup 6 0x162c4c9458d8f0604dc2de433589c600142c5833488db10242c68b11000a152c2c685c315e613342d486a708da10242e28b108b871a9c271858d1572102458880050b1614fc19a446d89c6163455c8363000a162c0a683a9074e2c5c3e9846d15c61a9c30b446d8b1a2c5c002859d0fa6138c002858b029a0ea41d38f9d0a7611b2204c58d09c600142c5814d07520e9c2fa859d08122c5c3e988c11f3a247c29d949908da2b8a204c731000a17d42c6859d09c62ae41b1858b081212e42e1833f25062b8c14a847d14411c2e2718363000a162c0a683a9074e3e7419f92808ce70ba403b89bc8beb19cc2fa87d308111a9e2ce80048ce70e8c1d2881f2cb2165400a88d9291624ec4b186730ede1aac3048079225d17d62fa8ab1094a2a2c3b994c50d66138c002858b1321185e460886f123e25aca4295630b6511b627183710fa600142c5814d07520e9c460846d10de247c4b58113290a16cc7cc87e9015a12b4386867f269917d6271800511a223f42f7c58b073d174600283a3074a192425f88ef0821102627180050b1605342ce8409073d17162ca858d0fb6138c002858b029a0ea41d385b11f3a5254490833714e221c40a996110e7e044c2e284fb08e62b8a2e3c5a7099a16543ed87f924221cec1a3832927fa206a2e2c0050cfe17d22e1c58d000a17d4348867f14420ddc93e458d800a138c2c583a9074e4fcc050456d8e72578203cd22524d601e482645178eea1dac0124005954e138c0028b09151a23248d180051612588c553450f8226223a236c4e3029a0ea41d386a681530bec37c4005800a2c040548af9154e234c1bb8a13052a138c00a95b315b65b9454040a9800a2c04553850f1502138c1b180a915ce151c2368517121e2124197839906fe28dc00982951425145e55380a915ce151c236904d024a0ea41d285a10a2111b6271836301522b9c0708a3708da0dfc80e450f954e02a457384a51192151c236c5a107520e941d39213120e1444092904d0a1e03443a282afa98e12aa102c38d0efa2072054c0a9298a001458082af0e760abc236851709c600145808205154e0d8c40f8af90152169c0bb8025146e18cc95288cf11e21334297853b108111b6002872916010abe35984e3154e0d8c054856d08da170c269870b055e2a042c6956088db15b4359800516022a9cb0784e307460e9c33f86a10d3e284c56d82950b1e02ec2598a4108d9170e2b686b309c62a9c1b18177146e163495245c189a654422c6c8cf128e232c479800516020814553881f15f2138c1d183a70b2a200433f858d052a284c23e8adb0b1e12cc233458d8de61bc43248ac72bc212cc56d456d800a2c041ba8a63040a1fdc55380a909c613342de8125026e2a04028837d2e9e046c5174517840a001458085a70ce615b4b0787f70a2d15b60028b01040a169c3f78517899a4ffa102c0a90b4e20641a385ef000a2c043ee83a3074a13342ca87fd2422160c39d872905e223dc9c640a98f062a043a280a9024a08145318aa723a622dc46684a5807a138a102c0a90a4a14a42d3800516021f742ca9611281248dc17640a9800a2c042d387710f061654266877f0fba41342c180a90a2e03445538af9074603740708a37051e1afc25290d321862b1c10283268a2f4ffc07086d2800b1f7427183a50fc6164455385ab072600143c8851715ce58f4531856d116620ac49c8819103624f450987450efe2a047d4837d01ea0a642c69707083e1c3417b8adb015a19fc09295e12982413447191128b7b531426685ab133a41322b6c4e306e2164443788c912d65c6c1cc832f0fd202b41bf82350cfe272451b4517800a2a9c27183710b221f4c0a683a9074e168446086171192049482680e1254a28da002caf90a2e1acc2b685a115ce001454081371119001655384e30b221f8c2e385c5000a17042de85c306fa163446d935301ea1884b83456d954e138c2c887d3029a0ea41d283a70ada174445f884515b619fc34784a1142612b425b92e3077e2b1a28bd4c50e8a1dc457385a11386145c35f8125146e038482649cf8d1a0a3c30d49c9a5ce284a4e1c4e30b221f4c0a683a9074a0e9c2d0856d0a2e211409295230955185e2718591074e0ea43e9814d118225ac1b885170c2e26ee3ca87e68a2f138c2c887d3029a0ea41d283a70a2d16365538b0109661632271c4e313852696260928c8bb716a404b81648a6f269446444e389c6152c2a089c9137614dc2ed89d50ee226c6a6286b3132312e44c8453789c615044dd84cd0a9627242a489b10a76161c2c489cf0e6214da204c409124126e6407817e8beb0e8c1d38587097a17d4a4d49b5877e13042b9848a935b150457542db8d1e0b6a34bc3650b121a5c12e4991873e23e44c849a5a346588a4d0c35f0db921062a88841158d267e2d384cd0726025ca628165133b5adc29c855111c5266e46888fd004d26561c987832ac9264e2ce833493230e941d3859d094125be48e82872d79252e3ed84cd0e6249f42a9965c91df16d4477892289c7270c27185db8bb626b2271c9d509c612e44e144e389c626ec4d689c30b6a0e4c4e1859d074a0e9c48f892b242621244a584a101a21acc35f940f13362694914837d2ed226524a5c3a5074e1674251492fa9161494296915691f7037406c802091ef139c89744e3935a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bca4c4c59f14a62622584cb6d170a152c534c59f14d12c1e3468c7e960703ac6c845278b520f64293852d0b06531433c86d2960358043314affaa0a055229ac7ad0f8a14d257dc6bb13fd2be635986ee90af215c27d49ada34a26b257bc3712ef52bd6864909b03ba3cba579c1e7206d2b965728000935b4a2c4d64af1927e1b4a577c6bf150929ce0f481dd2159078e0f481e320e509261248a7295db0f0c2224aeb8a92152c6594ae98b2a160a573c59d24852b96851908303b6438a49fc21f127d0a0636a945b05012b8e2a58d8e95c31fcc34d896888d31f742344adf8bfe590256ec56f26692b6e1aa811103a52b6615589ea950f1be45434ad58b4e1c62569c55115a5235646a8b56950f2a1c3694ad380520f6432b844691ab2d6446a8b4895a348c4bda8a7f841a29fc1034acf841653fc916440b881640b484281db21d92b3627884469597000488b81db21252b260c2951523911abe357910683bf3bcc0ef8eee958f43c47a981dd21512b16128860b049515fe2bf870906b52b062c485871975134e26987092a62009255cc36b06d22e1a55bc29b02360b02559c4cd0aa63e9251bc54b1acd0eb62d3869b0d420eb4176926888a3133441588290e7e58442ca85a70d361a8427984f705da114429785c1146d2ac60898290954f203c5534aaf8e822902556c4cd0a5e01f498e40a58aa65664266961110a627ac1ec80a495572a3465e465983261cdc32c94ac83ff165c0ff4aa7942e0bb2251c59d089e12c42514aa582ee0c0a4a8d5e1035257ea448ca9906ee1334a38889112a1214e2a984cd0b2a0ddc398888f24fa11f44294a9f8b12162c5c347758aa65adc28bc5530eea145a540c78315012a761b18b6894ff181433045218a4229fa4e6c21b13992a6640f893a95272da401e8cdc9123209c448859500a12a3e2c58a8b86c6129251eca3d018a0082544c35f09492a1e10f825093fb1f7410d89fc950b167441d4a818a6a29fea6288e320990c1e1d6830694eb56ac82641f3849e09440f98f6094e304045314a6f83a60942533c28b065d1a5618f869494c70a9c18d4a618d461a740124a3d947a008252ec73308f929663db87c505c1295e00395809313202c3648ca91f96324a1a7cf49069e26248944a53870e5ce2510cced1ace4f0c6b44483871e120a4a8d6b7144249f221bc43712a129469ff8a168a2f13340d8851714830f1cbb94a3d83a6411251bc3d9004928be29d96b694431a8434d8516943b5d3c6854a19834a0bca509c74f25ba3f2a500c4d719fd27ee148928505c527de0c291c9049e1fb4a8a49f386ee51c24f8c58f0e85205e23682788edf1cbc0ae42b791360d7c1bf8213056e5a923b4c36306be2d8a391c81f11b2522caaa876885af207c39782d70e4605dc3b788168ed31da40bb49ef8d7e4baa4f6c58b0b0e2e524f5c6a10d3600924f3c3210e66529a4efc6bf107527766ae970d1a2526764ce8c7493b755dc4bf49d58b9e413a4e8c67f0ae1272620683551f51270e41c88f6936316242d99209123926b643891a0933b31c43a78c46932758bc248499186e610324b0c5a52a71255e1c0837d1a6525163ef926290f720b443d490f82c2522a388d4c11f5100160028710835b00140d64901800a3ec241ac0051069002e002800a907b001441e482d800a20b247bc005120123be002938a91870014461482f800a20ba41cc005107120ce0028832917f00144ab488d843a05f2425c6490f3d21068d287d32d5a1f942b18a108d8b0e0c8d846238d8a201431184a08fef528ca77831d00ed1fbea92895d02710dbe1b78a6e8efb0efc2ac9732881b53ac206476b8b162e8a2f2c5e50fcd1c2e153924a8dc32dcc8a18cd68d4f044ca55466b8c961bda30bc911236a5da22fac55b0aca1cfcb0884f90cfe215a1d4c3750cfe1fb41d445d1897e56122e2c21b0cd608ac35980d11075170e25c851b851e11aa236c10d08d9138e364953887830a3c1e0839c894b0a3c1bf928288db01ec09c442d89621b24b90442786e20fa4b9586df2e41106e25c912481ff21c48d2800506e21644ace8155276e03fc01a931488131644437896b136e515a1d4c2e502f258821d3c3c12b810e964b0949a8687192425b9196866f0f24b0543358b2606bc1e4921c800b0cd4002854b08da138c002858b1362102400283350b3a0cdc556853b08da138c2c5814d07520e9c3a28783150e0df41d284a50a36232409288b311820d0c17b43a588da0cdc00284e3074a0e9c296904d01a212e442540798c6e01e219bc409000a26b419ac409066a2ab4236839309c600142c583a5074e1674385899109720a3c14a86b3109628f450c80d124510cd619a84e3000a162c0a683a9074e1a9c7ce87d3067e0cdc54d8ab087470bb44cf4335800a167419a83a2883302b4b8343a3800a167427180050b1605341d483a71f3a170c27180050b160ea41d3814d1f3a16c448f8907074a174454983a3128a3b2c20d8ea487471744549846d07460e9420c8e8f1cd610cc2168e931d161e4c3708ea1101e3a6220cc5d1152611b420483a3084e39c420c93291d523ae437087931d7e203c7634427800a0e8c1d483a50836109c73a87932da63a042908a9e8b87170c1d183a51d863a7473e841b0ba22a4a2e1c4e3000a1a9c2e1873f292a29422e1c4e3000a) (q (ReplayFast.packedGroup 6 0xb162c3859d29322484438891f234620a41628451228610ec48d8c8c88a3588c5ad443b925621245468a7b12363242162c5870b3a5264495884906fe10b428d891b143904264958363296d0006000859d1532002c16281091972051461342c595321f6c0848cb916a2152c2c5836314f62a6c643837d0efe3252084c51b151e2e62036c06d125500062c3859d2932247c90987191256212449088710016000408482c516962ccc214c3612ac10b16a4f803d1845051614a846a821300042c3859d293224ac424800b06fe5d3c54c851b0b2a0424b08976918790426266846905f619d422b86d30d560364a6294090a4a4132000c5870b3a526448f92130e3224ac424892110e2002c0848001028a0d8c8a19561190105165a589e3169100062c3859d2932247c9098719124621ac49088f3000104260058a990b3a161ca4c892b1092247c9098719124621ac49088f306fe5d3c28d800116ce00f466d4001899a16542348963045201dc227839315321f6c2d496110e7e114433f86750d422b8429d8551264a0bb410e84c3076653142de85c112f613ec3599321024a0b140848113094205140008acb07de295220ec28f232907b635f8a52810b4694a2b867f28a2016c1b9819114dd002e00584292dc6167404281ed083a354c8928c52883b16743c885a909fe069c26685530876113c5c38d6918b6527c43791a324261a1a0d3c44f0b3a16a43b889d90d66526448f9213034d02162ce8085194507b600584292dc607b45bf8d53083a14ec26694051a22099c6aa86c913fd099e2ce87dd12660e7c4908871234a56748a18f990226338c386826709f110766a9859d2dc616bc496891f1242338c8d18871290a56740568113099a154c39c84f909ee15d430182678e72154c26685a907261dc44ec8aad0a5e0fa418c8633083a19fc38887ce83db1e44b7184ff03da099c363843b8fa6113c2ce9499123e24848d18871234a45845c4814d28ae3e64ace914311821a4c37e811508751b1e53c8d6884cf14ec227859d0b521dc44ec86b32932247c90984a1079e000a0f6c44f0b3a5b8c2d484ff0b5e247c8d1921303da13342a9868717125b8c227879104cd1a1e1c386c9101a12843a2938284cf1674496814d0b5e24848d28871123e468c8b08d690fa65674bb694571f3a045437e85f3087507b62ce85af123e484c22785a90ee2276435981a789420f3c2669414801710a4b71859d0016328c5bf8a971aa63544b1e85b30a96338c48f8921124a5db48d1889f10e246944a3870d0e2a1c3c8b094852b3a515c6aa80ad0226046408a867f0b1a34441c181a718a6084c05782350d0e06b4133826901aa1b1c4e141a7a9ce217c5f7400b8b3a10a4005808599562bdc5a6400b885213fc042800b0a962e146b287eb18b1002e227859d2dc616bc48f8921242621c48d296f703060534a82949f02aa054c62d8a03016e02c408a87d30fd23e743f386850d261c3c3ec88c300161b1c06a8ae683075cf45c34085889e167421496e309fe08a44229499123e248449291a310e2469444a916114422e2455a8d691ace28dc0a687d328ae3e64a42959d1f3a19fc34286930e1e02b405b80b1022a55343ec8bf91102230c0058643010a060c0d381ec908b10a4b71884493132e1c5c293c316bd24ce1c980c7018203a42ed47198b521c64a0786b3161521162ce882b127a2364a4c80770d66247c4909213234a2b9c588854b170a19bc6b24603a2c23552214c42916fe162c65186bf14f2355454c8d510a9629ec671884518a60a243018934908b10a45bf858b194629e46aa8a991aa25d74492894714f6338c35f9611123619fc22886ef0aa219246a0477f872616a409b87190f060a9c7d4863514c510a62148a990efe32b42c386d50d7627fc4228c928eff10a454c85870efe29e45c4477f88522a642c3877f113a29e462e48458b3a161c09b940f01a203c40768ae720163d2c422813f12651dfe2148a990b5216742c39499123e24848d1887122c2450c0528cec8853161c3ed85a9085232a45a6854b0b3a113c2d7892d123e248464191a310e20dd4a4f8c250efe32b49f98989098a503ca5880d9043e115c574477f995216742c3854b0b5e24b464183751246210c57c948b11b21d143bf879b0df259ca57ccca90b3a161c2a585af124221c4a4f8c25125a320c49289472c22114433f869b0d4215441768ca1298a192457c4b0996122e22214c4290b0e2c4c53c8d66962710a436a88290a9616d448f91a30d7e45e4078940f13122e242a585b514f6247c8d188291312246c6764b11a916034482685252152096487844298b0e1674a4c8925128e24844798871123e484c22786bf094210a45c296f7228633a4b08867f264a1bbc1f6891b08a215446a344298b0e1674a4c8925128e1afc5298393123e484c41d80d1281e16a482694e5089e128458884291671294e3488a528853152c09285870b3a526448f9213089e1afc25083cf1076248c435892110e25254a4f8c350292051c0418113123610a45894b11924621ac068940f209a04941c985a929ca152c1bb8b11026a04c402d83cf2d462c4e26680d1162603ec297855109852c4e3bd92d90a4a429a588c131026a016c587d48b11b21dfc543472586c21c924b7c36512dd2c3634988f6961703445734a538512) (ReplayFast.packedGroup 6 0x56fc09a8131281e086c914805b28861acc8e484bd281e161c5348b89144633b2050c87101410416000838f01c256fc09a8131281e041438884bd138d1c46000838f01c2503cadf8131026a0414361c21b2452016c13c94430d66068c31a91c9097a1b0c0cac37723ea0652361d5bf024a503c2c397210d8504162c38711097a0412388c21b2452016ca2186b323ea1c441bb819e96230e0417983312ccd1b0e58889ab0d863432588cb7b19be16745884711843647242c38b8f14d212b43888c1f812a03ea5c7c587171e30664908a5494d3167c4ff85b316da24a466949c78b0e271c1b08a69183e2ebc69e80bb16130df4b834a6986c2161c2cf9766938f271c5a38c7d189e0d8c60c49c78b3e16cc4958849138e152c3ce8a68938f2a345a14105961204142a58a37138e5bda61bc59f0702211260fc54b0d0e16d41be892110e2295a60cc37d0d0d0bd693482f504f915462ca80290aa2014498e4c1587124b0a609c8212c313006416884c97d710fc8e48bea97f70254b2b4be98cfe0ecc9924be3958a20525eecb37123a2de25e6c69316f12e3e4388b891ad2450c8f7837319d92c661c885a727921b2c19488190ef61b343ed821b06ee0c1c4f58a3b2d090eb6b7b8b39097a2c645914307872254941c8821b075a4b9c8cf80c703260c1a37ec6fd17112c66348866a962f450ca4f8c3e962b450ca4f8c3c8cd70a4c3354b13915a226c1498a1127592c46494949a961f450ca4f8c40961b450c66f48a591fa22921b7c6bf05120dba142c383034a0a122d6c59f0b5a2012585d49f017608f257cc09104152bde8a18c3695cf0e1c36484b912b12b2e35e87009583321c8a18b50957306b413448f591ea418a55bcccd123a30b2534cb4314d22cda55ac68d0b3a0fa2555c85d191d26b68d28cd1199e2d6c48e93c3186226b46484a938c6a5472547c741024257d2545c09101f52a065a5949f184523562c388d510ba19bc6474a6f89120b7a0cac05b13d60944127821f03a606540124a5796f6527c6274a558b3a526a529cb9b173a06645cc41ed896607b2357c0830d5d284e1c28a12936b164c4da43d786460f5a00dc60b003514862918520947f04dc5404a2d86d22ada16cc2d914ad1dbe40f876e8837167420d4a2986c247aa510c35f1571287610d822a90430e244104531870a14c22fec3710bf90b3e40f82ce80330e1c00c435986b2538a4f3c34d299920961be882492cf0dfc1be8c94925b0d8454d48c38b12259a44bc36509c52206359953890bf0d941b18b9a908b152c54d47eb86c6167c27147d986fe1dfe2c5871986c62a6a388c4b1096a3502380c54b2609000625c800084c3098441b46fda93e3172349c68d2d591a167cc86fb016f5214a2b80b701621a1434989c28d832ec45988b4716f62dacaab818506460a9c1b9959a8c472cc45a389e716f508be148870d022608ba28dc92b10924a92216c21d043e115a162c31d030a49740e08af08433146c5a141058b1616d448f8921234621c4b7b81051aaa4fa46884105a93e002c7e58c5c810b527c8a18c3480175cec5b640018002002c0428219020a32f465d8ac10702167c1b285b30d0e24ac65c88492e9e117c6438695192904162ce82c5085a16cc2c48c6b020a3642216c91f1256468c42491610e4a31b2162c59d06fe5bfc2d9891f124224ac8d1884922c2299cba78d91181e33ec0c294511739086604280010016086465d8ac10b3a16cc495884908be163464a4219810a0004005859d2dfe0dfc2d9892b10925bbcb7f8a8b17350216005800109fe0b1404282190b0e1674a4c8921234a10b45ac891d166510b62c3859d293224848d28871123e484c8d1844f293e46646188c2f13f20454b9096e127e6188cb5686c10e02225c586421986fe5bb434385870b3a10b4a4c928312560a1c4248c7f18fa117c2a98a29189d021616287110b0e1674a4c892b109202145ac8a9516b502162c3859d293224ac4248921234a21c448f844f045213fc0a6836323325c6c8a18113022a02c438c87d32d5a555c22f88c10d0a1bf444b8219054a20c45469745192204dca078a2d01ba021238cca8d19a11c461bf85870b3a10b4a4c8921125646944248a672e9e4a8c5d88b3116d60d94b5695570d0e19fc3869487175d1b1e1b989ac858b0b1436385870b3a526448f89211256484c43888490e3216bca4f8c2f08be308a363d6ed06fe161c2ce976329311a1e2a5975a858b161c2ce844f2932247c490892b242621c48d288490e320b144ec86b309422b9c03286870b5e4664b8d8119022a02c406b8861106619bc51f468786fe4a8c301c28f073a46545bc42c58b0e1674a4c891f24261c6449588491242469416285af007a19bc64e45af96b2117c5a542c58b0e1674a4c891f24261c64495884912660dfcba7851b058a0dcc4158b0e858b2a4c22f8cda8003000400585a9058a16bc5a8859d0b1616cc4958849155516be2d78603167a04145ce460386c6162c1bf859d0b664a0c48f82872346458463645af86fe16bc5ce91611306261447e88490b6a5d3c2a58b61014a2e622d7c3630b1615d62ce84a488770d84b3342c58002002c2c3859d29322484438891f23460b142ba843b08a115d62c3859d293224ac424892110e20dfc216974f08762dac1478695232a2dea21dc50f2331))) (q (ReplayFast.packedGroup 6 0x54c410e802311030c7c399952f2c2a05640be93369017161c000859f10162202470c1b9077922062cf8587170212f4a4d8a79074a24846528c55234a0e3c070866f2452356c359801313fe344a405c5410b62248448f9213234612f44054877abae1fba405c7d5089e1aec8f192bd0942142419e88bc8fe332244e58b528f33023c07d45518a96366220ac31f0d8d0bd61b2838124062a5480e88cb234646944dd972e84670e041be8d2c820b592c14140278c9a022420a4001804e00040828233071e0384a0795bf024a04c409a82f50f32154459e84d3119646943f880eb173a2a645cd47f1820a0004070940f04660bd41c795bf024a04c409a8799167a0a5401383a714d22e6a3cccb710436016c13c9443034647244d58b6085eb00041c780e12b7e503c2d48233004e04142c582f50f322384696837d11b633ec0528a688f330384a0787990fe20df4695841b18891fc61b1858b0b3a12e41cf928312560a544248c6b08be31123ccc58b071e0384adf81350262503c10d805b288647245118cf919aa1d4ea1f845e85eb08cc133c58b039d08ce0138001020a2dfc13388e11aaa0e3c070940f2b7e04c409a823314d1099e0828b7f0b16009c0008d53071e0384a0795bf026204d417a8d5510ee12e42a9826685eb08cc43b42d1a286338a119cd11070a167c10d922900b6510c35991c91016338c168897c804f000408280e1281e0bd411980270aa2134c46888fd0f32156c25c87528f33000408280e1281e0bd411980270aa250fc26945e18b3a21122a8c36106c62cf2269d561157e3112013c7db0b5235445bf854b0b1613342ca858309a621c4490802689a71654629836d2286054c67181130e7e58444e384fa8467000408282f50bc20e3c07095bf026a04c4a0785a904360ddc914805b0fe209e4a2191dd158a092c119880f0c6a472434d84d30aa117861c780e12b7e04d4098940f0b52200c11985e085eb0004070940f020a20ac3cc87f110ee220455f88d111fa167425c82f4910331a46358c450b3a0df446148779aa6106c62947f1871e0384adf813502620494a078229043648a402d82792886068c0ea91c9064e3dcc7db809b0fe2522c3bd803b0bd2062443f90428fe3355469689ab19f51e66b7f8001071e0384a0781051006167c3cc8a5310be1fc4546879d119631a46c791a501d51fc644092288f3335443f88d108edb12e434345e18bc2162c5bf8b9916e22cf41b08fcb10ee599a2f0c7db0b3e1db42d8853b0a962e646a884cd0b2a0e0446d81b70b06178467b476d925621243b6854b27d234445468b708edb24ac424892110e25bdc5468b988ea716cc2da858b0a962e62388c05920b11bf64108bba8c0b335426b8b708aff05ec11d43319732450c67b430795ee2cf217ac5b30b6a16245714233a452016c1bb91f5033d069e11982bc820b12f4082858700020384a0781a705ea2a6418396ed08520cc4ab0442987de16744d889e916f10fbe626859d2ec90c1e070904d026a0494a07838f043624cca2182792392068c18389ab07de558422f8a9c87df161c198c79911a10c1e2c3859d2936248443891a5060e135c5e643078d26337217ac1a700020384a078105060e0bd40a2859d2936248449588711092527c2148b7685eb038482681250b52503c27f84930a9611ac2da891f1242248c4959213116623cc43588490292051c01781130b3a113c2bf86fd06fa558419882f505e60bdc14b86b30c0a128405685bf07de245237ecb3714f613342ca8c3308d2584439f86750d56182490b457f90561ab4b76948b2ac21494626868d2301124e5a18c4b0b3a01b4a4d4307820a0004070904d026a16a4a07838f043624cc9bf944304f209dc36591c9064e0c1c415880f06ee092c2bf8550860f0ca488c8adf031203e410741a7820a0004070904d024a16a4a0784ff034e0c1c114858704ae1674a4d891f124224944919213116621c4479894710d6210cb7b800b0a961a443358149028e4fb49928083015a03ec26183e70c0a0be43cd96d70926476ca4e46058a960524227859d0e8a1d4c93486b3150a128402c8604834f04142c381a68d872d7c308c66f19d518160a48147010600bc07d84c307ce4632183c1050002038482681250b0e1814308854b0b6a2484491887111e621ac1838b39010a051c08985952c221cfc5f49216860f16a400080e1281e1f741c7821b12662c64183937f06ee15fc13c82770d96203c12585518eda03ec2a884c28c231f741c78c59170a086c499830706ee25ec674968b04951816070904d281e20aca4588d90ef600ec292852d0bd21b0c2a5892f22de3f1c03280f701f2130c7c28f5321e20f9c4cc906d0c0a184422346c39aca2ad45c24105897a000437e86c3020a0e3c07095bf281e1c4447a8a698fb616a426685530b2a1cc42c1805109e65d844e3c6090cea1aaa47ac58711ea271c5bd8a5b1761271ea4f84cb10e234fc465842891eb2c1c627974718fd1c461c780e12b7e0494a0785870b3e0e04b9085b30d66247c49588b310922a343889769166d1c4658881a307791b0e1c780e12b7e04d4098940f0d85065631a95bf026204d40ca46fd897a00043888587138e2e2462e86fd0d220e9405d88f510e9271e00087110b0e0384a07859f0b662484438800b2742247a388c38f01c2) (q (ReplayFast.packedGroup 6 0x15042d8892110e21b0c0958923108621ac48f88b30b5601dc1c983270292020c46a8ce9190612f43aa841d2dae54b45ec48d58256135c46a87551709235626b91b107062d32361ccd309ae2db20d0c1510fba06844ae81a106e605443ee86c32962064c461c21d0e311d2625e841c8acb0a9c1c6831d0ac91c66153873f0c860b92361c2a706e60e343ee94b1032654c410e82dd854e190c16e831f2b2e20aca6e46c1a34a21c4a7d4193830a064a321c121023e05f447d904c83271f741b994b1043a0e341539531032606440b0817d298a29c48264565a4ce019c3c081c124b9040e25e866f06e21a344ba977b108e23f42b2959d2eba16d408181131ab214ec1d993f68c472d4c3378cc283430684000851b0b0e15042cd85b1124203848d2887100260bfa28dc587160e146a308c4bd11a906860a880010c46161c2cd85410b6224848d28871034256cc17fc6c309ae59e45c341a18a82161c2cd85b1123e484c49091a5124621ac42188710b560e3417488030c22190c5af8a4d19d2320c0a684bd083a0684386879b0f421d143a487510c921914a6286b3089e20ec25080650a1225047ce8149028e240401794268343165425e83770b0e166c2d889231086247c90982ff10021e6c33f86a1034253147cd86b305fa24d4227883b094209642848e311f390bfe25e83770b0e16c44928947124223cc48f9213071a08a42ca88010cfe1a840d094c51f361acc17e86ef126a20ec99286490f26096406892152132408c82682ff0911190e2c3859b0a8216c4491884310d624944a3892110e2247c90985ab071a0ba440184d713522d345c284bd083a2c8c321870d0f361e843a287490c925314359844f107612840698065128205240a3802f022e3004045464386ee0e342ca88010cfe1a8434d81a1298a1acc377863f0c922df404a8f9b004a0bf49f8820d091220ec17f95228c23161c4c491430c21188e2c38b8119ca146c43c89770c4656ccb3c8d5a8c475384258885c8beb52743d045999746450c680451b9702450c672441d9246210c49289470c96208caa296d686f728045d0422f83820c6a0f5c541153505464e381510b0e00040f5822f06f62e945bd8b470b3615041be892c86f70d8c1bd864f124224ac43888492ac2295a1bdc957292e31d2117c00102a2271c1bd858703d608bc2cd85410b6224ac4248abf168d0dee4e38151000207ac11785870b3615042d8892110e22c3c8cc81130c8605442c3859b0a8216c44908871138e527c8d2869318fd0a2e2cd8541051508be5d289e918e907ae2c3822f0b3207ac2cd85410b62247c49588b3109210741bd8b5b16f6086c1c780e106fa04ac13c956103464eca1bdc5b1124221c41b9836302aa02b428d871906f65d1410d80e12c2253ac5f1451b86c616c4490837315360df4ba291ef1a7d10762cd85410b6224ac424828b06c610745bd428b8a3616c20f5c5870b320dcc5d289571a660d8cab0970711962344056887111e6469447e919902260a2c6ce87e903d619fc8ee8cc4851712f4a4d85b50a7617d20f5c3632ac2232c43891990226234447e88cf112a46942c380f50a561fa438686870b6a19fc6cd8141290e43dc60b8179051607aa2ccc5990b3615042d8892110e22b8c1be8b0d16f516664ab8ab4845f161c2cc82a7143e166c2a085b1124221c411786230fb61b04ab48b5a8d834664089864391d2008a311c5870b3615042d8822f12424694153862316b62ec4ab483650fd219fc1a646238b0e166c2a085b1045e248443882a706e60d8c0aa80ad0c46190c1538cd115ee2f5a311c3630b0e166c2a085b1124221c40aa80ad045e0a9c1b9864319a2188c18f924a8c870dcc10d8a392ad1188e1b985870b3615042d88921045e24ac424836310e205541cc833f06f6466408a8113029a248c42191a519a229144d68ccf04ba1fa4a28870f08ba06441668f9d043a13140be8adb00ae02dc3a886432dad08be2d8892b1092248c421886b054e0dcc174822906fe299c36087db0e322cc4311838b2962061418e9267045e2eba360c5b112562124533837f1242469415a82290e322ec436088c3175d2bde18e924a943f0a9c5d28af7198a55a40708a1e95ef0d8c1bf8af71b3a22046cd84b10d0d2206153838b12f608741b9953111012bde258837f06c60a9c1b986871b360c7c39c924b24ce232c5338c168b332c4457b85870b3615042d8892110e22c64495884901c2287421f85989633324426b8b5a9623161c6818ba522862c1e4388c1895ef161c1bf8ab50b361504571c5b112562124ba792a316d52ad668188db17492a563498c2e94f70d541a582e094f3311c01e8b3e94d30a1c10983a894a7325c01e8b52911b22347cf49cba3462a0a4e3c1510b0e073a4ddc8d111fa526a4d8c4c51f39266604193f091d31ccc474492f8ebe4e1a493c73f085d23d62ab8926901709441278355043a061c1d2c17d062905462c3800110164f945c48d5d0c9e150425e83a51242248c4e58c5d10e246944358ced0cde0dcc6b488f51a3604ac0118151071e038410d94eb245209e431a89eb24f905463998cad1a3624bc0a88bf9034a0a344cc93b120f905460c28ac902a20b8a4ccc28d1ffd24be6568d1b064605245fc8089034a0a346a58557210a4ec480048f58fb60dcc1c582a72962) (ReplayFast.packedGroup 6 0xb142a0859b0b6212f40da892110e20ddc3ee971b015a16644fe85c90b2a09cc070896323ba413400b8ae08b93086c1c98377128a477413b89ea8b33161c2d8892110e25c6c056898d0226450c1b1814d0b5623cc1bb87dd191a1a1c2278595067e258c7ce84c50b0610b4128850b8cfe1fb42859324875b0df4368956086671cfc153819305c906d62c385410b3616c448f892b109224944a39213113e0dfc53384bd089e0a3c25286bf13be465c2358935232a0ccc25080d50bd609a41e881b4858b235425e8587058a0eb41c985c519825d74235892b052e21242cc45c587261f742e4459986ee294c5e78565854e54c42b243ad851e11ac1d68ba0858b0b141bf837d0b32152c660837b1a6116662da892110e21b842ce87f106f7038400942c58ed20e6434388cb10e20dea0c1c00b02a21f742c380010306166c2a085b1123e2484491892b116621c443588490b32269c2e28373058a086cab494b10532180c5bc843f06fa04ac1798b2f0292068c191808326e5180e10d83632e3602b4ab08bea858b0dcc2c3859b0a8216c44958849072618445ac8a670c062cbc3b982c5298918462c3859b0a8216c44958849124221c41b19199022612f421f84a508ce2f522e2c5870b3615042d8891f1256212449088712426146c25e843f0c221b0c2e28b2e8d87450c5f0862381c22872308c61116b22a245b4461186c6129455545998002054400581830b0e166c2a085b1105616641c988d9291618c4308821b132220ac46c86b3291624ac424891f2426161c28d843f150a0344826830904851846005882b02a200040c185410b0e166c2d88921234a24ac42485992916236431884bd0bae516c3c5821f149618441bf84a52e9e2a722ccc9a7030514ae1b994b08a3724ac424851b16f2278c5b4451b92562124490887106c6450cab08cdc88cf1ce4445445d86fe5d3a0c1c7dd0726060c10d80e1209a09e403d87ef1832161c43891a50d2616620c1c59d293612f42c38921234a188c0c18ba3075b0d8c2ba41838b0e1a4a081c19328a1021609586c48017040c0a88001010a060c2c3859b0a8216c44928947124221c41d683750016527c25e845d16da119c46996f688cf04ac34884bd0b0e166c2a085b11242248c421886b124a251c479891f120e22cc335834511621d540f682f92dae144c28a90750bda19242b4920d08cd1176348949f06ea0e4c3ee82a72b6652c4b7b866b16460c7422e81ed169a08849b8882102fa1e044d1445da5ca07b45a6400b875a0dd42c3859b0a8216c4491886b124223cc438891f120e234c39f85952c225bdc33f84bd08ba002c09588b10eaa044c2898569098a215a285c3b309f51176b08873f06ea16ac1c987dd054e52c433b86ab0c160b7c38c831d04422edc20e8c24875b161c2cd85410b6224848d28871075a527c48e8b86875b161c2cd85410b6224848d28871123e241c9098a031672316c0a687d328ae5674a42852b08ba04547ce84c7031e02dc4548514816f0f541e980b6831f0494285904d01a2128a0c1cc5513d22e0205cc31d0ca102cea4f891d1745021608181510b0e00040c1851b0b3615042d8892110e202145af8b390b0e166c2a085b1123e241c34884bd124621ac4928947124223cc45981ed27da2d3405980b901c24134092818f2b66207c5b6948b11b21d1435981470292145417c86f3022e07741ed418f8b0e166c2a085b1124a251c59c891f120e07b45a680e1209a0494348892111e612f499283b327da02e405980ad124621ac43888b32dee0eb433581470292044c08b80830b2a063c5b6875505f20f6c28a418f81c241342d587dd045606e41108223077a115c0be858300aa133c0c781768307161c361859b0a8216c44908871234a02140c146c3970231542658d5a882f2c5c8a1807328ad0bfe1918ac883430e0c50c410383420bfc0a8858700020e4c20b82cf0206166c2a085b1123e248490991a5127e04ac36183930fba1cbc10d80e110ed1cbe1c982cf06e601dc3a4818506461d92167c3730fba207c39994890e5e1a6c167474980ee161c081859b0a8216c448f89211246484c8d2886b0e92255c0a480831282567c3d790bd03ba42524abcbf70cde2c8a4a0c0831282522c3d98ac69283020c3e287c31e265d2a49fcb6d0cde3462361d04d01a203c425c9009150a1acc4c5441782a20e4c3ee8001082e172610d80e110ee413220bc00129c205442d5839306e6161c03b894112ae166c2d8891f1246484c43586c3030a1d240a481470106044c3fb958d082e24fc033898921ed105e1c985ab2b1a531446c84170bba53a42e482e48e930494095904d192603444ef46c38b0e166c2d88923108621ac48f88b306561d2409586c317962fd41c188b1068a4044089870d29491b0e0a481470106044c36147499926345c3a48be492af53842d5839306e632946ac84bd2eba107448f892317e2484c435818512ae413409281470292044c04187f70e7e5844ac6898995b20b924abc0d115dd25060a880011056522c496c8d912031774a2d41039702040c6ad4765aab6081a361d59f2b1a2c0217fc1a102a200042c3851b0d86166c2a0821b072216c44908871234a0384826827905fe01ec3b2897a8d87161c28d859b0a8216c44908871234a0bfc36188d5903e27ca361c5870b36)))) (q (q (ReplayFast.packedGroup 6 0x3ac21f8b3d164e28ec19093a880e75bfc000800b000e08cc025892b1092166c3ee80730946354c21f885f181a0fbc6c781b5254a0a5465d895d18d50fbe3b982dd10420fba251c923108624848d294570206124c2518791036a20ac258d48b0e8a1ba4b6b44a392424694a2b8871290a24ac424863b18d20e7421f87730dfa309a249c0eb18a50f561e983d51385119e82680fb024a5a8a039d6ff0002002c0038233009624844389143125621248d28ce319f25ab4039839d087e2b043118bda84675bfc5ca8a23046633ca16ec773298a1eec31a82a7071a1f747d442339a9a36143ee82db18ca064c4ae8a4b043a087c1b982dc836b152c3154007801600040038d870b3615046aa81b504661dfc5ce41b5800e002c5ce800b000e00046c384671aaa162c3278363124224ac438884902a6450c21f811319f6303c1ba873f0369119e6aa85410b3636441b28abb124224ac8d28849160655841ce843f18da34b465e8623181d105e3ad87610c41001e003800b0002119c1d08d1104ce2dc21d0c5410b3e0e143af84170aba2022003c4930742001c3ed838b09460dd415394b1063e115a251c59f0016128c2c58b7f13422d82251c04b123e24848d188712c460b421d0c00700160004414891b0742162c5bf8b990c722d821d0c04b0742482c168449380160004233cd4d13da073a22bd6110e7e19dc16f8489235910a62ca873f2c31001eb7f80010016115c025891f2346406c495884912424694438854108ce001c2148d1088cf2e6c6a9914323321e741c09769087e33e40898d8f18d6119c6064007a34a21c454180eb08522dfc1688ca318a60a9c4ae8373000e1b0222bcb951b0a167c6a68381084e0e9c375841e88530e041d396ad0dbe4c1220bd01b025624ba1d0c4170a82012c1d0892b0e9a2124b2a8cf6882f33cc6c1835f186d0fbe635872519750f864938d2887b7088401042d185a22dfa19fcb9b0f4e2d82199c31f0e150b161af8394843346dc27d418f8d7e0a120a8c11b2ca105161e8915481730a6c0d040b387a2343a058c37307160c7c15393632c2a0b7ca98952f05b20564446404b8b361c1a005c151016202e440f80b30096002c000814506c256cc46c86b3031e150425e869113c9063e5b9859d24ae526a0a2c81f167e166ca4d891f125622cc42495b329162cdc3a2837d02564784ab040b98166012c0058151000202e42c3859b0a8216c44958849157e161c2cd85410b62247c49588491246210c435892111e6484c5a184b108d60864599843f01c2413409281470292051435986e3155253120a2c02f0962113c2cd8a85094201941e8808b109e2134907939101ae026c9f689150dd217d205ccba1167e12c40a240b38162012c0058151000202cc40f83630b0e56cc05c864f124224ac4388849293e450cab0891b186502e64f48a790b3a26ea059c00b009602c400081510166166c327892110e224ac42483e1131a044c1b195610b0e450ca4f88f3029a0b1425e843f0172211419f83331866113c48d818f2c210cce0a885ab072602c402587dd0b0e0ccc1ba82a729624dc41108457089e22f42628ae88667161c5da80e1089e16540dc822b117a0ef433d8221098a25a205cd49f0b0e2c542498bc101c202e448d42c5950230841ba843f0e7e2ecc0dac31d26c5063e828850a816727a4059839306c6161c6388c290b3a12c4a4d80e1108a52542358921209a0df461c829710e2311c1ba830b177a26349b8831d1042044c05bd5c702c102ce1b1858706fe1d9c2f08c708163012c00581510b0e0004b7680b1016602dc2cd85410b62248449591a5109255845ee8773298a1acc2c385b112424694b76892b109255845ee891f242612f4542977b094a10fc0688b5923d22cba05bcb3f174624744ba88fd14a902ce058804b0016054400080b30b0e193c49088712dda24ac4249561293e469425881b5082e0fbc54a87bb037202dc21f8bc2816f469434940b38b0e29544908871234a527c3498c728163012c0058587000202cc2cd85410b62248449591a5109202c41978693052a2d12058c00b009600040a880b3058a5bb42c385410b3616c449588492ac224848d288710b560e4ca4f898d2e36046408a80b1016e12c4349843f1056105c2148bc310320c740dc807922260f6c84d40b78b0e15042cd85b1124221c44c68115293e0534491886b234a247c4839213156e27e4617844f0fa6097445e870f031e02dc0a484a30a2a01643a88684858b5bb40dac587051502ce2ce949b124221c48d280b32dda5dec63941838a7616d2025c151030623542c3800102a2002c0c182c50a82166c2d8892b1092247c45981b5097a10fc1c9804b066617145ab8b1d067a0eb45a5433d86ee1592199c5410b3617142c385b1124221c44c68113125621241b19561029a23cc1398c9b0d0e246cb08844f067e26c4285427386ee0cca025c4bd000205440058183058a06d41bb8273067a086c4fe804b01c2038e1c988172099012e1bb89fd043616ac1c98945055a09dc4f591dd049a012c24180e306150cf62d585870a82166c2d8892b1092248c435892111e622b448f921306ee1f745a4844f06be5d3c19c833d067e3e742ca84c5031e258c2c18147085a044c2858599849a09bc400450b8b2a142a139c1510b56161c000800b0306) (q (ReplayFast.packedGroup 6 0x12dc37b41ed84261c94a279620813b07b404e8b410b1e0cec63d838111b630ec2158c49007a06dc46481132346223c80d8c6e88570dd422c87db054e52c418f838b08ad0cee5a0881f2b662a64a458c4918de1d141be812b08561b4204ec33b01391a468e382c4867707b440f95b31532522c3a2881f12360a5434883610d6a2c2c19d94968d6b2d945cf86d716e907b635a81ed18920df436188290dbd1b0e35a81ed18920df422c8393168255442c7803d11b6232c61d88712c2216541ba873f02a6044c361828f1856038421086ab0c161824172921706aa038a361c1ed1682163c22c95510d6a312401e88cb10e2054c089837d11b630ecb0882fb0cfe246c467894711e616ac259850b0d861bcc26784cd18561acc3c5926883db027435a85ab052a1a443b18abf16ea232446788b3128e12cc0f686f316aa1acc0709269209a1d14a7983bc8d6b1ad4362882918f60e0436fcb410b1e236c368c91b187502763b1809c8d8b0e3422c86b518ee2d04aa8858f09661b0c61580e1281e413463781250a8e01cc61d8375054e3e54b08937104421aac30587188d870dfc14786bf254a236c4678c3b0d73251c90d96108d6b1d8c5d38763052a1a4419788cf128e12cc0f686f30cd62d5435988e116551a4eab78146813b02745d54685a3d634e22ccc8ad106e08442cc467786aa198e15588148ca70d9442094528c77192c335849b0de118e61c0919a8c5b1fb47d9462b852e0a545df450f8a1e5c7a04ec09d16820a549e546238d7a0a3c87d42d7903e0b5a308c38d2d1d16661bb859884c338ec861826120f918161c6925d266e2a4c40e42d787220b5c2b793c910321b2c3b740058d721ad40024603852e0a3c5e844639a0a322c5ef864b08c5180641e80048acb56342b286628beb56342b2866082db05b40b788308807451c8c18403231517661b885d8835306148e48ac903520a42251c4a307b917ce2c786910176527c77086528bd7503c09b96688b93205c4bd44638de2118c4114587879e1282165c2cb2c4d15961bb86a10c022002269c58f036d12f61968c150655128e26d833e8927472407994ee88971fb4a5e89ea882f5c3c2578796867f18cc918827c82a3112c316844280e705448a1406b85a200bc1ba800711a601cc035802f0fc60b4415a80070016000419f8b9916fe105c24982951679124e2e2828f16a1105e3aa812b0a82166c8ca81b511920eb62ae91b2867f04ac2a0859b0c9e247c491892b1166241c4358843109200f46a88755068a22c428a96d70a260be40a4811900be07842f683fb098e022c38f895310a101ce035859b05a200bc1ba8073000e002c0008d1116e20d8c2c5864f125621244698d29108a134c2e2896680d70b44017837500e6001c00580011a4a27b45ca8d4d06fa0d8c46985e11b0500be03596ff005e002c025892b10920cfc1d68b9b007a354a1d6c12b009624ac4248921234a21c448f88b30f220b4415a80070016000422f8b7f152e5214ace94571f3202b408c867f0be6124c34786810b8a55346518bef082e235a19fc00b00e601acb7f804b1256212449091a510e215042cd8d2b1a222dc4b5682d100e6001c00580010efe128c197406badfe01cc00580011b0a34943a98d4c805f01cc0058001067e159409596ff009624ac4248923108621ac49091a5123e241c45985410b36051c0a4802f097a0d141d687551aa62dfc54b85152dae0be4a2b870f0e2a01aa25ecd51097a2e622b2c00b00e65bfc000800705a20cfc0258921234a21c42a0859b1a5634445b88d292d5a1dfc0da84a392ce26dc2e28c44867f34945ca8d831a9a152c1be859d0efd01ae313806b07f60784045884f0d0223ba168c073000e002c00082d1067e207ca458745094615042cd8565144e2dc45bf812b13c650048e944a39a4a27b45ca8cf31262353219fc0730016000419f859b0a82128c2b2ccd516c2338c25ec37d0efd128e2a0859b09460a6c2b2837d13c61dfc46484bd173115965bf94951aa10cfe19f8b94897b22cc80844a396e2525469442d1adfe01cc00584a300962484495887110920b4428d845f0c09128e000800b00e636146928b9519e6135c43888cb08be35321f7c70d0e761ca43cd81772a790f862c496ac866323f4025430786be27d43cd86e7142109ce3a28a0880e7001c005800100e656cc18383310fba0dd4a5882a72b660e342c583ef0b36193c490892b10e22124251919902260f840da843f052a09cc5dd831d08ad0f8617483e1063a10fc60544a3924221c42c587dd06ea52c415384a318a60db40a981132c221cfc33b95490d55128ead98d51054e16ac1c687dd2ad20cf46518bef097210721f7c7dd06ea52c410882a71a9a0fbc19788cb10e2226cb08873f1236466408983a905ca064c63243ef871a0a5c14a8c07067a3192183c073000e56cc0058001060e0cc65cc8b7f066212e42354331852e0a541478b27167a188c5a84307ab66162c19f859b00962484495887110920b44198914306c606d4422837f190e10fc14a8bdb0c460c1a19fccf31b0608ce2ce949480e7001c3ee800b00025bfc119804b124224ac8d2884900e62e6c5bf833f01d60e7459e895d16a10cfe5cd96ff009624848d2825d0e1a5ab433f892b109221c45b0833f2e9e2e641bf956d0ee62b04a628f9b02ee) (ReplayFast.packedGroup 6 0xa6c8088b9f24a21ca4229845501a21afc2ed904d050a049459589e101221d14a6286d30c52083211cc5ab000a53b414a9551013a1f6c5cb8d27196e053410987810e4a0dd446488cb119a227c459889b10d61ebc82685952c22246c46982fb1b1202f46c084cd0b061be433a94c50d561494a0440bd9162404408982990751001604e87ef0b2e001405e838b04720dd4153876526e2092634f870b004508e6aa8809d0fde001405e870701c2503c14a824904a60cbc2cb86c30236232c456873104720ce41c096c10579094e07081b9045647a41de822323ed08e6361811b119621c40a780af016a02b48a18561119a21ac0a680e1281e10ac14a822d086a0d0414c829f053a28a411c80e1281e0e2c0b296a10af230743ad8b130cfe1a0c345935d07aa130425183fc849310ac14a824904aa0a549e38b0504a509568f58da084a705343cb86c284932eac5cf93c7174d02f61c585ab017a0dd4153937103ff19142cb973103fe1cf43668252817b0a5405e832e82df0384826838b0ffe522c1a5830f04f102f6070904d026604bc0d781250e46503c2cb88cd10d602f40b78cfd1b26239c322948309821c3a0b7c0e1209a04cc09781af024a1c8ca078597052a191438784c10ab204b404588e721b20f44677408b8a8a022a05ec84310d61c8c070904d025e04cc09285ab281e2e7c5d38547028e044c32283ef2966095412981610dbd001604e87ef0b2e00141c582952aa21f6c22b837f2ed22324465889f113627bc068940f017a0dd415387650cfe246c39f8829063e570a05ec005013a1fbc361845706fe5da4466886b1196232444f82130daa0e2c14a95510dc6053408d8743056e08b42ad80ad0532138c6cb86bf13de09a406881a3017a1cc40b78239824a239c29d8545136a35e20b7c31106361eb412440bd834620a412440058b5602743f782952aa20014102832f06ea1f6c2d58f9529ee047409b812f06ae584434c80250d8a5314319838b2b1a1cfc09981af024a08443ff82a71196233444d886b0752044c26e83e5028626d405e90d11ad90476a7b8597209a534407480f10d32123a05ec8cd10d6232c44d87db0b560dd47ca94f704221ffc15395b307160494099812f035e584439f83570d321b141d48025298a044c26e83e52b1a18cc0a38143136a4344045c5471ae90016ad98295017a047419c837f1466331c645811b2d3a13d4197855f0ab602bc05a88c9119623342c69213115a21ac65f82c1057a151c0bd88e7029604940948127209a20cc41e80d1109e0014045411d8b1a56cc14a8395119a21ac46789471192241c44f88cb029a0ba408e8a5f1916341467e82130a8e168435f89ef01a609a406880d5209a04940a38119022a20cc41c888902de14442b584c7054a20da0b7c6bf0932208c823411dab660a541ca88cb119a21ac4649213113e053408d8401045a02b405780b5068205bc14e811d197e364c4f780d1209a049409988e7028614eca41808309821d2208ec2950e8615842ad855f0236053408e88e7028614ec2a28547010635d40a8c4c1251a0efc4da845302a200a208ec295024a04a4826883d01a227bc66385470f0e1d1428682ae817b0a544df8b5516ca2e9c1bf82130e4a232446588cd113e226c43588430e521afc06980d101aa09a4a07904d173e04942a381470292047408b8833105a213c42c80bd04720aecaa3805c8fdf55445cb87ef196e03843f8940f1b020a54ad9904d1b1204942a3832f119623342ca889b10d6210c473814707de33d4089973106ea0a9c7ca891b04220ea23f7cb970fde1fc68f58d8c8fdf0dfc14a95b31b124a9446488cb119a163444f889b10d636042a387af209a0494473814719ea044c153961114d2246a3d7c0d113dd1e6e08d829b04591e065cb8cf51a4e046c162829b0f011c2e18f870a8f2f0a5419788cd10d6232c45688c924265a742b0855b0abe13d405a80af0236095c2a388e7029604940948127105a20f441a884d2606035c3cb833905820af4002817b0117129c25b808a8f2f0a5419788cb071208b41a082990f0e1d149eb4787852a0cbc46688431192484c465830712ca00142534781845a232a3b4d661052a30746bc84b70c9a1e1a3b2c3752ec221f23add02b275e1242254c4b709511d461cb896d0702332a0e3c37507221cf40e34749877e4f8a39dd4ed052a5da4464889f116627bc6638cbf1932598c64545438a86212a397d6612ed11b8e5d586e30b462e7a322c5ab0d321a7c3628253291605dc3f68f9a83030a54b1086f10c8a0602394c9ef16a91c662a189b2840b175c102471593de322a387c48d091e0f2422a80208e171ccc153815918251c1e8f58baa8dfb34e42718c98856f21c4b9f814f0ac20ada371cbab09c62d522e0c6e30d321a7c55282ed0e561702371c5972e6252cc0ff873d0d9a0c0a370c113242d1b4639d8a40845b22b44388153029e0af41608561046e08b450841c78e561b440bb925d0e96071c03346df9f3605da36dc649096e1bd20ebc3570b2e1f6c36586cd02ee075c01484cf102628d42fbc47309f50eae1ab83910b2e1f6c3a5827f04fa0d540de83ab03ae00a426785f7146a13ec40884728daf1b6c86046d18b2e26e43a581608d8b1a6434f81608d870d848f58d0888af0d848f58cca885747ac6cb433b8c92))) (q (ReplayFast.packedGroup 6 0x8660028d4f03af22745c141c7877e110a0b1d0bf02c6409a0c0c7d52346227c4188273100d05462f98b82829f165c410831d0d8a071cb9840bd8be6353a051c37d06c20e5412a88ca813b169436487d52346227ca088830800b0274aa8800518ce2d0405180bd1892053c63d85370079053e0708c4906fa1c8c8268c77024a558446488cb119a22cc456886b029e30ec1ba85c12c221cfc637869903ae1d5438c8c62829f28b48e9879511cd02f6051809d000a319c5a0955101c2503c63780bd18f6467430f862b04a631da05ec59701c2503c63785a10e46413463b8125026604bc2a381af0c8a58443878c3b0982239c0398c6310ce15741e896a681470014aa88c2b051e02f400280a3189230ac147837f168202746339551072a232446588cf113e22cc48388ad128e005463b81811876584439f867f02a23124637812b029e40442a383410d7e168413686f3093214520c0c37f053628b4808870d18de0546af0834318c5053e3a287552916207c63b40a3800a30ac147809d18ce554405180bda33a31ea051cc2b06fe165c5a095510fb602f461d83750a0e31dc1cb88cf128e58441a18c63296213041df94f70146122a05ec37f141e046c16288c91196233c466889f10e2251c435814f015a56cc2c68c7718de151c1a186bf11ce052c63181250252049c01684c1077e413424680d10cfe09b435b826b06820854b5786010d210016aa8809d000a060405e81510b2e08641ba870704720a762d4891b129620a211cc5972cc25da434288cd10d61d9433f8295085618e4095891b0e7e20a411c8d790ed20f4419184a3217108e6a558113053d0866b3082950e0e5da4465868504aa1b0a0a8d5510fe102f60c080e1000a0a54aa8809d0b56413409282190b2e1c8c0a883750b821ffc55f88c91196233c46688b3120e226c4a3886b108608e414e837d0b820dd439180e1209a0a5405e8d932c221cfc34c81d70ab2022c6ba812d07a2436205ec3750ffe17042cb8295017a584439f867f0d320cec6b681d789820d5c2cb80e1209a04942d5838f0fb60efc14f811303ae13eca62857d09a249ac0fd95792b1a111214fc3eb028e02b429d89b4853b17041ba87230b2e16ac3ed8d351a5e151c2d096110e7e051c08981d7298a1d1428984c50bed08e65ba8ba7173e02f61a280bd0539054639180e1209a049414a8239053e0df469a8abf10da054214fc723064e038482681250b560e3c14a87db072a232446588cf119a241c14f894710d6210c0a88255055e33f4928845305761a7c15b83288577038482687db0b56494422a8097079204c409a81af0b2e123426080f92bde3c6c85b8cef009e10141f79216856f19fc34f87ed060657843598cef096e1bca157c5470eaa1c642d081490f3e145467780830c7e0f3c26094f484ab05343cd415199b2046c47384f5028614ec2a680ad0106054468f42398e460a545ba8ba716ca55844f088cf0e8a1d544a394c5173e1acc36586cd0052578436d8b8c843355443ed8b971a4e05341be8781072a0dd446488cb119a22cc44d886b0b2a584448d873f11a6362405e8d81099a160c33a86ab2812182429d8218817b0df48088341017906060029551013a060412a859729da0a5411c97690eca2324467867f113e251c22b891b105247ac69c86bf0de60a1425684b7183a174c6bc4255852a349c65b8d8d0ace23243a84239a9da0a5439788c9119608e40a686c302361d0c116855b05361bf211cc29517562d542b38b74830308e41c985ab000a1f6c12a8181055e0dd43ed80d901ba584492894f708e211dc15b42afa09a04d409881af2c22494422a8471055e176a152c4c1183d0606a7682952aa2165c9b08395119a210c43588cb1136232445983750ffe0e4c3ed82a50302413408e80d901ba03a407882b787e20abe2cb873f02420f248fe4181a9da165c9b08375052a0e54467894707261f6c00880170302331c35f96110cfe1a6437986f1044e12b425b863f07e235d4a6d807d29e9060600b8011024a53b40a68295072a233443588cf128e232c44d88c91166227c1ba82b50fb6584439f867f0d32089c1ad83f10532015c03e8181197e34bc10986bf25d60bdc41886f30de21e4c24c8e9c830353b414a85472022051c64c8a7d0232045410986bf25d618ec0c080d310f50a96a768b5516ea2e9c5cf8213017a0d1414ec70d2e61095611c80150472165c00294ed052a55443ed8327072a2324465889f04aa0a7c14e82af01a21c540a694ed052a0e5446688431196046c3a182a5045a15842de8fff068203b40788f1b0e8a42ec09f8306855f53b414a8395119a210c43588c9113e165c1c985ab0fb6413409282a51916336435f9251050a114c22a8bdf0bb602441e482af028e044cafd921719de1c34aa342af899a14ec2a6805115a633ba152c12529da0e54465814d119a21ac08d88e7045a050c29d854d0536020c68f84c1077e149c221429d829a53b414a839511960a74697879b19f90a7614a94ed072a232c14f88c9113e0a74092812b209a1ebc64c429f829a34d43cd8d04853b53b414a839511922334435889f0a8e1cec47381470292016452f8c8b19b2046408a86bf01a61d5441982850e324b2212ac00529da0a54aa88395119222cc44f8327047201dc1c985ab0fb62d545ba8b65174e) (q (ReplayFast.packedGroup 6 0x344255826d0d6e0f4c28682150c022592103c00506ee081c6658b5519160e342c7811b0f6216acb4e91430672081430188732c5a21ac45781792d6216542c6870d197e20042a389eb029656344cc4207800a0ddc1168b651a120a3c35f8207096616542c6832f015a33f446488cf0b42484c4a3883b0de60864231422d86fe5d3c3d88bab000a233c4a393170c962cac35f84b3051e1bcc33f8377071a08b449981370f0607cc405422d8d7e23249098005173e16542d0822d1076030406380d102fa4132116c8cf128e2324909800506ee2e7c25993170b420a3c35f864b10761bcc595821981a219fc826824f04a2061c1ac420b96aa1ec4645420799ea322c1bf81e483ff36246828cc706fe0a3c4f88ba683ef0a3c13441a7877e4b8a0c0c125025656fc6cb41238d66554a057c12b040d02760d7870e803f0f240be4005800a007c62b4049999634e40d28c1c803f007c1ba80050092027405781230b2e0a746b185970d761d9434f86990cfe34541c780e117060db46ab812b0ebe5794011897f0e6621ac0fb8323030247d4367954f05fa205431483550f9e0834463853b0106572a0c0c597097634546ab812b071e03840d3818083ef3454af28981128e25fc45b897d113604ac5f996492abe0a4c1a093a6834f005c008832329f204e41f9811f118d06060b290150aee1eac7d2900d077e15146a240af813a001400f804917060dd43ed94b1044617cc6a7859704921d9204ec005003e01245c1836d029a358c653828904260e1c35e889d1a9e165c3b2867f0b4a060468a809d1132250c9d2823b016a02bc462898f28f225e437882a30542260424a85f1114619c455c41818eca19fc6b18ca7070e084c1ba87db054e0e2c0118733063e570c0c0889880930e4c00f83750092038482681230e4617043ff815182a2004439f961106ae066ca6281a70656067448b81d7aa2a0a0a0d3c3750ffe1cfcb088357033603840bf419ba4b25c940bb417f8b8241341ba94c504fa13f41d541518b560dd43ed94b1017b088c0ff4049800a2e0c1b6801f06ea329c1448213113a353c2cb87ff26c2012468a8077017a1afc0a8932f02fe2fcc195951882ff165c9b08d5f0b561f6c0bf8157026a04c40d782a50e7e58449288d45264211c425b90e682ff165c1c983750fb6413408e867301da0d6c16682c704164c84b98415187062e0c0a685ab298a054482680d12116400c72682eb0a3905462cb87db0a52160c229835705d902f66538d150706165c9b08d5f170605341c983750fb6355c2d096110d3202f414c835b023a005c11340bd8eaa04ac2a39011116a22e441b890d0ad6144a024c0050b2e4d846af83930b560dd43ed94b1054e53dc08e8205026e355c39f961106ae151c34c86c5004a089ca62958d001e18d492e831d17e6067417284dd0815007e0028ce7003e02f4070838f02a2353c2cb87231ac6012468a829b0d765a046ab95bf02f71cc42a9816f899a0142024c00519ce007c05e81511a9e2e0c08d87231ac60e3c070940f1aae094c5f986bb052605ec0bf804902de5b3a024c731000a1c8c6b186bb17e60bbc81891f323ea0124a38965906962052024c7c30f5a1f14817927b0c9a3fdc6a28049136905be0b78fe482ff001467380bd003e05446a7872304a62fcc1498d630d76430cbba816fa3e6066a0b1c557136902f600f800519ce0d9c65382890426075c6a785971706053405e8d1505360e0c12a88ab12fa28b438681631ac61f5435e8a071062355c437850f0ab620342a984cd0e8a0144b5b41638b2e1f8c90c948b2aaa1fe434c815c817b0014673801f194e2e0c08d82892b66358c36a86bb017a0c845f9817b1fca0bbc81840bd800a007cad98d63194e1aec36a82892185007e0028ce71abe007c1968bf3052605ec3258162803f00146738d5f003e0c9c0bf80e1037208aca0783bd06962e0c6ab811b0a8e165405e816f1ac620a47eb874d0ffa46142758ff482ff007c0028ca7051208640bf8d6310521af436a90fa82ff001419385ab040a339c193858d1abe2e0c6ab854702de055c07680f101d204740d386c529161fd40bf41a79aae357c24683bf09b635142ac953a82ff03742cb838b0fb60d5c1ad8301055a531447d870f07921fb499082f1091615cc222855882df168408d904d024a04cc097814700e606bc433855d120e14441e882a51a89007e0028ce71abe007c070838f0246165c0b78d63105205fc68a829b2ed61d3c6ab91270b521334adf926b0a4a1694298417f81c206e4115964d077a0d2c0bf416f9706046c1c780e11abe0d9c3ed85ab209a04940b78d150536081c6ab9251026a04c422a81af00420a941e480911a8a2b443ac80fb0a9a5634238814714fe21a40fb88ad2bde069c4cb42078236151c45887550b4201cc1d6886682df0384328816e824700140a88d4e803f0014653801f1ac620a4b22401f800a339c65382191706046c0a682130512357c1b3801f1a2a0a6c1c188ab045a0b0443488a10e1a22c46ab95e11a8a27bc2a680d114e9007e2d58005040a339c6af8b83023616346ab8ca70d7e151c1c9801f069243247ee90c3217a1fd4407855909d20c5426080490919007e6538ce71abe1afc1c98b8302361f6c6ab854706ae3f7486190bd003e15642758123012a28d402782fd040d) (ReplayFast.packedGroup 6 0x487c40f824f00525634094832d2c5e42fc97184c10065012600283770032032c23e86a5243e207c127860f04b6087410f8393019a0124045832702fa05840f9408b800a006435280cd0b560e4c12d821f08fa00a4ac6821d243e207c1bb80cb23ba022c07880f9209a08340be80768117001400c825b06aa1a9423e92e309be0efc273809900c642f488a86ed2235018e04594831b25012635888ff01e2413200cc00506ee1f6c0578019043629dc070838f139a53ac0cf82792a4a031c02d8635037601ec4f58483059615bcb984019815e246c0c08005015e018c44081290e66207c2ca80a50032052c02487c509ee134408881b7027a072ca6b807b027f3f840b38fd1027e3bf209ecfdb210a04f40a08ffd2af23c32088cbf3165630740b58c1080931ccc3c882b50fc6231c0888299009206dcb378c10829734545ba8d391a5e0d8c2d186fc8223431483e85bb110e07349e2862f0396535c03d894d2172185486390bf1e363ffc94e850d07f650e200cc063103e044c00c8ca7196e2d542698cca803300140c080af00c62204094881f022604440a596110cfe207c0e18d4f1ac6169400c41d3ac0635120e1d1951192232c8d1887122c22eac4c68d8c836f01240d29521194e32fc0b5c3630c7102962d480a4829734545ba8d2709a634e2088cbf3165630242698c1c803312cc00c4063815e018c48d409992f6026410e80968133044447d816480c702bc39f81810252070c19588290b564f7c002807720fa16542b290bf015e58440a582ab13d60aa433f816b056a1f8c86280990322091c1648f6911f63f742f680351f5e026c03181b70d66127ca628637217106de1958129218606dc9978115218e20e437d89550e3d02660c08829038601dc094832b20fa16ac9ef8005015e0ddc3ed89fb05be5454857888501321fcc02d80ad0aca037450a8faf17e62cac5e88c0904c607920e1c00506ee02bc41481930fb6230ca5841b797062cac5d3832f0c9657c44674181800a02bc1bb87db030a06dc399832311165454b968885030106de057891b000a02bc0db837710524f7c03b85ab2c22074c12094eb0386124a0e9d6110e7e16542d5818506ee47241aa82e50242047c47d81d329b61fdc07d958d0bea50cc21c844a838756344f541b787160cf44144195852e30720c0c91b2c221cfc4fb926700b60aac04689eb03864dca0a5c3770e7e29bcb0841298c06329c1468bf2824f004435840af800a049c10d818119ce353c5c1858f015e0b5c6b180e10026345414d8a77071e1acc13c9681032a355a057cd5f19ce001410d81291a2a02bc6b1976b14ee03841c78d57032a09e2057c29b1706001410d83772c5a02bc0bc814b1aad06060938005040e0b5c0948219030233d46848b650b1e00f40db88c90226468c447963083030014093820705ae04a410c9661043603841c7827903460e3c1af8399135623249d081808433598410c4207824e04a419382072cc220a410c8005043629dc070838f23ea47b413c9127032a1c8210cccd916ea1ec46934207824e04a4002821b06ee081c1be821919ea2d9401e858f03ca12cc46580ad10e223cc8ee8595131a03844e689630226038c384850a8433049c1c88005043603848268279024a082e0d189aa840f001410d837719b22dd4693858f0f620ce4b1680e1139a05e4071814b9266092a094c37b0009049e09481271a2a052c65382071ac6339c14d86bd2d02355c00288530aaa2242103c2150009052e0938129194e353c0028d151706163c6af8ce71706046c1b4829b07060ddc0a9886f10e6468c45988af0b2a4eac8088a2d1ac6355c38684cd10021a6c35082ed0b7a0494028853b00e504a6093812919ea336464594ed000a0ddc1478b6506c60e544658871131a044c0a588d3111e342431c8cfc8297322c66c8b6506c653b414783950b2a233c4a388c9234600141938d05275634241c980770b56052c2599317217618fc536414b9a0a2f7c2b281a52b4104a6105812729da001410a8129040e052a10ac81f06ee1f6c1c985ab29161dbc34d821f061a03a4128420b824e53b40a5859506be0a3c4b688cf128e232c4568327000a082c03b8215099a24cc234842d0432046c5d38b9709661afc1a1931710462e3431f8b2b012a083210cc393000a25ec14c835f06ee0af40bc824a842b0d7c147896d119a21ac4678947119653b410a811b174e2dd45cf87550d690856002896306ee38e471d8fdd042a20042cc84eb053642f469a85471a5d0856350869b0cfe01dc1c993b9043208547ee42198cfe531486386b30bae0bc437890b90f26364c281850d028d085671c945b276a098424482b9204d082e09394ed02960a3c41496b2824f049c1058ca719ce353c5c1858f0236053435e83870faa5c7c43791a32426169422784b31076128440688c101a21424a078d568417049c1c0814b051e081c3128b64840f0d7c147919c83ff1b54311414b841632da093c127029656cc6b1414b800a0ddc46981299b1a3424665837f051e27c45d54127824e358c6af8ca719ce353c35f8b83025216346ab41298b1e450c43792130a8e168403995d11075049e0ff820715ae36345cb8cf5196e0a3c35f811b06fe13d4197969d119223342af855b113e484c435858d1b02151c473814b024a04a4093802d209a))))) (q (q (q (ReplayFast.packedGroup 6 0x9240848921054e503c13986c1032223ea036c7911052246c0f2879d19a2152c2c582490b3a24840da8871234a07aa023c06b005e011c5ab806d16a6166c2a0816901522d640868abb1696248416e91a501d62cca0b4c06d16a61144081d26d291d01b634a806d15322d642d78589287d01b62d48593038615b45598553099a2d3c01f847307ca152425f961108de209c8b74047805e01b402381031982193c490892b10e221248cc803d087e044c64d8bd3063a05a44938ccc82d3106c0f38c2c820716ac39c810308b61eec3b9831f0c2209cc09986350c0a06bc36982e70cf60a840be4103802a05641628249125621242ce803d193a12e4892843f0206308a0acc2b90982150416340478b16011c160410982120922023c3630b161ce436a82c9054e0c7c05881690a7609244908871234a05548cc80ad022623a49b182e3104e0d2c0df83e10cfe582c33e83c709b2415c0ac80470f9506fe2c581cf19a105a639c82c901620c7c15382cb0fb60dd4b08835711d210a4a5882df0d3206fc0ac81d102d21f3a165c73905920c7c41387d0859302848cc811329560424124864f058f152465742b98a7615042a48cc307c632ba087c903023e043c9d1406d805e0ae4080858b048e326c036839e858b162c2fc42b98572162c34a82c1839e333a15cc3632e8a0ae4bb18248857302848cc8113038657ec57540a18b160282084d745021109262c5861c805f170c01741cb86ea16ac1c987dd0e7e58441ab9251057257840e5869908aa048429082ed04910ae62cb82b88577032c1b9948b11b218c4543429f8f2209d6415829e83bb12d46b941b78f22008a017c02f036d02a61ba83930e66207c16780a8805f01ac01787bd03b908e623e80cb0d4a553413a873d06ea1ffc0e685ab07260404553832b0472531213ac0cb04e908e606586a506ea1ddc0c8825b150e0874319824883bb01ac017822d2e1608e40ee8b43174224243924239805e08b42d587dd04722d0c14787250d7e12e435c88ce8473165c1bf828f04710ae639f9611099a11cc90b42398e7e584426689c108e61b82116c3750e66207c054c7fb11b21ffc054402f805e08b41b983930fba08e441588d9291618c414f89c8847308e415bc589055f50fc1ce429da9aa0682141c1a5011207ba0d4c323035108e616e823916f20a3c8ca88d111fa091ca478ba28473032c123828f06fe270408982830982155cafc422d805e08e414e85892dda08b42ce84ad09490a7e46c85ab07261f74140d25108a60a0214ed6ed06fe0a3c5d6858b287e0e6a11cc02f053a091c1bf828f055e5bb492d88cb11a2469447e85890b3a2aec2d984ad04720a7a157d6ed174624241cd429d848e0a742ce858b06fe1f6429d829f09820f8a150c8fb20890a7e2a085492f010a761bf828f1382044c39c94ab050716741bf83630736234447e858b2502193c2a48d70848f1f742d5877113b249442b68553155a0c649c6422d845a091c2ce837f2dda2eb45a18ba10b120a1c4e24247845a0dfcb768bad168616242ce8287250214ec0e5422d845a167412387d884e704bc48142478b1614ec87796fb0e4a0f8c46883311b3104061c9940f15aa26543c1813714c60c74080422d839614ec2ce87d8839716ac3ee925108aa114c2668aaf05da267c556853302420cd20dbc1cb036d08662cb86a50ec9072e0e582191052487c035421994ba01aa0e5c1cb00d6081c2cb8765168e19fc1438725119e12e435f91e6840f0d8c0ee41cb8396167cb8584e283970dd4399806b146a19fc1bf828f26a106de10c8247036e2ec45d78589040e2e94025810d1242072c5bd42079762162434a875316f506de035824704320dfc11688270daa285c13982071b3616742a081b6840f0d8c2c5837f051e0e744e088d1022623f4327820684e70d8c2c5895104c235f425a857484c7087482242618b521ce42a98775099a15b428b87c9026a4904297425591f603ecabc816484971ce4268811f14b24e8a124c5db012e14e426a88fa845b0d8c2c58da5045a167454d424784321fac1e08bad005e032c8b089851092299c597873905fd090648188fa8473155c2f2422d8a9215046bf856d1b3908661bf822d00d6090410c823884832d145a18b470b121b2498285490a822cec2b68b3e84732af45d8422dadda07762c581dc84331c944e588c8840f0dfc39c94ab0b3a35cc2a4928083d726dc1f04103a34a097438683e10cfe21c42c4810323325c6c5e48113015a539a0f3c103104a326a0f2cc2f0b1207920cccb5903322d6a0f2cc2f05ea30c20f0c3b307a210420efc5890b162da20eec59d03b712e425241b7851e06da0ecd1a50bc907361c982ce839713bc05841c38e7257520dbc58b140904362cd837d06ca16240f5404583720e2419087732d0647a49e793cd2d2e05dc06d80df021a196c0228020830316443a1416b83be07740f48f6682cf1be42e591fa8297155c088c3bf02224a3209ec4532bed0446229848d2bee26d2057c48d24c20f1c45d408b81163c2483881e12041029642088ca81332364a6287a91055022e04581db03ce3c5a045d0ab03b23d52024c67909d90066049808f0041001600280190d4a0ddc93e800500320124414921e8093001400c86a52c2201242d58393000a006412d821f08fa0ddc06586a523ba) (q (ReplayFast.packedGroup 6 0x23c42c981530fce2834089870d19ca0664a55960b19c20ecc1e88413094204ec2ef40b3836a30d414481cd19d2152c25c86bf16be162cbae822d1242249433f8871128e5cfc37a80ad046e19240598464839b30d40da836f002a33aa0dac00b19c502ce2608ce08153003c0178ced1506260c47e85ef16bd01e680290df0a1a43fa023c0791ebe5312007c047005e01ac0078373015202cc0da87bd105502ce11c882b057502a6007806b0196073416e80a90e72091c05981998a7615042a489b51a8502ce12381990492247c44f88b3016634646ad8bf70d7e0e0c09582268167091c124892511e224848d28871123e241c4599213113e1ce4ace9457022619fca55960b07660f2412081250432344c5f28d0f016612e40448412843316741c184b90d7e0864113c1a503420a34a6a421997e20a645f64199970e16245b68b8116461afc1cf838302560694146891f113e22cc14e411d86820682054c2dd00ee02a205ac28d003f193437a400f80d616ac1c980b503320a9c08094e1040a09cc00f83750e7e58441ab8f950cfe1b1434c8025023a08bca6282270c6a0494124800f24ba248c18e886b033a1a4a00fc1cb035e164c41588d92916059ca2d809d0cf619e407890450922007c8264199816a01ac2d583930fba164c10c882b06ea58440b4867f29c208bc124891f1166241c0cc822d188506662ce94e1045a31640cc8c54845f2ce4116c4b90d7e0a2449a42198b560e4c3ee88d929160a0448041c1845e2e1a0dbc59310e24694ace94851f32515c08980ad0e1a19fc24781ad8afa06da05ac06b0b5602d422d87bb063e072c308817b025e055c0e081af0da61ce433d82e7208a05f205ac22d00d6099c145854104320c8c39c82e704820a7c5c38d1918b605342c595050c9e12e435f838304260a2448f8921126a227c438868b0d064bac134815502a6034c05a8115035a1f5c1518830853f0a2c2a08589045e012c48f892110e24694ace86a7120e484c2cd81251222314425c86bf05330f44142c5df094108661168267051601dc0358219170e346462d8bf70c9e1afc452828484331ce42a08589043208bc0258921124621c48d2886b2b3a5214a2b8113015a19fca55960b07920f1c82b82990483090482642998b561f740ab83c508ce1c5c783428b9ab60dbc62a4267848e01aa130c0f92c0d08be1b78b3884330dbc5db420782561d5428941eb831a5c020f3d48528ae02b44e841b78b261df427d41b587262364a45945b0c62087c206419987061d5409590110a260a6426294fc8153061419180a90412026499083d682f70c7c3b98604808f00bc023800702f6008c2cb8b89070e2974bb08b390cfe0a249a8417b97120e1c5c3858902f62b2c5c2417b8b1205ec5c0854115222e220bdc007171215b45be85490b122a42084c5a904c21f842299250808f00bc084858b00d6008c57385972ec219fc02386bf09720e7c144975e821300bc2c5806b021205ec1c386c922c24c144ac897d0a7615042a484ad033235242b68d5a8333164c1f185fd1a8505ee6b4859d104e1b5435f84b9083645e41f48c5d098203dc07c867f2a9a352c7ae808917f10426035858b02120e1c3648701260a25646b2853b0a9212b41f18d46821301ac2ce858b1ad2359c51b83710b6224844928871234a251ca42959d0fd21f9c05681130cfe1c34b0583bf1a9612d435f841b10463174aa68bf8808f297462e402f805e011c5a4802f008e0b4408483930b16167425c839f124624ac4218849007a10fc6408bc702f632340da82951842066412d837708fa1a941aa821f043a0d5c01480cd02fa058411741998b1600bc0238c8d036a0424647882b09620fa20bdc047005e162c1cf892110e204244958849007a32042c68c890a8210fc5e3919902260d8c0aa80ad123e484c25c859d05a216ac1c995b30ee618441908c8f0d66106cbb683e918421c3433f94ab10160334642834909520c54068826302f90426023802f1922099c5a440478b86011a081c3c9078e0e8a036c53f0e9a16b2023c02f05a2011c036802f040e00545b3406d80da00bc15b8b6880db00bc03681030b160aba081c3630b160a2c680406d808e0dfc2d587dd005e13342c6925108a601b44a881030ee227642a986d30c6614ba081ccf10b3a15243bf406d8b16146c1cf4047800e081c017806d16ce2dac0238b6302064582023c02f008d01b65b5859f112e2da2023c5a90fb64944229859702f61dd2017c02f008e01ac036810903321cfc0b4847d16a62ccc14a84b92ea506660db810980da152c3c88b59033216240848b532e9a04344908b4b234a09cc2c983e10cfe072c04e84c110562d3c2ac923b03cb0f448ab41cb81ba587a084c19916b20d942c4810116960df42f0406d821201b42a58249124224ac4388849233200f4089837507261cfcb08847d0d32072c1538f9526c60b94113831d001e006a0e5cabf184501b6084806d06c61e44415815991b2522c31885ab0b16164c0ac85d728b61be4124867927fe24844388155015a02bc2488a2b09b243c40dfd17d0dd24602084c791004601b41b1858b0f3a3344662859b2e9a06d44908871234a05541f080ad0cfe08d40f2954d052e2f5a036c06d021205a63ee85a903965844238925082130a7c036c06d06e608643ce8cd10a96) (ReplayFast.packedGroup 6 0x1504113822c813b164c02187892dfa0e3c2ac8095077e089c222809d084216da04ec6570cba0092037cfb51e4e1c4486a4043837208ac099831d025e08840c5802080470ad400580e100464134033948b26fa0ad400588d90d96015427f80bd0d9a1f74ab4838f122e09e41a582210086190c05b4043a9d25be43c54023856a002c070806b056a002c1c7804302ca15e402a84ff044e008c0338215029e01bc1a5827f1fae47cc8fd94d300ff5bec2ac900f22ae14348c2406f920613fc1c78215029e05942bc856f0aee089c03f82a726e202743549409078e01bc2ac409d813a49840e280f3010101fe2bc84ff065601fc1aa827f23e647eca6996fb0ab2447203fc07f2a1e3ecc1e38adc80ff15e41178add24c213c4902404380d6008c033805509fe0ad4005838f042a053c03f834b04f209fc03d863528864a1c09781af03ca03ec0be8261013e010c11782e280ff0ad4005805509fe019c0118593042a053c1c78227027a0a9c099812f26e202740d7822f2bd201fc07d890b05c9053e2608559037d04f615a800b00aa13fc1138067004608541c7832b0022005c0fe971d2bda0084abc811300f62bd413e8883047247cc7d195052a1e054c27584f110f206fc282844712ee0542071c13d2729019e033806a817b0d5415380e280cf0ad400580e1056a002c4158829017a053c2cb837500aa13fc1c7904d03fa4dc403397310d3e066c0bf40678e7a1cac03381772bcd02f615a800b01c20ad400588290b5620ac1ba878d00aa13fc120832b017a12f2120c829209a20ac2cb8375071e1cfcb0883570f7a5864322846d0481062e0c59613052109061aa82ab02ee09ea11ccb2f08362c6a0fec355102d040e266859308d2114c081415198062c944888bb8822305dca62405580d6008c0a88055056a002c10a81fd0222089e070838f038f48841de827923ea47cc319835082230444079882b037e038411681c72df507ce1df806e822320ac0df80e102223f1c8b7822d044e01f40f99224844f45bc7e3838f02ca4d7424d947f2305044608896fa837f03841c782570982128cb7d822721e217342ea84210cc206fa11bc6e922f907f615a800b03fa0856070838f04360dcc06780cb29d6067a0fec02302a201542ac83bf09820ad400581fd042a01f49108f5f077908be21095f6842b03841c7816524422b74a3f83bc83fb008c0a880550ab20efc260859310560ad400580e1071e01bc0b2807f0192030c0be8789097243ac8bd89dd052a267203fc3bf03ca4a34246845313aa57dc35493950b9617fc090811f03fa05f4abc406f898215e456e848b01e61084037844480ab0ad400580e1071e16a400095bf026a04c40d781e50bb6073415a800b000206bc0b481e50a460154545807e82d3086c1b9942c80ff06bc03f803f24a2164c04e81210792114cafb921680ff0f0c00c848d2bba111202ac53b000220ac25680f9098216d401f892324a2164c09083c9108611c490b80550e1a0b540c58669086e01fc3d090c90dd244820a8c06b00460ad4005882b02a21714070904d291649ac46c86cb04ae0854113822d21de05a420d8ba2845b3f1c8ab849922dd089e22c84c12df63f1c8ab8065017f03dc07c8f8521e23d4c04d802d01ae218442d80bf0b0208c48c095e920d9085615a800b004620ac46c82150e821cb40bb4215856a002c011882b02a215641df84c107ce11642e280e1209a522c93588d9071e0854a69848d08aa06b407980c90c86047c222802129d2562402b81d50972087689d90591e99085636586cd01c241341c789d52bd21e2c184830f2a2a09e20a8c0e1209a522c46c86cb000214942948aaf05d9008e0358023042a0dd415a800b01c20e3c3ff904d0b8a054210cc07d008d085615a800b0002170401141f3893612648c1863322ad07961109044839b1334b0641b58b9e172c3c741a986462fea0b4c53b2df613041f1855082c3152c5c241598b121daa084c97d22c100be416930a801f0a54599400b805e003c641800b02b205840b48cad104e1ce40d48c250162324c08483a1194906a620d8caa82d32d340ac81611956106c61280cb05ba06a46498bcb0e72091c0cc8ca5049204ac491878510d6044c0a494ab011232820b0cb4d0b16165c52e9361184a32b41b686bb09720e7c4ff8921192621c453288e882b32d342c58ca90a9605844158cab06e20564656859f021616c433f868f123e248461291a3234a1b5406591e31f3249e435d954d0f261304334918a82b31f741c985ab11b20a040ac4161804605843de8c2482c316ac3ed8ca90a962d342c5836d02d232942cd974d123e248449289230972241c438894710d6210c0a981130e7e58440b0867f192619ac217831d179505862c9820711620d1426281130e1a06b42c1400b8016328a059c55903c902a614489ee801f02a42d58393001e00bc0da80b301962d7c2c581cd19d212e41cf8921124610744218bd9042a339410c837708fa1a9412d870d019a093c1aa821f043a0d140c48cd302c205f40f98314843308545af85ab0fba33ac4159451299e2364a4581870cf217742c985830396134447d8a3c842b032c13a86a504b60334127821f043a06241d141cd836a02cc5af858b0196085467583710b3a12e435f839f2446247c49089250cfe484c4838871234a))) (q (ReplayFast.packedGroup 6 0x47bca2885d9048a13440f3805325ea494a0b5c70d2c1d05a62ce84b9039e12945ad41558c7e1bba03fc75f00fd04f614381ec8267151c103411f8b261c3a088c37f03ed043e2d084a8820f002c64540c5818a098a06fc58b084d036e2fd83b081872ce40618b5e81af0a4c37a95450f3d030e9778b22817f02fc0b994c4817f05cc33640bd8ae2489a05bc7550a85027e9f08152813b162c046408f8536284a046c29510c5003e147800e81172a0c2284081870a1aec524407f93b6406a03cc5890b162d12038c727013901be415948a80af16242c58bac802f1f741c8952506e627f41b9821b0196006c0b48251158a005c010405587022a8201cc36d047a5cfa011c4c10f31006e11080db08aa030c055401781be19da008c06b056a002c10a806b0046005c00d80110f861392008c2b50016008c0e680e10036413400b831f0e7200740879579071e0c8caec806f2b2e09c4365821900c200443d6815d02a20f1c3d28bfd17ce2fb40868c0280230ad400580e10036413401181cd0432005c00e8061071e0c7c19187390022043c02a80572af25764037959704e21e4412b96fd02ee17a41e384f905a6184c33f8069007203ec05681c500e21504b754071847254d46014039895a03dc01c4069ae1e105c25783ff040500e60348ef501163c04521816b0136035c430920f129e00e438e86fb209501a611c859d07d2300a030c3bf0982110200ec7c51435006e011801706460c7c15a800b039a03841c781c700d2006c0cd87c70c5e3c1433281650aee2aba00dc2b50016008c00b831f071e073407081c700d201bc413873900220c8c22c82570036043c3e480551f1e06d402b8a77077a0674111807102fe01fc70c801d0a7a02fc7e3401b856a002c0118017063e0e3c0e680e1038e01a439c801100de0c8c00d83c500c2059413e80f301f247cc083401b856a002c0118017063e0e3c0e680e1038e01a403788270e7200441918079095a006c0bf84bf00fd006e2c982c305a6006c82b843109f501e615a800b0046005c18f838f039a03840e3806900de209c191807901ee45447a690eb22e20fec0f4807e80f314ec2da892110e2005c01187b3056a002c18f838f039a03840e380690b3a01bc413873900220c8c046808102fe220c11c807f2a0a055400e8079011e3fec83d850d20b5023e4418231176e2f142138bc281030b0c040408d856a002c1c780230e720c7c008832303fa576404096e902fe13a421b807e81030b4c00d851e8023164c1e481210022581427d40698aae0efc2608441088601a40cd406f8046005c191831f056a002c0e6859308b2038439c838f0fb60dd448d961111a60d5c34c87bf03ea1eb43e181c70cee244c02a96fd06b6006c01296e90392044c2ce806f010203e404780f30082023404f84bf00fe1504205409f83ba12fc6a18a2918c10236572807f003a14f47e1916922da10947bf809b0bda21fa00ecbf1182e2ca42a4801c80df0494abc951300de121c240849700fe12e4572407f837e2ff2037d51301f612b423d806f0b6616d42c585410a922e2a037c921124621c44358143028e12bc2a0819923322e2a00bc2b50016008c0e680e10e720e3c088807f027a023482680bd002e01bc04f88d92a0e05dc0f5954b25ea495204fc5ab0fba0e3c39c80e1022207342c9809f0042092c268811f021e0d2c23a94ab09f6552c38b81d501f5027e97a94f903d605dc40782be80df0ad400595d906965454099971d00de0b847d990572af201ec089959f110608e42ce950502a621c449085b10b6614ec25685732b7102361c7873901c2044409e807f039a164c413809f011a0d5415481fd04f205940dd8579004206bc055408d871e1ce40708111027a0734046811f29560b8c170834b04f209fc7ec821c811b038404692f5016d02361c7937105c20b7c16c8221004202340f2413d81c20a9c1399397016f04f4010409f813e29dc1aa834b016d027e04f821c80ff0e3c39c80e102221f6c1ba891b2c22234c1ab81f50cee01fc1ad822100420234a7c81bd246904462c983c902422a3c08881f309f6133c40a41cd8aa607340a7421d9f1e1f2a05bd50f016e06d4a8041f58552092a0f9c3c90242574cb0541e5a9f206f4367409d8e6e02720f1c0f3015507561c78279045641340fa8ef705c5027604e817711b106f60de8655041907165c595351ae106fe5f383a11809066e070838f077a09e431482230d9d05fe0bf81e31e1505fe87a8af31e4d054678c8a732d7243d20a7c0e1071e56fc09a81310bb604f60d781e4827309f413c862906a104ce1aa834b016d04461aa834b2c29041e8fd935c816f5c44a87409f8c525b2c7ac8f8f0d9e1f3421c84330b6d027639b87270f46044203fc19d0c5a5454331406fa88601541aa961480cf43acafe8fb480ab0f6ca21404386da162c0a94023856a002c07082b50016019c011805509fe0e3c021904d02ca089c0378789123601fc035856f071e08540f9407f89fe01fa037c31d2ca5010e15a800b00ce008c0ea805509fe010c48d809d0fba2364a4585c50d961b343c5872d00d613fc3c5870529d21aa4008815b071e11642c9814f03f606b40838ef70272095402b848509e615641f3806f043a1bac7ad905922890276035805509fe0ad4005802300ce246c10a814f013a) (q (ReplayFast.packedGroup 6 0x2c7c50e8b5c817b077c5b4839f06c624ac424843f2ac22f8450e8cdc810f005401484b900d61c8c0da800f010e0a5459a8c3d2eba03842ce858b06c62484422887106fa4664b8d8c33022602b4a0780bc810f01ac391800f010e162c2ce97270b65021e2358b66805300541c8800f005233ac2c4806b003603845af859d0972106c1cf83e9186a248433f80cb019e086c43891a504f256747cc81130e1a582c08180528053003c2d580150fba01ac00d80e10e4606d42cb904d16be33a461a84b92eba248443880430226021c672925101ae040c2298525242e58740144087801e2d7c03581b5186a12e43918ce92eba248443880430226162cb9f80ad1246210c435891f120e16742cb84ff017a334c3aa81e90a860efc67040158016003e05081170b1201ac00a801b01c2021c1af800f05b602fc08681470b3a12e41cf9223125619fc42489e3024d051e035800f0aa613341014127967e013c5b9410d802a003c05f8087022e162416d80e1209a049403587230a82012c0868921124a248c49591a511e221ac42483e1028e10fc197867f02261bac37494ab024e2cdc0228238824f032c027960b03c22dba08bc01501c24134007806b0e46021c15a84b90b2602fc08b88d111fa523c2da8ba30a7605ba08bc9e3087e2de40228b2e802b003c035808706be045c2c480570b3a00540ed8b5280af16ac3ee8056802b021c08b858905b60d7c00a806b001e166c2a0804b021a0754490892b169612e459991a510921dcc0b992230fce10fc359867f0e1a2c7402788f501a207245a74117802a16ac043806b001e1f740df8057174500560358015001d021e035800f0726021c07087230036413425c8a21170e167420d9223167219fc06580cf043602fca5986cd049e09e4027807b11be03340c480210366057415840878b5601ac00787dd169a05ac5108a9f170e12e40e0859d073e488c490867f0d121a048d287e70e1a1c4c0438b8100af1dc402b89d8810f01ac1cf891f2426032c35f859d010e034425381c9089a26945be40878a8213fc035839f124621ac48f88b30d7e26a400782b5209a0494027812716da52ac14d808507061d841798b7d0292051c47b81ab0392021c08b80d31071013e062904d019605f41e4960b009e093a0b5c00f0f22200c0f24057a4a2154c22994632719004e260814a801f015c035816b0026003c0da84b9014201ac5a18295065e234447e948d0b6a060c5d0400f8972028400741838a76035a007c16b00ae1f8c0df806b00262e84007818301ad05ae00980a1170902de14a9727291d004e02b80b702d612e42a5835f00d60e4c3f1885d0d0e11ac2da837d052a0a5c00780e1209a004c2c6814f166e2c8435280cc8027004c59f416b80ae02dc1af8a2709721f8c0df80e1209a049427f854b00d60e4c343846b22ea0df414a8923002621ac59b8147039604bc08981af0179035e2d587dd099a4944368845308aa0bb408194c5271a15cc3198028816f12e402b80b70a9601ac2ca83930b560ad43ee885d0b6a2e0448f8925124616349289213128e21ac421832708aa040c0b58b3901ae2c8c0e68289169a03840a7904d019202445458125054a2b44238814702922df42e381130d5e5a4490b41cd80d616ac3ee9251089a073435994c50e8a079c36b96d6839b16742c381f482d70ddc35281cd02d613043d0864916f902de2a5806b0b2a0e4c2d584ff0b36289c25c9175123e24944918907128e21ac42181f30e1a11f459c80d7164607dc5b680b703d20efc5be41f780d611f459c84b90b2a072c02381f703ea0a245a680e10c8a219411541f78d661afc4708b4c83eb01ac2e886f516fa18fc26083bf282d07ce27f87a127760d1431f864916462db45be8095039613041df80470889015e035805703e607d40fb820700de006c070904d0a4a14a4101c5a70fba494408185730406489a103c5a703ea162403587dd0b1a494422a8103040e236c5ab8b770b3a03d40ea870d0a7615ca103c37f2db5080e089870d0d2d07de02b81f303ea07dc0508ba083ef16242cd8541144e043402581d516ee24ac5ab82db109203845a1843f143a2cb20fac06b170a289c6ac89511a8e152425a885c83e7015c2c4854b2786261c4ba405783e607d402b8bad144e236c6cc837d114e34ea0fac1f303ea07dc2a58a21056a1634193820304662d641bf876c840701bc070904d0a4a20ac88e41f784662e8a0fac1f314420ad4513882b291606fc07084b9209a1a1c23596c306fa0a5414b8b7904862d120f9cd6504662e1a0f6c011083630e20f4c345116204cc38681130e69035e32580d68143028426b404181da01020f3c69f0d320bb20f2cb851712005403541b1934a0efc2ab8453036215ca0eec4b9037e002c51385410b6a247c8d18b4d22c22e220dfc06b0016289ca47800f86be248449588ad10925d3c197833906fe003c5ac80cb037d07561bf8aa0839b1a94971405390e2567408991ef069252cc06580532c160f1c1df84d903661564b3f9270839314f408788f90c39071e38681e709f5071637283a6817b0384826801b0c8a072c0be812f0792047c05e84c10ab106fe352824f04de11f20dac0cb0d4a0ddc8ee419b8982174a0cccb85107e2eba0b9c5ab11b2184441540138436004c2e440538b26006c0658871234a) (ReplayFast.packedGroup 6 0x45ef415980022f420a9c001177d05260008bf2828f000460d413780022d02093c0011705045e0008baa821b00045c6410b800226fa077c001172d03ae0008b6481bf00045d340d780023072066c001165503260008c08818700045ff40bd800232da05bc00116a902860008cbe813f0004653409d800235da047c0011ac5022e0008d8c810f00046d140818002332a03dc00118f501e60008d7880eb0004561406d800235aa035c0011ae901560008cee80a30004658404f8002318a025c0011ac1010e3a082a7063a06340f582e306ba2992015c5ff245d00963ef87e1004900a60d29088804f00045b294511a0d007e1a3905c8023000495e8c7a801f132c3b38ccc80170d0ca86845c800f1accacb40018022003c2cf8007004e0dc400580290056282c00f80070b16000466984b915f500ae003858b0002010a014c007001e167c01383710b1601ac22c800100161504327810b123e248434786890d02468c43891a50096054ca428f99019e046435982b3100a2464526875d0eae1882007c001001e001c00580e1071e162c0358ced00520e7c620892b1092164c01e80bd143a337a013c02b000e162c0008027039e33aa013c02b000e162c000800b004e282c25c86bb039e27fc66940278056001c2c58001004e1504021c1cf19c9009e003802b0b3e002c03581b50096162c000800f0b62247c49089251256468c43888f11092010c089843b19ca020425c86bb19a601b467487312956094c6708bd907a2009a025c0070b1600040e78c348057002c0358001001e34340da8c4119da00a604e8006803f037c0e282b2800f00045af8001000e077c00781cf16d5001e0008b5f0002002c03581b5166a003c5148b6a80030284000801f0a92001c1b585890a7600ac01481cf16f900a61b58589005201aa015c58900d6003c5c98029873e13040ec8920800f01ac00585410a9615245d18bad172213041df8007036203240a7400787b25d5a000c00700020e04523801f000e00040148541001601ac1af85970b3e14eca9c87310d661d2c05b84cd00a21dd2014c00700020e0400f8a4700950006005806b036a00a4003859f003e00042c5836900561504027888f022612e404f404f8b1601ac68985491a86315447584c10ba62fc2015c06b0b2e5384266832700d6116429d800b04ae003c41480e11f6e053c01580c90792507c7b9910b1e5e026c202805907760eda000c1610a820002014c0a1000e007c005802900960004505806b001606d403c400180022e02025c07b02c100a62a0801e800300042a48086800f007c050800f000e15042a58549174a2ebc5358b92803f00a42cf808b003e00a4025859f0016288402a8385074201d41c780e12b7e04940278a9f2a72048c4d5404f803e00a402580550b3e0e14005838f074201d407095bf024a023c510806b001e16c441f819912422e1c8d28593099a154c02787e680eb2e8c5508b8080ab167c5bc805516d9012e2cf87d500d6002c025856300ea0e1414d83a1016e0e3c070814f2b7e049450980c306be5954a9c89ab11921acc0d195ff1061030e5c284cd07921cc42a99772816f01ac00581b5170201e65148b3e80eb01ec5b6404b8b3e16c449588492caa2db41c286bb260900a600f8a25001e2dec5c4899b13c5007e025859f0116002c505801f016e012c0ac80751701007e0358593016e012c0058389001e00a412980bd003e01d45148078817b0384065821b019e09e48fa91f303660bf422989932edd02de05b806b001606d4025859f14162cfc5c083670db902de035800b036a012c007802904a6007c4849654803f01ac59c84b9164616d406186bb052624942608947003e2df2014c59f13422e1425c802880972894005800f016e2ec405e8589001e002c3d3804b175e24ac4248b89087e094c59840b7801e2e24007800b016e02f65058ba4816f003c005806b036a02dc5a3408d87a2444a045c58b125216c203dc5372ca9013e386805080531c6c2da400b801600a40279655119621c426b800f1192468c045404f809e002c0508b4c8053013c005800f005232b46628b5b0b16135c46d859d10e25d14a4a8921026e333c2d88779145d01d61af883e809f003c00380750b3e002c03d804f1506260c4c288fd1092595425c8b810b6616d4bae8a9f0a922e14043ca6b16f901ee03a800f0a822a442c481dc80eb002c03a858906d6003c03d837f11b605a203dc00f14462e2203ac00f000e002c03a807b06be117446488cb11a2484c43888fd09ae2e945d885a90fb649442ce844d08a613341bf800f000e12e435f86870b6a12845d7853b079e145c297407b801e002c0508b8880eb002c0078a27037e2e22027c0ef09ad00a6005800f144e2d6a007c011001d005610d839101c209e4826827706160c3c03782bf017e2984027400f810e00a400781df00f64bcc0468015073e106c49580751865005600a8029010e003c0ef807b00d60234070904d0036072ca07812f02fa07b40d7804b124221c48d283e104ba03ac33f870d166a46640898336811b003c0468c3e80f70054007808703be00a407080bd06ca035c25c859d01c2413410d839104f201ec0358365021a510c06785b32446248433f91a5019a09740a7870d00a504360708305048650fc21f40d7873e24ac424843f2ac2)))) (q (q (ReplayFast.packedGroup 6 0x29c05540d780f6023c52d81e48157012c0c18a29010d029e2c886bb00f60b6c04740418082016204ec95f022d01ae87d804d00d5020626184b722f101ae118807b0c4605ba02cc005104e1b5402a8059063a448a02cc8270daa43ec026805500b20614035828f0482020411780b7126e4af2035c04b024e023c04f9451021101361448295013d0106002882701c2010406790fb04fa016414a82930096049c04780a7081206e48d1963303d101060028033104e0e3c07091f323ea027402c91fb008209c41a88139067e18c402680f902a202ec05380c3052a2084069404d809a0a54025868f00d5013687c96c721e901060028033104e0e3c07091f323ea027402c804d23e647d4070838f04f206cc33c80f301560d4c00291fb104e00cc0208f59014e19349de404181f203cc070838f0122176c02084b707bd0136070838f04f248c48f980050066209c8fa809d23f6013431f8f590456016406982952dda091c79390df07360fd493240d38096049c04781e906e21a3c25b838507721bba02cc07b02de5bb44b0404da462038412b8033009a03ec26184590176030c7ab91891f0e3f2402c8235005b00b4a0e809b1f2e2162061c6e922c61ba41fd8f5a81773c9c86f83fb21e9029e0a480d700625bb48ce404d886e00fc07b804d1c320f3427384d909d211d40ad8903035e06ec0ce817f0062563a04ec21b06e620540cf8279049a03dc07980cb09c23f6436c40798d76045a03ac3d103bd0156413805480db092435684c300d712dc8bb4055825243ea028c0511e3e3c8a028c501080a0fe4865404fad56013c86c840f21b5013e1fc83fb21d900ce002809d007e00cc028838f01c201ac027821b04f2068c0e7810d0b2201b403c904d024a01d40f6895d143a015406182972d3901d601e89ab119654cc02a406d843600fc002809d00da07b401e85e71196514402a82cd0d8d01b6002809d12ba01542f3810c80d7073c002809d12720432019c10d000a02742c8803303da0e0c0e7806b26a6013a035c1cf000a00cc0f68005013a0dc41c1828f072e2324459889f0b224d6433f88cb0cce01b406586bf045201d446d80552a9a030c0d2826b0222034c06a834101fe0682019c09d006601ac08681cf0b220dfc1ce935311961054027406b821a01540e7828f06fe0602019c09d00d600cc02a810d23aa25dc424845d039d00ce05380330219029e1bf81ce80670a9c04e8033039e0dc495286171196492c1b9804e8067095c18e8129006619a441590f480ff563456f8660802300440f0861f02d5004600880050305004609b801106ca07840c480e7203500461c0880300220c7c1b2838112fa2614199884906960e741cd829704620384115807e80bf08441a0810480b3016402f8fc081070a6c08d82bc80ff0334363815280bb4c7c3598129024e027c0a481e9034a421483e832b064a1ce415a908d0f22069483e838303b242443e187ad210e423c30c864d0c8e1bec38e894d12aa20bc4828217040e09a4095807f1142023c8d2823d0d02515a018c149052a054a007c00509fe20aca45800f065600c40ab852d0a4a245c7db9113223a426c02e8f2f01f2126488c405d8c4e0fe4a1c88ed26925162018c3932b7e038409490c8801f0014415948b0ef6236431883930fba020c00795bf01c203a407880a70df202bc4158249202644847ad832726da04ec7f9400f81060014415948b09fe14b4292803100ee02ec12486ad001e44848b191811eb642c42a6832702824b1c7f988ed05a6215402e9076817700c403b80051056522c0988157026a020c46c8393035e18c41528a7f064e516c2e6867b0cc20b345674031800a20aca4585250a5a04c40ab813501061dec46c83930fba13fc0bb8031035e0a940a783cb0f4a073c086809d1272013a018c00510560924356912121f2458c8c08f5b064e0fe40a0818d1fe641dc9b6803104e216fc8584083800a20aca4583930b52020c07680f3012202540b280970176053c11082490d5a09e49a7912081770e4c0b281251056522c46c807701764114112945a817720ac12486ad017643e47e690b104b208c205dc0bb11962334438886b04ce527c1314267801e564403640bb842a098c2c784cb0176012c58481e684c7087409b80b712de049a10ac22703e6117c0ea400f842a073406f800f02d509860c1816f08be062212dc37306b60fc451880c704b5097610e80ef016e508c4e74253ab3a094a05ec68d0179096e1a4958a84ab02b406595350d1e05ba129c98d044d018e08b88e501990006000806283a700040e9424b800259c2094c001025106560008194800b00040024033800200ca124c0012a11091e0009660848b0004aa04241800253b211ec001243108e60008a0e8467000457e4231800230aa117c001199108b60008d9e844f00046c5421d80022ea210ac0011b11081e000854e8407000464c41f780022dd20fac00119b107ce0008d2683db000468f41e9800234520f3c0011a6d07960008d3883c3000463741df80022e7a0eec0011aad076e0008d9483b3000455141d58002353a0e7c0011a8907360008d5e8393000461d41c5800233d20e0c00119f906fe0008ce6836b000468241ab8002341a0ccc0011a1106260008c488307000463c416f8002315a0b5c00118ed05a60008c1082c3) (q (ReplayFast.packedGroup 6 0x19c04380a103fe08ba050c0e1000a019c043822d0096087430f8a8d03b62324a0791a32c66079a033c0051056012c1c9948b01420384826821d007e49ac1b180a3135e086c0c182950ec6019c2608226814704943a281a3061e5a6c0f340a1800a019405080051056432446c948b0c6216ac1c987dd045a028c49e830903b605942a386d301da43c433c84dd2b1d028e002882b21922364a45863106560c9c0c2837315e10286002882b00ca4324025822f06fe2364359948b03061c94464889f25d603448268309001e24b2048c211034626ba046c0fd28ad0226149857e8103022432681f080fb20ac3dd882680db2074aca881a80d31a3446e866e80b74e3c9174055904e092c36a917880a31f740c996e90a5501161478241016e178c08340318062014402283930b5656341d74045872616acac692f726321f74a4594c5103e1f0c022824f09c211bc1f296d4808b11ec0154031884641347b1807d06325312010c02d0042015451f8033039600140b98319007e00c400281730d6655b43da87c300d900c6016956d0f860e4c2d5958d0ee600140b981cb00d23f6404080e1008a4134332812f00b600c414b829302dd016e02d8ade81034c840268af1049e0d2406080c7074901a618981d106920ab44d7804d00b62a1a026c04d02de0a3c118402180aa00cc25b802d039600140b98319007e0e4c010831f0642012409480e1209a0c1413c821b00620a5c027c079024d00860168055006612dc0e5800502e60c640108049809e03e486b90e107ee438a010c02d0ee61f3c01980bf0ee61f3c0e5800502e60c641c985ab0fba081409480490122008404680810cf21b4c2e5863524ba01a2046c22503a218d4369402182fa59b4010408181b2078a034c313062e4f541a482ad02fa016c47d80c5245e202a024c069041a183402481b280ab00cc25b802d039600140b983192ada1f043e280550102282ca0795270252036407880ed055a083c929834e81030154016956d0f8a1f0401984b7000a05cc04083d103ba0a3c14b80a1008a05a2040c02d03960c64886802d0b561f7401984c308f203e43ac4055805a55b43e287b7006612dc0e5800502e60c64359803f00aa01b685c84b700ea0f442c8894903ba5a740f080b103810156a0780f1217500fe0168005006600fc0e5817306320154035806d0b1a076a036d56d00660f442a290d90f8a42e2035c0050096019414b8045028d0156415822d127a153405981da807f00140f38033096e00b41c987dd009600fc4158055209a049410e803d1192233c90988b3120e251c036806b011a06ac39c8081045e1afc05a86f3028e19fca43824900ae076c04ec3d10a8a1684142408d807a233443588cb115a0d8c1be87b10802046c51680830146026c0a185fb011221fa040c005005a015402081830fba0e4c0f3804b209a049410e803d119222cc03688cf128e22541be803f105600cc25b82331006020404681470c9a02240f781230de90236111834b06aa0c8c85d81eb01f205740de96fd06a102060928791006612dc13c8a772bb2068c91886b306460be417986f30dea42e4151868b0d0619041e888be808341341c987dd043646ec02095d880db012c1be829500ca060c10d8279034626ac1799571035501ae00281e7009600b402a821d007a233c4a38895209a00fc4158033096e0e4c035806d03061d8c0518227035602040a3864d011207c437a86f702f21acc33f94c5296605d2040c3231f5d01b610d8faf04f257643e281f90f8648c4027406b800a079c01e88cf128e232444f837d045e1afc13680a904ca1bcc10881830e8619fc0d589e71f5d0156002803f1056079c025802d006603440708077045e019435f80551192484c08781db13b21dc40ab88e30a6a26f202ac005007a087201fc005043a00b4a4587450b560e4c40d86b3000a079c025837d006612dc01e88c9119e484c4598947007e06ac8e988db024a157c2ad96a9209900fe002804b005a0e4c3ee8033007e0a540328297030603840a3821b23764134020d1c9126607f201fc5ab0726206ca4586310d6612dc37a95850c9a08b40a3893b06460f7404681da805b00140198827005a092c36a806b21f6020402a84b722f2010433f847b08fe11c4032806d014e515c8b28973128e05548a3803f2316100c203851920d23d72036c0b7024e188c08b406580960a3c117400da07648e41ee80c5001a176a020c005104e43ec8c7976f0dd2462c1009122805b001441380410066095c1c780e100da1acc8f991f5013a086c13c8815246202ac01684c3096e45447e2917700ca03bc346821c80cb209c032804b010e0d8c24e953880cb130c25b917701761a340ea402d845200cc22c80cb2ede0d4c7ec80c31f92457c7c38f5700ca00b205dc4c3096e45dc34681c50bce022a055d231006602acbb784c3096e43aa055c3531fb202ea04ec041000a209c03691f3006647ec055809d00f2034c34789d681a7039c03d4079837e5b340b7406d800a209c0208033019e0ef40369231077a033c0028827015601e487d9165013a034c50581b900620f4414b81dc813b049c04e813681a702ac413859101ae039c14a868f01a61bb405340e78392179c0b740a7a2f2515c8c7897308f6251c8a383ed0ddd010600280410d66092c067807980f2) (ReplayFast.packedGroup 6 0xe4c065803f0982164400880c5054a03ec0948093065e47342ed88cb0e1a004e2608163036d00460018077048216ac1c987dd098200fc00280d901ba03b412d821f299e20ac32c815d103a1b4c314863329de1124094801d0c3642fc37390ba800700fc00d8013000a000c011807b2c462614424826100f6282c09b801101a5008e001801b071e038401f80cf04361acc8f991f5135e0bf41a68023143a25740128591004e06640ca969c804f0d942f388e502c100961b2806280470d940118961022d008e1b28591048e106412392e711b625840cc401b8026000c1c780e1007e023c0b7821b024e006c0f4802d2c6625f48d2866f03aa032c01182a52885006e009816f019e0e3c10d89af0c6a00fc0938591000a000c413802d23e647d491a802512ba06fc08d801903aa1a3403491211fe602b431e824e8033032c26080ae802700fc00989390026000c00aca29022d004e093803f0d1e08a426589112a6a07544b580ad2346000c04780052c6607a450581dd005a004c35d89190399000e070904d024a00fc002800306ca005400c803b0b22009c0208189009655841be801b083e03d4b8388c91196233c33f870d015a484c483887111e25674089960b07660efc081803303c212dc1e885a10a8a1444208856913a61282013c03f0076164400c80150006009c0c481f50236236c26483390cfe1a34b1681f302f25dba013c03f0076164400c801500060d94070904d071e00141be893103925584067821b083e03d446589af2bb219fc346870d004e07140c3801b012e014a01dc019002a000c070904d024a0e3c0fb8137043601044d7820b01d5006600a800301c24134092838f007e1a3c14a8019007607dc075837d0ca602444d5403b8b2224449a9897506fa211cb1c81f48033000c01f893900060a5401f868f045200541b285ab01c24134092838f000a07dc025837d2ac2296c46488cb119e156c2ae88b3120e226c8d289470fca1c3400c86b3298a01b402f874504760be40bc81a303ad006637886f30c7e12dc01995e10432077c03081330aae037a00ac03f00060d94070904d0fba0e3c00281cb02e604bc3598019002a04dc34782950b0a03bc00d81af02fa00ec03280cd087e232c46791a5128e1f9437983c902421c34256939480770a54359800506f203ac185835b157e084413888cb119e226c4a3823b01121bc40bc80cd0c7e2be200ac019007e00140b986b300060d940708a1d019a0a5c2c2801501dd0066070904d025e00140b981cb007e000c2c88019007606bc02182db039258f40b580130041010e070904d007e000c0028173003200ec00d817d00ca010c0a9843f119621c48d28593079204840e38f9880cb06e4115831d0315010e01f8939000500ee2c880050492515c264897512ee046c4238849087e00ec16d815303720c74021815e8077072426581c4803300fc00281730d9a1acc070904d1416086400187dd071e086c50e895d135e245c943806f0486008414b80191f5e42e424c90ba803316441b284ad0982256c00bd69d0389000e01f80e1209a0014093806503aa006c0018a0b02e604bc0be82190d66005c1158149003200540b7401986e216443478911052625cc8748947095a12dc37881cf0c7e00645764017800a000c0b986cb01c2413403281d5003605f4093803f043609c40b7807900fa1a3ca45890f09920c240cb8ab0800700fc2d5812700ca075412a87dd000a000c0b780790d1e13240898593002e088c033882b00de003c46c863129d200ec0fd87030359019e11180e1209a001405f801303865ba453d81cf025a07740e995e9003a051200bc127007e01940ea8255000605bc34784c9022601e4070904d071e29dcaec86b30d960a940e784b7011a19240e6954b02ee0574b7e40038b56049c2c880e1209a04941c780cf0436005c4d795d9037e06ec15280732c7a0c6429d81d3039a1dc40014065824e00fc070868d0be613240b7811b043606fc525804080970924a1196ad12ee212422f821504c21d8c0fb403f80d600140328087043a019c025803f00e206acb4e84f50b1e02b411380bf02c501c601f800500960194043821d01c241340338071039605c409781830ec6089c26081af029501c60388005043a038482681e700820df40c19497044e155c26095e1077e52ac10c8ef7088501ae0028065010e03848268125071e019c025806b052a079c0c1821b008226bc10581aa810f001402580872c4626144248a8d04390196002804b045e019441381ff010d0196002822f0d7e00fc03280670096028405180950cbe0c84002877303960dfc10e83630736232444f85eb008e155c47a8acd2da9028e00280a1039616ac01f804b045e0dfc033817b0356087420087b1015a089c2c684c103620efc0239756814301dc002803f00ca08bc03380a10226028c0d48067000a08bc032803f00ee079c02580a10226028c1c987dd0d7e051c122951926da084408888a30e8d028e00281e7009606ac1af832f0536232c45682bd02f2028c0a383252a31028e32f9412814300140f3804b00ee08bc35f803f00ca019c8ca821d1192232c44f88b310e2155c050904d024a029c04a96570646028a053c1e7045e051c122811d0221028e002804b03560c9408d819b04a502860ab80ed027d019e002804b1056))) (q (q (ReplayFast.packedGroup 5 0xe4c036809914290026004800b824e00fc00081d50d1a10f2004c24f007e00040ea868d000600340934001800600fc0658001013e049c1b8800b0d7e0024bb781790022567443988af003206140df808303d200fc072870d2c7a07340b1802080330004093803f0006032c005809f0d7e0024bb780112b3a21d444a886f113e05e40a48129003258bc97180810982073a00cc373032609440f4821107064efa008c127013e0014089811b037e0dccaa6819304a2052409481e900ee0d5410f81a5299e422c4158a5900b9003604f84c9023606fcaa68193029204a40f480770051002601f80010196002c2d58393024e0dc42c88003013e001433f869d0d46533c41587e9099205744b88113023620743698893037e002439c81e91116058c0a48129039e1934141400b807e000409383710b22023c0028003013e00fc0169161098225f401195288003000400580eb06e600fc00180b7051e496c464889f06fe032c0858365000a467435f8117001a2a1c30a85d50c6a18a43188633299e20ac03e879103ee004419187b9003a03340d29087211a423c8408269210a191c37d82170a0622fa008d5192a560332006c5ab07260032005c003000202dc147803f06ca00148ce86bf022e16ac1c9800b001b01b4861400b800200fc00180b7051e0d948ce8117001607dc35f925b119222cc90987d3000a00342ea8633299e20ac02b81df025626ac05c80cd033600cc03a810f1c82097c7d0400d8006175c1c985ab0b26032c37c86d3003202bc33c8a510066003425680f9092213640188048801716ac00180b7000a05cc10280090df2006401980210016037a004c58d0396011c00281730006175431494cf105600842ab80608003000c01f8011006600940048027019619fc00f8033000a00b401085ab039605cc415807f063224f425b8559000208dc02440278b220d94120804511b60e6c8e6810703ea232446588cf0e1a484c4838871128e56740898593096e0d0c35f81b523520704095809c801300fc00180cb004a19fcbb786890d0200442c8814d06ca116411487d3000a0ad41b9954d04a204a4108821f004e09041cd91cd2e0e2324465883102da21c436386ff2b3a0cac01a87910e3a00240168615149d009e0c9802c804b16441b287e90992006c4bb811310920e7401e843f0406056418e85b8802300fc00184c10022009433f801b04960162012c005104e000c12586d5231e008e413805504961b5437590fa8023000c01f84c10022006c33f81a6803716441b287e9099225dc08d8849073a041a008c005002205cc525819305ba19ecbb7882b0d46243a008c0030482) (ReplayFast.packedGroup 4 0x5aa003c03f000e000c000804d0012013a005c02110550026347801b016e03ac1bf8213014a1c92003c0030002013401f81c902de5aec09b4001800e0004001803f0012027c0ea808f024e0dc42d291e480130004001803f001600fc001800100120dfc000803f000a001c4138003076a07fc045400b816e02f40124009851e02f40054007800200fca1180090006003412080070cfe186c005c28f004a02da003c03f00060004004800b284600341208007015a00441479707016d0046a118365072e4d64465868d10e25c6c077400786e6000c00680770012090401f836500020014aa68251025208449ac8397017a1a3446481f30192227ca8c81a5000e09a2006c00907260004001803f000a002c1b982dd054e54c441594ce8017508c0058025017a1a34147801680170d94a1180b701de0a3c1bf935a80130004001803f000a07543468009001600340b9922f0c0e049c2648113023601440df400d8b560e4c00281e900ee0034244823f0c1648bc46c94c500da026441587450ee20774093945712d622cc00881910552472447d8149209a55e4acf4011813e02140df400d80ee16ac1c98005001a0044036809904110046002805a801b01dc0f481d5013e00140a48129034a3d94006922f00561824780907f01f21184572400d8b56)) (q (ReplayFast.packedGroup 3 0x1afc087809b01aa00ba003c00d06fe002401f8365000e0ad40018001009a1f4c00581370d1e084c92d861b027a15ec0ef81f71192232c2ad855d0ac600dc44f8907234a04cc41887e50546063c06d400b800204dc00a803f0d1e00341bf9353000a05cc0e5800700060004026803f284609cc0d78167023e130400590f8801b000c05b803f0006000449c82308013000c01f8009001a24e405b400d807e00241bf86170d1e001c0018001009a001492d861b04ba23242ad91a328f2045c0808057001d002601f8007000204dc2c8800304620dfc026800524b6186c46588cf049221c44a3959d022657ec0e180330686) (ReplayFast.packedGroup 2 0x1c001809f000205bc109803f0d1e013435f81270b22227401c81d5015a05bc34780050992252408984ad096e073c1df89a501c61232003c03f000e1644006837f0012000c000804d000a496c30d91cd26a60ed446488cb04921c3411c81e1242621c4ace8aff0232045405680130066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43726 : (runProg 6 (evenMask 217) (s43726,get4 s43726 0) p43726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6439 := (m.poolC false [18, 57] [60] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h56 h64 h72 h76 h79 h80 h88 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s43726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3209,(R Z7336 u88 88),(R u1 Z3 1)⟩,⟨Z1030,Z4322,Z1030,Z1030⟩,⟨Z1831,Z5379,Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z6204,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z139,Z3493,(R Z7569 u88 88),Z139⟩,⟨(R Z1199 u88 88),(R Z4495 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1966,Z5509,Z1966,Z1966⟩,⟨(R u56 Z2736 56),Z6563,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3697,(R Z7688 u28 28),(R u1 Z414 1)⟩,⟨Z1390,(R Z4703 u112 112),Z1390,Z1390⟩,⟨Z2191,Z5641,Z2191,Z2191⟩,⟨(R u49 Z2907 49),(R Z6794 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z907,Z3884,(R Z7826 u64 64),Z907⟩,⟨(R u29 Z1557 29),(R (R Z5142 u78 78) u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2325 109),(R Z5802 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,Z7010,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3311 u112 112) u120 120),Z7498,(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4367,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,Z5418,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z6408 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,Z7605,(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),(R Z4532 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1998 39),(R Z5532 u96 96),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2778,Z6595,Z2778,Z2778⟩⟩,⟨⟨(R u106 Z505 106),Z3759,(R (R Z7726 u28 28) u64 64),(R u106 Z505 106)⟩,⟨Z1448,(R Z5076 u78 78),Z1448,Z1448⟩,⟨Z2223,Z5670,Z2223,Z2223⟩,⟨(R Z2972 u42 42),(R Z6821 u88 88),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z934,(R Z4140 u78 78),Z934,Z934⟩,⟨Z1659,(R Z5180 u78 78),Z1659,Z1659⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5867 u112 112),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7091,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3331,(R Z7517 u28 28),(R u65 Z62 65)⟩,⟨Z1131,Z4414,Z1131,Z1131⟩,⟨Z1865,Z5442,Z1865,Z1865⟩,⟨(R u56 Z2634 56),(R Z6457 u88 88),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u72 Z276 72),Z3594,(R (R Z7638 u28 28) u88 88),(R u72 Z276 72)⟩,⟨(R Z1330 u28 28),Z4568,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u72 Z2069 72),Z5574,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u39 Z2801 39),Z6640,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u12 Z580 12),Z3823,(R Z7758 u64 64),(R u12 Z580 12)⟩,⟨(R u29 Z1477 29),(R (R Z5097 u78 78) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2249 12),(R Z5708 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z2992 106),Z6850,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z971,(R (R Z4170 u78 78) u112 112),Z971,Z971⟩,⟨Z1750,Z5324,Z1750,Z1750⟩,⟨(R u49 Z2497 49),Z6020,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3095,(R Z7144 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3384,Z7541,(R u1 Z99 1)⟩,⟨Z1161,(R Z4450 u112 112),Z1161,Z1161⟩,⟨Z1937,Z5467,Z1937,Z1937⟩,⟨(R Z2675 u120 120),(R Z6516 u28 28),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3641,(R Z7660 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1356,Z4616,Z1356,Z1356⟩,⟨(R u106 Z2171 106),(R Z5598 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u56 Z2846 56),Z6684,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 (R u79 Z760 79) 80),Z3860,Z7789,(R u80 (R u79 Z760 79) 80)⟩,⟨(R u29 Z1502 29),(R Z5118 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3019,Z6950,Z3019,Z3019⟩⟩,⟨⟨Z999,Z4274,Z999,Z999⟩,⟨(R Z1814 u103 103),Z5350,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),(R Z6100 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7231 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3234 u64 64),Z7370,(R u1 Z14 1)⟩,⟨(R Z1037 u88 88),Z4332,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1835,(R Z5385 u112 112),Z1835,Z1835⟩,⟨(R u113 Z2554 113),(R Z6248 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3500,(R Z7573 u88 88),(R u12 Z161 12)⟩,⟨(R u56 Z1205 56),Z4504,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1971,Z5515,Z1971,Z1971⟩,⟨(R u56 Z2745 56),(R Z6568 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3718,(R Z7692 u28 28),(R u65 Z440 65)⟩,⟨Z1396,(R Z4707 u112 112),Z1396,Z1396⟩,⟨Z2203,(R Z5646 u112 112),Z2203,Z2203⟩,⟨(R u113 Z2939 113),Z6803,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z922,Z3934,(R Z7836 u64 64),Z922⟩,⟨(R u93 Z1590 93),(R (R Z5147 u78 78) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2332 45),(R Z5808 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3048,Z7029,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7503 u88 88),(R u65 Z34 65)⟩,⟨Z1095,(R Z4378 u96 96),Z1095,Z1095⟩,⟨Z1853,Z5425,Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6424,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3560,(R Z7617 u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R (R Z4536 u96 96) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2002 39),(R Z5539 u96 96),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2782 u120 120),Z6603,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z521 12),Z3763,Z7733,(R u12 Z521 12)⟩,⟨(R Z1463 u76 76),(R Z5082 u78 78),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2231,Z5677,Z2231,Z2231⟩,⟨(R u106 Z2978 106),(R Z6829 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z946,(R (R Z4145 u78 78) u96 96),Z946,Z946⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5185 u78 78) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5960,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3083,(R Z7095 u88 88),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,Z7524,(R u65 Z66 65)⟩,⟨Z1141,Z4420,Z1141,Z1141⟩,⟨Z1869,(R Z5449 u112 112),Z1869,Z1869⟩,⟨(R u56 Z2645 56),(R Z6472 u88 88),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u72 Z286 72),Z3614,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u72 Z286 72)⟩,⟨Z1341,(R Z4572 u112 112),Z1341,Z1341⟩,⟨(R u45 Z2096 45),(R Z5579 u112 112),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u39 Z2807 39),Z6648,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3830,Z7769,(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1485 93),(R Z5102 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2260 12),(R Z5715 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3002,Z6857,Z3002,Z3002⟩⟩,⟨⟨Z981,(R Z4179 u78 78),Z981,Z981⟩,⟨(R u106 Z1756 106),Z5328,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2505 49),Z6036,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3099,(R Z7162 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,(R Z7545 u64 64),(R u1 Z103 1)⟩,⟨Z1170,Z4460,Z1170,Z1170⟩,⟨Z1946,Z5478,Z1946,Z1946⟩,⟨(R Z2679 u120 120),(R (R Z6532 u28 28) u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3647,(R Z7665 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1360,(R Z4676 u112 112),Z1360,Z1360⟩,⟨(R u106 Z2177 106),(R Z5605 u96 96),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u56 Z2853 56),(R Z6700 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3868,Z7797,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5125 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2306 45),(R Z5752 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3026,(R (R Z6971 u28 28) u88 88),Z3026,Z3026⟩⟩,⟨⟨Z1008,Z4280,Z1008,Z1008⟩,⟨Z1819,Z5357,Z1819,Z1819⟩,⟨Z2522,Z6132,Z2522,Z2522⟩,⟨(R Z3182 u64 64),(R Z7236 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3243,Z7390,(R u65 Z21 65)⟩,⟨Z1042,(R Z4350 u112 112),Z1042,Z1042⟩,⟨Z1839,(R Z5403 u112 112),Z1839,Z1839⟩,⟨(R u113 Z2558 113),Z6280,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3506,(R (R Z7577 u64 64) u88 88),(R u72 Z179 72)⟩,⟨Z1212,Z4512,Z1212,Z1212⟩,⟨Z1975,Z5520,Z1975,Z1975⟩,⟨(R u56 Z2750 56),Z6576,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z455 u77 77),Z3730,(R Z7699 u28 28),(R Z455 u77 77)⟩,⟨Z1407,Z4727,Z1407,Z1407⟩,⟨Z2211,(R Z5654 u96 96),Z2211,Z2211⟩,⟨Z2950,Z6808,Z2950,Z2950⟩⟩,⟨⟨Z926,(R Z4128 u78 78),Z7846,Z926⟩,⟨(R u93 Z1594 93),(R Z5155 u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2339 45),Z5816,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3052,(R Z7083 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R Z7508 u88 88),(R u1 Z38 1)⟩,⟨Z1107,Z4398,Z1107,Z1107⟩,⟨Z1857,Z5430,Z1857,Z1857⟩,⟨(R u113 Z2612 113),Z6439,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z3569,(R Z7626 u64 64),Z256⟩,⟨(R u93 Z1299 93),(R Z4547 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2032 39),(R Z5546 u112 112),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2786 u120 120),Z6616,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z3771,Z7741,(R u79 Z551 79)⟩,⟨(R u29 Z1469 29),(R Z5087 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2237,Z5695,Z2237,Z2237⟩,⟨(R u106 Z2984 106),Z6839,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z958,(R Z4151 u78 78),Z958,Z958⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5988 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3087,(R Z7112 u88 88),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3355,Z7532,(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),(R Z4427 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5454 u96 96),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2652,(R Z6484 u88 88),Z2652,Z2652⟩⟩,⟨⟨Z300,Z3618,(R Z7646 u88 88),Z300⟩,⟨Z1346,Z4586,Z1346,Z1346⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5586,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2835 u120 120),Z6660,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z693 u16 16),Z3845,(R Z7775 u64 64),(R Z693 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5106 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2270 106),(R Z5722 u96 96),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3007,Z6864,Z3007,Z3007⟩⟩,⟨⟨Z986,(R Z4184 u78 78),Z986,Z986⟩,⟨(R u39 Z1770 39),(R Z5335 u112 112),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2509 113),Z6068,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3104,(R Z7176 u88 88),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,Z7554,(R u65 Z117 65)⟩,⟨Z1187,Z4467,Z1187,Z1187⟩,⟨Z1953,Z5496,Z1953,Z1953⟩,⟨Z2705,Z6543,Z2705,Z2705⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3656,(R (R Z7672 u64 64) u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1380,Z4690,Z1380,Z1380⟩,⟨(R u106 Z2182 106),Z5614,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6723,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3876,(R Z7807 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5129 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),Z5777,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3031,(R Z6987 u28 28),Z3031,Z3031⟩⟩,⟨⟨(R Z1015 u28 28),Z4302,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1823,(R Z5367 u96 96),Z1823,Z1823⟩,⟨(R u49 Z2526 49),Z6156,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3197,Z7285,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3260,(R Z7490 u28 28),(R u65 Z25 65)⟩,⟨Z1065,Z4359,Z1065,Z1065⟩,⟨Z1845,(R Z5409 u112 112),Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6372,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z3527,(R Z7586 u28 28),Z194⟩,⟨Z1254,(R Z4518 u96 96),Z1254,Z1254⟩,⟨(R u39 Z1984 39),(R Z5527 u112 112),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2768,Z6587,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z470 12),Z3738,(R (R Z7711 u28 28) u64 64),(R u12 Z470 12)⟩,⟨Z1411,Z4732,Z1411,Z1411⟩,⟨Z2217,(R Z5661 u96 96),Z2217,Z2217⟩,⟨Z2961,(R Z6817 u64 64),Z2961,Z2961⟩⟩,⟨⟨Z930,(R Z4134 u78 78),Z930,Z930⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5162 u78 78),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2382,Z5860,Z2382,Z2382⟩,⟨Z3066,Z7087,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R Z7513 u28 28),(R u1 Z42 1)⟩,⟨Z1116,(R Z4404 u112 112),Z1116,Z1116⟩,⟨Z1861,Z5437,Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R (R Z6449 u28 28) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z266,Z3578,(R (R Z7634 u28 28) u88 88),Z266⟩,⟨Z1316,(R Z4551 u96 96),Z1316,Z1316⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5556,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6631,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R Z562 u76 76),Z3794,Z7746,(R Z562 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5091 u78 78) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,(R Z5701 u112 112),Z2241,Z2241⟩,⟨(R u106 Z2988 106),Z6846,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z967,(R Z4166 u78 78),Z967,Z967⟩,⟨Z1735,Z5317,Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6004,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3091,Z7129,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,Z7537,(R u1 Z89 1)⟩,⟨Z1154,Z4436,Z1154,Z1154⟩,⟨Z1924,(R Z5461 u96 96),Z1924,Z1924⟩,⟨Z2668,(R Z6500 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3633,(R Z7653 u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1350,(R Z4602 u112 112),Z1350,Z1350⟩,⟨(R u106 Z2164 106),(R Z5593 u112 112),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2839 u103 103),Z6676,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3854,Z7782,(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1497 93),(R Z5113 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5740 u96 96),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3012,Z6876,Z3012,Z3012⟩⟩,⟨⟨Z992,Z4254,Z992,Z992⟩,⟨Z1799,(R Z5341 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6084,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7207,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R Z7565 u64 64),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),Z4476,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1961,(R Z5501 u112 112),Z1961,Z1961⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3680,(R (R Z7681 u64 64) u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1384 u28 28),(R Z4699 u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2186 106),Z5623,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2893,Z6740,Z2893,Z2893⟩⟩,⟨⟨Z883,Z3880,(R Z7814 u64 64),Z883⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5136 u78 78),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u109 Z2319 109),(R Z5782 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3035,Z7001,Z3035,Z3035⟩⟩,⟨⟨Z1023,Z4313,Z1023,Z1023⟩,⟨Z1827,(R Z5372 u96 96),Z1827,Z1827⟩,⟨(R u49 Z2530 49),(R Z6188 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3205,Z7312,Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,(R Z7339 u88 88),(R u1 Z4 1)⟩,⟨Z1031,(R Z4325 u96 96),Z1031,Z1031⟩,⟨Z1832,Z5380,Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z6212,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z141,Z3495,(R Z7570 u88 88),Z141⟩,⟨Z1200,(R Z4496 u112 112),Z1200,Z1200⟩,⟨Z1967,(R Z5510 u96 96),Z1967,Z1967⟩,⟨(R u56 Z2738 56),Z6564,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3703,(R Z7689 u28 28),(R u1 Z415 1)⟩,⟨Z1393,(R Z4704 u112 112),Z1393,Z1393⟩,⟨Z2197,Z5642,Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R Z6795 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z908,Z3885,(R Z7829 u64 64),Z908⟩,⟨(R u29 Z1564 29),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5804,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3044,Z7011,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3312 u96 96) u120 120),Z7499,(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4368,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5419,Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6412,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,Z7606,(R u65 Z226 65)⟩,⟨(R u29 Z1267 29),(R (R Z4533 u96 96) u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1999 39),(R Z5533 u96 96),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2779,Z6596,Z2779,Z2779⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3760,(R (R Z7729 u28 28) u64 64),(R (R Z506 u76 76) u78 78)⟩,⟨Z1454,(R (R Z5077 u78 78) u96 96),Z1454,Z1454⟩,⟨Z2224,Z5671,Z2224,Z2224⟩,⟨Z2973,(R Z6822 u88 88),Z2973,Z2973⟩⟩,⟨⟨Z936,(R Z4142 u78 78),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),(R Z5868 u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3079,Z7092,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,(R (R Z7521 u28 28) u64 64),(R u65 Z63 65)⟩,⟨Z1138,Z4416,Z1138,Z1138⟩,⟨Z1866,(R Z5443 u96 96),Z1866,Z1866⟩,⟨Z2637,(R Z6460 u88 88),Z2637,Z2637⟩⟩,⟨⟨(R u72 Z277 72),Z3595,(R (R Z7639 u28 28) u88 88),(R u72 Z277 72)⟩,⟨Z1335,(R Z4569 u112 112),Z1335,Z1335⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5575,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u39 Z2803 39),Z6643,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3826,Z7761,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1479 29),(R Z5099 u78 78),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2250,(R Z5711 u96 96),Z2250,Z2250⟩,⟨Z2994,Z6851,Z2994,Z2994⟩⟩,⟨⟨Z972,(R (R Z4171 u78 78) u112 112),Z972,Z972⟩,⟨Z1751,Z5325,Z1751,Z1751⟩,⟨(R u49 Z2500 49),Z6024,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3096,Z7145,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,Z7542,(R u1 Z100 1)⟩,⟨Z1165,(R Z4451 u112 112),Z1165,Z1165⟩,⟨Z1940,(R Z5468 u112 112),Z1940,Z1940⟩,⟨(R Z2676 u120 120),(R Z6520 u28 28),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3642,(R Z7661 u88 88),(R u79 Z340 79)⟩,⟨Z1357,Z4619,Z1357,Z1357⟩,⟨(R u106 Z2174 106),(R Z5599 u96 96),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u56 Z2847 56),(R Z6688 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u79 Z768 79),Z3861,(R Z7790 u64 64),(R u79 Z768 79)⟩,⟨(R u29 Z1503 29),(R Z5121 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2301 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3020,Z6951,Z3020,Z3020⟩⟩,⟨⟨Z1001,Z4276,Z1001,Z1001⟩,⟨Z1815,Z5351,Z1815,Z1815⟩,⟨(R u113 Z2518 113),Z6120,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3158,(R Z7232 u88 88),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3235 u64 64),Z7373,(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),Z4336,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1836,Z5387,Z1836,Z1836⟩,⟨(R u113 Z2555 113),(R Z6252 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3501,(R Z7574 u88 88),(R Z164 u8 8)⟩,⟨Z1206,Z4507,Z1206,Z1206⟩,⟨Z1972,(R Z5516 u112 112),Z1972,Z1972⟩,⟨(R u56 Z2747 56),Z6571,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R (R Z7696 u28 28) u64 64),(R u65 Z441 65)⟩,⟨Z1400,(R Z4708 u112 112),Z1400,Z1400⟩,⟨Z2204,Z5651,Z2204,Z2204⟩,⟨Z2942,(R Z6805 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z923,Z3938,(R Z7839 u64 64),Z923⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5151 u78 78),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2333 45),(R Z5809 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3049,(R Z7030 u64 64),Z3049,Z3049⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7504 u88 88),Z35⟩,⟨Z1096,(R Z4380 u96 96),Z1096,Z1096⟩,⟨Z1854,(R Z5426 u112 112),Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3563,Z7620,(R Z244 u77 77)⟩,⟨(R u93 Z1287 93),(R Z4542 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2003 39),(R Z5540 u96 96),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2783 u120 120),Z6604,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z522 12),Z3764,Z7734,(R u12 Z522 12)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5083 u78 78) u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2233,Z5678,Z2233,Z2233⟩,⟨Z2979,(R Z6830 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z953,(R (R Z4146 u78 78) u96 96),Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5186 u78 78) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5968,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3084,Z7101,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,Z7529,(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),Z4422,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,Z5451,Z1870,Z1870⟩,⟨(R u56 Z2646 56),(R Z6476 u88 88),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u72 Z289 72),Z3615,(R Z7643 u88 88),(R u72 Z289 72)⟩,⟨Z1342,Z4578,Z1342,Z1342⟩,⟨(R Z2107 u42 42),(R Z5580 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2828,(R Z6651 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3831,Z7770,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1486 93),(R Z5103 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2261 12),(R Z5716 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3003,Z6859,Z3003,Z3003⟩⟩,⟨⟨Z983,(R Z4180 u78 78),Z983,Z983⟩,⟨Z1757,(R Z5329 u96 96),Z1757,Z1757⟩,⟨(R u113 Z2506 113),Z6052,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3100,Z7165,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7546,(R u1 Z104 1)⟩,⟨Z1171,Z4462,Z1171,Z1171⟩,⟨Z1948,Z5479,Z1948,Z1948⟩,⟨(R Z2680 u120 120),Z6535,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z3649,(R (R Z7666 u64 64) u88 88),(R u72 Z383 72)⟩,⟨Z1374,Z4683,Z1374,Z1374⟩,⟨(R u106 Z2178 106),(R Z5606 u96 96),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u56 Z2856 56),(R Z6708 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3873,Z7798,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5126 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2307 45),(R Z5756 u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3028,(R Z6973 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R Z1010 u28 28),Z4290,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1820,Z5361,Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z6136,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3183,(R (R Z7237 u64 64) u88 88),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3245,(R Z7391 u64 64),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z4351 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,Z5405,Z1840,Z1840⟩,⟨Z2574,(R Z6292 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z180 72),Z3510,(R Z7580 u28 28),(R u72 Z180 72)⟩,⟨(R u56 Z1214 56),(R Z4515 u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1976,(R Z5521 u96 96),Z1976,Z1976⟩,⟨Z2751,Z6579,Z2751,Z2751⟩⟩,⟨⟨Z459,Z3733,(R (R Z7704 u28 28) u64 64),Z459⟩,⟨Z1408,Z4728,Z1408,Z1408⟩,⟨Z2212,(R Z5657 u96 96),Z2212,Z2212⟩,⟨Z2953,Z6811,Z2953,Z2953⟩⟩,⟨⟨Z927,(R Z4130 u78 78),(R Z7848 u64 64),Z927⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5156 u78 78),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z5854 u112 112),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3054,(R Z7084 u28 28),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R Z7509 u88 88),(R u1 Z39 1)⟩,⟨Z1108,(R Z4401 u112 112),Z1108,Z1108⟩,⟨Z1858,Z5431,Z1858,Z1858⟩,⟨(R u113 Z2613 113),Z6440,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z257,Z3572,(R Z7629 u64 64),Z257⟩,⟨Z1304,(R Z4548 u96 96),Z1304,Z1304⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5548,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2787,Z6620,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z555 79),Z3773,Z7742,(R u79 Z555 79)⟩,⟨(R u29 Z1470 29),(R Z5088 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2238,Z5697,Z2238,Z2238⟩,⟨Z2985,Z6840,Z2985,Z2985⟩⟩,⟨⟨Z959,(R Z4152 u78 78),Z959,Z959⟩,⟨Z1712,Z5313,Z1712,Z1712⟩,⟨(R (R Z2459 u16 16) u64 64),Z5992,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3088,(R Z7113 u88 88),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3357,Z7533,(R u65 Z71 65)⟩,⟨Z1146,Z4430,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R Z5455 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2662,(R Z6488 u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u39 Z316 39),Z3619,(R Z7648 u88 88),(R u39 Z316 39)⟩,⟨Z1347,Z4588,Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R Z5587 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6664,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z694 u16 16),Z3847,Z7776,(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5109 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2271 106),(R Z5723 u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3008,(R Z6868 u64 64),Z3008,Z3008⟩⟩,⟨⟨Z988,(R Z4186 u78 78),Z988,Z988⟩,⟨(R u39 Z1782 39),Z5337,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2510 113),Z6072,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7177 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R Z7556 u64 64),(R u65 Z118 65)⟩,⟨Z1190,Z4468,Z1190,Z1190⟩,⟨Z1956,Z5497,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6544,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3672,(R Z7675 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1381 u28 28),Z4691,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2183 106),Z5619,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6725,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3877,Z7808,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5132 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z5778,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3032,(R (R Z6991 u28 28) u64 64),Z3032,Z3032⟩⟩,⟨⟨Z1017,Z4306,Z1017,Z1017⟩,⟨Z1824,(R (R Z5368 u96 96) u112 112),Z1824,Z1824⟩,⟨(R u49 Z2527 49),(R Z6168 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3198,(R Z7286 u64 64),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3261,Z7492,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4362,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,(R Z5410 u112 112),Z1846,Z1846⟩,⟨(R u49 Z2578 49),Z6380,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3528,(R (R Z7587 u28 28) u64 64),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R Z4520 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1987 39),Z5529,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2769,Z6588,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z471 12),Z3739,(R Z7712 u28 28),(R u12 Z471 12)⟩,⟨Z1412,(R Z5073 u78 78),Z1412,Z1412⟩,⟨Z2219,(R Z5662 u96 96),Z2219,Z2219⟩,⟨(R Z2969 u42 42),(R (R Z6818 u28 28) u88 88),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z931,(R Z4135 u78 78),Z931,Z931⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5163 u78 78),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),Z5861,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7088,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R Z7514 u28 28),(R u1 Z43 1)⟩,⟨Z1117,Z4410,Z1117,Z1117⟩,⟨Z1862,(R Z5438 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z6451 u28 28) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z3589,(R (R Z7635 u28 28) u88 88),Z267⟩,⟨Z1327,(R Z4552 u96 96),Z1327,Z1327⟩,⟨Z2041,Z5557,Z2041,Z2041⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6632,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u12 Z567 12),Z3799,(R Z7747 u64 64),(R u12 Z567 12)⟩,⟨(R u29 Z1474 29),(R Z5092 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z5705,Z2242,Z2242⟩,⟨(R u106 Z2989 106),(R Z6847 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z968,(R Z4167 u78 78),Z968,Z968⟩,⟨(R Z1736 u42 42),Z5318,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2492 49),Z6008,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3092,Z7131,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,(R Z7538 u64 64),(R u1 Z90 1)⟩,⟨Z1155,Z4446,Z1155,Z1155⟩,⟨Z1928,(R Z5462 u96 96),Z1928,Z1928⟩,⟨Z2669,(R Z6504 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u72 Z329 72),Z3635,(R Z7654 u88 88),(R u72 Z329 72)⟩,⟨Z1353,(R Z4603 u112 112),Z1353,Z1353⟩,⟨(R u106 Z2165 106),Z5595,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u56 Z2841 56),Z6680,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3855,Z7783,(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5114 u78 78),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2297 45),(R Z5741 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3015,(R Z6877 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z993,Z4258,Z993,Z993⟩,⟨Z1811,Z5343,Z1811,Z1811⟩,⟨(R u113 Z2514 113),Z6088,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7215 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R Z7566 u64 64),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),Z4492,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1962,(R Z5502 u112 112),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6556,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3684,(R (R Z7684 u64 64) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1385 u28 28),(R Z4700 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2187 106),Z5624,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u49 Z2895 49),Z6742,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z894,Z3881,(R Z7817 u64 64),Z894⟩,⟨Z1553,(R Z5137 u78 78),Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z5786,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3037,Z7003,Z3037,Z3037⟩⟩,⟨⟨Z1024,Z4314,Z1024,Z1024⟩,⟨Z1828,Z5373,Z1828,Z1828⟩,⟨(R u49 Z2531 49),(R Z6192 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3206,(R Z7319 u64 64),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3232 u64 64),(R (R Z7342 u64 64) u88 88),(R u1 Z7 1)⟩,⟨Z1035,(R Z4326 u96 96),Z1035,Z1035⟩,⟨Z1833,Z5381,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6220,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u12 Z149 12),Z3496,(R Z7571 u88 88),(R u12 Z149 12)⟩,⟨Z1202,Z4502,Z1202,Z1202⟩,⟨Z1968,Z5511,Z1968,Z1968⟩,⟨Z2742,(R Z6565 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z429,Z3704,(R Z7690 u28 28),Z429⟩,⟨Z1394,(R Z4705 u112 112),Z1394,Z1394⟩,⟨Z2198,(R Z5644 u112 112),Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z6798,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z920,Z3886,(R Z7832 u64 64),Z920⟩,⟨(R u29 Z1566 29),(R (R Z5145 u78 78) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2329,Z5805,Z2329,Z2329⟩,⟨Z3046,(R Z7021 u64 64),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3313 u96 96) u112 112),(R Z7500 u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1088 93),Z4370,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,(R Z5420 u96 96),Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6416,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3542,Z7612,(R u65 Z227 65)⟩,⟨Z1278,(R (R Z4534 u96 96) u112 112),Z1278,Z1278⟩,⟨(R u39 Z2000 39),(R Z5536 u96 96),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2780,(R Z6599 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z512,Z3761,(R (R Z7731 u28 28) u64 64),Z512⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5078 u78 78),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨Z2225,Z5674,Z2225,Z2225⟩,⟨(R u106 Z2975 106),(R Z6823 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z941,(R Z4143 u78 78),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5872,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3080,Z7093,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3335,Z7522,(R u65 Z64 65)⟩,⟨Z1139,Z4417,Z1139,Z1139⟩,⟨Z1867,Z5445,Z1867,Z1867⟩,⟨(R u56 Z2639 56),(R Z6464 u88 88),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z283,Z3596,(R (R Z7640 u28 28) u88 88),Z283⟩,⟨Z1336,(R Z4570 u112 112),Z1336,Z1336⟩,⟨Z2083,Z5576,Z2083,Z2083⟩,⟨(R u39 Z2804 39),Z6644,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3827,(R Z7762 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1483 29),(R Z5100 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2251 12),(R (R Z5712 u96 96) u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2999,(R Z6855 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z979,(R (R Z4172 u78 78) u112 112),Z979,Z979⟩,⟨(R u106 Z1753 106),Z5326,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2502 49),(R Z6028 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3097,(R Z7151 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3405,Z7543,(R u1 Z101 1)⟩,⟨Z1167,(R Z4452 u112 112),Z1167,Z1167⟩,⟨Z1943,Z5475,Z1943,Z1943⟩,⟨(R Z2677 u120 120),(R Z6524 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3644,(R Z7662 u88 88),(R u79 Z343 79)⟩,⟨Z1358,Z4620,Z1358,Z1358⟩,⟨(R u106 Z2175 106),(R Z5602 u96 96),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u56 Z2850 56),Z6692,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3864,(R Z7793 u64 64),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1504 29),(R (R Z5122 u78 78) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),(R Z5750 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3023,(R Z6959 u88 88),Z3023,Z3023⟩⟩,⟨⟨Z1002,Z4277,Z1002,Z1002⟩,⟨(R Z1817 u103 103),(R Z5352 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),(R Z6124 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3180 u64 64),(R Z7234 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,Z7379,(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),Z4346,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1837,Z5388,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6256,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3503,(R Z7575 u88 88),(R u72 Z173 72)⟩,⟨(R u56 Z1208 56),Z4508,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1973,Z5518,Z1973,Z1973⟩,⟨(R u56 Z2748 56),Z6572,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R Z7697 u28 28),(R u65 Z446 65)⟩,⟨Z1402,Z4722,Z1402,Z1402⟩,⟨Z2209,Z5652,Z2209,Z2209⟩,⟨Z2946,(R Z6806 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z924,Z3963,Z7844,Z924⟩,⟨(R u93 Z1592 93),(R (R Z5152 u78 78) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2337 45),(R Z5810 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3050,Z7054,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R Z7505 u88 88),(R u1 Z36 1)⟩,⟨Z1101,Z4386,Z1101,Z1101⟩,⟨Z1855,Z5428,Z1855,Z1855⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3564,(R Z7622 u64 64),Z247⟩,⟨(R u93 Z1292 93),(R Z4543 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,(R Z5541 u96 96),Z2030,Z2030⟩,⟨(R Z2784 u120 120),Z6608,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z528,Z3765,Z7735,Z528⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5085 u78 78),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨Z2235,Z5679,Z2235,Z2235⟩,⟨(R u106 Z2982 106),(R Z6833 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z954,(R (R Z4147 u78 78) u96 96),Z954,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5190 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2456 u64 64),Z5980,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3085,(R Z7106 u64 64),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R Z7530 u64 64),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),(R Z4425 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u56 Z2647 56),(R Z6479 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z292,Z3616,(R Z7644 u88 88),Z292⟩,⟨Z1344,Z4580,Z1344,Z1344⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5584,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2831,(R Z6652 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3842,Z7771,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5104 u78 78) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2262 12),(R Z5719 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3005,(R Z6862 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z984,(R Z4182 u78 78),Z984,Z984⟩,⟨Z1761,Z5330,Z1761,Z1761⟩,⟨(R u113 Z2507 113),(R Z6056 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3101,(R Z7166 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R Z7551 u64 64),(R u65 Z115 65)⟩,⟨Z1172,Z4464,Z1172,Z1172⟩,⟨Z1949,Z5480,Z1949,Z1949⟩,⟨Z2681,Z6536,Z2681,Z2681⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3651,(R Z7667 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1375,Z4684,Z1375,Z1375⟩,⟨(R u106 Z2179 106),(R Z5607 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u56 Z2859 56),(R Z6712 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3874,Z7800,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5127 u78 78) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2312 45),(R Z5774 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3029,(R Z6974 u88 88),Z3029,Z3029⟩⟩,⟨⟨(R Z1013 u28 28),(R Z4294 u112 112),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1821,(R Z5363 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,(R (R Z7247 u28 28) u64 64),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3258,Z7393,(R u65 Z23 65)⟩,⟨(R u29 Z1056 29),(R Z4352 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1843,Z5406,Z1843,Z1843⟩,⟨Z2575,Z6352,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z186 72),Z3512,(R Z7581 u28 28),(R u72 Z186 72)⟩,⟨(R u56 Z1216 56),(R Z4516 u96 96),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1981 39),Z5523,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2752,Z6580,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z460 12),Z3735,(R Z7705 u28 28),(R u12 Z460 12)⟩,⟨Z1409,Z4730,Z1409,Z1409⟩,⟨Z2214,(R (R Z5658 u96 96) u112 112),Z2214,Z2214⟩,⟨Z2957,Z6812,Z2957,Z2957⟩⟩,⟨⟨Z928,(R Z4131 u78 78),Z928,Z928⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5159 u78 78),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5855 u112 112),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3055,Z7085,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R Z7510 u88 88),(R u1 Z40 1)⟩,⟨Z1111,(R Z4402 u112 112),Z1111,Z1111⟩,⟨Z1859,(R Z5432 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6444,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z264,Z3574,(R Z7631 u64 64),Z264⟩,⟨Z1307,(R Z4549 u96 96),Z1307,Z1307⟩,⟨(R u39 Z2035 39),Z5550,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6624,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u79 Z556 79),Z3774,Z7743,(R u79 Z556 79)⟩,⟨(R u29 Z1471 29),(R Z5089 u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2239,(R Z5699 u112 112),Z2239,Z2239⟩,⟨(R u106 Z2986 106),Z6841,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z960,(R Z4155 u78 78),Z960,Z960⟩,⟨(R Z1733 u42 42),Z5314,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5996,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3089,(R (R Z7117 u64 64) u88 88),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z87,Z3359,Z7534,Z87⟩,⟨(R Z1147 u88 88),Z4432,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5458 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2663,(R (R Z6492 u64 64) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R u39 Z319 39),Z3620,(R (R Z7651 u64 64) u88 88),(R u39 Z319 39)⟩,⟨Z1348,Z4600,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z5589,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6668,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z695 u16 16),Z3848,Z7777,(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5110 u78 78) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2276,(R Z5724 u96 96),Z2276,Z2276⟩,⟨Z3009,Z6871,Z3009,Z3009⟩⟩,⟨⟨Z989,(R Z4187 u78 78),Z989,Z989⟩,⟨(R u39 Z1783 39),Z5338,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2511 113),Z6076,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7203 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,Z7559,(R u65 Z125 65)⟩,⟨Z1192,(R Z4470 u96 96),Z1192,Z1192⟩,⟨Z1957,Z5498,Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z6547,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3675,(R (R Z7677 u64 64) u88 88),(R u72 Z392 72)⟩,⟨(R Z1382 u28 28),Z4692,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2184 106),(R Z5620 u112 112),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6735,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3878,Z7810,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5133 u78 78) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2316 109),(R Z5780 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3033,Z6993,Z3033,Z3033⟩⟩,⟨⟨Z1018,Z4308,Z1018,Z1018⟩,⟨Z1825,(R Z5370 u96 96),Z1825,Z1825⟩,⟨(R u49 Z2528 49),Z6184,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3199,(R Z7292 u64 64),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3263,Z7493,(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4364,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R Z5411 u112 112),Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R Z6400 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3531,(R Z7596 u64 64),(R u1 Z201 1)⟩,⟨(R u29 Z1260 29),(R Z4530 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1995 39),Z5530,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2770,Z6591,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z473 12),Z3756,(R (R Z7717 u28 28) u64 64),(R u12 Z473 12)⟩,⟨Z1441,(R Z5074 u78 78),Z1441,Z1441⟩,⟨Z2220,Z5666,Z2220,Z2220⟩,⟨(R Z2970 u42 42),(R Z6819 u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z932,(R Z4136 u78 78),Z932,Z932⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5164 u78 78),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5862,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3076 u28 28),Z7089,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R Z7515 u28 28),(R u1 Z44 1)⟩,⟨Z1119,Z4411,Z1119,Z1119⟩,⟨Z1863,Z5440,Z1863,Z1863⟩,⟨Z2626,(R (R Z6452 u28 28) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z269 u8 8),Z3591,(R (R Z7636 u28 28) u88 88),(R Z269 u8 8)⟩,⟨(R Z1328 u28 28),Z4556,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u56 Z2044 56),Z5558,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2796 56),Z6636,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z569 12),Z3800,Z7748,(R u12 Z569 12)⟩,⟨(R u29 Z1475 29),(R Z5093 u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,Z5706,Z2247,Z2247⟩,⟨Z2990,Z6848,Z2990,Z2990⟩⟩,⟨⟨Z969,(R Z4168 u78 78),Z969,Z969⟩,⟨(R Z1737 u42 42),Z5321,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2493 49),Z6012,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3093,(R Z7136 u64 64),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z7539,(R u1 Z91 1)⟩,⟨Z1158,Z4448,Z1158,Z1158⟩,⟨Z1934,(R Z5463 u96 96),Z1934,Z1934⟩,⟨Z2670,(R Z6508 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3637,(R Z7655 u88 88),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1354,(R Z4604 u112 112),Z1354,Z1354⟩,⟨(R u106 Z2166 106),Z5596,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u56 Z2843 56),Z6681,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3856,Z7785,(R u80 (R u79 Z758 79) 80)⟩,⟨Z1500,(R Z5115 u78 78),Z1500,Z1500⟩,⟨(R u45 Z2298 45),(R Z5742 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3016,(R Z6880 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z995,Z4262,Z995,Z995⟩,⟨(R Z1812 u103 103),Z5346,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),Z6092,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7227 u28 28) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R (R Z7567 u28 28) u88 88),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),(R Z4493 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1963,Z5507,Z1963,Z1963⟩,⟨Z2731,Z6559,Z2731,Z2731⟩⟩,⟨⟨Z406,Z3686,(R (R Z7686 u64 64) u88 88),Z406⟩,⟨Z1388,(R Z4701 u112 112),Z1388,Z1388⟩,⟨(R u106 Z2188 106),(R Z5638 u112 112),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u49 Z2901 49),(R Z6752 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z904,Z3882,(R Z7822 u64 64),Z904⟩,⟨(R u29 Z1554 29),(R (R Z5138 u78 78) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z5787,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,(R Z7008 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z1025,Z4318,Z1025,Z1025⟩,⟨Z1829,Z5376,Z1829,Z1829⟩,⟨(R u49 Z2532 49),Z6196,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3207,(R Z7320 u88 88),Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3233 u64 64),(R (R Z7352 u28 28) u64 64),(R u1 Z11 1)⟩,⟨(R Z1036 u88 88),(R Z4328 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,Z5384,Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R Z6232 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z156 12),Z3498,(R Z7572 u88 88),(R u12 Z156 12)⟩,⟨Z1203,Z4503,Z1203,Z1203⟩,⟨Z1969,Z5512,Z1969,Z1969⟩,⟨Z2743,(R Z6567 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R Z7691 u28 28),(R u65 Z434 65)⟩,⟨Z1395,(R Z4706 u112 112),Z1395,Z1395⟩,⟨Z2199,(R Z5645 u112 112),Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z6799,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z921,(R Z3931 u96 96),Z7835,Z921⟩,⟨(R u29 Z1568 29),(R (R Z5146 u78 78) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2331 45),Z5806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3047,(R Z7026 u64 64),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7501 u28 28) u88 88),(R u65 Z32 65)⟩,⟨Z1091,Z4374,Z1091,Z1091⟩,⟨Z1852,Z5422,Z1852,Z1852⟩,⟨(R u49 Z2591 49),Z6420,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3543,Z7614,(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R (R Z4535 u96 96) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2001 39),(R (R Z5537 u96 96) u112 112),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2781 u120 120),(R Z6600 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z516 12),Z3762,(R (R Z7732 u28 28) u64 64),(R u12 Z516 12)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5079 u78 78),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨Z2230,(R Z5675 u112 112),Z2230,Z2230⟩,⟨Z2976,(R (R Z6828 u64 64) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z943,(R Z4144 u78 78),Z943,Z943⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5184 u78 78) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),Z5956,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3082,(R Z7094 u64 64),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,Z7523,(R u65 Z65 65)⟩,⟨Z1140,Z4418,Z1140,Z1140⟩,⟨Z1868,Z5448,Z1868,Z1868⟩,⟨(R u56 Z2641 56),(R Z6468 u88 88),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R u72 Z285 72),Z3613,(R (R Z7641 u28 28) u88 88),(R u72 Z285 72)⟩,⟨Z1337,(R Z4571 u112 112),Z1337,Z1337⟩,⟨(R u45 Z2095 45),(R Z5578 u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u39 Z2806 39),Z6647,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3829,(R Z7765 u64 64),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1484 93),(R Z5101 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2252 12),(R Z5714 u96 96),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3000,Z6856,Z3000,Z3000⟩⟩,⟨⟨Z980,(R Z4178 u78 78),Z980,Z980⟩,⟨(R u106 Z1755 106),Z5327,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2504 49),Z6032,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3098,(R Z7157 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3432,Z7544,(R u1 Z102 1)⟩,⟨Z1169,Z4458,Z1169,Z1169⟩,⟨Z1945,(R Z5476 u112 112),Z1945,Z1945⟩,⟨Z2678,(R Z6528 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u72 Z380 72),Z3645,(R Z7664 u88 88),(R u72 Z380 72)⟩,⟨Z1359,(R Z4675 u112 112),Z1359,Z1359⟩,⟨(R u106 Z2176 106),(R (R Z5603 u96 96) u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u56 Z2852 56),Z6696,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z830,Z3866,(R Z7795 u64 64),Z830⟩,⟨(R u29 Z1505 29),(R Z5124 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2305 45),(R Z5751 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3025,Z6965,Z3025,Z3025⟩⟩,⟨⟨Z1005,Z4278,Z1005,Z1005⟩,⟨Z1818,Z5353,Z1818,Z1818⟩,⟨(R u113 Z2521 113),(R Z6128 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3181 u64 64),(R Z7235 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3242,(R Z7382 u64 64),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),(R Z4349 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1838,Z5389,Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6272,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3505,(R Z7576 u88 88),(R u72 Z174 72)⟩,⟨(R u56 Z1210 56),Z4510,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1974,Z5519,Z1974,Z1974⟩,⟨(R u56 Z2749 56),Z6575,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3724,(R Z7698 u28 28),(R u65 Z447 65)⟩,⟨Z1406,Z4724,Z1406,Z1406⟩,⟨Z2210,(R Z5653 u96 96),Z2210,Z2210⟩,⟨Z2947,(R Z6807 u28 28),Z2947,Z2947⟩⟩,⟨⟨Z925,(R Z4126 u78 78),(R Z7845 u64 64),Z925⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5154 u78 78),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2338 45),Z5814,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3051,Z7082,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R Z7506 u88 88),(R u1 Z37 1)⟩,⟨Z1106,Z4388,Z1106,Z1106⟩,⟨Z1856,Z5429,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z255,Z3566,Z7625,Z255⟩,⟨(R u93 Z1293 93),(R Z4546 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2031 39),Z5545,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2785,Z6612,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z550 79),Z3767,(R Z7740 u64 64),(R u79 Z550 79)⟩,⟨(R u29 Z1468 29),(R Z5086 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,(R Z5693 u112 112),Z2236,Z2236⟩,⟨Z2983,(R (R Z6838 u28 28) u64 64),Z2983,Z2983⟩⟩,⟨⟨Z957,(R (R Z4148 u78 78) u96 96),Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5191 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u16 16),(R Z5984 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3086,(R (R Z7107 u28 28) u88 88),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,Z7531,(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),(R Z4426 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5453,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2648,(R Z6480 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R Z298 u78 78),Z3617,(R Z7645 u88 88),(R Z298 u78 78)⟩,⟨Z1345,Z4584,Z1345,Z1345⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5585,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6656,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z692 u16 16),Z3843,Z7772,(R Z692 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5105 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2263 u42 42),(R (R Z5720 u96 96) u112 112),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3006,Z6863,Z3006,Z3006⟩⟩,⟨⟨Z985,(R Z4183 u78 78),Z985,Z985⟩,⟨Z1765,Z5334,Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R Z6060 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3102,(R Z7169 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,Z7553,(R u65 Z116 65)⟩,⟨Z1173,Z4466,Z1173,Z1173⟩,⟨Z1951,(R Z5494 u112 112),Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z6540,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3654,(R Z7669 u88 88),(R u72 Z386 72)⟩,⟨Z1377,Z4688,Z1377,Z1377⟩,⟨(R u106 Z2180 106),(R Z5612 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6718,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3875,(R Z7802 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5128 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),Z5776,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3030,(R (R Z6981 u64 64) u88 88),Z3030,Z3030⟩⟩,⟨⟨(R Z1014 u28 28),(R Z4296 u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1822,(R Z5364 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6148,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3196,(R Z7256 u64 64),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3259,(R Z7489 u88 88),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),Z4358,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1844,Z5407,Z1844,Z1844⟩,⟨(R u49 Z2576 49),(R Z6356 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3524,(R Z7582 u28 28),(R Z191 u76 76)⟩,⟨(R u56 Z1219 56),(R Z4517 u96 96),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u39 Z1983 39),Z5526,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2754,Z6584,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z462 12),Z3737,(R Z7706 u28 28),(R u12 Z462 12)⟩,⟨Z1410,Z4731,Z1410,Z1410⟩,⟨Z2215,(R Z5660 u96 96),Z2215,Z2215⟩,⟨Z2959,Z6815,Z2959,Z2959⟩⟩,⟨⟨Z929,(R Z4132 u78 78),Z929,Z929⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5160 u78 78) u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2363 109),(R Z5856 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3060,Z7086,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R (R Z7511 u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z1114,(R Z4403 u112 112),Z1114,Z1114⟩,⟨Z1860,Z5434,Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R Z6448 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z265,Z3575,(R (R Z7633 u28 28) u88 88),Z265⟩,⟨Z1315,(R Z4550 u96 96),Z1315,Z1315⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5554 u112 112),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2791 56),(R Z6628 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u79 Z557 79),Z3793,Z7744,(R u79 Z557 79)⟩,⟨(R u29 Z1472 29),(R Z5090 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2240,(R Z5700 u112 112),Z2240,Z2240⟩,⟨Z2987,Z6842,Z2987,Z2987⟩⟩,⟨⟨Z962,(R Z4156 u78 78),Z962,Z962⟩,⟨(R Z1734 u42 42),(R Z5316 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6000,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3090,(R (R Z7127 u28 28) u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨Z88,Z3366,Z7535,Z88⟩,⟨Z1148,Z4434,Z1148,Z1148⟩,⟨(R Z1920 u103 103),(R (R Z5459 u96 96) u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2664,(R Z6496 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3632,(R Z7652 u88 88),(R (R Z321 u8 8) u15 15)⟩,⟨Z1349,(R Z4601 u112 112),Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z5592,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6672 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3852,(R Z7781 u64 64),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1495 93),(R Z5112 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 Z2282 106),(R (R Z5738 u96 96) u112 112),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3011,(R Z6873 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z990,(R Z4188 u78 78),Z990,Z990⟩,⟨Z1789,Z5339,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6080,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7204 u28 28),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R Z7560 u64 64),(R u65 Z126 65)⟩,⟨Z1193,(R Z4472 u96 96),Z1193,Z1193⟩,⟨Z1960,(R Z5500 u112 112),Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z6548,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3677,(R Z7680 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1383 u28 28),(R Z4698 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2185 106),Z5622,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6736 u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3879,(R Z7811 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5135 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2318 109),(R Z5781 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3034,(R Z7000 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z1019,Z4310,Z1019,Z1019⟩,⟨Z1826,(R Z5371 u96 96),Z1826,Z1826⟩,⟨(R u49 Z2529 49),(R Z6187 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3200,(R Z7308 u88 88),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3291,Z7494,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4366,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z5417,Z1848,Z1848⟩,⟨(R u49 Z2587 49),(R Z6404 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z218,Z3536,Z7599,Z218⟩,⟨(R u29 Z1261 29),(R Z4531 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1996 39),Z5531,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2777,Z6592,Z2777,Z2777⟩⟩,⟨⟨(R u106 Z495 106),Z3758,(R Z7725 u28 28),(R u106 Z495 106)⟩,⟨Z1443,(R Z5075 u78 78),Z1443,Z1443⟩,⟨Z2222,(R Z5667 u112 112),Z2222,Z2222⟩,⟨(R Z2971 u42 42),(R Z6820 u88 88),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z933,(R Z4139 u78 78),Z933,Z933⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5178 u78 78) u112 112),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2385 45),(R Z5866 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7090,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R Z7516 u28 28),(R u1 Z45 1)⟩,⟨Z1128,Z4413,Z1128,Z1128⟩,⟨Z1864,Z5441,Z1864,Z1864⟩,⟨Z2628,(R Z6456 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),Z3593,(R (R Z7637 u28 28) u88 88),(R Z270 u8 8)⟩,⟨(R Z1329 u28 28),Z4566,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u56 Z2047 56),(R Z5572 u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6639,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u12 Z574 12),Z3806,(R Z7753 u64 64),(R u12 Z574 12)⟩,⟨(R u29 Z1476 29),(R Z5096 u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2248,Z5707,Z2248,Z2248⟩,⟨(R u106 Z2991 106),Z6849,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z970,(R (R Z4169 u78 78) u112 112),Z970,Z970⟩,⟨(R u106 Z1749 106),(R Z5322 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2494 49),Z6016,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3094,Z7139,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,Z7540,(R u1 Z92 1)⟩,⟨Z1160,(R Z4449 u112 112),Z1160,Z1160⟩,⟨Z1936,Z5464,Z1936,Z1936⟩,⟨Z2674,(R Z6512 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u72 Z332 72),Z3639,(R (R Z7659 u64 64) u88 88),(R u72 Z332 72)⟩,⟨Z1355,Z4612,Z1355,Z1355⟩,⟨(R u106 Z2170 106),Z5597,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u56 Z2844 56),Z6683,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3857,(R Z7786 u64 64),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5116 u78 78) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),(R (R Z5744 u96 96) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨Z996,(R Z4270 u96 96),Z996,Z996⟩,⟨(R Z1813 u103 103),(R Z5347 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),Z6096,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7229 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,(R Z7568 u88 88),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),(R Z4494 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1964,Z5508,Z1964,Z1964⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3688,(R (R Z7687 u64 64) u88 88),(R u1 Z408 1)⟩,⟨Z1389,(R Z4702 u112 112),Z1389,Z1389⟩,⟨Z2189,Z5640,Z2189,Z2189⟩,⟨(R u49 Z2902 49),(R Z6767 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z906,Z3883,Z7825,Z906⟩,⟨(R u29 Z1555 29),(R (R Z5139 u78 78) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2323 109),Z5788,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3042,Z7009,Z3042,Z3042⟩⟩,⟨⟨Z1029,Z4320,Z1029,Z1029⟩,⟨Z1830,(R Z5377 u112 112),Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z6200,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3208,(R (R Z7332 u28 28) u88 88),Z3208,Z3208⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43726 ok43726)
