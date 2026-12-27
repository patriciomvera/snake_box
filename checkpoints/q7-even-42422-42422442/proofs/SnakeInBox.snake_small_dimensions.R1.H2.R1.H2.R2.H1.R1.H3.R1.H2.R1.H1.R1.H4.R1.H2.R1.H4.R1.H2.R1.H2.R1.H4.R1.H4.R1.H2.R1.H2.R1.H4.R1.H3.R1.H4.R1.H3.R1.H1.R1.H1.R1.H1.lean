import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s30660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300893987373086) (lf 8707754997987748134934) (lf 57349)) (node (lf 101716168335497) (lf 1080959578684112926) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745161) (lf 9298059838636526469184) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911023) (lf 972878684984377400) (lf 16040911023) (lf 16040911023))) (node (node (lf 13356032135) (lf 1008901984982138926) (lf 107757508788272) (lf 13356032135)) (node (lf 12282405043) (lf 1008905283852566580) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 1130481580922486792) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566573) (lf 1130534364192292972) (lf 8389566573) (lf 8389566573))) (node (node (lf 14161207443) (lf 14362001443) (lf 1108015258624950376) (lf 14161207443)) (node (lf 106115288703145) (lf 7527172396562072010796) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827031) (lf 1130493675953225742) (lf 1827031) (lf 1827031)) (node (lf 3211559) (lf 666609717644263436) (lf 3211559) (lf 3211559))) (node (node (lf 14832345237) (lf 9371729701549977747484) (lf 14832345237) (lf 14832345237)) (node (lf 12819292319) (lf 1080963978207084596) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 1130538756467507222) (lf 7986798663) (lf 7986798663)) (node (lf 3260777) (lf 7305586274501646270484) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1204363) (lf 1135014319085289502) (lf 9076545771971115532324) (lf 1204363)) (node (lf 26941055131685) (lf 9297978755151535980574) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329415221) (lf 107762542248004) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7453250302387237781643) (lf 864791188510081078) (lf 882806689014251576) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 1135012670488936512) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 1130512367248523272) (lf 5973401673) (lf 5973401673)) (node (lf 8523849793) (lf 666607517010395144) (lf 8523849793) (lf 8523849793))) (node (node (lf 5838659603) (lf 131955758227542) (lf 5838659603) (lf 5838659603)) (node (lf 1564843) (lf 9298167914032467279916) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 1130533258372415502) (lf 942181) (lf 942181)) (node (lf 3424565) (lf 9076680866765797359628) (lf 3424565) (lf 3424565))) (node (node (lf 1581215) (lf 7896071240443822080028) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 9298077846437966217268) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 1071946881670430756) (lf 7449976939) (lf 7449976939)) (node (lf 3252619) (lf 828743700665794580) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 123156577935456) (lf 882795693897973796) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 123155906297886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681671) (lf 123158993305676) (lf 16040681671) (lf 16040681671)) (node (lf 13798700558169410289718) (lf 1130533262130511942) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13758734477) (lf 13087801408) (lf 1098986069003206724) (lf 13758734477)) (node (lf 9002857885867424645268) (lf 1966248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 1130481581190922252) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 7231952413996934955016) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 139654084452478) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 100067235512366) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 891797948303196180) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 6051207674188580175886) (lf 3195205) (lf 3195205))) (node (node (lf 10773348923200854310916) (lf 16107405340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878448541828) (lf 105565330604086) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104127639757) (lf 1130533259983028262) (lf 139104127639757) (lf 139104127639757)) (node (lf 711654507528044572) (lf 1071938082557263892) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 4764803079) (lf 13087637548) (lf 9076861023945032040484) (lf 4764803079)) (node (lf 131403384971407) (lf 918828893258481708) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791060552) (lf 16913399932) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577896665) (lf 118757658525784) (lf 16577896665) (lf 16577896665))) (node (node (lf 11745353871) (lf 13423370312) (lf 972886378143219782) (lf 11745353871)) (node (lf 9076653869361651925158) (lf 7084360466799689891884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 85221547048972) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 9002902895471056437256) (lf 3440925) (lf 3440925))) (node (node (lf 1261056277933621256) (lf 918826693429919772) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 1130504671606538262) (lf 6778560549) (lf 6778560549)) (node (lf 3424599) (lf 7305793436785970806798) (lf 3424599) (lf 3424599))) (node (node (lf 10846928735012479320070) (lf 963862689837924382) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 117659958689846) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298226494919463764140) (lf 118757658394672) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 10469531676) (lf 747680008495218710) (lf 10469531676) (lf 10469531676))))) (node (node (node (node (lf 90119) (lf 878307491057238046) (lf 1071939182068891670) (lf 90119)) (node (lf 92919873962120) (lf 7379508364282998194206) (lf 92919873962120) (lf 92919873962120)) (node (lf 119310502109321) (lf 1080976073640476736) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175186156) (lf 1062950677531951160) (lf 16175186156) (lf 16175186156))) (node (node (lf 11342520455) (lf 878301994975412276) (lf 108858631045168) (lf 11342520455)) (node (lf 16308953267) (lf 864791195288076342) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 1130485978969063432) (lf 135804250415255) (lf 135804250415255)) (node (lf 1139548161054572732) (lf 1108015261108060268) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3557007381) (lf 15033172035) (lf 3557007381) (lf 3557007381)) (node (lf 864792845495992488) (lf 9371846803936382615596) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826975) (lf 137998239137806) (lf 1826975) (lf 1826975)) (node (lf 3326247) (lf 7231862344203410636812) (lf 3326247) (lf 3326247))) (node (node (lf 10551816850382935736334) (lf 98966515908636) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325151) (lf 7896071253637961613364) (lf 17114325151) (lf 17114325151)) (node (lf 16040911047) (lf 882795697320525860) (lf 16040911047) (lf 16040911047)) (node (lf 3244397) (lf 6125057704176870785044) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1597587) (lf 94569275613228) (lf 90165322580004) (lf 1597587)) (node (lf 59926672416781) (lf 7896071241543333707806) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114897932) (lf 112163608428616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664576181) (lf 1071964473856475204) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 42334217805837) (lf 963877534855512118) (lf 101162049732664) (lf 42334217805837)) (node (lf 101716973625493) (lf 963880282695057480) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 1130522262853320712) (lf 14564384969) (lf 14564384969)) (node (lf 3187075) (lf 6789077433839769534472) (lf 3187075) (lf 3187075))) (node (node (lf 30238650327059) (lf 1144031964036055126) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 9372080991117006307372) (lf 1466523) (lf 1466523)) (node (lf 942187) (lf 1130538755930636302) (lf 942187) (lf 942187)) (node (lf 3424567) (lf 972854491232206860) (lf 3424567) (lf 3424567))) (node (node (lf 1843357) (lf 7527172387765978988572) (lf 1843357) (lf 1843357)) (node (lf 1613893) (lf 16107601972) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 1130504672680280102) (lf 16040943819) (lf 16040943819)) (node (lf 3187075) (lf 882786896194338836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 138549740724348) (lf 8707755005684329529380) (lf 13221568645)) (node (lf 26941189349391) (lf 8265105202209998159902) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040648847) (lf 1080981572004003916) (lf 16040648847) (lf 16040648847)) (node (lf 16577880247) (lf 1130538759688732742) (lf 16577880247) (lf 16577880247))) (node (node (lf 112711552966797) (lf 1008911876090257472) (lf 8781623064364780814404) (lf 112711552966797)) (node (lf 65424767508503) (lf 131955758006358) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 1130485979237498892) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 828737105206640648) (lf 3162383) (lf 3162383))) (node (node (lf 3825393685) (lf 756691609286066204) (lf 3825393685) (lf 3825393685)) (node (lf 8389107741) (lf 9371765740242601426990) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 85222084116500) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 7231862345302922264590) (lf 3162439) (lf 3162439))) (node (node (lf 99517145063557) (lf 9298122869240100470812) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736542807803314182) (lf 9298023804341949300790) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057823949) (lf 1130537658029604902) (lf 132507057823949) (lf 132507057823949)) (node (lf 878297595318222876) (lf 1071938082557460500) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 2617434119) (lf 131954482970668) (lf 7969876236634862157862) (lf 2617434119)) (node (lf 1071961176664260774) (lf 810743601713020974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089988771729391762) (lf 1135039061855010902) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16510779608) (lf 1071975468972752984) (lf 16510779608) (lf 16510779608))) (node (node (lf 11745353871) (lf 131954818703432) (lf 9076861042636729712710) (lf 11745353871)) (node (lf 9076653868811560468630) (lf 9371756731943835041836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 85221547245580) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 1062924286098538504) (lf 3359007) (lf 3359007))) (node (node (lf 1286299) (lf 1134999475544096796) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 139649654702126) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 1130512368188047382) (lf 16443547845) (lf 16443547845)) (node (lf 3391835) (lf 891790796914212878) (lf 3391835) (lf 3391835))) (node (node (lf 88859811120685952352403462) (lf 1144006674933071902) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 139650191573046) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203907735787) (lf 129752774836272) (lf 140203907735787) (lf 140203907735787)) (node (lf 1008892084880957468) (lf 828744800177422358) (lf 1008892084880957468) (lf 1008892084880957468))))) (node (node (node (node (lf 1138821) (lf 963859941058854942) (lf 1107967979624923158) (lf 1138821)) (node (lf 1400875) (lf 1080962877219045406) (lf 1400875) (lf 1400875)) (node (lf 118760746303624) (lf 123158187999296) (lf 118760746303624) (lf 118760746303624)) (node (lf 1974508) (lf 1107986673805738040) (lf 1974508) (lf 1974508))) (node (node (lf 110512261111941) (lf 12080144436) (lf 129749620490288) (lf 110512261111941)) (node (lf 31339638464533) (lf 131953610522678) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1130494775062216712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800687) (lf 1130538762373087342) (lf 8523800687) (lf 8523800687))) (node (node (lf 85771907383428) (lf 16912769148) (lf 85771907383428) (lf 85771907383428)) (node (lf 417835) (lf 9371864818334892130348) (lf 417835) (lf 417835)) (node (lf 6510321753) (lf 891797947900542990) (lf 6510321753) (lf 6510321753)) (node (lf 3359023) (lf 738667311682322444) (lf 3359023) (lf 3359023))) (node (node (lf 10671546511) (lf 9371756723147742019612) (lf 10671546511) (lf 10671546511)) (node (lf 11806208975238779568176) (lf 9371810779537410097204) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15503777959) (lf 90170356006948) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 738671708118220820) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 98967322124340) (lf 1071946878650023972) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 109961766567966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 16107765832) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664461493) (lf 1107993270875504708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887797121271134789642) (lf 1135007172595253302) (lf 7969885260326791331908) (lf 9887797121271134789642)) (node (lf 134702859460773) (lf 1144024267790205000) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 1130533257969762312) (lf 1007709) (lf 1007709)) (node (lf 3318163) (lf 7969669054559328321544) (lf 3318163) (lf 3318163))) (node (node (lf 118208171532435) (lf 131956428505155) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 98967723868206) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 1130494775867523092) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 8707836057283482812428) (lf 3506491) (lf 3506491))) (node (node (lf 303139) (lf 9371846795140289593372) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 1080981570393391156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792478797) (lf 1130512369261789222) (lf 68726792478797) (lf 68726792478797)) (node (lf 3416479) (lf 8781532965983954173972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 783720904101576748) (lf 1062939679261327396) (lf 11074183301)) (node (lf 61026184060943) (lf 9298167906335885885470) (lf 61026184060943) (lf 61026184060943)) (node (lf 130855441318030) (lf 1144046260438679628) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577781975) (lf 16845176912) (lf 16577781975) (lf 16577781975))) (node (node (lf 9961448981879698046982) (lf 1135012670153392192) (lf 1107993268392362052) (lf 9961448981879698046982)) (node (lf 93696104730989123407855638) (lf 1144037461929738336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 85221546786828) (lf 1663131) (lf 1663131)) (node (lf 3326223) (lf 882780300735184904) (lf 3326223) (lf 3326223))) (node (node (lf 5973155863) (lf 7526983236581629083676) (lf 5973155863) (lf 5973155863)) (node (lf 16980123837) (lf 9371810776238875213870) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 1071941933398343700) (lf 7852597349) (lf 7852597349)) (node (lf 3342663) (lf 738668411193950222) (lf 3342663) (lf 3342663))) (node (node (lf 125906229502117) (lf 9372080982320913285148) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 1080973873946099766) (lf 15503794375) (lf 15503794375)) (node (lf 132507057627309) (lf 101163324604464) (lf 132507057627309) (lf 132507057627309)) (node (lf 864780749122306076) (lf 7231862349700968775702) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 10134560903) (lf 810743601377476654) (lf 91266445082662) (lf 10134560903)) (node (lf 35737416622125) (lf 963865989043896366) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254295) (lf 1144046261780856928) (lf 65426915254295) (lf 65426915254295)) (node (lf 16376332472) (lf 138004547862632) (lf 16376332472) (lf 16376332472))) (node (node (lf 1155209) (lf 13691543628) (lf 129749620686928) (lf 1155209)) (node (lf 4362543159) (lf 9297978762848117375020) (lf 4362543159) (lf 4362543159)) (node (lf 8523620447) (lf 1071941932861472780) (lf 8523620447) (lf 8523620447)) (node (lf 3522847) (lf 9076770936559321677832) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 1080958479038251036) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 1135039059170656302) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 85222218334230) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 1071934784022380558) (lf 3408225) (lf 3408225))) (node (node (lf 127004935774343) (lf 94568603549726) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874309) (lf 9371909859828724056118) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194343) (lf 135250333057072) (lf 16175194343) (lf 16175194343)) (node (lf 1135014318951071772) (lf 7305793441184017317910) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1138823) (lf 1008893184392585246) (lf 7305658340891777351716) (lf 1138823)) (node (lf 15772000427) (lf 7527091324072197799966) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 1080981571198697536) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 107762542051396) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 1135006073083625524) (lf 1108015258624950320) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 12886278208) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 1130504670667014152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148555360443547838) (lf 6124985639985762959368) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 98966516703364) (lf 17046683715) (lf 98966516703364) (lf 98966516703364)) (node (lf 1548459) (lf 139649520484396) (lf 1548459) (lf 1548459)) (node (lf 15101305049) (lf 972862741193359374) (lf 15101305049) (lf 15101305049)) (node (lf 3309873) (lf 7305793435686459179020) (lf 3309873) (lf 3309873))) (node (node (lf 8191210140077751713934) (lf 100066027552796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 9371846808334429126708) (lf 565315) (lf 565315)) (node (lf 1621353597059760200) (lf 90166933094427) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3277173) (lf 828743699055116308) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2483134469) (lf 109962438402120) (lf 828752498369429540) (lf 2483134469)) (node (lf 846771849111306380) (lf 7896125284738862252062) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 1135039060915486792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826975031351) (lf 1130522267014070342) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11610988677) (lf 900827140743299136) (lf 9076689904751377694788) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 1135019267558703180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1130537656016338952) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 7231871349203642138632) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145159) (lf 1144037459110920259) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 9371756733043346669614) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 828743703551475732) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 9076861010750892507148) (lf 3440961) (lf 3440961))) (node (node (lf 1368227) (lf 9298077833243826683932) (lf 1368227) (lf 1368227)) (node (lf 1026932878649893058) (lf 9371954894725486215220) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13429788191944442740780) (lf 1130522264866586662) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3383707) (lf 8707754996888236507156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 918828892922937388) (lf 972867686445547556) (lf 1105927)) (node (lf 61026049777679) (lf 9372080983420424912926) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 139652339056726) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310323415) (lf 138004682096720) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1215997190170861574) (lf 1144021520621748288) (lf 108858631127110) (lf 1215997190170861574)) (node (lf 135802102669463) (lf 6715398563727063498796) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 882790748511567884) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 891787498379329544) (lf 3424537) (lf 3424537))) (node (node (lf 5973155849) (lf 9297870667660967264284) (lf 5973155849) (lf 5973155849)) (node (lf 12684992669) (lf 9371846805035894243374) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 1130494776001740822) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 9076536752677232869390) (lf 3244369) (lf 3244369))) (node (node (lf 8412526037914533249156) (lf 819747501761806366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (node (lf 139104127393965) (lf 108862053597232) (lf 139104127393965) (lf 139104127393965)) (node (lf 900827138327379996) (lf 8781388851895389683734) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 11208351879) (lf 900815593925050414) (lf 9076861025044543668262) (lf 11208351879)) (node (lf 1466419) (lf 819754099502661684) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 129752774959212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089211) (lf 138005084799080) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 1008918477656555596) (lf 1062968266563846232) (lf 10134659219)) (node (lf 12416639157) (lf 8265006130714777223212) (lf 12416639157) (lf 12416639157)) (node (lf 8523603999) (lf 1130538755796418572) (lf 8523603999) (lf 8523603999)) (node (lf 3260709) (lf 9076861008551869251592) (lf 3260709) (lf 3260709))) (node (node (lf 10478164998020038606868) (lf 95667980976156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 7379517383576880857140) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 1071941933532561430) (lf 7047274535) (lf 7047274535)) (node (lf 3342691) (lf 6051207677487115059220) (lf 3342691) (lf 3342691))) (node (node (lf 8486322021408760414342) (lf 7084333437505344225310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 9372080996614564446262) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194287) (lf 891813891691561016) (lf 16175194287) (lf 16175194287)) (node (lf 92369916772382) (lf 8781532967083465801750) (lf 92369916772382) (lf 92369916772382)))))) (node (node (node (node (node (lf 90117) (lf 878301993499017246) (lf 972859988790345750) (lf 90117)) (node (lf 101716168319113) (lf 9297942726354516951070) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 9371846814931498893376) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718383) (lf 1130522266074546232) (lf 17114718383) (lf 17114718383))) (node (node (lf 1122313) (lf 1135002774548742190) (lf 972885277557686320) (lf 1122313)) (node (lf 12148170899) (lf 131953476304948) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 698139315229851656) (lf 122610110881943) (lf 122610110881943)) (node (lf 114852565098911132447113276) (lf 1099008061853302892) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 9076870070726705397868) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 109962706092076) (lf 12953526453) (lf 12953526453)) (node (lf 17114587351) (lf 747682759824424974) (lf 17114587351) (lf 17114587351)) (node (lf 3227943) (lf 6125057699778824273932) (lf 3227943) (lf 3227943))) (node (node (lf 12684861581) (lf 6715425576528734748700) (lf 12684861581) (lf 12684861581)) (node (lf 17114325175) (lf 9297978767246163886132) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 747687708499165220) (lf 7986798631) (lf 7986798631)) (node (lf 3309929) (lf 675621313334919188) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335435) (lf 1144003926154002462) (lf 828752495148138532) (lf 1335435)) (node (lf 24741897609229) (lf 9371765731446508404766) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 1135039060378615872) (lf 59928820162573) (lf 59928820162573)) (node (lf 1675403390463279156) (lf 138001863475268) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1155085) (lf 12215148598) (lf 891813886658396216) (lf 1155085)) (node (lf 99517816152213) (lf 1144019869743693888) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 85221278613512) (lf 6510288969) (lf 6510288969)) (node (lf 8523620417) (lf 7969660047360073564168) (lf 8523620417) (lf 8523620417))) (node (node (lf 3691241495) (lf 1135024764781297750) (lf 3691241495) (lf 3691241495)) (node (lf 1564827) (lf 9371954890327439704108) (lf 1564827) (lf 1564827)) (node (lf 942183) (lf 1071941932995690510) (lf 942183) (lf 942183)) (node (lf 3506485) (lf 891789697402585100) (lf 3506485) (lf 3506485))) (node (node (lf 1843359) (lf 1080969474154692636) (lf 1843359) (lf 1843359)) (node (lf 1630403) (lf 9371864822732938641460) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 91269867372582) (lf 16040960235) (lf 16040960235)) (node (lf 3277175) (lf 7969822183543728963604) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9463472261) (lf 16107503651) (lf 891802891542118436) (lf 9463472261)) (node (lf 1062952877763625100) (lf 16107421726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13624729743) (lf 16107798604) (lf 13624729743) (lf 13624729743)) (node (lf 13798732086115580952630) (lf 1071965573368102982) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 95118293049477) (lf 963875879145463872) (lf 1107993268392165444) (lf 95118293049477)) (node (lf 1499191) (lf 16912810108) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 698139315498287116) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 7305739390291907379208) (lf 3326217) (lf 3326217))) (node (node (lf 963870386419851398) (lf 1144052854756982908) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 1130512368053829652) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 6125057700878335901710) (lf 3227973) (lf 3227973))) (node (node (lf 10773348927598900822020) (lf 138548935098396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 7896071254737473241142) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 1071947981182058534) (lf 139104127639725) (lf 139104127639725)) (node (lf 92369916755996) (lf 1107966880113098772) (lf 92369916755996) (lf 92369916755996)))) (node (node (node (lf 1543626759) (lf 1008900885470511148) (lf 91264834207782) (lf 1543626759)) (node (lf 131404458746023) (lf 11544100908) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309215443) (lf 17047617662) (lf 16309215443) (lf 16309215443)) (node (lf 16577896633) (lf 138003205652568) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302671) (lf 963880277192015907) (lf 1062958370959196230) (lf 1302671)) (node (lf 9076653869361651925142) (lf 7527082324569524437036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 137998105182220) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 9076689871766028861448) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 11275567132) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 123156980039726) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 882790749182656534) (lf 16443613413) (lf 16443613413)) (node (lf 3490135) (lf 882783597659455502) (lf 3490135) (lf 3490135))) (node (node (lf 10847144912193109418018) (lf 1008898686111711262) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852103) (lf 123157516910646) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 138003205521456) (lf 1957999) (lf 1957999)) (node (lf 13087506460) (lf 828744798566744086) (lf 13087506460) (lf 13087506460))))) (node (node (node (node (lf 548871) (lf 10940039198) (lf 1107967979624726550) (lf 548871)) (node (lf 828755251310133384) (lf 7527082316872943042590) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118760746303684) (lf 9298077853035035983936) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175186156) (lf 1130533261190987832) (lf 16175186156) (lf 16175186156))) (node (node (lf 13490004103) (lf 864790095440904244) (lf 1062958370958917680) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 900819992307105846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 738675560167014408) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 1108015258960576620) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (node (lf 516147) (lf 112161729380396) (lf 516147) (lf 516147)) (node (lf 17114587295) (lf 1130504671069667342) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 7305649320498383061004) (lf 3375405) (lf 3375405))) (node (node (lf 10551960965571011592206) (lf 8264952078723155656732) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9371810785588483047582) (lf 8265006135112823734324) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015)) (node (lf 3309933) (lf 738671705970737172) (lf 3309933) (lf 3309933)))) (node (node (node (lf 7158066364012550996100) (lf 107213927809068) (lf 972867685371478052) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1080969474288910366) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871749) (lf 1080976074177347656) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980549861) (lf 1130534361507938372) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887652997285959254020) (lf 1008906383028650038) (lf 972878681561825336) (lf 9887652997285959254020)) (node (lf 134702591025317) (lf 1008916278968844360) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272265) (lf 85221278810120) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 7231799291609604079624) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 1144031961552699459) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 7084360467899201519662) (lf 2056371) (lf 2056371)) (node (lf 942115) (lf 698140415546802196) (lf 942115) (lf 942115)) (node (lf 3359035) (lf 76972793921548) (lf 3359035) (lf 3359035))) (node (node (lf 15101075613) (lf 109961632350236) (lf 15101075613) (lf 15101075613)) (node (lf 11953940561512800755778) (lf 138550545711156) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040943787) (lf 882796796832153638) (lf 16040943787) (lf 16040943787)) (node (lf 3219847) (lf 7969876226739257507860) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 138551552704636) (lf 9002902910864219226148) (lf 10000375941)) (node (lf 26941189316623) (lf 1080981568916996126) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845455) (lf 9298122895628379537484) (lf 16040845455) (lf 16040845455)) (node (lf 17114783975) (lf 118757658394704) (lf 17114783975) (lf 17114783975))) (node (node (lf 7527046286980775231620) (lf 131954281570368) (lf 1062957271447568452) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 1135024765116842070) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 738675560435449868) (lf 2056403) (lf 2056403)) (node (lf 3211535) (lf 7305793433487435923464) (lf 3211535) (lf 3211535))) (node (node (lf 5972877333) (lf 6420178592157042720796) (lf 5972877333) (lf 5972877333)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 137998642249748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211591) (lf 7305649321597894688782) (lf 3211591) (lf 3211591))) (node (node (lf 125906229469349) (lf 9371909845535072895004) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 9371810780636921724982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823917) (lf 1107976778201088038) (lf 132507057823917) (lf 132507057823917)) (node (lf 810737553593761820) (lf 9076861015148939018260) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 4764917767) (lf 1135001675037114412) (lf 882796793409601574) (lf 4764917767)) (node (lf 1071952929991475342) (lf 819750800967778350) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 1144046261109768278) (lf 1761367) (lf 1761367)) (node (lf 16510779576) (lf 1130534362850115672) (lf 16510779576) (lf 16510779576))) (node (node (lf 9597722761) (lf 1135017068199903304) (lf 118754235842640) (lf 9597722761)) (node (lf 1515577) (lf 7084369473998944649260) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 137998105378828) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 1098953083654373384) (lf 3408159) (lf 3408159))) (node (node (lf 1302683) (lf 1144006674798854172) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 9298122879135705120814) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 85222218137622) (lf 16443547813) (lf 16443547813)) (node (lf 3539291) (lf 891790798524825614) (lf 3539291) (lf 3539291))) (node (node (lf 100617059377319) (lf 6420241643651337650206) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 8265105215404137693238) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194347) (lf 138004547862576) (lf 16175194347) (lf 16175194347)) (node (lf 131951864864796) (lf 7969822184643240591382) (lf 131951864864796) (lf 131951864864796))))) (node (node (node (node (lf 1204357) (lf 963857187447791646) (lf 9076861016248450646038) (lf 1204357)) (node (lf 3154485291) (lf 9297969747952281223198) (lf 3154485291) (lf 3154485291)) (node (lf 118760746287240) (lf 16107700288) (lf 118760746287240) (lf 118760746287240)) (node (lf 7986913395) (lf 1130538758749208632) (lf 7986913395) (lf 7986913395))) (node (node (lf 13490266249) (lf 13087703092) (lf 130849266335792) (lf 13490266249)) (node (lf 64325255864357) (lf 1135007172930797622) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 85221278351368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457101795695841518534718) (lf 630578721601978376) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 98966516703378) (lf 16912449603) (lf 98966516703378) (lf 98966516703378)) (node (lf 94905178124558540946620442) (lf 117659287601196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288977) (lf 1130512367651176462) (lf 6510288977) (lf 6510288977)) (node (lf 3457327) (lf 891789696731316236) (lf 3457327) (lf 3457327))) (node (node (lf 12819095703) (lf 7084369465202851627036) (lf 12819095703) (lf 12819095703)) (node (lf 12953575609) (lf 7527172400960118521908) (lf 12953575609) (lf 12953575609)) (node (lf 1108016365720617126) (lf 90168208523300) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342703) (lf 738671709728833556) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 100066833752118) (lf 1098968476816900132) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 7896107270340352737310) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 138551887888456) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135041812513980596) (lf 1130538759554515012) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537246859) (lf 1135014320695902262) (lf 891820485338775620) (lf 10537246859)) (node (lf 134702859460757) (lf 13691584588) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007711) (lf 1071941932593037320) (lf 1007711) (lf 1007711)) (node (lf 3326211) (lf 675614717875765256) (lf 3326211) (lf 3326211))) (node (node (lf 100615985488007) (lf 131956429316192) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 8264952088618760306734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 85222083657748) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1062926485121990668) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 112160655638556) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 9298122882434240004148) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68726792233005) (lf 91269867634726) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506557) (lf 9076680871163843870740) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221666949) (lf 878297596391964716) (lf 1071946878650286116) (lf 13221666949)) (node (lf 25841409253391) (lf 9371954882630858309662) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528078) (lf 9372081008709192351820) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577781943) (lf 129752774836304) (lf 16577781943) (lf 16577781943))) (node (node (lf 1215988393071165446) (lf 1135014321366990912) (lf 8781713136357328388164) (lf 1215988393071165446)) (node (lf 101717107957927) (lf 138554572603516) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 137998104920076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227927) (lf 8707745983091911983112) (lf 3227927) (lf 3227927))) (node (node (lf 3825377289) (lf 86871887822876) (lf 3825377289) (lf 3825377289)) (node (lf 12685058221) (lf 109962840309806) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 1130534358286712852) (lf 7047258181) (lf 7047258181)) (node (lf 3457357) (lf 8707601871202370748430) (lf 3457357) (lf 3457357))) (node (node (lf 6641602578041397330052) (lf 774711505488019486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 9298059833138968330294) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590605) (lf 138001057775664) (lf 139104127590605) (lf 139104127590605)) (node (lf 864776894858919964) (lf 7305649325995941199894) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 11208302727) (lf 819750800632234030) (lf 1071947978161913894) (lf 11208302727)) (node (lf 167129056133164) (lf 1008901985317683246) (lf 167129056133164) (lf 167129056133164)) (node (lf 65427317907527) (lf 9372081019704308629600) (lf 65427317907527) (lf 65427317907527)) (node (lf 1024123) (lf 130852286480488) (lf 1024123) (lf 1024123))) (node (node (lf 9530605704) (lf 13690830915) (lf 134148204068944) (lf 9530605704)) (node (lf 4362543157) (lf 9371765739143089799212) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 1130534357749841932) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 1062924286098735112) (lf 3178789) (lf 3178789))) (node (node (lf 33537050976269) (lf 9297933718055750565916) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341871) (lf 1144046258425413678) (lf 8523341871) (lf 8523341871)) (node (lf 7449944167) (lf 137998776467478) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 972855591817641998) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 1080958479172468766) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 9371954895824997842998) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 138005219033136) (lf 132507192058031) (lf 132507192058031)) (node (lf 1144003926019784732) (lf 882787995705966614) (lf 1144003926019784732) (lf 1144003926019784732))))) (node (node (node (node (lf 1204359) (lf 131951999082526) (lf 747687703466000420) (lf 1204359)) (node (lf 11745452171) (lf 100066161770526) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 9298122889031309770816) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 138001863278660) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 1135014320561684532) (lf 7305793459875714990136) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 963875884648546368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 882790748243132424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555359906676926) (lf 6789068426640514777096) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 1080981569856520236) (lf 1548443) (lf 1548443)) (node (lf 123709958095064) (lf 85221681463310) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195187) (lf 882782498147827724) (lf 3195187) (lf 3195187))) (node (node (lf 1302685) (lf 9297978754052024352796) (lf 1302685) (lf 1302685)) (node (lf 581699) (lf 112162266251316) (lf 581699) (lf 581699)) (node (lf 1621353597059760200) (lf 90170356203556) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3309941) (lf 882786895388868628) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4630618117) (lf 112163273637964) (lf 7305793448880598712356) (lf 4630618117)) (node (lf 1062952877763674276) (lf 9298077834343338311710) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 1144046260170244168) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13798732086116386390102) (lf 108862053875782) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 13758472325) (lf 918841539252813888) (lf 972885277557784644) (lf 13758472325)) (node (lf 9002857885867424759956) (lf 1144026466813460556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1107970729612066824) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 747672310303211528) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 138554572243011) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 7084369475098456277038) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 1130504671472320532) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 6051198666989325418510) (lf 3506497) (lf 3506497))) (node (node (lf 1400995) (lf 9371864809538799108124) (lf 1400995) (lf 1400995)) (node (lf 918844288368394372) (lf 1135039059573309492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139104396091627) (lf 91269867831334) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408255) (lf 972858889278717972) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1006706695) (lf 918841537910636588) (lf 1071946878650482724) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 783720904437121068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256791060552) (lf 16107962464) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204310323383) (lf 138005084799056) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10671480971) (lf 918844280247222339) (lf 1062958370958999622) (lf 10671480971)) (node (lf 100617327796375) (lf 7527055302971760164908) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 1130511268005314572) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 7969885227341442498568) (lf 3490073) (lf 3490073))) (node (node (lf 1261056275651919880) (lf 9371657643955939688476) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980091053) (lf 112161863598126) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 85222217875478) (lf 7315693605) (lf 7315693605)) (node (lf 3293521) (lf 747675608838094862) (lf 3293521) (lf 3293521))) (node (node (lf 8412526040113556504708) (lf 864783498035593246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1080976072969388086) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368016167116) (lf 138001997414448) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 918820090991370268) (lf 9002749780780306956310) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 13355835527) (lf 918829992434565166) (lf 891813885987192880) (lf 13355835527)) (node (lf 3691421747) (lf 864790095776448564) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 698134917183275016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056435) (lf 135250333057128) (lf 2056435) (lf 2056435))) (node (node (lf 12013707411) (lf 1008918479804039244) (lf 1108004263508639832) (lf 12013707411)) (node (lf 106115288719529) (lf 1080969475228434476) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321431) (lf 698140415144149006) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 6051171644292049518604) (lf 3309861) (lf 3309861))) (node (node (lf 10478164998020038606860) (lf 8264925057125391384604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 7527091336166825705524) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 1130534358420930582) (lf 7986864231) (lf 7986864231)) (node (lf 3178857) (lf 6124994653782087483412) (lf 3178857) (lf 3178857))) (node (node (lf 8486322024707295297670) (lf 7379481342685233922078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 109964048269376) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718443) (lf 1130512370469748792) (lf 17114718443) (lf 17114718443)) (node (lf 774706001822973982) (lf 9076680872263355498518) (lf 774706001822973982) (lf 774706001822973982)))))) (node (node (node (node (node (lf 155653) (lf 864780749256523806) (lf 82470352060438) (lf 155653)) (node (lf 828755251310133384) (lf 9371729702649489375262) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 112163071557696) (lf 110514274869385) (lf 110514274869385)) (node (lf 9372026984762366017710) (lf 101165472481336) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 4899020807) (lf 1144009973803499566) (lf 107759119401008) (lf 4899020807)) (node (lf 16308936883) (lf 1135006073419169844) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 1130484879457419272) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139548161054703836) (lf 1130537662727225452) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1220629) (lf 14362001475) (lf 9076897092324469669996) (lf 1220629)) (node (lf 12416622761) (lf 1080973873275011116) (lf 12416622761) (lf 12416622761)) (node (lf 14967038111) (lf 1130494775464869902) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 738667307924226060) (lf 3260711) (lf 3260711))) (node (node (lf 8117414155484147122316) (lf 7084360458003596869660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 9371765743541136310324) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 90170355744804) (lf 6912794663) (lf 6912794663)) (node (lf 3342697) (lf 7969669061156398088212) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597579) (lf 1144001175226966046) (lf 882795691481890852) (lf 1597579)) (node (lf 26941055082509) (lf 7527136360068471586846) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 1144046259633373248) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980549875) (lf 1062957274601717828) (lf 16980549875) (lf 16980549875))) (node (node (lf 42333143932939) (lf 12214362166) (lf 891813888269008952) (lf 42333143932939)) (node (lf 134702322573461) (lf 918844286421270600) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509769) (lf 137997836746760) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389402689) (lf 666607518621007880) (lf 8389402689) (lf 8389402689))) (node (node (lf 5838725143) (lf 1135024762163740739) (lf 5838725143) (lf 5838725143)) (node (lf 2056383) (lf 1135039059036438572) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 1130534357884059662) (lf 843843) (lf 843843)) (node (lf 3359031) (lf 891789699013197836) (lf 3359031) (lf 3359031))) (node (node (lf 15101075615) (lf 9298023790048298139676) (lf 15101075615) (lf 15101075615)) (node (lf 1663171) (lf 117659824472116) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 137999849750566) (lf 15906726091) (lf 15906726091)) (node (lf 3342711) (lf 9076626827968315326484) (lf 3342711) (lf 3342711)))) (node (node (node (lf 10000343173) (lf 16107503779) (lf 7969885242734605287460) (lf 10000343173)) (node (lf 1433647) (lf 138549069316126) (lf 1433647) (lf 1433647)) (node (lf 16040845511) (lf 138552156323916) (lf 16040845511) (lf 16040845511)) (node (lf 17114783987) (lf 1130534361642156102) (lf 17114783987) (lf 17114783987))) (node (node (lf 112710479093893) (lf 963877535526600768) (lf 972885278631592004) (lf 112710479093893)) (node (lf 31339772698647) (lf 17047027838) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 1130484879725854732) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 828737103596027912) (lf 3195149) (lf 3195149))) (node (node (lf 7896026205551422750854) (lf 1144052852273938499) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 1080963977804431406) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 85222083919892) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 738668407435853838) (lf 3293509) (lf 3293509))) (node (node (lf 99517413531813) (lf 139648446742556) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504451858498) (lf 8265006136212335362102) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 130307900154029) (lf 1130534359494672422) (lf 130307900154029) (lf 130307900154029)) (node (lf 107213659275292) (lf 8707836061681529323540) (lf 107213659275292) (lf 107213659275292)))) (node (node (node (lf 2617368583) (lf 131952939393068) (lf 7305793449980110340134) (lf 2617368583)) (node (lf 131403384938639) (lf 1008900885806055468) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 139654889193596) (lf 14430134419) (lf 14430134419)) (node (lf 16577667257) (lf 1062968269717995608) (lf 16577667257) (lf 16577667257))) (node (node (lf 1433743) (lf 1008916278633300040) (lf 1098987168515031110) (lf 1433743)) (node (lf 9076626847213796245654) (lf 98967589650476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 972862741059141644) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 972852292208951304) (lf 3490077) (lf 3490077))) (node (node (lf 237595) (lf 1008898685977493532) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 16107552814) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 1130511268676403222) (lf 15906676933) (lf 15906676933)) (node (lf 3539287) (lf 7969876223440722624526) (lf 3539287) (lf 3539287))) (node (node (lf 10847144907794593103878) (lf 131952670916638) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 16107618358) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648386740300103782) (lf 10402725936) (lf 1648386740300103782) (lf 1648386740300103782)) (node (lf 963856087936163868) (lf 7231952421693516349462) (lf 963856087936163868) (lf 963856087936163868))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10603749406) (lf 1062931982680129558) (lf 77978150488493595035746308)) (node (lf 101166412513416) (lf 98966650126366) (lf 101166412513416) (lf 101166412513416)) (node (lf 110514207752328) (lf 9371864829330008408128) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175186156) (lf 1130534360702631992) (lf 16175186156) (lf 16175186156))) (node (node (lf 11342520453) (lf 918833290969448500) (lf 118753162035248) (lf 11342520453)) (node (lf 1482805) (lf 963870387090407478) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1130493675550572552) (lf 122609976533143) (lf 122609976533143)) (node (lf 9335178535360133824700) (lf 1130538762238869612) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99516339626117) (lf 1966243) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 8265060173910305767468) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 882790748645785614) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 738667310071709708) (lf 3391789) (lf 3391789))) (node (node (lf 10551960982613777399830) (lf 1080962877084827676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 1080969475765305396) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959)) (node (lf 3162479) (lf 6789140490831622602772) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1089541) (lf 95668787241006) (lf 90166933192740) (lf 1089541)) (node (lf 59926403915789) (lf 9298023791147809767454) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 117661166649416) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980549813) (lf 1098986071620747332) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887797112474035109892) (lf 131953609695286) (lf 9076861034940148318264) (lf 9887797112474035109892)) (node (lf 134702591025301) (lf 131954818482248) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687688) (lf 137997836943368) (lf 123159866687688) (lf 123159866687688)) (node (lf 3219847) (lf 7305586267904576503816) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 1144031966183538774) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1400987) (lf 7379508373079091216430) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 738675560972320788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 1062926485121794060) (lf 3391803) (lf 3391803))) (node (node (lf 1843393) (lf 1080973872201269276) (lf 1843393) (lf 1843393)) (node (lf 11953832472922519257092) (lf 139650057355316) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9224444023324234301610) (lf 1130511269750145062) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375485) (lf 882786897804951572) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 139649252352126) (lf 972867685371740196) (lf 11074117765)) (node (lf 61026184060967) (lf 9298122870339612098590) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783528134) (lf 9371909871923351961676) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114783959) (lf 138003205521488) (lf 17114783959) (lf 17114783959))) (node (node (lf 1171471) (lf 131954280783936) (lf 1071964470836527172) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 1144031964371599446) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 747682759690207244) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 882780299124572168) (lf 3244303) (lf 3244303))) (node (node (lf 3825393673) (lf 6641539521041959993372) (lf 3825393673) (lf 3825393673)) (node (lf 12953559213) (lf 1080969475362652206) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1062934734143586324) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 738668409583337486) (lf 3227975) (lf 3227975))) (node (node (lf 125905424130181) (lf 1135039057962696732) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504384708614) (lf 109963377180726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091597) (lf 1130538757541249062) (lf 139104396091597) (lf 139104396091597)) (node (lf 819744752848519196) (lf 6125057705276382412822) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 4765048839) (lf 1144008874291871788) (lf 891803991053746214) (lf 4765048839)) (node (lf 1071961176664260750) (lf 900815594260594734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 9372081014206750490710) (lf 65426915254343) (lf 65426915254343)) (node (lf 135256306548920) (lf 1130538760896692312) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1171597) (lf 1144024267454660680) (lf 1062968266563715152) (lf 1171597)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 1062934733606715404) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 1107960283043332104) (lf 3440927) (lf 3440927))) (node (node (lf 1269907) (lf 7527046286976412385308) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 9371909855430677545006) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 137998776270870) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 972855590743834638) (lf 3318163) (lf 3318163))) (node (node (lf 127005338443943) (lf 6641602572536254922782) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 1080981570527608886) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090799) (lf 138004682096688) (lf 132507192090799) (lf 132507192090799)) (node (lf 131954482839580) (lf 828744801788035094) (lf 131954482839580) (lf 131954482839580))))) (node (node (node (node (lf 1335429) (lf 963877533244899358) (lf 747687701318516772) (lf 1335429)) (node (lf 11745468587) (lf 9371756724247253647390) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 138551351017536) (lf 1679563) (lf 1679563)) (node (lf 16577896691) (lf 891820488761327684) (lf 16577896691) (lf 16577896691))) (node (node (lf 900812293645844612) (lf 1008905283517022260) (lf 118754235842608) (lf 900812293645844612)) (node (lf 64325255864341) (lf 1144014372185554998) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 137997836484616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1148555360443678942) (lf 639585920856735752) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 98966046916740) (lf 16913031292) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564861) (lf 123156845821996) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 85221681266702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 76971183046668) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 7379517370382741323804) (lf 14966579351) (lf 14966579351)) (node (lf 12953559225) (lf 109963242962996) (lf 12953559225) (lf 12953559225)) (node (lf 1621353597059760200) (lf 137999715794980) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3482023) (lf 6789149498030877360148) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 105564391891008) (lf 7305739405685070168100) (lf 4630585349)) (node (lf 103915460010125) (lf 1080973872335487006) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464516) (lf 139651399532616) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023543) (lf 108862053679174) (lf 2023543) (lf 2023543))) (node (node (lf 13758472331) (lf 1144014371850010678) (lf 8707755023276515573828) (lf 13758472331)) (node (lf 134702322458773) (lf 1008918477992099916) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 1130534357481406472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 7305649318299359805448) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532423) (lf 1135030262339436640) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 1080962878292787246) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 137998641790996) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 1071933684510949388) (lf 3375425) (lf 3375425))) (node (node (lf 417827) (lf 7896125283639350624284) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 9371909858729212428340) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429788191944845590572) (lf 137999850012710) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3539325) (lf 891794095449096212) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221798021) (lf 864785697394393132) (lf 1098968476817162276) (lf 13221798021)) (node (lf 61026049810471) (lf 1135039058096914462) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783495310) (lf 16107880534) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577650871) (lf 138004547862608) (lf 16577650871) (lf 16577650871))) (node (node (lf 1215997189164187654) (lf 1144019869408149568) (lf 9076861041537218084932) (lf 1215997189164187654)) (node (lf 101717107859607) (lf 139654084231294) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 828747552983023628) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 9002893888271801679880) (lf 3375385) (lf 3375385))) (node (node (lf 5972860937) (lf 8264852999531353325596) (lf 5972860937) (lf 5972860937)) (node (lf 12685058205) (lf 1080973873409228846) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149)) (node (lf 3178833) (lf 8781388847497343172622) (lf 3178833) (lf 3178833))) (node (node (lf 8412526040113757855906) (lf 783718704742776862) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503909063) (lf 9371846809433940754486) (lf 15503909063) (lf 15503909063)) (node (lf 139104127590573) (lf 107762541953072) (lf 139104127590573) (lf 139104127590573)) (node (lf 878307490923020316) (lf 738672807629848598) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 13355786375) (lf 878301994572759086) (lf 972868785957175334) (lf 13355786375)) (node (lf 167130062790702) (lf 131953073651758) (lf 167130062790702) (lf 167130062790702)) (node (lf 65426780905495) (lf 1144052859924365436) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 138004682096744) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 13691805772) (lf 135247849914448) (lf 1204243)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523604055) (lf 1130537656284774412) (lf 8523604055) (lf 8523604055)) (node (lf 3195173) (lf 1098953083654569992) (lf 3195173) (lf 3195173))) (node (node (lf 10478020865789331144716) (lf 9371720694350722990108) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 9372080992216517935150) (lf 8523341855) (lf 8523341855)) (node (lf 7986815079) (lf 1062934734277804054) (lf 7986815079) (lf 7986815079)) (node (lf 3162467) (lf 1071934784022577166) (lf 3162467) (lf 3162467))) (node (node (lf 6715398561535624495238) (lf 9297933719155262193694) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745221) (lf 1135039059707527222) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114734831) (lf 882806692436803640) (lf 17114734831) (lf 17114734831)) (node (lf 1144000075715338268) (lf 882787997316579350) (lf 1144000075715338268) (lf 1144000075715338268))))) (node (node (node (node (lf 1335431) (lf 131954482855966) (lf 7969741127546529169444) (lf 1335431)) (node (lf 8633859947400709554314) (lf 8264961087021922041886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 9371909865326282195008) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 972885282054144068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 1144013272338382900) (lf 882806687403638840) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1008911880922333248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1130511267736879112) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 7231790284410349322248) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080563219) (lf 1008923970718318659) (lf 2080563219) (lf 2080563219)) (node (lf 2056381) (lf 9298122878036193493036) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 137998239596558) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 7969876222341210996748) (lf 3375413) (lf 3375413))) (node (node (lf 12953313437) (lf 9371765730346996776988) (lf 12953313437) (lf 12953313437)) (node (lf 614467) (lf 7896125296833490157620) (lf 614467) (lf 614467)) (node (lf 197919140266056) (lf 90168208719908) (lf 197919140266056) (lf 197919140266056)) (node (lf 3162487) (lf 81370840170516) (lf 3162487) (lf 3162487)))) (node (node (node (lf 2483200005) (lf 1597608) (lf 882795692287361060) (lf 2483200005)) (node (lf 1062944631225090188) (lf 9371864810638310735902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 9372081006510169096264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13798732086116386390070) (lf 138001997692998) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 11611119757) (lf 12886237248) (lf 107759119499332) (lf 11611119757)) (node (lf 9002839869819446395028) (lf 14362673238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 1130538755527983112) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 747672311913824264) (lf 3211529) (lf 3211529))) (node (node (lf 963857191810515078) (lf 138554572824700) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 7379517380278345973806) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 882790749048438804) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 6789068429939049660430) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 1144046258828066868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057873101) (lf 137999850209318) (lf 132507057873101) (lf 132507057873101)) (node (lf 3441023) (lf 81370840432660) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1543577607) (lf 11544059948) (lf 1098968476817358884) (lf 1543577607)) (node (lf 91277957943849737030778894) (lf 810742502201393196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 184723389907016) (lf 138553498501216) (lf 184723389907016) (lf 184723389907016)) (node (lf 140204310192311) (lf 135250333057104) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1171595) (lf 918844288233209928) (lf 1098987168514834502) (lf 1171595)) (node (lf 135801968320663) (lf 9297942734051098345516) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 891797947766325260) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 891787499989942280) (lf 3375389) (lf 3375389))) (node (node (lf 1261056277933637652) (lf 819747501627588636) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980091037) (lf 7896125293534955274286) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 137998776008726) (lf 7852564549) (lf 7852564549)) (node (lf 3359063) (lf 828740400520232974) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 900812295054622750) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 9298077847537477845046) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298240007368016167084) (lf 10402529328) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 918841536836894748) (lf 7231871356900223533078) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 11208417415) (lf 918841538044854318) (lf 101162049536048) (lf 11208417415)) (node (lf 7717969971) (lf 900818892795478068) (lf 7717969971) (lf 7717969971)) (node (lf 119311441748167) (lf 1130480481410842632) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 138005219033192) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 1135019267223158860) (lf 9076861052532334362712) (lf 14161191059)) (node (lf 12953526455) (lf 9298023798844391161900) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 1130485979371716622) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 7231790286609372577804) (lf 3326245) (lf 3326245))) (node (node (lf 10537312397) (lf 1080959578549895196) (lf 10537312397) (lf 10537312397)) (node (lf 17114341567) (lf 100067638165556) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 1098963531296833558) (lf 7449927751) (lf 7449927751)) (node (lf 3211625) (lf 6789077440436839301140) (lf 3211625) (lf 3211625))) (node (node (lf 101716168335525) (lf 95668115193886) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852041) (lf 7896107289032050409536) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943791) (lf 101165472284728) (lf 16040943791) (lf 16040943791)) (node (lf 783715955963707422) (lf 891795194960723990) (lf 783715955963707422) (lf 783715955963707422)))))) (node (node (node (node (node (lf 286725) (lf 864777994370547742) (lf 1062931982679932950) (lf 286725)) (node (lf 101166412513444) (lf 7084360459103108497438) (lf 101166412513444) (lf 101166412513444)) (node (lf 119310502125705) (lf 7896125303430559924288) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175186156) (lf 138001058168888) (lf 16175186156) (lf 16175186156))) (node (node (lf 1188989884648439812) (lf 819754099167117364) (lf 108857020432432) (lf 1188989884648439812)) (node (lf 12282388627) (lf 1144013272673927220) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 698140414741495816) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548161054703804) (lf 1108015258624950299) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1946329107) (lf 15033720928) (lf 1946329107) (lf 1946329107)) (node (lf 12953526441) (lf 9298059827641410191404) (lf 12953526441) (lf 12953526441)) (node (lf 2089183) (lf 85221681004558) (lf 2089183) (lf 2089183)) (node (lf 3309863) (lf 6789140486433576091660) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 7379508363183486566428) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 105565196386356) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 828752501791981604) (lf 16577847527) (lf 16577847527)) (node (lf 3195245) (lf 675621314945531924) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1335443) (lf 1144021518340046878) (lf 891802890870849572) (lf 1335443)) (node (lf 59926672416805) (lf 105563719991326) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 9372081002112122585152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662517) (lf 1130533261996294212) (lf 16443662517) (lf 16443662517))) (node (node (lf 42334217674757) (lf 13087719478) (lf 972878680488017976) (lf 42334217674757)) (node (lf 103916265447573) (lf 13423149128) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272279) (lf 972862740790706184) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 9076464691784659927048) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 1135024766928781398) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 1144046258291195948) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 1107970730014720014) (lf 843811) (lf 843811)) (node (lf 3408183) (lf 8707754992490189996044) (lf 3408183) (lf 3408183))) (node (node (lf 1581213) (lf 9371810766343270563868) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 123157382692916) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 828753601303609382) (lf 15906726059) (lf 15906726059)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 16107724968) (lf 891802893152731172) (lf 11074084997)) (node (lf 26941189349415) (lf 139648580960286) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966907023) (lf 139651667968076) (lf 14966907023) (lf 14966907023)) (node (lf 16577880279) (lf 1130537660177088582) (lf 16577880279) (lf 16577880279))) (node (node (lf 112711552835717) (lf 1008911880586788928) (lf 8707836088069808390212) (lf 112711552835717)) (node (lf 65424767508519) (lf 1008923975550238806) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 698140415009931276) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 7969822176946659196936) (lf 3244301) (lf 3244301))) (node (node (lf 1543675913) (lf 1144052856904466556) (lf 1543675913) (lf 1543675913)) (node (lf 8389107757) (lf 9297978763947629002798) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 137998642053140) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 6789140487533087719438) (lf 3342661) (lf 3342661))) (node (node (lf 95119098552453) (lf 1080981568782778396) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664485213765386246) (lf 1080969475899523126) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091621) (lf 1098969578946330662) (lf 139104396091621) (lf 139104396091621)) (node (lf 783715955829489692) (lf 1062930883168501780) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 4764852231) (lf 131952938606636) (lf 882796791798988838) (lf 4764852231)) (node (lf 855780147877691534) (lf 131952939434028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 9371954913417183887446) (lf 16309182611) (lf 16309182611)) (node (lf 16443449529) (lf 1130533263338471512) (lf 16443449529) (lf 16443449529))) (node (node (lf 11745222795) (lf 131954818441288) (lf 1107994367903989830) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 9297969755648862617644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 1130522263121756172) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 74773770665992) (lf 3522845) (lf 3522845))) (node (node (lf 253979) (lf 131952670900252) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 138550143057966) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 891797948437413910) (lf 15906676901) (lf 15906676901)) (node (lf 3359067) (lf 882783599270068238) (lf 3359067) (lf 3359067))) (node (node (lf 10847144912192639614982) (lf 1134999475678314526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 138550679928886) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493627318318) (lf 16845176880) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 1008895937198424092) (lf 7305739397988488773654) (lf 1008895937198424092) (lf 1008895937198424092))))) (node (node (node (node (lf 1106053) (lf 13087522846) (lf 1071939182069088278) (lf 1106053)) (node (lf 101166412497032) (lf 8264952079822667284510) (lf 101166412497032) (lf 101166412497032)) (node (lf 972888033719779464) (lf 117660629778496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974510) (lf 1098979474550980664) (lf 1974510) (lf 1974510))) (node (node (lf 13490004101) (lf 12080930868) (lf 6979977264) (lf 13490004101)) (node (lf 64324987412517) (lf 1008906383364194358) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 747682759421771784) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 1130537662861443182) (lf 2089087) (lf 2089087))) (node (node (lf 810733704834072708) (lf 1966147) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007679) (lf 1080976072298299436) (lf 1007679) (lf 1007679)) (node (lf 6510338129) (lf 1130511268139532302) (lf 6510338129) (lf 6510338129)) (node (lf 3457325) (lf 7969732107153134878732) (lf 3457325) (lf 3457325))) (node (node (lf 10551960982613777399822) (lf 9297969746852769595420) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543153) (lf 9298023803242437673012) (lf 4362543153) (lf 4362543153)) (node (lf 16577781927) (lf 90165322481691) (lf 16577781927) (lf 16577781927)) (node (lf 3244399) (lf 7305649324896429572116) (lf 3244399) (lf 3244399)))) (node (node (node (lf 872488965) (lf 107214062026798) (lf 1062939679261065252) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 9371810767442782191646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 123158724870216) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547829) (lf 1130537660042870852) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797121270128132100) (lf 131954483052598) (lf 891820483728162884) (lf 9887797121270128132100)) (node (lf 103915996881045) (lf 1135017068535447624) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 1062934733338279944) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 675614716265152520) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488019) (lf 131956429054048) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 7527082325669036064814) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 747682760227078164) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 972854492306014220) (lf 3473723) (lf 3473723))) (node (node (lf 123158188507292) (lf 9298059818845317169180) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681079912863791333380) (lf 8265105214304626065460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 891803996086911014) (lf 1941613) (lf 1941613)) (node (lf 3391869) (lf 8707745989688981749780) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 139651064332414) (lf 90166933454884) (lf 13221601413)) (node (lf 34637904994319) (lf 9371909846634584522782) (lf 34637904994319) (lf 34637904994319)) (node (lf 122059348295822) (lf 1135039061183922252) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114783927) (lf 10402725968) (lf 17114783927) (lf 17114783927))) (node (node (lf 25840603750411) (lf 131954483134528) (lf 1098986069003403332) (lf 25840603750411)) (node (lf 93696104730989123407855654) (lf 1135030262674980960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 1130494775330652172) (lf 2056395) (lf 2056395)) (node (lf 3293455) (lf 7969876220142187741192) (lf 3293455) (lf 3293455))) (node (node (lf 5972877321) (lf 7379409283991684235292) (lf 5972877321) (lf 5972877321)) (node (lf 12953559197) (lf 9298023799943902789678) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 1130533258775068692) (lf 7315726437) (lf 7315726437)) (node (lf 3293511) (lf 7969732108252646506510) (lf 3293511) (lf 3293511))) (node (node (lf 99517413499013) (lf 1144046257217454108) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 7896107283534492270646) (lf 14430052551) (lf 14430052551)) (node (lf 139104396091565) (lf 101165472088112) (lf 139104396091565) (lf 139104396091565)) (node (lf 819740898585133084) (lf 738672805482364950) (lf 819740898585133084) (lf 819740898585133084)))) (node (node (node (lf 9597689991) (lf 1144021519279570988) (lf 972868784883367974) (lf 9597689991)) (node (lf 1071961176664227982) (lf 918829992770109486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 1135039062526099552) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510550200) (lf 129752774836328) (lf 16510550200) (lf 16510550200))) (node (node (lf 1171593) (lf 1144024269602144328) (lf 1108004263508508752) (lf 1171593)) (node (lf 3825655861) (lf 1080963977670213676) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 1130533258238197772) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 972852293282758664) (lf 3490079) (lf 3490079))) (node (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 9371954891426951331886) (lf 8523341879) (lf 8523341879)) (node (lf 1099008066820014244) (lf 1130522263792844822) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375457) (lf 78072305549326) (lf 3375457) (lf 3375457))) (node (node (lf 127005875314855) (lf 7527046288075924013086) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852101) (lf 9298122883533751631926) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735783) (lf 138005084799024) (lf 140203907735783) (lf 140203907735783)) (node (lf 1134992876326379548) (lf 9076626829067826954262) (lf 1134992876326379548) (lf 1134992876326379548))))) (node (node (node (node (lf 1597573) (lf 1008895937332641822) (lf 7231871364596804927524) (lf 1597573)) (node (lf 11611234443) (lf 7379517371482252951582) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 139650862661696) (lf 15772262603) (lf 15772262603)) (node (lf 16443662547) (lf 1130512371275055172) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 131954483036212) (lf 130849266532400) (lf 1138699)) (node (lf 64324987297813) (lf 900825489865244736) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 828747552714588168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678910) (lf 5534689829625983565832) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 810733704834072708) (lf 17046986878) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 16107536428) (lf 1548467) (lf 1548467)) (node (lf 15101321433) (lf 137998239399950) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 8707691942095406694412) (lf 3244337) (lf 3244337))) (node (node (lf 12819095695) (lf 7527091322972686172188) (lf 12819095695) (lf 12819095695)) (node (lf 106115624304824) (lf 9298059832039456702516) (lf 106115624304824) (lf 106115624304824)) (node (lf 197919140266084) (lf 972867689868099620) (lf 197919140266084) (lf 197919140266084)) (node (lf 3195253) (lf 747678908983590932) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1409392645) (lf 107215269986368) (lf 828752496758816804) (lf 1409392645)) (node (lf 130303739076749) (lf 112160789856286) (lf 130303739076749) (lf 130303739076749)) (node (lf 990904631520952460) (lf 1080981571735568456) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 65428660084791) (lf 138001997496390) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 95118293049483) (lf 1144021519950659638) (lf 9002902928456405270596) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 131955086917708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 1098963530357309448) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 738665111048454152) (lf 3449251) (lf 3449251))) (node (node (lf 118209782210711) (lf 1144037461594194016) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 9297969756748374245422) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 828747553519894548) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 1107962482066784268) (lf 3408193) (lf 3408193))) (node (node (lf 1351843) (lf 1080976071224557596) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1080987067951611956) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429720636300764741676) (lf 972868789379727398) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359103) (lf 891794097059708948) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7231862348606289805445) (lf 900827139401121836) (lf 1107975676206120996) (lf 7231862348606289805445)) (node (lf 34637770711055) (lf 1144046257351671838) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770662473870) (lf 138552827412566) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140204310421687) (lf 130852286480464) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1215997190170861578) (lf 1144019866924638272) (lf 972886377069412422) (lf 1215997190170861578)) (node (lf 135802102669479) (lf 1144052855092527228) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1130504670935449612) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 9076680864566774104072) (lf 3408153) (lf 3408153))) (node (node (lf 5973155861) (lf 1080950782456741916) (lf 5973155861) (lf 5973155861)) (node (lf 16980091061) (lf 9298059828740921819182) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 747682760361295894) (lf 7852630117) (lf 7852630117)) (node (lf 3211601) (lf 9002749776382260445198) (lf 3211601) (lf 3211601))) (node (node (lf 8412490009117514285188) (lf 810740302507048990) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 112162400469046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497500845) (lf 138001863180336) (lf 130307497500845) (lf 130307497500845)) (node (lf 900805692213190684) (lf 738672809240461334) (lf 900805692213190684) (lf 900805692213190684)))) (node (node (node (lf 10134610055) (lf 864786796906020910) (lf 1071947978162110502) (lf 10134610055)) (node (lf 167130062790700) (lf 1144009974139043886) (lf 167130062790700) (lf 167130062790700)) (node (lf 103366625961301253300994070) (lf 10402881584) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072827) (lf 134150821412968) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 963882476215304259) (lf 1108015258624950352) (lf 1543675923)) (node (lf 101717107974313) (lf 7896071249239915102252) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054815) (lf 1107970729880502284) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 1107960283043528712) (lf 3227941) (lf 3227941))) (node (node (lf 10478164980977407000588) (lf 6715398554930970476572) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 1130533258909286422) (lf 7047274567) (lf 7047274567)) (node (lf 3195235) (lf 9076861011850404134926) (lf 3195235) (lf 3195235))) (node (node (lf 8486285992611741450374) (lf 9371720695450234617886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 1144046258962284598) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735727) (lf 1130511270958104632) (lf 140203907735727) (lf 140203907735727)) (node (lf 1144021518205829148) (lf 8707745990788493377558) (lf 1144021518205829148) (lf 1144021518205829148))))) (node (node (node (node (lf 1597575) (lf 1134996726899245086) (lf 747687705076613156) (lf 1597575)) (node (lf 1417261) (lf 1080963976730689566) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1080987068756918336) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 1130522266879852612) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 864791194952532022) (lf 7969876246530466807864) (lf 11476787339)) (node (lf 93091568025196665124454420) (lf 131954281611328) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288983) (lf 891797947497889800) (lf 6510288983) (lf 6510288983)) (node (lf 8523849825) (lf 7305577260705321746440) (lf 8523849825) (lf 8523849825))) (node (node (lf 3691175955) (lf 131955757334595) (lf 3691175955) (lf 3691175955)) (node (lf 1564851) (lf 9371909854331165917228) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 1062934733740933134) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 882782499758440460) (lf 3391797) (lf 3391797))) (node (node (lf 15100797085) (lf 105563585773596) (lf 15100797085) (lf 15100797085)) (node (lf 680003) (lf 1080976072835170356) (lf 680003) (lf 680003)) (node (lf 197919140249672) (lf 1062939682415673380) (lf 197919140249672) (lf 197919140249672)) (node (lf 3228023) (lf 7231952420594004721684) (lf 3228023) (lf 3228023)))) (node (node (node (lf 4630683653) (lf 117659019796566) (lf 7969876235535350530084) (lf 4630683653)) (node (lf 1062952877763674252) (lf 117658348077086) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 117661435084876) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13798732086116386258998) (lf 1062958374113345606) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 13758603405) (lf 12885450816) (lf 1062957271447371844) (lf 13758603405)) (node (lf 9002857884217955877012) (lf 15033761888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 3227913) (lf 74773770403848) (lf 3227913) (lf 3227913))) (node (node (lf 963870386419851410) (lf 139654083887171) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 7527091332868290822190) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 1130511268542185492) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 666610817155891214) (lf 3178821) (lf 3178821))) (node (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 9372080995515052818484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057873069) (lf 1062940781927301158) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506559) (lf 1062930883168305172) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2617319431) (lf 11543273516) (lf 1107975676206317604) (lf 2617319431)) (node (lf 131403384971431) (lf 900814494748966956) (lf 131403384971431) (lf 131403384971431)) (node (lf 184724396580936) (lf 139653010145376) (lf 184724396580936) (lf 184724396580936)) (node (lf 9372058511608756486326) (lf 138005219033168) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1171591) (lf 13422362691) (lf 1107994367903793222) (lf 1171591)) (node (lf 7010591510958326464662) (lf 9371729710346070769708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241755165) (lf 1130512367516958732) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 8707754990291166740488) (lf 3391773) (lf 3391773))) (node (node (lf 1261056277933637640) (lf 864783497901375516) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9298023808193998979228) (lf 9371864819434403758126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7852564517) (lf 828747553654112278) (lf 7852564517) (lf 7852564517)) (node (lf 3408215) (lf 78070694674446) (lf 3408215) (lf 3408215))) (node (node (lf 30239724199943) (lf 11275583518) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259987013) (lf 9371864823832450269238) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855504637150434525356) (lf 16844980272) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 10940022812) (lf 747680006884605974) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 891820483057057840) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 12080971828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 698136016694919176) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 1071986464089030764) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1144026468625399884) (lf 1071986461069115496) (lf 12013723795)) (node (lf 12416639145) (lf 9371810775139363586092) (lf 12416639145) (lf 12416639145)) (node (lf 17114603743) (lf 738675560569667598) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 666609716033650700) (lf 3162407) (lf 3162407))) (node (node (lf 12684861589) (lf 9297942725255005323292) (lf 12684861589) (lf 12684861589)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 1130537656955863062) (lf 7449927719) (lf 7449927719)) (node (lf 3228009) (lf 7231799298206673846292) (lf 3228009) (lf 3228009))) (node (node (lf 92919941079177) (lf 8264925058224903012382) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 1080973874617188416) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718439) (lf 138001057972280) (lf 17114718439) (lf 17114718439)) (node (lf 810737553727979550) (lf 891795196571336726) (lf 810737553727979550) (lf 810737553727979550)))))))
set_option maxRecDepth 524288 in
private def p30660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d48de5279869a08e293bc655092d49d61d083bea4e746dc938c0d523ce1d32937c0ef1e9949b60f282752337466c37f526b858a079a92fc3a1009e497a934d22d244246f2933c41508a546f60d991bca4cb16842db5263855a044a2f2c6910bc949861cd82cb23fa48f4910d2210e9d497e21983bca4bb10c421684d2a46b48d4384525b8afa46da92cc061236d495e322854aa4ab14748cb5253810e05640a78155005a47fc81b8fd51f2205f415691d4a4a31ccc3d247778f561ddc2964745837207e2358c6b10e89493e3d4879ca49b414c2248f4ca49706cc02f91bd8b0646f2924c5a30bbd491e16b81f8a48b16148cb51a78dbe1baa321d1a70e8118fe32185230c7d490e01a9214a48306cc2c182cb03cd48fe243814d1fa948f60d9858503cd48ee1c78274a47306447a652378496079291ac7330ea246e2919c14f1fa948c60ac9036a45f05f40259178a45b0e6c2c0846d079548ae0f29203a4061c22888c00f003e4442914c17d244f003c00d8110a44b44d43a55223855a0452910c76d0e0d487e2a08604a43348642cd521d8b36486e8db9219a30e1dea90bc24d03c948561cc855d0761484e8d28274a4231b0c3998751236d46360bf91d4878f0e6c1e34499874610148c64497892e130424c520f81ea03dc7c88181022148361cc8073012a080481b81491f22060407880ef02223c347a680f5007647da905c569231d48261d09110a40315d4309864108d611d42389043209a0e8c040859107ae0f642019201080e40f43c18eb70eda017401a92078d82021a902c2cb0581480e39987850b2d48061ec84030b36154c81e51ff806600bc78651fd8b0211d41e542a18096008404e82a1066506560ca91cca3f71db436051f980e20252173c58d00ea0f5a172c2e5063e0b9a8fbc063013200328bec1b122f947d603a858909020f5a160c1b3058147ce0238075012947c6071813ea3df06cc16381e7233a16728f6c1b3049607948f5c0d123d31c0c8f3c7a10d9947962a3853b090e0f5a8f1c013001e04ea8f0c00f02790b062bc806903cd0af616083170579477e28083cf092144ce0409132a3bb141c2fa8694a27b0e1c89e51dba3b62e3c1a38ae0a3b70cf419b833915cd47668ec86a50d462b5a8eccacf0d422b420a1c4bd096e0e0c34c413f8286006c09f516b8c9e45aa8ebc415089d475607c810e8e1f1e5438751d38aee166a8e8c56d03b5473e2d1860483f70e041c281faa39b03e409e45318a5e14c430251cb8e661e128e4c7a90e9246da0e0c1b1007208b40e051c781f204528e2c5a30bc1470e0dc91c18b1e07ea8dfc3a109c60f023dec2d10f7a1ca63d387288f2f1d2c3d5879685430a8408742178376085c015519780c2465a8dec2c703cd46ee00e854aa37316148dbc39b07911e661cd806d07951be637c87910f3146d61408332a367014c08851b18372162c2a551af8eea1aea8d6c10108fe11a28d5c4fd089d46a6100858b00e607da37ac0870dea469e3d586bca34b1dfc8d1c7a10e2d46862cc919f83ca46763ba877a8eb71db43ad519b8f521c528ccd1870ea9465e1cd83c9010e1d248cac7a90d75464e1ff83e51941464610a8266a31f0e84204918d80920efa8c5c54b0cf6186c26943af87320eba8c4c39b0789461e3d48748a30b12fc2688436a30706c40e046178cf6185a8c0c3990aa60fc41d7517f8d8e1bda30bc61709a545f61488555007a070a8bdc55307ea166a8bcc0f902211a6e28583890d3512be33c85030cba1a62214c16706da048c0c64427884e12bc2144c718cf20df434d4c6f8d6e1bb260fcc1f18e21a84637468b89d21a2a8bbc4190cfa141c2fd869b064216b28bac6770d121a2c30a85630a95044e0898013023145ce02983ba8d5b003435686aaa2e319e432286990982187236cc7a70db145be1c3869ca2db15540e0516b87061a5a8b4c5730b39453e32085210b35002e0058001229d459e14082e0a2cb014c08a476382d21d8a8b1c0f902811a7633c869ca2c30e840db80550055457e2b2842f07711e6e3bd878d8f521e32358c6b10f35348e6928d2309a545768aa877ca2b715b402a83bca2b31db43a251578302134a8aac7ab0de9454e07d8332a2a303e437ec051056a045235ac6b50df902860b780a0a29f154c2cd912307611d8e269831d03091ba63b186e8a29b138c8a5c415086d44fe89f86e8a29319e434d51478cf207ec2c5858f0d3945162c781f8a28706e40fd40ff81fe04ea8a0c0f9027544fe3dc876ea27b19e428386030d3544ee0dc859103f544e63a186c78f421b1a3c4c7a10f1144de33b868aa26b1eac3a051338b2207e23aec7b90eb944c636f87708e1b1ec438647638f721eb23b0c7730ec51ade35b8760a25f1d143b686faa25b0d3488f512b8e421e9c3705129860e19ba34bc6790d2d449e00580010aa60ebc892c59b22471d043d5877ca24306ec0de8332a23f085411f511386c6444a88ec7370dbf1ec436f471f8f621c7a88dc3a5074e134a88bc281222d446619e833b135d445e10a8353066544560b284e102f1444e13d82d0a22315a41df510f8de61dd63d486fe8d531aa43ba852c8e271e5438947118f721c423d7c7b10f5d443639a910b8f721ba2377c7730ddd1ede3dc87b68d731ae4372510982ca136c19d8178a20f059c27983670319) (ReplayFast.packedGroup 6 0x1d480d81b9040216440fb8095048a010c0728f0d1e9a026406a86d10e661e14954463fa09e000c05886ff20ae15d49528fd5206e48c480d8003080e01d41d1859107ae11ac37f90570592413c2ba92a50b36453c3bd87330f521acc3ce92010c8218fc82a852b0006482c81e840700ea0e8c2c883d708fa120437f90571b2a36443489053029211047c884d3008a483237fc4070746121417343bf8b46176a058d04f20861bfc82683e90aee1c5c37f904d0162413c81483bf1faa410c1f481b30aee0e6c90847178f521dec2ce43bfa09e410c37f904d07d202c40a883bf24c240dc2a890570cc6415237fd0290006413c82192a5016206cc2bb85970ef61ea437f81e5049649ba2dcc56524bd0efe0d985770736474c3bd87a90dfe1d2494281e684ff0dfc88b40b1a09e410c2bb8003203601cc95083d907d20f7c826903d254a01249058095040240dc81480051f2205247ea9037209e19ac1c7863b0b2e09149094005800601241d092a5209e364c6c78105077e0eec2b2841d20a2165c3be877f0f561e8407880ef0f0e1b1438d87171e1a3d3492980990452093c12480b104ee02bc2dc85b709c20cec17982f1000e0014294817904fe1b9637283130ee61cc20fcc20100e606e48d4858b04be098c0fc52b78352044a935c0f924d54ad61468114a553413c2ca92a58006413c2a8855320aa482c81e52a1a09e410c94dc57707930e6c1e4859ca51b01cc10091568e131ccc384526b85ba0502929c003251a09ca0fcc1f905a60cca8cfc1b322d209348cf523f882a10ea91cc0ef000546860d9824d234148ce024840923f1484637f874903ce07941e582c3049611ac908517b807e45ec89183b0a46346f490bd19d0b3545160dc82dd22890a9e264849a8307060c065417f823a034a08cc2a702fe04628abc1b922ad484691c813e87630e642a983b0a23b44741c851ff8736485a8f6c61709a60404234514f8aea453a8e0c39907613ade0d981e694d306cc2bc926a8d8315dc9084003800640a231dc07d03720b748e042a18aee46da001ceb7209e18ec200923108d648fc8218a6905424adc8ff901b0af2053c7ea807f091e415c36081551f2248cc1619141030e06447a691ed0006021a919c5790366079c3848733229f1e143d2914ea3ff49b491942a194d23adc31d923108d648fc82183a3209e10046ca8d91041206e4040814f1faa123c16a9057227615d412281551f2203e48a08187032606447a6805b24a6021c01691ff005605f415082a723a9494e82786c30d761ccc3d487850d9245ec068903d012e014c015524d8a3e166291fd04f08020e6c2bb806107961d3c3a4876d0f521e0c35d92ab24a64152918d04f1d6e18ec200923114d248fc95b814f1faa49b480d8579249a1c24399878502aa3e4407c917b0b3640f42a89055055a4592936c1b925694936827857903660794959929aa47f29a49188eb70c760824040814f1faa0b548b192a08d83413c36186c10e661db43c2870722d24acc92652319d6e18ec24e841114d248c4104904f08022a9a918d2a1029e3f5403e82d522c5485e23783ca94d33adc918863b9d6e413c826863b25520e8c53486650cce4adc82b90550aea154430985970ef61ea437f879d2572485c91f83d708d6121c3208fd505860b2c93d901aa47f0f6420192a52079485e2c885892036414c8cac1b3242d29a6954904d1d6e40dc91f903725520e8c826863b1d6e05340a98fd51f2201fc07c91cd0282061c1c081911e9a016c53483d707b248bc78691ff0132021c8ca80d294d33d3481b85710b1a16442c482e1203609bc140824b14d20bcc93652b9a09e020403d901b25663d3295bc05f256e06e480d52b780be017480d8fd5256b0b5489952b38af248da958c553255f15cc2cc52a9a09a3adc827904307da4abc333905525524aaa957ceb7206e054c75b9043206e05347ea8061209e0fb42bb8f91245e47fc04392ad8d861ccc3c2859ca55715448e952a980c2413c1f692478aee486a1e4c77b0f521d241e451578b1e491a31dceb7209e082410786650cce0bfc182905720aa15d42a886130b2e1dec3c187a90eda1b243a4879d0d824aa482183a30102164489d824522ae0f641eb846b090e18ec3208fd50d22017482984491e9a048c06c51578102164482790570aea15442cb877b0f521e743098d951b224aac2358481090e11f431d8fd50d22051c8298f910882455c08952ab87461df43d58741209e15441eb8403207a0e6401a83b0a553413c2ba839b07da01841e591fd08d63f5403e814101f24aa47c85195a32a1b22954c061209e0fb4953c031010d4a9601a92078f061db490352a3a246474a8e5c6c3239616628b7d1cb0d851de6301916e8a5b1c2429687330ef14a860aa8f90a53f111c269529d874601fc24783d6a537093492644558f561e1a228c4510986115294cc55d0c454a5e06a92958f521b223c7c7a10f1d49961148559084a4992949d19b04e549b60d9926ca523011404a47938bce1c243998792a51f064409e528b8496079438187a10d9a035404c928aa51b08a4945c0f11e194a2607281f68e571ee43958312a50f0f6404a5237836648da942c12707954a0e27e851aa50314748db527f86ae0ada93ec2c5247949ee0dc9132a4a319049288708a4d301b4934523580da)) (q (ReplayFast.packedGroup 6 0x19c20e8efb0842108c7a4913b1ea53e3e8238f8f1e1600dc8a2845d0eae1d6489a877f230240ec905904b228f15442cf5145883a1084211903b209244ee2b283bca2672edc1758071224a081c0dc9057226611442c582eb22760b7431d86030cbe1854338513ba27641640ab8f92a27715dc2ce877b230e46dc8c480671e9e11b47ac5133a08a055c7c7512585d601c47a68206a2271304264844ea0bb409c7a590191f1e3c2c0d9824b00ca00dc04c80d50d96479c38181e103ca0b0c292814101ea1ab25dbc07105d6081c0dc8f4d176e415e07c8195089e0e9420d802a976f415c038800505d6081c7a680f1224a0f941ed8f932082482c82e82bd052a444c1038f4d08a200145db85f90c7619aa892d05700e2001417582071e9a411c1f8903b222f12b4889c51723ae0eea5dbc4510b163c345db8459173e10548eb843b0a0e14242d1813f03d6181282bc2eb00e2001410390559e9a3e427c5c0b11f163cec8218f88a0a7108401d8553224a4602828c2c30cbd413e04c8259209b03548f481e49f233e4482283e520b1410e3a08585049640f63a8870903c940de2c581f69e1b12dc786502989fa475a80dc2c3027d3f563c785e69f230fec1f190469e9b16441eb4f0d8976113a3dcd11b23d91ec62bc91ee8f5715e48d047a98a9e16623d3c579233d1e8e0dc91468f4301f4935479580b64aca3c8c05f246d1dce1d191f48edb01b4930476b873647f23b4c06d24f91cf60d8916c82f305940bc418982ce06220c7c167031d1a0e3398682838706c40e1417b82ca05ea0bac16502e905de0b2817687570e641d543ad87320eb21d9c39907651cce1769112831b059c0c6418b82ce062a0f4c1b303d107860d981e087970e6c1e541e5836607920f1c1b303c51a4e33a8692879b0e6c1e6471787ea1c5a378c73d0de11b9e39e86e68db71dcc36d46b38e661aca361c7330d851abe3b686ae8e9f1db43a746cf8eda1b3a3a9c7950ea51c863d387208e5f1ec439746a78f621a9a398c7b90e611c963dc87248ecf1e443d147598f421d62362c7ab0d8900363d4800c896b1dac25a47318ece12d2397c76909690c4e39883128e5b1cbc18946a78e5a0c4a006c6a700191abe357800c8d671acc0064d958a8217726c9c06724b5364603f91e49b1f01b491e42e787460b9a0fdc1b903f51e960db91d08f3b06e48d441c18ab607023c3c3a723591de633c91dc8e8301b48dc468b8cee1a2a369c3a122e51b361d0915e820705b4081461d8cf6187210ec1bb04391a5633c86948d3319e434c41f7837207da0c2c1690309076e0db81da83b306dc0ec41d5836e07520ebc1b703ad07d60dc81f487770e841dd43c187420f022d6c67d0b591a2633b86888d0f19dc34346858cee1a121ebc3a307ad0a2e0de828a88d30e9c23441d3836e074a0ccc16b03311a3633b868c877b0e841de43b987420ee2364c07d22891a6e28387788c7f163494e44af870612ba246c6790d350f16040913a85670e848ad40b180ce01b47a140058006001482180b100ce49ba121c577073648641e2418185664632002c003000a01c41d1863f03ce40dc0c08407209a055c7c880f9037201140158097209e101481e855307b20f3c93591cd20ae061c0c885751e9a166c3bd87a90d92034c8278003000a18fc0f390370302101c82681571f2201c41e7926b20ae15d41ec8405207a154c0ca83a301f206e4022802b0836166c3be87ab0e8236446ca8001242a090a0c0c003000a079c81b859103720e8c0388d911b2a0f5c243848b091a41340ab8f91008a03e4015841b09a606048bc463fa03648e431f8f4c81b7036c015463f80ca18fc8278579036640a4125922a8d570fd48bd463f8006413c2a8855320aa1aac81e4243a2f241540c091ec83cf0804936412d8af206cc90b81e6800b000c8278fd50da601cc0969037029205447c8904d008a4a9431f80f101de3c347a690290132018c05883a30b221bfc1eb905708d615d41648005207a0e6401d82430d9a165a3c2c28d02e2044a31fc12d206e3f540a8904d00060f64203863f00d6410a121c6d30b22000c03983a307ae11f428081b91faa36446ca80f5241e00ac20d84d2847b08f418c82428da312ec22946ab8ad21262295c6a3177904b600186d300e606e47ea904f251a080482b8575025a41343c280b107461644899840703ee0b0c948809507ae09140728f91005a0124021846b1e9a03dc81e8f0d01320e6406a86cb0da21eac39986ab0f4a14ac8fb478580061b4c100807303723f54035806320863d342c89288825b000c7ea812d00c649ba096c0030da608040398fd50162052c7c8929107b2101409646d39faa406c81492391e9a413c00180690af206cc945412da09e40f42a98399016206e40018785040244cc161863f209a3f54946905708e215d40788f0d01de00ec7a68099025a04742ca86cd8efa1dec3d587a90d561e74006852b8a561902096c63f209a3f5400180b100ea1e14100814b1f2203c4786804501de3d3404c803b037216440fb824522660b0c946905708e2034436586cd0f561e843a086d3242a04b482a80f524451e1631f904d1faa054481b47498132035238dc5f90c1d1c5e01f83b08c7f3f5431f800301621bfc82b92a5209e1c5c2ba921724091c5e001904f01621bfc82b8575080e) (ReplayFast.packedGroup 6 0x3e468228405207d116e3a0919908b53e26271851a9eb3105421a4f55976e03c477d4f5389ca1a12534c06914d13c3e3be9135176e03c47874bcf82ae3cea554c12303c128d6204903a94671dec8c447159f1246822cfc59f2341149e0be811288e71dec230d1870e810b0604980a68243144c058caa908bd029e00280b1058211cc0538f4100e63d347a5806b1ea215dc2ce877d0ef61dfc89a91870eb20f2c2378f4f01e23bec5db8f49009212b41dd850d083a1182053c473058202c451980a71469034e8cc845c814f001405882c108e628cc03180731e9a08045e78f55011a03c47ac8f9100c63d4c78880a7078e1d343ac845f0a1a12b2053c06301320e6c090812501a61b2c94a91e70e2a1d543a6838f08ba46dc13b8527014e1ab27accf591f233d4c81c4f5982a23d4c82c4f55a0460544816902b0aee03c48db8f050e96461c89a877b176e409490590331e8b15442cd4bcf979e411a5dbc03b176d2f3e04680f11e16451422e8aa98eb21dfc2ce4a3380e63d347e9806723dd285e1cb831705bd1b5636a8a3302462f3a36ac127024a285a239c2c1016211cc7a08f431ea201a42bc86d51552049c75b859f8eea167a36ac47301623d0c1608f511e8a1b540024c37824e0f2a36ac5791e82023404486d51e961d043a691870eb21dec22e91890b3210748fa8f488dab15e403482e722f63d647aa9205049a1eac381851f1fa911ce16080b10daa11cc51a8fce88e71b5416080b1000a3f3c0318207011a03c461b8473078e1d348c387590ef63e4480f8f030aee477480b8fcd88ba166420e91f49f233e4c091905c88e711d423784731f2219948104f919f2604ac82e4c37a08e40648138f0b0af2415251aca351eae2776554812513b928d6554812715151b5603a83d70ae245ec16080b10daa183c61b8127024a2f4451a8f578a121f5e1c081988dab3f5c7e68fd900ca09640f287030eea1e3c3bd924d0bcd0b0600286d505823d0c0398f4d22d90b0605886d51e823e44002916d1ea2456c173857924163d647ab82cb0aa2480c16046d58daa01cc7a68f91000a1f5c02491169fa30c541744d9d9b3a036236ac6d5000a3f6c89d8005016240d403180f11fa241548af513b8af216148234fdba0320f9480f4fd19e220f9478546d5800a02c47c8807522f60f5c2b88fd100c614bc078918f0da93f467e88fd71f9a3f64905806504b23f6c2a8920303c91b568a786d52276415604c903d849641327c8c0051f2201cc82a4f91800a3e4403a83d70ae203c481e51f58a9a0ef28f7d29b1fad3f3e7e680651fa6410c7e751ed858a3e4a8f4c1b90055479628e83ae9fa33f5c1f88fd0a3bb00ec2bb8bb7244a0f2a8e8c7590e85167e3bd859d8b3e14742ce51b98aca48fa8d6c50b033146a627f851a9b1b362c6c684d2a06b3f5c1f28fd2a0631abc3834f8b88420eba6ccd281075d02c67c580710162004c0a082c3027a40c40028049008640d4228850923ae36642c581f70bf22ab282ec0670e821d348f380d301b202641258f049b3336645528f93202940c600280b1002601240218f8b206a01c41eb8f4d22f615c409e81870a12114c20a90311df63d24827c421154940c68188aa52096405281ac07122b61b543eb809907ae3d342b8914f00ca04f40a081870586034c89d91e704961c0c0f450159e06108480b4f8b811a02c27c4d19d23111f5e3eb904707e240ea36acf1107e23c22359d1890aa600fc0cac77d02e744d48e040b182e601c40418005012a03c482e81950162080481c8f53206902c66cc80b1202a1acc7c98f8b0586458a058c0b11ea63d42058c0b120863d4c80f46b381620e6c7a290151e0a06cc3a08f93013200dc3a882c30d6603d40a04195823600141d183d71e9a45ec2b8853f0a5e06547c4849d095a06b40d1860f146a30dc5ff815f09ee0d9c36a910b03193e261038f89209e3d3c7a88f3b0b3a1aac3bf91a91e913e2680e901f1f121674355877f202e46a63ac83bd22e7107422e504fa062412c0c39056a0633d1480a90311e0a0194827505d80e202540788173000a41748b9916d22be36641f280b1203e3e3c788419581f20654015841b08a54176002807101e202547a683d70ae240f410384ad0346415e17f813ea07b40f482e905700ca092c0f2870323ce035404c8f1107f63c3a892d1250e81468603292b2a33f15e40f2518d88be1d6c3c151898aa616628bdc58907ad45ce100903907ca40d28b6cf5107ca3d2a8afd02707ca40b28adcf5107e23d228a7d01f07e2405a89dd02d07e24092899c577236e44968cc845ea0bb3d3c1fd8f50a0af40741fd901ea097019412581e523d2036281ed02b07f640b27c9c7412442363a7c7c24b013216148264d9da3d207826cccf4b1e16026480c90270496019482e80d501f2479c0a08703058607825dbc4212301238e33886150cdd1f5e1f283db208105ce0388173012911ce0588f4f2056410c80e424f80ce410a0dad03d0e8105ce1758071224a081c0dc9057226601c40028bb7224a03c417582071e1a3e3c0b982dd027e068c25641739ea60e6c08d902d1ea236646ce905f1e223e4c0338581013200dc8db874d0ea2479c06a80d30492093c0c3813d01ea1acc0da88e308e6063437586a7066a05cc0c287d69ea715dc2ce877b0efe461c3ac91b708ba))) (q (q (ReplayFast.packedGroup 6 0x1bcc8aa877d0b2e14942b98577220643a43b9917b08920eec23e84871eee1104809806309a603dc00684311e8d0a5613f807325223f2c80c82950522441483080470ad6076280cc0732202025451ac049008e43546c9906084ff44040588a3524164354146807305d6154c6c99061008e07fc13f4d938aa601040e191550efa16741f890f6946b0a3403982eb0162441451a90610abe44046c98f0f21d216447a6847d0902121c87b901921aa01041f881c3203745742ce501980e60af4022910520c2157c14690991d1a3a24369841509a610c42758f39022200e411280fb03860ae437b831523460b8c139824522853c3e83091011e1e3d2e1f290f69e1f15dc8e9877d0ef645548c38f4a9b2702c41ec8407081243a486a91d30082364c3be4a35a20a01cc17580b1008e07fc880855104ff09fc8748095079315dc05883d90812474c87b90d50ef6116c8c38f3901d63ddc03391b684ff07fc0238073080e164493d91f903ee0a041bf82e281633a3474480b120c2011c1e48075203228d483c927b203616440fb827f03ae15ac33683c921fa02c4830901b146a41e415481e71e1d406e51a9079213244041e4901b203201d40589061008e074c0ec821f0a5e07dc811c245203f09cc5e7d1a50b3928d61e4901f080a440480d8bcf1469407e1e48075203202c4830901d808e025280dd019079201d40589061008e4a1a80cd0fd220240641fd90f6a03342640589061220207fc83c859d1fab1dec3ba91a11fa91d56039809487930f2487480b120c243f407780f11eee43dc79c806707c644042bb91b70eaa1d3486a875922e60aca1e4c3c921d13f560778f7687930f64880857701de3ddc03383c88487455480a40b1a1ee42647ea81bf21fa02c40788f39047a089480c90e907c6127c88085550485406687e840509462c0a058d10121fa0fec0584fd78f0616727ead0d50082158487e909901de03c47bb90f71e720fbc11284210132406a7e6c0f11e713d46020856123820a447a7c7470d6a070a7a5c1c3000246da7a4c4730b313d1e04c8f38979f0f6420290d522022f3c87b4f41849a34048744f0f9e1e404a79dc74503ee076413f81d69e2315b40ec4f0f82963f2a781c321047d3bee2b681d69b3314042484d93a2aa070a680c44922052f3e2bc80eb20a63ce251ad0d51eee10fc84c471580824ad40e1443f8af21c5221cc439097610fa3d0c58500da09340da46c98b2203940fb446f8ba2182a22dc55325462eda160c57707ca46dc3a691870eb21dec7e6426584ca07e62c5914281b703e406d91cc8303099481b412180d647fa053c6250a95002e160845b0242002c7a080a71e9e06042288d0119fe07e40a58f3b008a04620c0c2c100163d040538f4f02a23d1a053c2c1014e10247a48f51000a0f64237400b8582116c0058121000a029c3d08073081601242288f4f0d92340467f858b03ee1d14131825f05b60b541998f4702ae19b40c08f3a8f430f642048f5108de3d22005c2c102423d2c22d80a707b208047a8859d0ef6461c3d08f4f08123d242bb800b236d1e8624e866f1e8e1e845e741218582029c1ec8005080e3d3c0908f5088df03c43848efa8583001405383d9058211bc2048a352082019c3aa80f11e211d5e1bb83968eab00ec210845d0eae1d5489a91871b3128d6033929a8bcf147c2f3446f8582019c22d8073014e0f6451a9059205a024c0788f110132364c82d858b03ee1d1412280d523ce1d341e3922d08de417c16e8fd69b27019c6c9825124e128d616080a700ce0f6494d42c1814e0f6400282c1093a101c51a8f0301e21c24785445f8eb21172160c0a707b20014160904702424112160c0a707b200141608a351e063c3c2ce42c188b60b04039859103ee029c20283d9000a03c422f90411e2200ec210845d0eae0eb689a83ac88bf029c1ec800508be17e42ce8fd52319117e00280a707b216743bf875908be183c7ea50178982132422941fb83f63c1206cd1230b39035e06c800901ad40563be85949f9f034c8db4a33a30e28ca7aac4c709a2113a2f3c2510bcd3d0e29c85da9e0b14240cc409d8b56027410e4f03a08e101c82c4709976e10847c8445b88b63d0c00280a71e063d2c2c283d91e0a3d3c2048f510e123d22782c45b1e8600140538f031e960f6428991249e070f642028f511e9215e4384d1890efa44d47aa445b814e0f64781806708b61c2480e8409203e405c3a8c5770aa64872384c0a71e06001422d83d9203e019c2bb91b70e9a1d64289845e88b7029c1ec8f030e821d44384874d23ce161403383c308b6092c06c81e91e0a048c7e7445b814e0f647818741205a461c3bd858508b640ac20491892049116e0538f03000a40b41e1849d081601241ec8741230e1dec2c287a9205e1594289845b1fb310741e04f059fb20362781c0a707b200147829019080a407c0789017202a3c0c22e91d1176d40862ac8099007608a480dc0af22720eba7eac49f15913c1600280a71e0a0f647ea4f0587b210140788f049e1315e481e4f0580ca3c1480d8579234240f43ba80990ef64624784501b849601948208f11013200ec21080d50d9644d41d7851d20793c1681690251e0a15e4829902c9fb714340d74fd9830e406c0f44fd5a04e167c8234fd3883e46027c8d1d108b928d67c884071469) (ReplayFast.packedGroup 6 0x440208cc11920f215e488040d3815a3d0486a40ad823241e40588ef91eee016c7438e8b015a440406990610066364c2aa80330af2016c35e86bb22aa1dd439e81c30f2a467c75b827b067e094c12b872b0e1608c2069c11920f23a24029878521fa15b48ee903324ea107487483d921ee034c3a04785a20202c477c84010f0a02b479c8e8900a602c477c8f7700b6021c0a781590066404c856905d20c11e1608c907901623be47bb86bb0eea44043ca9098815b440474480531f964824882855101623be47bb8099005e016c93a83bb0ada107483080ad0d7a364a056c0b11df200bc3629155015a1e140e14fcb87b2046483c80b11df23ddc8808579224a1aec3ba879121313cee01883f723813a267e591011d124262746c56d22893a2608c907901623be40188f7700b6468438391fb1b27411c04341198232440230cc61905151c56283869884ff15b402a8f3a82333f3c0588ef90bce162c08c8fcb04fe0f2480c427f81623be408c827e879301f416a87448233445c7e780b11df242647bb85e70b16016c7468e89023201f407c81f70e8a098c12f82db06660f2483080330aaa47f404386bd22aa1c540e190d5051a45921e4c051055e074c1ac91d48233445c7e780b11df23ddc02d90130232364c1e4802d006600d48308f1121a90f260588ef91eee016c84c9117202604646c980870d7a455488f906123de0f2288fd11701623be47bb805b1f9e404c08c8d930bce162c02881d3022604541ac801b03ee05f488f4d93a20a154414691ff0d7a45548b681c31b2545b6058916d1df147fe0588ef9010e45b60198d939b26418208cd01301623be408c82ad22d904667bb90991f9e417c83091fd023204528fec0b11df2012c0298f3921aa47bc1fc86fb23f6449282fc0510ad60ad40ec41199f9e179c2c58e8d1d12004c00d80fb03ee1d14131825f05c604641994fcfa22e02c477c8f7700b63f3c86a803523e93f3e7e790e901623be47bb805b20bd47de02783baa0bf445c0588ef920be47d67eb8086a0bf445c0588ef9005a00cc830856d20be40ce20192749f9f3ddc8198fcf21a940ce2bb80b11df20fb4819505fa1fa3f5c82f4fcf81623be402d91a520c215dc1f691dd083a3f3c87b505f81623be4043803302b2417c83051ef8aaa28d28eec56d00aa0f027ebd1fb1fad4746145853303b1472e8d18272a34b15dc1f680332333155489c518d843a0cca2d5c5ab043945b60a690aca2b70e0c34c514f8aaa15cc1218a34a24b00bc02d80868bcf453c2f3510383fa49b22f3d15b202644942f38f39220644042b980b11df245b402c805f00b6018483c8f7721d243dc82990d5232a43f40c8918ca32b121c2018f4ca31b02c477c815502b23f2c85682d5228145b689280b11df2179c79c915f805e021a8add12501623be42f38f39005e0174043914fa24a440c88085732559451602a9274a27700bc2b99139a396021a892d101222f02c48238ef88903120423e84d28bcf44040588ef90bce411e1ff90f68f1b10741d745e7a08e02c477c80ed1eee016c04380ed1eee440c88085730d7647ec3c687832132179c2cc505f83fa42b282ac259233d411e87b9101005a02c477c803320c200d486a80311f9641548828551208e43a488185730b321dfc3ac845d083a0acc20190fd029e056480990ad20bb05f407c905b8552043a82ac56d056a0f0406081daa08f440c880857301623be40308fd9a36e465c3a6802d006600d43ac906121aa15b487b8fd908b941162b9921ca07300cc8cb503580a64822819c035232d40be2af8a348887110c94f502d8afe4652815c2a903b140968d1923aa033054c8564fd5852229f27e6c7470d86021a7c5c5611f153e3e2be802f232d3d2e20b85ac9e8302c47a08ef89e8f021c8d781e49e830fcc87b427f84fe404a3a7c74f236d364e0588ef9029a051c85682a91f951dce2c881f684ff051c7e540b181e202c413f90ad040241e484c8d93202601a488085790406418479c8039044a1cf43798775246e3ddc0f2824d220645543be8773089243a487b8f0f87ca1662058d0f71e7202c47a08f0f012a0f64203840921d2435422d91009e1f3ce484c8049008e4354830823d044a3c3a7a0d09900b201d4039806f21d241e47c78f769b273ce40588d93246643547a083d921ee1c248804f419e7202c46c9923321aa42648fc804720c208f411290f71e1f108421c8a609b2709fc856909904060804830910120f215541128579146a1bcc37b91550eea468c3be91a11eee43dc2cc827307ca3d02680c06520a909fe13f9100946b00e411291828793149c79c429580d20b1475b427fa13209fc83c80b10af20a5487487730b2e1dec3ba91a107923ddc03484492026440c243824d03c60b0c8f847738162154c2a890d5241644121e4c579234207947bb824d1a010a567a580b1052a435490591050aa209fc83c857921323f542cd429584fe41e403685790aa60f7c90e427f8162440413f8407081243a486a8553079109fe14a81ff20c209fc0588293220a482c86a910121ee0fc42ce877d226a2edc7e6427fa2020a540ff90610aaa09fc03980b11d1a3a246c990d50ee63f2c787916521d2044c36980fd1e9a13ac20a848109a51dce058829503fe41848808d9321aa28d42aa81b100e63a34744803d22fa)) (q (ReplayFast.packedGroup 6 0xb43c982290f92326c69e88571b562166126857f00be09cc8cd81e490af05bc0b6916103fa054c6fa47c9884a1564932878b22b20eca3c9cce90ae648ea3a7c24d0afe017c3c981e48afb0c6c196823f09a205b425f816f0e9e215c0db81bf22c2216c821802b087a21642be822924a64934674457d874612fc268843d065a05a41918ced1cfe389471f857d04d236fc126887d01521f222bec57d007607fc6578e6f07c24726030916f810e45bc8c4485986360cb411f885702de05b425f84d122c210f442c926b06360cb411f84bf09a205bc0b6885722c210f442c81b70056410c0df874f0646494c13491e924c1215e3a7831b065a08fc0b6832302de4724942923d10b2215c13481b900560e8493783a124d733b49358e2490af48f442c816d02de214c93091e91cfe367c12680391b7e06e401588571cdd47a6429885909a205b4263816f0846395c226824d074647a46d9526190a605b40b78ced19e2093466681b900560e84937523da4c248f46765261844a08a46cf525ba4b609441258dc2a4b7134426384bf099a340c1268d22a3930c6c196823f09a212fc6f491c919a11d3e18d832d047e134425f874f1bd2334482191c988763614116885908463772821ccd11bd20c6c196823f09a205b425f816f036e458442d802b087a37541d184250ab200ec6ec904311ba0ebc049874719261b0c930504387be37923a7c31b065a08fc268816d064612fc0b7925b0e9e47241339281036e4584015843d07464a2c6668cbf19b23374032904307be33a2945c229253a214a940c32306360cb411f925b2392099c3a784d102da12fc0b7928b04524a04429802b074210f494ec859084a4a6e6d5824b1a194a2e6668cbf1996092c1138852a5031d3c114831b065a08fc3a791c924b620a429b84d1098e12fc21d844f10b24a049375289898e48c61d1844e90b705b40b7885aa3931d3c18d832d047e496c26884bf087611240b6816f246208a442c926f08460e848b08db31c6a00ac002858500da14dc0e083bd0de60f648e4523182da05bc9448ccb044e216493783a10056152429b853f0a8a20a41de809324614a262248cdd19c205b40b781b722c200ac66c926f07b620ec46e9287812610328d7d1af010d216e0eb81b70a6a00aa42cc16d02de216442d802aa4df49bc211841f19b149be67084251c311d3e18d832d047e496c0b6816f19da36fc3a7802b036e14dc6cf8225105249bc71292811c7e161467681b71b3e089441480390a6e4a141de83d9232e024c657528589a212fc21d528189a212fc940843b07794a062028208a4df0c6c196823f036e367c676822509a212fc1d4843d24d621623a7c31b065a08fc92d8e6f1b7e0e8c71f806d0b0a0e8471283df0aa61d3c2c287831e1e394a92dc4d102da12fc0b781b900560e841d18535087a496c6768e251c7e00ec9378d9f03ae07fc6578e6f24fb0fe4938c577232d49be1d08e25044a216c935c4211ca5215e1d18e3f074238941ef873d10ae20ac37d809323f632bc930c061010d496e25f84d1074210f492984bf09a20e8421e822710b6496c66c841f19c1496e1d0925aa4bf45543be8596a4a714d41d092530452216c92dc42508463862929c16d02d2332c0eb81fd03fe335463d81530222330a926ccf119da153c18d832d047e33440b6832302de3334134824d10a6089c66581b722c200ac66c83a319ba01b41ef87aa90a705b40b7885310a200aa91ec227199548ee0b7816d22c23364023805118f6330c1fc86b2a47304940c5427f8b22020413f5233815205ea918c209036e00ac0e6854aa45716f42e4854aa44b0d742769211226e189431845a98cfa16a42695223837606e4133522189b63d0290fc131026a00aa90ec2b5241948661d083a5086918c62e385bb0a9518a631486310a95115e27784f1183903160628184854f14041538456a42742f477383e121b148461ae8688a0f313b483c4231867209c4118520f8a8218ca906c56b03b509be32685030d3109ae137832104d5482e07285f904d9480632687788d37193434d51ff80f60f5a118c213046147f62e68434a33f07ac172516d8bee0e1c8a4514586a244da0fac07903e9447e93d8450a22f18fc7a682e0a20b106c05051018ace075a87ec53b243d186e30d8468a1ef0b5403e9140a1d318b415c41d58ace075286ac64f0d311c9e3538727059942b62b585670d1942662d984dd0d0541e61ae913685370c44110829aa0c317dc8b5465b8c5a1a2232bc6570cb616fe2e585bf0a9541762d185630bb53f3e1ad8fcea08f071415b50398aca49d280cc35b09ca1a227e7c4e51f9d404e0e282b89fb30f542a54e898a663a227e7c5cf226d3f2e101901c9eef1744060823e9e8304240bc4f398b66273277cc27b0e553a2e14782329d1315042ed4e8780a2074a6c9c1eb04cd179e2b08a34823303e48b040b18dea28d2056c0ad0bce02c477c8d9300c204626c9c0ad0bce0464880857701623be41f68fd8955701e413247858aaa00cc35e86bb22aa1dd439e81c3233e0cfc109825a8e5b0fb42bb90388e2700cc37a91ee84b715e402f919f1d6e09ec1b5825b0e261cb2385c5790aaa166212bca97035a2aaa0c0c4ff0d31046622490e881a701e40c040ad81a602c477c8f7700b602b486a8035010e47ec3c181192312) (ReplayFast.packedGroup 6 0x15f424e816d02de00ac1d083a308160e846ea8de5012231dc66884d1097e377421b842111b915f60248047008a37546c28f511a6508ae0b487c2825b02446f2816d02d615f409e813b05860b5416c8da31be225845718b0d025a2b6c02f877d192644d41154961899a12742638491074605b40b78c77005606dc6c28555025a017c0328c9301de341a2bec0911ab615f44b08d5182da05a40884c7787f637722bec57d01212b8e20083f5192601246ea457d9ab615f40228961829634ca2becd5b029e324a115c049008a375438b8d328123379411580910afa324c1ff8ddc8afb01246ea83f11bb9096e0b6816b090e04f2048cde504562c340168cd109a205a425f825b0092011c0228dd51b0a34cc6ee8437176e10843a386b5038604244b080911351096e6f2822b161a00b46f08cd11926096c043857d15c6373a586c5530aaa375402a8d8495c72b8c3328df095c747ec3c18adb8aea166a2bec6bd22aa44d42be8dd5176e37722bec05500a636148be8d3284b705b40b5806100be01746ec8da31ab64654243814505ba37546ee8df1084215d4893422b9bc2379463b8cd1001205b40b1816f0afa00ac0db81b90a6e36146d180390aaa15e456d8ae30b321df43bd878322aa1dd48fd9183038608ac1119039231e100c6498dd91f1e449412d4ae38a6e0f6493a4adb9bba33446ea886787e2414a2becddd1bca33441d08dd5176e1d0c3ac842107e21172252c159192510f60dc8da300da16140b6816b0eea461c09083cb1ab611ac0a282c31b1d070629c85e0810b017404340098afa02146f48cd1087a375402a8d85045a0124649802d03821bdc37d86c723f637946ee842307fe02bc0048086887b02146688de90afa134425f83a9084a10f456d822d1b0a011c0288c931a6612940aa8de0894b01446998169094a2e6c08489b2894b011c649886703922a940288d33008e324c0b6816902d6051c0a98d5b1b9e478c09e82f5094a06ba56dc4bf09a20ea421e808519a237a4212831b065a08fc585486787e637723c9c0cd1ea9156e263844e810b021418d832d047e15f42ad8e250f2632bc023923d097e134421e8ced1ca610845854793810a15f42ad8e2519da00b473783f90f2649f471f84491cfe15cc8298e528f2702142be855b1c4a33b473783f91a3e449435e9135176e394a2adc02d00aa0124029923d1b3e32bc6a681551cca051c6ba8e6f0e7a1bcc3ba816d02d6054c8f1813d1c120b0c24382d51c7e363c6df40858afa0c6c196823f10ce1e4c042857d10ce156c56d4789813202ba2adcca704520c6c196823f09a2131c25f843b1946108c28d85131619021618d832d047e15f4042886715b608a401684d1097e1e4c21d8ca3084603cc57187891936156c5808449193e0f94655455b8ab6100c6558c9f0aee3c3c8ae81c095c708a4211855915c60f644b64ae3960211241ed8c9e8f272b6c26884bf009210f4024822924de1e4a56dc02d18f601240238cd9247a332c674873d0df645647e98ce092db3e441d7486790ce25b466e808313de02124b6c8670afa00b467480610a9e0fb42bb913890cf020c042886712da108c530ce3513df1124079496d89a212fc21d831b065a08fc1148b0a90cf134425f843b045215f418d832d047e219c3088b0e90cf0184211926f1c9e01548d2800490b73f341d74859884a40823c5c78b22b20eba042c32d064602143e4c0e504d91e263c480550092322a3c4cc9b008e36223a7cd631bea041e16a91e2819f014c696816d02d6054c0a38d871aaa029616a813a810b15f418d832d047e1d3c91e80cf0f92021464580a510b2360a052c74f0f9202144b68c8b06360cb411f857d019e48f4016885b014a041c8a145b7a3460e3c13b4107805a322c1078d9b05aa355402e8107010e0fe40a38d8900a634b2083c54f0b421af422a85b708460012052c5710b22362c6cd80610a9e0fb489c40858ab625b43e4831b065a08fc2be874f019e168491e81c10dee1e242db8423194625b418d832d047e15f43a780cf0b4248f42ad81c10dee1e242db84230df649bc0d8923d0afa00b418d832d047e05a40298d450c1625c4052808507b2453c727408590ce05a44b88b05020e0214357496d8f920c6c196823f0afa1d3c067923d005a332c63d855b23061bcc3ba896d199a017c816496d9996156c016918322aa1df467485730b320fe41f6840119b233746728053232a330c0a38cc690b7182c53347c986360cb411f857d0e9e033c91e87c91996156c02485a1005a216c8c147c9897e13442be8049087a0c6c196823f0e9e033c2d0923d0f92156c0e0885b8dee1e2493785b690af094413947c9809236242128793811a2982067d23d1b42156c678802d09a212fc0e086f70df61b1c8ac87930092014c6598d510876395c21184d102da131c25f84cd02d62b6c4f780af019e348c0aa81471cd235e42268487251d1e4e678802d1c5210941d9474f8afa0c6c196823f09a205b40b484bf02de4584028843d0e9e38a46788d51084a08a44b68a6103920424571474f897e13440b7816d22c210f42be804706360cb411f85a10f261f2463d874f199a07dc2b8923b19d11f2611487c9084a182c58747c98452326c3e48dab03ee164470a8e2100c20fb42a7913a8f93093452d479380a2011c0b7816d22c2)))) (q (q (q (ReplayFast.packedGroup 6 0xcb4133857d063621f411c805702d220ac29b88510f8e08940548d8b10f612648c2482b8b36024443c8323065a099c2be831b10fa08e402b84d102da12fc0b78b01086e2b8c415802b14b608946c483f11b35296e0468a5a960305b40b783a1009200aa571c59b06460cb4133857d00ae13440b684bf02de10dc415802b011e023453648798afa166c02b809102da05bc66e8ccd197e0e8c43c802b00923364571843f19d121e602b859b06460cb4133857d19ba02446668cbf049614dc416809310f21264571ccd907e233a24d4c5f904d123761128d888ab713441e1855a90fb015c268816d098e05bc0db804700560e8c227885381de015a415c3a300ae024466e8e15084203bc1d18daf065a0c8c1338d11049621f22cdc05702da05bc2be8e350746166c0db80470055166e6d98ce100ae0244196831b064608e4002822501de099c68a824b14b60234429457d8786015c252c4d1098e0ea6077844e816305b40b78829105600aa02bc09100ae0ea405843ad810e1af489a9255075d073e7148d0d01a636aa058c16d02de33a46558e4f1c7600bc1f38061094a02c41128d9b22c238841d686bd010d02c66748cab1c9e38ec25283e709a205b40b484bf02de02c46cd81b722c210dc20689a9160223740158051039e35240848b92816301841f3802f0161129603083e7005e05b40b784211c4245846cd80b1a4aa02c21d4c0570afa32ac252816f02da0e8c0dc802b00a635240a38d71232a0ea2252c09100ae393c6558ce902de05b41d1857d037200ac0168e210b36366c0288d49094a29860a38d70894b05bc0b683a3037200ac0168ce91c9e166c6cd80511a92440c252459b87e6166a4f7c6250c391b263b986c904d925860a38d6a91cf05546db48398c4a1a222cdc5e7225e3e2a2bec057012233a46558e4f1b7615f44f78e728afb017c017816d02de093481687030e0e468c8fd8273010e08941f98d9b22c23882252c1531c090ea60aa8e60855b041c6b840afa2fe02ba132c033005e332a067c09924e5015e067805704ca328c1f289ef193d099602b80cf07fe0fb453040cf80ae05b40b780cf22c207260e483f907fe38620e4cca307e2326a067c0570122033c0b6816f08020fe41ff83ed1c32392c6708e57000a38d41d0822523de1bdc8d18273049a36cc0dc9195005635ac02981471a89033e63d8cb3191615cc2aa80a5a4be47ba02bc0a500ae033c67282ad0afa332c2aa8033094a47ec3c185990ae627bc67840cf814a033c0e489ef09a212fc0b7816d019e458421b80a50b36015c13283a91c3a104c2108c2a87530294067816f02da06dc1d1802b00a245845718d3d028e096c6b1426582de05b48b08e4b15c63862067c091014a015c1d48265019e258463b40cf812202941d482650746166c02b816d02de365c00288391b4215cc8298d890806239c556802b019e082241cc091014a0ea44f782648b37024405280570b3600bc41c81c924e2099626884c7097e13346c68713229e017c02d805d1c8636bc6888d6701a6099416a820e9a0f38543968d88839300bc268816d097e05bc8b08437081a0724668d2711c29072601781c91c6a15dc8e441c9836e05b40b4816f0842414c46e8aa5135215dc01581c900a22e4c0848d409073029404880570b3613440b684bf02de20e47258c771b2e458470e8437082610846144c778e26453c02d8e690892346241cc057014a166c41c860e961b15042f04ae387462c343be913515c62edc0a3825b1ad52c3695887091cad20e67eb883895c705b40b781b722c200ac0288d45176e34f241cc02f224a021c02e825b10712586389914f00b6017412d8d791073112467d459b99ca0ab42be8ccb00663f5c252c08700ba12922bec2ad074605b40b781b7005601446618147094b096c66342ad82da05bc66e82ad0aee01848b08cd9087b00d48b743a9805e49c2156cccb0e5a3372115c4d1098e1132052cc7b014a326c3848ca2814b31ec048816d02de08aa02bc09102da05bc02b80a518f6326c115d1610456322a052c091014a33642ce802f0efa1e0c8aa91fb23de021c6c48159029e018402f8df51ac638548818daa814b02440b6816902de45840528ccb0aaa00cc2ce877d22aa070c146814f02aa331c661805323a90296115816f02da45847eb802f02da05ac0438159029e017c6c38d55014a360a115d01b23dd015e0488fd7094a10f406c803507521c5c90a805719aa2edc6fe4057810e015c02f81691b8e498c6974057810e01840a7816d02de06e42be81fd055a350402b822a855b05a40b582ac8afb05a40b58087029e01842be82ada1ee044c1568d7c8afb35049368d2a894b10f463d8c97094a15c42ba85791976323c16b9157228607f41228c8b044a407a252c03b0aa605b40b4859b0d561df4641913522aa48542f38cb719160ab40288116887b154c0b68169087a166c355877d226a45540ac8c7b190600ec2f39215191632dc02882b5022d10f621e877d0b3910f62bc857702da05bc89a91550e2e056463d8c9f191e320c2f381b919160144115c3a3005504b62d191b0812302440968dcf094a3794048812d19a20cb418d8c770afa06dc0dc82391b0a368c10380390aaa15e411588390b3620a43be877b015244d421e83af1bb210146ea457d9bca02440968dcf18ee) (ReplayFast.packedGroup 6 0x30dc2198d071a7a08dc90e8e2d24363d1261bc16902de032c11b8d890aca0f02001c0cb046e000a083c10724e238d2083c107186e1af4043806100b603b46884c37801213440b484c7097e13340b7913522aa30dc6689181083a032c10f82370e7a49c46c64c3780121594615c4330781041e026804b009e05ac61586bd010e018402f805d1a8236bc6b38153020e37e2615cd07226a0ec25c9c41d086637748c08dd494b705a40b78a5a960310cc70c4a3589a205a426384bf099a05bc6c68a351c292b8e0b4816f1c5228d46d04a7d82d205bc6868a3519fd296e0168035006637546c28a35886608dc0654879805a465a0e7c057146a01dc0078879005e331c0a681cf19a921e602b805910f228d403c8ae314fa296c9228dba95c738ec66e8e35005e0ffc8fa4a7d8aee0fb48cb4a678aa60eba52dc3e71c9d28d643c8f5491bb36ec6e192b11b5521e6041805700f603ca3c9c04d0f2521960298d508cbb197417446b18d624a623c9c567046e075a3c2c14b1c011dce07880568d7f011408840099ca61afc00480f119d91afe65788790d7d1c4e0b6816f0372020401546bf8ee6367c01987131a3e016c04386bf0eb205bc0048ced0f0a013c0b4832d063608ec8b980ca8f0b1dcc6cf8e250ac2010425f84d1086a1c4c68f800919da05a40b78785195e0fcc02d80870dea1af410f91350196012c6a681531e7648547048e650cce3a0a3c2c32d063605a40b780430476032a37ac56100821bd48c14773801233b40b6816f036e01343b98dbf0f0a1e4c8b0802b1c4a0e8c71f886501d632bc43dc035248921960048ced02de0134268816d0f2606dc944802a8f27002467688650f2603b468f48658f0a1dcc6df807b1a3e21947128de9087e39ba432c07f00f601d465780591a3e35d43c287731b7e0024676804d1cde05347048de904961e543818707234647ec1398087043e00c43d282a91a991e163c28879195d1e163c280751c7e0f947374785801233b402681b702da05bc8b0802b074638941ed8e3e8ee71344263877300f221ea3b9c00919da01340db84d102da131c0b7802b0746113c389c00901da33b2004c0a310ca347c004871311b900260048773195e134425f80a308760f641f982b31c491c4e7378773195e00bc02f80870d76461c3ba86bd226a00244328d1f02da05bc2bc8bb71d6e38948b0807b00ee38fc61b8d7480131dcc657802f10ca31e40b18d9f1cde0ffc2aa80091b7e017c89d80870e261e12004c8651a3e028c03c800891bb36fc03c805690fb017c043477390ca347c051877290cb13440518865195e131c066844f00ea0022432c0cd09a2028c263886500ae21ee040844e90cb21e404c805b1b7e21946ba802f224a1aec094824b1bd121966df805b10f2449435d887b0eea3adc161886490f715e4737487987fe39ba432c6bb230e05b40b587411c7e01fc09d452584b215fc826412983664a543ba81e503c203442928129001920f61ff8579233120ee27c818e8ee701bc00447098b1a0f5a37bc1c922de386235ac0810ee5166e39b83908afb0f94899455b86060e5a06fc0df01e509961f38f8e8457015c11580df18fd090e1269293205908ae63d8c9300ae016404c822b193e02046478f09195508ae066855a839f05b40b4803104ca416c6614117860e0e5a058c38f117102462bc8d00811f019481e4057811e393c02b80b1037205b40b781170122011c41e802a8123023c0488117065a0c6c11c859b14c5045e02b80b103722c040478e190aa63384048816d02de07fc0028a3522aa1df4046802b074638d4067c3df0aee4622047c057016206e4580809102da05bc08b808f03fe1bdc0678e211b3638ec210803b044a15848c183db225e0eba067c4d1098e12fc26680cf039e2edc82987470aee1ad48f78d8c839f38546c4857723de1554121408f80ae02c40dc8b0110ca15f404780cf87ca0fc470a408f8afa2194058822b0b1607dc12281170bc6015c0dc8b0103ba023c70a81cf0aee019c067408f82de05b405881b9011e00ac08b84d1097e015c5808437084220ea047c09110ca02c402b81b91602045c196831b008e08e4047457d81222194058805703722c04115858b03ee045c196816d063605bc1d1802b008e08e443c808f8e12011c2be808f14bd21e61f885f90afa299a432c0b109a212fc02b81b9160210dc11580d30122045c196816d063605bc71084211eaa0e8c01580470472366c415c2251615045e67480b10456045c0698057037213440b684c702de20ac0238864905706e45808cd907e213440b684c702de20ac432d231005520ae0dc8b0119b20114661882b22ae33dc429c5750d6520ae0228cc319960c6c1948cd5056e0a440478a7c822f015c05881b91602336410081ff19d23354665808d0082154c0b6816902de00ac1d18cdd0aee3c3c3be9155038645f41468117198508ae02b80b104561344263844d037205b40b786f78746023401546c9a3de472c37b422b81620cb419186c904551f1e1d1844c8b37338411280048afb237466c40b190a60c6c196887d0472166c02b8091001221e42be925b0f8e089441591ef0dee1bec8d1915901622edc94d40b18aca01240588093077a2c0443285f50b9a21b443586a104ed20ae68d824b1b751f1e6c1824b19fd15f604888790646)) (q (ReplayFast.packedGroup 6 0x154456d425b8abe096a66cc4f7247133561a08f4099a30d4c8094ccd80ee4a3a665c05f20a9331e032923699870d146454cbf89fa499a659c4fd1f1128d61ab8a3491cf0d2447348dd8a0e2372657c4e3247d32ae1fb9242994f00fc90a4c9f80e2473264dc347213131e602990328ed701ac3b5474f8a1231e230cc5670e9d0a961528618894b15a4252471387461c4a64bc0551df5324e2769210991f02047a647a580aa1e92645c4df2465321e26f911d246531fe3248653245531ee27f915a98f30e14074819898ef46e421b4c378246441a615cce719ca134a5c9c1371ead2c0622984bb0a352b8e27b8125031929f61bf8d9294b7142c1c48698946b18b43434a338bea1232473c4e102f523762ff864b0d2921e627f88538c9a1a522ecc5d90d1520f62fd854a905f0e1c2fb86968f2b192c92b478d871246b23a7c04d046e076a3a3c42b085e134a37bc563025906562a991d3006a065230cc0fb0c31129602983c0876301c48b1425b852e070a115c4a90cdd07260369044828b01fc12d404ba42e0792001c1c90006328c1d88c7f028a329c115800919560fec0258c9f0822019c2bb85b9236e28cc64d404b828a000c0e48ca7194632ac1fd8c93076231fc115800902d205bc1d1804b0e26323c125843f2342326c38184332346032c10f82728097329c6518cab07f6324c115800f009e012c64d8413190610fc2528c8f18621acc2ba8573197632cc2fc82d723851bd62a983f50f550ec600181c90de905160a281c9876201d43b94145800607241ec83b10806326c655855307460514389802d0456012c641804d19161bdc65b874719664ac43be915522fa199c64b4747800608ac1d883a303920514389800907b2100c64d8cab0aa600b40258c83009a322c37b8cb70ac6168c8d8861510a632ea0a2c403193632ac2a98c9307b2323c2bc843f231231fc3bd8775089201ec647857907b2324c0b6816b19661eac126806903c60f3c64382c3028907260018cab000608ac00485b90392000c6558003001208ac2dc8c9b19260ec41d187470e26323c076843f18fd1d1e2a9800f0e8e1df49588599196615d48bd84851975129664b822b06360ca4025804d19060adc645820f1fa90ec62528003076208aa3a3d1350aa600b48e041b580da06d237bd215052e3d3a37ac0ed04551b0e07882048b3f05b40b7882d105e00aa2aac01f23750ec626884c7075b03b422742ad81da015a0e7c323229106d62c281b482e7176c06385dc820f04ec24a4003810600240e7800307b216e40e48003039e00241ec85b91c420fcc727400380060ab46dd81731c76041c2c28878820f000c1568dbb00be073c0838e21006a020c00483b1010e366c35e85670f2608dc0ed9135041a0aac90a8e7682e7000c1568dbb00be073c6f281071c4200d4004816902de05cc007807b0762346c0438d9b0d7a1aec11b91350eea032c91b841d23c905ce1d18003039e05b40b781731b3606dc026802a82e7073c15680031b76017c08381731c410ab600181cf02d60eb41d18713009635240a985551c0a017415645558006073c0838e21075a0e8c389804d1b3605ce2b08172875b041c7108035001205a40b78e3b00c215546cd8237009a032c20e83ac8aab041c710856100c205ce01a8173010d0ec60838e210ac200d40b4816f010e1bd435e821f226a1e340654107801200ce2b2804f1855000e0e78083001205a40b783b1020e00b401a80331602000a083c3b1020e073c2cf85550e9e0e8c389804f1c3115560e781070b3e0e8c2aa8713009e012c02686c28aab041c1d8874702da05bc37b9161000a395c6ee8db30aaa1c2a3a3c059010201ec6ee87471b651d3e6d9805f1bba11243a3cd15235e1e52385c05f0f551bde0418e570ae636cc02f86f68b3f041c2a983b10b3e05ce0b986bc8b3f154c0ca80870b3e11249588e568b3f016c68a43b1820e073c2cf870b009e012c026883d076211243618553032a1672361c16b1b1234f42aa8e290ae616643be915522fa051c3a743b1809e013402583a300120ec46c48d3d1a1a155402d80870d7a47ec8aa87830386166414b85750ae638b471888dd1c510ec61d8816b0e8e44d4361877d010e462402d805d0aea33ec69382dd23c523762d186150ac646c241ec1cf0e16012c007859f020e20f4043805f00ba34bc6ab825b11cd20f60e7870b009a013c00a859f020e47ec3c18a3511ba017c41e48dda3f61e0c35e9135074600246d588dd0b46162490a91891b8e15d42b18dcb0c2a152a51acd891b06154c39ec5790b311c2e2cf81070746073c004816d02de1c4c39e841d08661c2c51a80870d7a1aec89a8775172646046c48dab036e1e54015807b14f928d60b6816f00b2017c01581b71b051c2e0e7859f0e7a041c1d1871314b60024219841d0d7a47ec89a878323021c2c6d5473d820e0e8c389859f039e05a40b780cb043e28d439e86fb23f6296e043805f00b603b46814a35801205bc0b480cb046e087c1d187131b0a360c02f85790486021c6d086bb23f61dd43c18795231230da2cfc1070746073c041800902d205bc000802d006a00cc0188a5b0e2628d421980cb043e08dc6c1824315c6167c61bc44914f928d66c48d3d0ace1e4c11b81db05520832083c1cf0012041c000802d006a00cc0188a350aee) (ReplayFast.packedGroup 6 0x15a415e5211a372182a8f4c49f181d479626d84d71365090602a8240a3ab0dc45a45199896e46626d9c2831b652c362998b0ca3a7171c2e683c09b670cac1428db2a3970d546b382bb057206dc3d14205836e08121dec3bd002a152a05dc0bb0055472629b85450bc1070629781c0a387136426d84d71371470626c84db1385322e1a38c8a840b06e410251bba1ae43ac1f68ee4a37315941dc49db863e0c5415f49d393a6276a4b9c33b06720cf44b951afa27e0632120c353009e014c12051ad87ae14ec23451a5881615942f0519b89b2135c6054d41a242350419940c98ba203228ccc4bb089946562518b5693ab061401584b90205274e4ea827113a5345600c8d14a2ef12e430e42cd86e2059c1664e2d871238b27a7c8dd0a0e3d3c2e091769e9f029c7a783150d31462e6838baea30b0e547f1517f86e22b8a8b8d10b08510b3688587250e56062412982cca2df09ec82d4e438ac619aa34ec1690d392fae7218bea8d3b13b434e509986da426217dc2fb06020a2a8b1c56b0c6545762b381da9ab70c146ad448d871205a433c835d0919456e1c48da104de05028acc5032291455e0de8027003a04f4174514f8baa44ee31586869c5b05ac33c91211c5944e60b2816712a938d61b78e34a26704244df512f8caa04f2895c3511f170ddc7c55125866e0a7288fc61f093a447a296c1b30a5a078a88fc6350cd144163239104a22b191c2318490a21b187c33451078c8e19442df51058ca248aa87bc247059943562c6918aa1331bb43948d9ea0b7084c19f86a69b3f09ec1778d9ea0ab0d0c3415053a3860832826c52f0ace380236dc6db05391c36177829c851f030c0c2422f8e1a1a9c147822e90730d6c41c504585da3462821c5670bb540f68d38cd485a30bbc1685033a2563352372c27b0dc939ce1a081091ce63352810c37d022d29463508a508da312dc368501b86de38d431c81270f79404e1c280e924453f6617782989c6b13d471a425584aa1a4a7eac5af0c3e1a0a7e6c3cf08213e462e886108bb30d6c2ec47778c421dda7c7c1b70372081a71dce3b12693e2e17e83969eaf17343424f51824a05727a7c7950ba713a42e94723840e1c8c1064f4d89ee319a7a5c379022d3d061a886888ba7174c79dc62b0d09029e274868b0d1217042e980a69e230ddc17d83969e1f0c5c1714f0984f61b946454d638706358a130ce210dc1027e130809e8e47011c90646db8db61c8a77dc61f0cd53a0e2b38e8285b70b6c1334e83808e076273fc4e119a9341e1b68d069cef01547884e738dc21c8414c4e6f8f661ae466a4dbf89c20d246df88e69cd3366c732d1a71985398615d80510571395e27c8375031920ee1ba883a9ca717e493346038a1603a420a860308a5393e1b183909b2f0f3c2808d969c97158c2f04e43824e048c5244e3fa23e09aa71dc8c70d4224da10dc21b220907b60f6826a9c6b18e43494e318bfa18042a545dd8a7217726eec133025e00aa2d5c3570cb5027e04f85aa891b4484276816920f237742d1848c9c5b13a434585c11bb903162758355018938a620a85f508a538963768e218db2057247dc45308a210647ec48f991f223ec0154e1d8706435270cc38105c1379620c85e0964701fc0a045eb882a114c2f58de496432c843508b229c2b0ae42b389329c13178c702c7bf0d2536166c2866a9c03081c1078073228537f60e582b89bf314249334df587aa11326dfc6e71b7d37c61be83969bd30df46a84de588a617c42a5922b0ad210d26f0c5ef0d2d377633b8a5b091a142c2c3869c9bb30de41cb4dd5802e00a40884dcf869244526e5c4630c8e189c6ab4d4d8b7e35342a54dc787be3b626e1d10b1b3536fe3da86829b7714042264db782220ada03cc58f00f207da6d9c46909a520f628388dd107a4522151c2a3066536be39286dc9b5706440504da3841e081c03991c283f301cc0fc4da18c9e296a6cfc12305a136762fa860e9b3713e421440c9819213ac91f4d97a226124a6c9c6f90c4518ee28583890c75363608d818c9b170d5c6ba4d898b9e28d26c2c6350bc61a4a6bec64f02861a226bcc62d1925356e31781cb05791a7688d91748c7718ec6ad869c9aeb17343454d71879e11426b5c5090bf203a49334d67837a35026b1c64f0e291ba63748682859f0714103425586220954167410d8c061232062c10d018908c6118870f0dc5354628385f5229101f603e81f68f47042c086802a8aab0e0c1408d5122d6193c69e84af0bd217bc52d82e105c615548d88029027918ee31d87a300f21e3224bc4a9092d356e55587a300fa06625f5cbeb024a28726abc2850c391ac63588ca692670ae415d805103ad24be49789330a953546142862722e1353620c85ac9a830a0c0154d3d8c5e19aa693c6dd2216063a68fc5f70c1d346e1d083a30815090612082be8f8f0e943e34d19a21a0e4268ac0210281344628386948d3b142c1c4869c9a1b08647a54d07825613dc0c643b5876a15ba120c3270481340e32486530a9533fe2f585f10a9533ee1e7840a99ef14042294497879e125a2f6c5ed0be6152a678c3db248d33b60328d9c832b0f7c0ca41c987ca0722292c0650a4933a62bc87a885370cfc14d4ce787ca411222dc3e508b533962bb8f0e887f0fc421f475187be1d4263bc41518ed33862b987a899bb))) (q (q (ReplayFast.packedGroup 6 0xc9419582b50b3a1df489a81df05be0ec42bc91a1079611c40348295205a342c7068e03024211246fd44718cf6131433c84cb1ac233f42388d810aae35a4249806d0cbe40b42c38d7a8aaf19f42678331098a12f40db83a30b1a43548c485670ad635946bb8d7f0aae35b2238cd6f058e49a43a043cba34215e41e58d6119fa11c46c082c71b1e1d060f18d69049a11246bd44718dfe1d046b443cb8af20a549028e130dfe1d046fd43b183fe077c0da91871ab20ec49648db100d646da1d8c1df03fe35641018da906560c9416f81b5056a493c19783cb0b1a16246e682691b8a0b241d88407167a094489343cb9a5201d41d1867d0cf606dc2a5856b1b920f2c6e682c90c261904235847107ae101c6dc4d298aea37341e5c6ff076305446dc41df83fe16743be913503be15c42bc91ed2591077e0ff8203036a0ad43ba867b0cf2077c1d891a11d6e0b0c69483cb1abb1634691c48f0cbd0f2e8c38775205a3adc16191a1099e19ec26284bd0cf2132c1e5865f0b0e03bc69143cb88d60f2c0778d129a53080c69480ef1a1534a60da8775237a03bc69443b183be07fc0da9187076246dc6d843b183fe080c2ce877d226a0c941958d5d05c247b42c484cf098a0ec422951ed83fe0e8c023867d0cf606dc8c4854b1b5a15ac0e58dc9194e471c6984d5d874619f42678331098a12f40db858d21aa46242b3856b1b5a36d46e085571b91077e0ef8d5d012618fa6aec1ff040606d415a877523da03bc6ae51ed83fe36c4033912781de34120efc1ff040606d415a877503be03bc6ae8db100ce34126aed1a100da344a13acdb500da38da0efc0ef1aba07fc10181b5056a16743bf91a30eea077c13a91a11a520b1c68542759b520bc413a41df83be48d26aec3a306560c940ff820305c206d415a87750cfa0cbc33d81b71aba099c8f692352342093469285892312152c6878567224e348420f8d16a46b0e8c33e867b036e34141288dc50b1246242a58dad0ace449c6e0841f1b6947b60498b3c9abb0cac19281ff04060b847c983a30cfa19ec0db866d0ad6152c1d8c3d523e10ad63ba8325065636946e9857914d235742ce877d226a0ec41708df3058e46f46c780651bb6342415a8f93890e47c215acde3056a375c69ac56d09310ad600080470d56485469a8def056a471a1d8c59d0efa44d48c3867d099e0cc426284bd036e1d046ed83a30b1a43548c485670ad6375c6ef8deb0aae37ba0dac77b036a16746f341b58ef61cfc10181ff0b3a381c6de83b11c7a48d40da4e798cfa19ec0db91890a96388c2b58ca71cf106d60ff877b0b3a36f439f83b11c7a06d473e83b11c7a07fc6de82031c0e19f433d831d064a19e40db824d1cea161c8f68f931ca235cc161865f022e12248c48e23081602c42a585670ad639c42ab8e78a31319f433d81b7074215b42a545578aae2d0e20f83aa876307fc101867d099e0cc426284bd036e0e8c8c48e23076239f486a854d0ace39c41d5852d883e39421d8c1ff040646247118399074636f4703867d0cf60c9419581b70c6a160c16382e11686152c2a685670ad639c473c8ca70c26352c2968e7507624b3612584491a390ec66de82c70b0601d40f187050ece1904235917b0762101c6b981511cc514b612685a10a592d0e6de82c7065e0c942c482691cea093459e83d3080e2d0c731847102ae35cc1d88d4aa3130e8c6de8e070cfa0cbc267867b0662131419284bd065606dc2b6840521aa152c73e82e10b120b1c1348e75049a2cf28a3c3a30cfa19ec0db91470a9615c42c4918922d238aa8a3c5670ad64b2c2bc91471b914b2e3d48f451d094b262bb85791b614b1e71e8e2307c232b2962c5530aa238ba025c0650496012a961c3031bb14b062c58208864f0f6c20f8559236e00041d7404b8af2012a166c367066e09ec1c882cd0e690b6e19382da8cb70d5c272865aa57f0df434c52bd824610a41778e24a52301c494852bb86520c8c16f52b9998e1e243638702a4cb20cc41a82ed10611e662c287988f17109401d878b24c91be637c81c2a56b01143aa4733824e1cca959cb170b66310a956c4c10a354aa634f8c62a54b0d2c926839683ef01cc0fb52a386fa0d2c1cb52a1a262145294fcdcf234e063294eccd52537469c571522186a235d234bc3870d2d35366a684508aab0be42aa42cf860a0b3a2bec0670af9453e1ad914e84b700f412d421b86824882073c0e704354a4e19680030b5e0c6c11f412980c604a206dc07701b5321e1a28c86a22f01fc88b528f89462fea59dc36f16754a2e2439256a5130da41b2836316914a162518aa69d9f3b3c1f88eeea06b0ae481a82b6a5030d140bd527d862a0b8a939c019001e032a575ccc315d549c627884f309de293a937d25324e949b6262844ea4d715a41e0526386ce2b8a930cc8f08a1497e26284cf08a5496e2808492a4af01fc1eb52558b22152a6a6ccf707ad1e6e3cd85968adf18bc2b7424184820eea2b7c1d10add08662a582191a99494e29783d6a49b0c7c18a82b8a487017c3d8523d81fa0442918c1b7246148ee276868ca4731314267844ca46f0f14106523386ea29da21cc3f92175031e0638241087137d62808df4a46306ec11d521d89ae301290dc4d716b527562b385e08f470d543d18d6713a93cb611382251e59485e15983b90da6) (ReplayFast.packedGroup 6 0x21214ac3a307f219f42678331098a12f40db82951b9a43542b58dc901b232aa14ac3f90aa600d433d86770aea2b6c355877d1a6244d4154921522c63722042c035194e34c402882a9022a03e40428d58823303d404d8c911a4614b408c8db11b6a02ae26283a1036e15b425e867d099e0cc486a8dcd07fe02ac6dc8667080637241598cdd083a117c3bf40ab87fe46242c48dc500aa45a43be86c5029e05546ac8d3101f201fc154810f22c21e940b8817d012e087c667802f0155046602a80f501363244691852d0786018408c8411058236d208ccdb50cce37242a883ed00c2462402a8ce719ca37143bd87830b0e461c8fd8dcd0ed6021c6ac80311a620aa48e3409b8a5a03d404d87690232464c6524119813603d429681190ef61da4650806d05291da604d80f5192a14b408c877b0eea4684640844901ea14b42bc809b192a04643bd8775234232043b482c30cf619e465a902d00d232246548d5d197932a604d80f5196a3254126832f064a09a433c86910c1e2dca3b4c1e31b1e09343b48ca0823314b42ce809b01ea348c29685790b2e154465c8667194a0fec654409b81361dd43bd852d0af2348c08c8ccb03c3165c0f083ff0b39046608c92c50e7a0ffc1fc8e1a887b08dc2f0409b80be14b404d83ff07da377c8d0902d1cb238dc2248d168137348c08c852d013634243c191fb1a4a017c296809b087a1dec81691a11c56343c22484611c2d349601a887c9a134b1439e443d8af2017c21e8dd6823319ec33b82ab22c5026e2968d232312026c08c8d090b1245a46f64d098232376c9558def199715b433d86770b270aac3194119a312017c3bd9187023237b42c482a11bb504666658d090f0647ec02f8087005e03b4669409b80be14b42bc8d23205a046404d82ab05523a3c6a985510062155e2ab85988137017c81691a11a4a15b41d085791d6e19f42678331098a12f40db85931d2243547228fd722be33cc30c8e8119d21dec8c38799024e35ec03b809a8b27017c81691a11a4a462431a92050b2635ec03d809b19e63f5c8af409b80be186404d8e8122c233a407c87831aa647ec95341198a5a1674296805f248e46242c385892342344c72492051ad23f5c03b805f22be021c66f8031013604646a1487b828e352a296cd231b7a03d4656830510f635cc2968cfd1c461e946948e3d1a6b0f9c7284cfd9ade32b2296c30501ea32b402f8de70cfa19ec0db8cfd1c4600d404386bd0d7644d43ba902d1cea34d471e83a30b12152c2a68567075e14b47384d358eda053c73e86651cc533f602f8de723121e94694821f1c7a1db46b08e7c90f7348c17f83051b7a03d46568de71a6a388c01a887b1ade21f41d180f5195a017c33e867b036e1af435d91350eea40b473a85890a9639e40e68cfc9adf0fcc728487b995a388c6de8e3d258e21ea69acd350f4935862c382431ce934d66de8d291c7a017c6f38d3519d639441f3915f049e1aec68e91870f3211ac8f84d359a5238f402a83a1036e379c72883e7049e347403b809b005603e46a58031248934a68c485891cea087c02f82431bcd348e07a820c9a17054c6a54cfda38e352a534c0f5010e0f6474692c681630e5c0584769889232d23a4c3ed00c2491a3a0c3ff1c3519b60178031198915fe901924a8aaf017c9034525884a0eba249c14d1ad911c60a68d7687630fc465243a9829a35ca15ac4850cbd0a568c382a0836b3a3464e4121995a0f9465240f583fe080c09081b5056a03d41d482950b1a46242388e1f07e2393214ac29507530f6437f8e8d25920ea41ef8d651b5a37dc53487750ef61984962859687534b241d840f5836a04841ec80f507510ec66fd8db11ad2385c5348553240503d615a812107b21314265807501ea12548bd810381de497a07ac2b5036a048410181ff00ea0e8c023832f099e0cac26581b701e203bc050802b01ea040c1d884931c6636b46eb8cdb1a1e15d4680449387320fc46b68db51bfe338c68b806914d206cc01d809920610f2e04c8524876315b463c42b582420f6410181ff064a0cac03882b50c7e0b841d884871f2645ec92f43b1876204841ec82b50c7e0e8c0da820303fe19f433d81b70cda15ac2a585710b120f2c238c3f507f6386a1e5cdb91bc6380c7368e6b1c3e0b1c12685532406078a1d8cd35056b06d415a812087533a341d442b5856a0ea61d483e507e2385a1d4ce3707be386a15ac3d91d190a5614a8e3907f638da14ac3e907ca39320f0c5511cb506d60da81df899e13141d441b59bce07fc6de8203036a077c0778dbd1c0e35cc162832b064a0b7c197826724be0e8c33e867b097a06dc2c491890a96394471185671eb239c420f8b3e836b07fc6de81b50e06479c0f080ef1a3a0194078874919d507866f381ff1b7a077e12681de836b07fc6de82031c0e04841ec863f1cfa0b1c2c18de7198e078c68e824d089239d2090c121036a078471e41b5824206d40ff84611b79078609081b50eea080c70381ff1b7a379c14a8d730cf619e415a8d1d0496019466381e1237a15c41618d231cf90ad60ff82030242379c1d181b50eea381c6de867d065e133c19884c5064a12f40db844904d239d42bf824d03c60ad416390d51cf90ad62b3860b16c90a560348769058a40b471e81e103bf4b3473a4121836a461c3ba820303fe)) (q (ReplayFast.packedGroup 6 0x93e0968dad049e03bc68742578d422f3c13b41c98cee19e45578ab10d3e1a8412b40b3816603d402e8aa68167022c711854f0aee03d42cc877b0eea0f0c33d867908161034059852f039238cc21e8dad1b1e12a4828443d820a4a340ca845d029235920e4c08b1c46153c2bb80f50b321dec15a83c300ba133c26286770cf2072421e8dad019f034c22740b38116388c2a7857701ea16643bd85af056a017433e867b0cee19e40678e33087a07246d680b3236107268c38775073606cc6c787990c6e18e43548ad70b622aea067c08b1c46153c70d867d0cf606dc067854b0b1e161c6d681c91c55033e2d7805d01671844423408b81660ad402e80cf0116394428ec41f156d022e2bb808b01ea1aca22dc4ab072e0b02067c0b30b5e1842059c08b01ea02cc72885770d6502ce1e180f500ba02cc06741f19cce1e4c61540cf88162a9a059c2b50166033c738805d0f2633aa067c05d08422aca059c08b016603d422d80cf03e20f62059c0f500ba0c7419286770cf2199c28e845b0a4a382c0598dea8a4b03d402e831d064a19dc33c879319ae02cc669451d81ea017418e83250cee19e470380b31bcd124e8d8923887b30174742879319e9076633b84250d022ae2045c0f5011607646528061006a394490380ce83b3022c1ec81d900ba417c07a8e511caa396c2ae857725961df489a843501e2338a21ac03b0a49076602e905f1cb6157407a879319c600ec72885770b321df489a921481670e5c1c782c109562a5a045c3d9011602ca0ebc7a11d01022e210841f086a022c0eb81d919d631f40308cf1019d076602e87931c1632c40a6922f1aed075e02e929103ad022e20f8421086a01441e1840d03b2022c8bc81d781e23324035875119d5022e210805d20be0144045853503ae02f40778ceb1982019c3a841d980a201740ec8567091303c4677443580ba046415485671d0e33bc05e8112816710d415a867900ba2aec33b8ab901ea2a94255869f1569022e19784cf0116472c05980ef014110f61e19238886b017415a80f5154a0f0c20543d9856a01746a38ab300ba107c21083b19a9e1e4c66242c1a3b22a8c54e869f15410466028902a81eb0f6408c82c1056603d41d883e707c2386a1d8cca507b6327207ac11907b20b0415980f51942385c1f98e3685830f6474682b580ba133c25e84370f2610d208cc11900de131407a84cf089d04661ec805d203903d61ec80f5024204620e9c05d065e0c740e981d90ace08fa0e6c24d14e9048602e91f281eb03d40908e23036b06dc2b683271b7a01746948c9682430ffc07a83d91d1a386a08cc0f507b206d2058ccb519220cbc19282690162325207ac0f507e20fe41ec805d23e63292042c2df010903d602e8d6f195a0f648f940b1849a29aa042c67b0cf2163415a405d81ea021402e80b10b22462408c8cfd07f20ec208ccc9d0e82388a058c05d023203d46508e3d07fe38da02ec05d023238dc0db8085064e072c0e6856b0162017409081fd0582124c6ff42c19ca2396c8e38d470b3a07c68918ca6816302c402e8e1a8163017408c8085036e15b41938e3680bb04840428119036e01742b5832703fa37ec0a68d6902a645446a1405d824202140fe81b7016207c41608591064e46242a681cd039610f402e85990efa44d41e38df7029a359202ece231ae600d420f805d10b5117e2cc877d226a0f1c69f81471ac910f68e3843d08bb381c6fb86b31a7510f621e875b0f061ea4685443d88ba107c0a98d3e858307c42d780b10242046404281fd1bf638f4965877d226a05346b481531a860b0470b83c7806a3f4a160c4cf097a4774917843a83e3048408c808503fa0cbc26781b705820e8402a856d23120c9c0f781f11bf605346b481531a8645e407c9141245e45946d591ca85830b040588121010a07f41e38567039a072c7058e271d0a4b2c3be9135194e05346a791c71aed0f1e16080b102420464042867d0cee06dc1938e471c2e3d1401a88670efa337c89a9181083a10f472043278cfa19ec1d1925485830464042867d0cf606dc71e8e710746164419340b18242046404281fd0cfa19ec0db857123120b040588e3d1ce20e8c193c5670a9502c604281fd023204842b8918901ea06dc160809b0cfa19ec18e83250aea0c9c1d485670a960e8c6fd840d01610ea670580ad1d0a16743be91351956053473381951aed0c9e08c867d099e0cc426284bd036e376c6f98deb0746159c86a42c18582026e6fb8e231c2e15d4719814d1aca123c04d42c18a3a0a5601a841f12d9048608c808501ea19f433d81b7195a32841d185912312152c64e854d0ace32c42ce877d226a2d0c652411981ea046414a8c9d024232920cac4890135048607a8119195a154c090857719ca219c3be877b18fa44d48c38327032a159c65841958aee19f433b82a1064e00046588a67046e065214ac085078619f4267867b098a0e842b691b10899048607a81210233046469a8119052a0b043a687591ca245cc8ee42c1852a46242b89258852b021408c81fd1c0e01841e18e23006a29a435d918700c246dc1e3858108d639f404d83a8832b10742f0411987da1d242ce409b8cf619e42c782dd0cbd021604d852d01ea324408c8dad1a4602140ca8db0810b0fe414a8db90cce37243328dcd19ba1df43c1913523f6) (ReplayFast.packedGroup 6 0x325c20280c10565001e2d7805b000d019e6758ccf19f2490c66b405b800215b41d0867b036e33fc305404b88da2b22003c007010600048c4804b07a21042025c0f500ba2ab2003c00100ba001c64b85af065e0c7411f840301da022a003c00100ba133c2d782b3192e12f4060843a800306dc067804b064e153402d8001000e03d403382951c45019e02d8001000e03d405981b7019e012c193854d00ba1ad4122800100ce03d46eb80d91bee026c2cc90250efd036600380011bae016c0db80cf00960c9c2a6805d0d6a091493d80f522060b5c7198575203e117c10f82a08097016c0678001000e03d406c854f032a375c6d6804b00be343c3d584491c550656003805b01ea000406780d9078e44d43be914681b3388c6de80350ab2107c0f183ae816703641e3405b819e0e8c00080f50cfa19ec0db80b31c4e39c401a81951d0216242a5856b1d0a016c6e0857900be021c8fd87831e89034e2bc855680b702cc0db867b0cfa033c1d181951d0216242a5856b1d0a000471380351ce203d402e80d31a42016c04386bd23f644d43c18cab19ba399c05686650751065605980cf00ba0cbc19285e3032a37043e486b4832b02cc7138e710aa6000407a805f0f5637aa059c195019e0e8c0008007056a03d402e867b036e1e4c2b380b304ee16fc193858903e210846758cf319a6333c2a9870a83e306dc0678567064e000407a8e2303e2375c6d6805f0f4d065606782b500ba0cbc19281b7032a389c0f885670bc60c9c6eb8269073236b20cac0cf0746000415a80f50cf606dc01a81951ce2159c05982770b7e0c9c6f385710b1236f473a82a9849a07620cac001006a020c06780070552104c07a8553230244d43be8195255e0eaa0cac55301ea065439e8dc0832b033c00080f5036e0c9c2b58e8519ba02b4332819508e2382a154c2b501ea017455240cf8002020c00382b500ce03d402e8e17081a033c7208793209e337a067c0671c2e001c0008083081a0ad407a805d083e2a92000c0670002328400380671c2e38f41d88e4101ea01746ed82a919be033c6d8843f01d6344a067d23900ba033a154c5530f1621641548e4501a6344a1d8c0671c2e154c00382b501ea01743c9827719be087c01d8421176e1d0c89a86c70efa1e2468982a901a64abc72242a9a592219a000c00700ba0aa41e98001196232743c983ab18fa15cc4334001800207c41d58489000207c41d58e810aa6001c15a8421176e44d43be80f50b2a15e421a8dc087570e8c003805d0cfa19ec0db87930ace152c2b8858910ce33ca0f8c3a30cfa19ec0db8e271c56159c2c4854a80030ad407a81b70002389c2b38277064e375c10f8dad049a407a000c573000e03d402e8553075616543be9135176e07c438b800107b2417c1d841f180ba133c26284bd099607c2000c0f50ae6001c2a985950efa44d45db805d036e485400084890f26159c1938cd30dea333a1d5c075008e01741d543d385520e8c00382b500ba19f4197867b064a06dc7388e230f26159c67583270a96379c2108dbd0b1239d41348399849a29ba154c0f505520e641e98e2301de34740788de710b233aa1e9c3d31c5603d421e8dad1bae153c02584491a1d10f602e86b5048a375c07a901f045203c466d443580ba1ad42fc8c4287a7001c20f85af056a184462143ab880e02521ccc5af000e0ad402e8c9d083e184455b42a9800e0e6464e841f0bc616bc1544399800e178c2d782b501ea01741cc83ab0c1614742a785e3065e0c941e980eb04da343c35a804b1b590f4e2d7832f063a08fc66d842304522c3a1d5c007056a178c2d78dd70c16107c6214399800e16bc711841f0bc60aa615a860b18850a861548e8684af091412686b51921078e321887c83b3017c7a3400780ce03d402e867d065e133c33d8331098a0c9425e86770cf206dc15a8e371c360e8c72881d9000e39542b385db0b7e0c9c86a8ddf0ae216246da82691cbe396412692b114ee29b43bd83d30eea29c431c81e2800f076410f8e1b00ce38dc728855307320e8c07a805d0cfa133c19884c5097a06dc2d782571cb6001c72c85a10ae633843be877b08aa16d430588430d52184c3108e5f1506074486a400783b206dc33d867d00ce38dc1d185890a9607447288257043e03d402e859d0efa377c00385791b6a408c35a40079cb6386c89a8e510aa60e6433b9215000e0eac5618a7f0b621dda12bc0671c6e39441d18e1b01ea017433e84cf0cf60cc426284bd0cee06dc2b5905f064e43542a58d470ae2164c72f8db50aa60c941958dff05c20b1c2bf8a8b0d5632942038e4c83b3386c0338e371ca2154c15a80f500ba06dc12b8ce304ee395421a91350efa076472d856b064e33a46da41d983b2386a13bc67d0cee275212bc05d0f26395415a86771566298c2d98ac2849f154c65386b1226a148c80a41d381ca113a067c4cf098a033a059c67d0cee410a045c4cf24d9019e07a805d011602cc69f905f1c4615dc96281d319b616643bd918700ce03b4687406780ce0a820e9c08b1bae028c02e808b016634fc82f805101ea074c154824f043e08a48808e26849f37dc7178e230aee3d140e4c5b70efd02ce04582b5078603d402e867d0cee02cc71385670bc2087c6eb81c91c46103491c867b0cee09dc12b884b049d09de33d8679109e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3941d183a507423c340608436839314f42a1860507460e940e484fd03a50766000823a839307242a1853d092613f4485844b098e12dc30281d90cee150c29e85350052007c2a3837906a245142ef821506660e5c13382d305f61d12249c53d0a8618141d283a303a511be0ec890a88b70004197831d047503a61d183a50a1203a422741df83be346c47443a783e2242a16ac1531f0907c60f8838904de07c46d081f10712142c014801f0282038c0cc41f1815600a400f845b08de358c09d83a70a0e124c27988cf115e225c490849f257a04243f682d503e1124e055881c8913136c22a43a787460e9c281864d093511be22d80ab08de116c238c50d08e1075e0eb88a9024a200a238cd79035d116e055881d227a358c238836d08b511c62798507257e18d41be826f08e21bb439484731126367c45344738696156a238c42915c622a2237c93d0d4a233a230c3a30742118490983df08db0fb4766446187460e84857811921b110fe24f843f24c5117e1c4826e88bb136426b88d3055222ea22dc37110e9115628a9131043510fe89f8514887b0e0c17e864f1e1e3e2a21dc371253910d6084815c81570e8c1d2850701550f6626d84d70fb90f4e2e6907887a30d6c2e78686855313a415443c7862a35421d8d263024a38921d7c0bf086d0eae1be826e8753048c7be439989d602fc0c2433186ba061217ac2f50ead0c9e27485aa860318b41ab82ba85ab19dc0b484ed22350ad61bb82de85670c140e282bc855703340c542a9874a0e848fe42a189ca4a0a14ac4e5235109de1d183a1081609da13fc4e70a3509de0ef88e084eb18cc3384269a116409c1168f1284cb1a7c46941e186f246420efc1df074607841ee83f507de43620f0c1df07460e840f090b307f642ba0f0c3e907c642f20efc3a103be078212bc4e5048713ec28d41f581de3db20f8c6a51279078e367871883c30e8c1d090b121c20fc486b41df83be42ec1ef90ea83bf0f941ed90c483b3233c351894083af048c0938814839b0c0495141c98a8614f429a8547125e06d64a0869f127906562719218824313f43e3411987f2371a07ac0f11e3903ae1408353208d036e1a592c281b3071411e40cf87460e8494340b387460e9428480e3089d02c62118efc815717d4226409b8cf213fc88d408781e23ca400282252119019e2d185a704d9017629785390bbd016e2af80410df24a62025c10912c500be2728f40800f0154000871304fd000626584c50cf619f402e80f500020e8464b856d2312001c02d8e4d005e37fc8ee8ddf1ca2019c2c891b10b1e38dc2378e5f0922012a033c0670932056465240679b6a38dc13a92690f4e397c2c38e58805f016c0038e4d00ba000473b828d2312325c07a82ab1cb647747288551005e11bc33b8679060601866318c610d42304a017c5890b16161c71b8275005e397a02fc6510921016e02d800100ba0c7419286770cf2116c746405b800e0174000918900b6163c72f867d074219ec2b691b11cb2325c33c869123ba11bc56a405b800e3944003805d000239dc1558e5b1b6a03d42a8873d0ef63a3420184611c6d00c656a869f15a500be309922d0f2e188a003c00703be00042028120800f000402d806700c2019c02e80010ada00bc08c8e770556016c8c48571192e087c1d080f50cfa19ec0038e471a8615440188ddb01a6165c6d8877f2362468c722827310ae051c1228d131ad20b540fa4007836e00042b6832700ce00bc05580012312017473b8067036e15b419384c5074212f433e84cf0662435401782ab000e15c407a805f0166021c8fd878303c1019e02e800100b6325c10f918901ea32842c48c95195a32d412b901e805f016c00091890ada0e8402e867d099e0cc42628325097a0cac0db802f1942326419390d50b1232441708cbd058e02c2017c05b00ba000464b821f231215b41d080f50cfa19ec0178591236238f46ed8dfb1c8a07248b4402f80b600040178061836a38f2017c05b000e00048c4857101ea0174030879300ce337c6ed8dfb1b6200bc0ec805f0f62093472485871c89019e00091890ae2017464b821f0ada01541d080f50cfa133c19884c5097a06dc86a858900ce026c6e98e0d055236a204dc3a1013636946e2901f04a234140a6815302b235646988db9090e036a04dc05f0f6237cc1218e9080c301740008c97043e46247208deb1b82162402f82431d01016e1e1867d00020e8433d856d0926016c6f380f50002462402d8cad000e15c402e80610b0e39c43c98067232d018604d80f50f4239d202dc0f500b6018464a8c910f4232d2030c00700ba03d4030809b1fae021c01780cf0f26075c6f540cf99a61e84679409b800e01746e08dc50f260994667405b800e00048c4805d01ea161c02d8061013637043c9806723e9026e00080612312161c00380b300c203d404d887c816700042b680f500ba00c40338793015a353c3d881191c15026e07a86c080cf00042b680f500ba00bc336811900cd016e00091890b0e017473b80f5192232f403687b119320aac65c847319b9001e00091890ae215b407a805d099e13140db85af000e016c656854f01363284226858b1e92324204dcc95065e0c9419385891922182c65a82690399016e02e8001192e16bc197831d047e016c26784c501d6113a02dc05d0002) (ReplayFast.packedGroup 6 0x91c36e871d0e6a33540ba912507221354051861f044a1a2411c886a848f1a841c68361068204240b2827b22161cac6cd85d10dc21b7c3908737224a0e4430f82470c421a2427281af070a2202310c81f070a220a2e8c341021233540ba84d509be088c488913711e221742e8890c8b6319347d2432385de0bc444542c585de17b44474291802a009c0b485ed021e0c8c4478027003a05ac2d8813b037206dc1488da71b0e357c69b82cb052e384470786610f090a460dc81b70c420a446aa82c51b05188669782c51a550c8e01385b1002a05a42f6810f06461f3444381091a6e0bcc1cb889e8b630c8c0b581b9003a009c0de85b08bdb005401381bd036e36da2f5c1bd036e43a444345bf82d219dc1ae91208b7313fc8b645b78d4221322dac6a30d4224d22d8c2df0b5b44bc17042d184f60b422d0c5bb0b42452425b84c3226e0c642d645a1862a0c8489b84bb0b59167632c855882df05b40b7802b055a488a2ccc5991d5e3fa40a98f828b331664750814d1f4116660a481471d8916561308dce88ab13cc26d84a308a9164e1b483650aae2fda0ebc1d70d31163e27e8495892a12e428d457f85e6153a2b9c3cf24b515ae32686250a96156628186948aaf44f45a2454f86ce1536712818c8a9717fc2fd81ce897f1a2425b84bf0d3244841d74547a226477a2a1ca9f0d4a2b4a29ec35b1072453c89b85c3039d075e2c391370b46075a29ac64f18f514b62d18589039d149630b86328a4712ac334451d865619dc18e8001056e18ca267c4f3235e145220cc507083217ec22943bd809e00cc1e085690d19005e00b83bc8433005c10c44cb802e359a263c0170f45131600b8d40897b005c7a7449b802e3772249c017220911be00b9106814f005c0534461802e38c222ec0170bd5112e00b88fa887f005c67f4437802e20f21ecc0170cad0ebe00b8794875b005c63f43a7802e1bda1d2c0170b7d0e8e00b85ec8743005c681432f802e487a17dc01724490a9e00b863084ef005c915426d802e18a210bc017042d07c600b91b083af005c8ba41cf802e152a015c017005507262818852832b45548f7412d80920eea090d05b0e6d03a6000832f063a08e42dc80e881770f5415340b5844a1b22059c017016a02ea025c04b14fd02ae8f48c108137005c2b3812c8053004c8f04025804a00a4794841f1e3900a62118425217500968768f310842431a00fc21504d9005e0ca801f004a242c05581c9002e00940ca80b2802f00a400b835d09da35e408a81d70309007e00f812103e209dc28c8517039e026a0f8c3a70243007c090819508dd06d627f8694832b06540d0881d0746007c22880cd074a1134283894110761bac36f9199034e1fb4012890b036a16ac0f840bd817a08e20f8c21b112d06d60f881b485a70dd457142a9860e083a127c351022d0766072826a83af007c1d180ed08a1074e11682252121065600f860e81d30cbc0ec40cf87ca0ffc76540258242007e067890b0352074c074801f019e242c0ca82a903ae138c2d780030136009448a83a1074a138c21b80a304ee239c36e910b049e23644139263094e24b2127c2770d4220241ba8ae3094e23120ebc1d301d2007c067890b032a138c2d7800301360aa43ea87f10d421fda0e9c0cf035a242a012c0cf0346242a00fc0cf121609dc1d183a50a32145c01281d3075a007c02b911b063a0cbc000823883a703a42a185350bc21842012c0cf121609dc28b851901d2007c00b80250cee3f3c88d80cb00ad05ee2108f32819f074c35188c1034203a40bd81d309e2033c35188c103ae1a7c1278821034e1fc4169851508aa1dbc44d910b03be10a4459424f81d205ec0e984f1019e1a8c46081d706a2069c7c58dd505a6093c1818301063e0e5a169c49d04ed093e28a876f0ee2442c36f824f04361f8a127c801085222220ebc3d9034e1172067c1d30d4605ec0eb81a71176116445c80cf106d075e0bd88f508b2075c3ec80cf0f89075e12781d70342203a0ebc45911c2074c1ba869f09e203a468d84a903ae1842132c3030c5a4a920ebc1d7031a1bac36f8cc3122a173c43041d7830e04940eb912b124d093e28680b3816606ba0e9c0e90c2203a4055817b11fe093c13280ab03a602cc41341d3815623640e484d70a1a00a400b818705a6074c23080f1035e0d746bc82f589da04540c242d389e60e8c1d0840b095210fc496426581d202ac0bd826511fd099e68c9262849f03a4055817b11fe093c132c45904c9093e07480ab02f6069c3fb85af11fe135c1d18029003e0e8413380a910de0d340d085cf104e251c27983491f1604ec45b842902460db43758ffd253e3fcc80287af02120f7c127868284cf03a40bd80ab002e00943fb826701960d340d085cf104e251c27988e71f161b748b888b684cf03a405583a307423c8c78d8f2b07be099647780cf109d077e1a582f483a722e435188ee839307244a386a511b10726351826482f703a4055817b0d3e246a0bdc2a9122903a60bd890b03e203a20bdc0e903be13fc1d283a3089e007c076851900ae026a074c53d0a861814074881d12820dd40e483a3074a0e840e9886904ce3c3422784370a0213f4051892112160b4c3f6834509b64a6c0bd42d383920e841d283a304ce3c341d742678a7a150c072860483a714f42a186050392)) (q (ReplayFast.packedGroup 6 0x13242208490872f06f40db927e85bf0f3c2a342918cb6041a0b7c16b0cee0ea209bc33b09be05e2088c1090b29008e08884a702de044427d87df002a06dc01181070bda0c541a98291026e21ac7c488fd0196472405482df11620bc478b8c87044e3c1a16fc1b9037a19541704291820e05bc2f6831502221a8413782de82df05bc148413786ce0da41b1881f128604dc4584291822213ec00e8027020e0be40d1813b092905be0888107060a19341484111921a05bc1e38107002a009c0de81b70bda044415f86630ef10d7e3328661057905be0b782eb06be3e3c424435f8d4205bc17582df9f1e21320b7c1070a7e06e400e80270a9206f40b7865f05f217b418a82df058b068c09e416f820e05bc182829082df009c00e810702de05042f68353058a248c3508928858b0b1400b884c858b1a844588639024e3fba0b7c1b905f20b1417240178a6e06e42a481b71f1e005c1af8305041203c4319835d02dd0e562798428872709c41c8435f80ae22f47c780170cc6015c1828107035e296c1758393120d0ad60b582b4826f0e040dc81bd026e197217ac4e91ead09661388c8682bf09641289062802f3e3c02b830505fe041c00b88551116227c463833f04f6057c402819b0fa2059410d86b9202621dc109836b062619d41af88d482bf227c13d88c7030e059c1b684f3035e10a437586ed0e52367c31a8c9311a219cc34f905b119623544178876802f015c7c78305020e005c0d782ff05d6151429f85370a92324c2da815f112a22ac49a8863126e205c3398123125e183c2fb888104e20b320afc1b9036e1a94458881f186e048c37682090db2020c049815f094623aa00bcf8f060a041c175819b002e218c1af8392802f009c7c78015060a066c087810705d6151429f8537037200742a481b700460bd41af8393112a1f9c084892f041203c404988e50c22173400b88f901523bfc77e83f11e010e4e0dc81b70d4622743f9810904361b8410486d90106024c0b084a311d90d7e0dc801d004e06dc8ad878d01de082217acf8f060a066c0b5810700ae0d7c15a82f486631a7c46843238d4a1a8c4a142f58b6a24dc3528942856b19e41c4912085370e1c0dc81bb135106ae2768330832f0c8c44382f3113d05be00a802705e9015e02b837702de0c54181819700ae05bc1bb837d116a0a3418a83030bd622c434f88ab035617b20b7c0570726015c1bd816f1f1e1fe20b7c16f00ae0df41bb88b5062a0e4c0cbc1a7032d05be15a805706f205bc428837706f221cc438867502ce0dec00e80270276048c14d86eb1cad0a6e1bb837910e60bbc13d833f06c21c7c353829b07263f8a0b7c16f00ae0ddc451867502ce015c1b0885d22de223a0b7c05706ee05bc45142b580ae0de41bb837d06f60d841ca839710d6250c44c881f11620ad44414397872e015c1bc837706fa0d8433983e102ce13cc2ad889d10da22d44428343042609ec35386eb0851156e34f839687c30e5c02b837d06f61a7c4114397820e015c1bc837706fa0dec1b08863126e205c4558881056a22521cac61f1926015c18a868909d213541bc837706fa0dec1b0885d122e0e543ff8887111a1f2c054816325010e56405833f0cea059c3ef887f114623c41098f08856b09ec0b3867520b605be3758d9a82c7370c36e405780ae05bc1838163020e19dc33c8849040b213434f884082df015c18e839682c7015c18e855a80af00540dd801d037a008c0b183510b7e0ccc00180570b5e1a2c065416382de058c0dd801d037a0e54102416f82c605bc0dd801d037a08163b9833282df3e3c15a416382c60e5410282b482c700540dd801d037a0ccc1cb805702de028c0b1816902d6005400e830705fa0c0c3fc87c3109220a42cf883310620d1433988e704260dc4372434f89c239bc34142b590920d3c3e184e1069620c41ca81a1035a1fe44208cd509e61b748858429056a20ca1d4c37b06a24482162c1b9003a009c0de813d1c32050215ac1b9003a009c0de83770b5a06e40de82b4848f18e4168410783521f7c0d68247111e22f40d1880b12220d9c0d186a109c24a74481801d004e13ec253851b0972245c29a864d020d0a462db884884ab04942a7425384a609547da83f31f4d09561f083e71f51094e74f8e9d07b63a82123c2a1094e091c0d1880a848f240c447849d09ee04940d481ad0fbe22f4084857e832f17b444781971f1e1f0a0cbc1bb052206f401380150bda043c16281091a760ccc0dc8f950682059413d801d048e09540cb813b1efa048c09382cb104616c4408419786c206e47ca8d39070a0e240cb88851e7a094c12586a70b35095612a837b0712235212ac01d004e04ec7be812310460df440242478212009c00a85ed021e0b140dd8291037a34ec199836103723e540db8f8d1a720d040b2827b048e09541d48dcf0dba442c3958d9b101606e43108f9484ab0b1401380150bda043c0848d39036e3e340dc8f9503760a440de8d3b0666091c1b0834102ca09ec2e8861f0d1213542728cd50dba442c3db87250e56366c12a862186f60e140cb887704a63cf212ac36103723e5400e80270276201440b8f7d06f213c416582550ff917461a0810904f60a7438e88bd22160dec6cd880a8753007401388d106f604ec1d4881e848f0d841a0810904f606ec0db86a10d46) (ReplayFast.packedGroup 6 0x104c6a6430f8d3e075c187880d033a1a7c2528a33121d0c3e35284f30ce613640b383a10dd6069c46b849f0852230c25788a083af0c3c0d381d708961a8c45f41ef83de008a225c2431211075e18781d7089613ec27f84bd118637a448f44bd875612f227fc4ff124a480449d44ff848613fc352891c89ff090c3529201126113ee0eb824312720c3c2258945034e129635288d6892304141cc4477992611dc83c444b889641e4649893f123e11de2b182ce889701a44828919075f17bc0e4430f83ae1f9412187e9073e0e741d787ef061e1f6c26b84770fa60eac3fa8491089619d427884b50de244ac6cd87ce88ef090c3f486a30fea48043f543af84861fa4352869f0fa61fd46f487ea861f0c3c3e992210fd50c3e12187e90d460a6c3fa41d783ae04941878127023613fa187c1d7024a0c3a1d2c9130d3e24620ebc4a503ae1f84187c19b1019075e1cd839f09de11dc3b286f102ce0e940c6830f075e135c26c8e57117e246447989130a0e075a252c2430fd2090c252819b1031129612183a509f50ef61ae84ed077a06ac02984a5078215942da453d8cce1a22296c07524a6126227fc7c10f9e142407187d689f7069c46444e782363c3a121c1ad048622fa25ed2011199124e64184d2892305940b3844b8fa606843e043af873e0e6c2254243892223cc1d784e30926090c250c3a51209124e0d1880c875f12441d784e311e50ebe1d784fb093a146a1d7c49d09220ebc659849282df1834312816e8927236c25088f68923243c2499201092612441d784ff0bea1de4580851b233216348ff44938346243c48c880d092606a43f0449389f2059c33a839f073a137c39886dd1986217c7e786a1122512462538493097a24ac24e83a5092112f62538905097a12741d284c79466203225ec49d094e247c0d183a51035126e1dd83b9001e494a249c49b0d4212f425384c70346124a263c675073e0e740b284df19861b740d1873109ea204a25ec913121e3f3c0d187fa893712741d284a712090e9627b83a518de498a249c1a90f8112460d1882488df0cec179911d19a911863b0873a875f068c1d7880c88bb139428d444b87421d7c23b443f8836102c208804901790ebe1d784e507590ebe21f83af0956244c22589050ce613dc09289190fc213841f0836d0a6a2292225c4e70a3613fc48c43af887e0ebc0928904875f13e41ba84ab122619cc1d783e0887f12ac27d851b086f0f3c78680ef08210f860b3839f073a12d4378818c87b313e434943c78c9a477a1d7c4d525050eb62559282874b0e7c1cd812508ed0e8e1a591b48487129c1214117869a045a168ccd51b5e0b421d0c39d073e1cba0c0c4e50cce1994344831503010e5e272868c83a73cb40e941d786fa0d4427481d6870f03bc2284297972a04244d541c3852e364c0e141ff83fe16b21c1c5630b4a008a00ac0150bd9075e00a81d68663005424d432f802a14b2191c0150a950bee00a853c859f00542b540b3802a02ca10cc01504310ad600a84c6854f00542a3429b802a12f2148c015092509de00a846e814f0054053426d802a1182102c01508b9073e00a844a837b005421f41bb802a10da0dcc01507b106de00a83ae834b00541d64197802a0e920b7c0150745041e00a83a0817b00541974069802a0bea02bc015054d00ae00a8276804f00541364023802a073a00ec0150055005e0349240802b00540dd8017017a009c02b81b704720d6c01181b9041203bc00e8322817b00540dc81b701e2082202bc015037206dc31183070d85009e00a8017037606dc05e4023820e005400b81b9059d005602b883500460054013816f1092068c0cd86310f860ad41ad83571b4218cc4188309032e043c0848f9882df015c41a80230cfe1a94198884080af008c02b816f069a212415a81a50409008e01181bd106a015c1e38844837b0e1c14883870f8621043188845037a0e0c24841bd80460f1c414829b105a09c419d87f906ce0e3441981bd0dd6442c36f873522120e4408282eb072d06f668381bc870f1fe401181bb036e16fc05e8829035218c41c38383108a20b44198d7904e220c41f081bda40220fa011c849037a20d401186a503522102011c1bd106a212401186a5108106f642481bb036e015c1a6823b0b5e000c0de81ad040918ce414883504e2404c4164623837606dc93c8056872f0e5c93242918522008a00ec01d004e188c0d74491895e193c6d0849087c30cdc1f04631909a1a8c4204231815208c46614039813200e2314c4fb094e3e22311d15b0f190c8e1918e3a8663067c011432386460cc446a462184f60bbc73945ed86a2029a2f5c60f0b4618422e8c20d008e081a094c1290de516de324828905c516d61ae923a8b63080404a41418026003c0a045ad808e1d5224dc49b0e9d167e1e7927689873e8c0a38ec683a7074c78a43a989860ea228ec67b0a390ece01f83b282330fc408c42db863e0b6a2cdc34d1bb115fe10092b48ab71714686454980023232117c33f045d151e33b869c889714042254241a372090210cc43f043115161948db28a7f0a2430e41d783ae31c229bc5011ca5132626c8ac2892b0d541cc44918372455a1e3c35b078d06f60dd81bd0cf20df419940bd86b202f2057c6610d2900e601c80af23050f861b390451a0d0f1e2e792308753))) (q (q (ReplayFast.packedGroup 6 0x2ec098871d02621a949008c6082631a8c0988c6304b2127434383cf08161a748e9861084b304c45238c630cda13cc1b284cf0a2a046c3b7910b031e03347ed867d00d104c612c920102610a9e81e8428826309bc18a864d095e0d9422882a7093a128c61882cf0262477a228c4d718850a9e267812317c909662868259148502ee05d82a70741109e5e5869f17910e863468c16854f07242fa8c12817730142138451182e0dc41538c930c56189405d849d18264a3c1e783a08177135c27984cf0a2a046c3b7910b107603346098069037a194405d4451884e4874602837108ee09bc18a84af08a212e434482cf8c560b3a228c70b09e6133c28a81230ee21b7c1cd872e884f016c51342a780b63f6a13ec50d04b317d412185030ab245642ce8315054e06ba02dc25908be1c7412c845f0e1a096422f86ab01c62e4c22886090d3e016c0cd89a680b72f2c1b58aff0b660d1c109867302ca330c05486dd0dc636fc3a0872b0e1e1d4c146827d0466016c213460984b23052228c2592336117c1d286bb08a21ab4304869f182d18266138c0109e2128c28a87710dbe086c0cd89a488a3038c6e586f908a235c41ea86088df3372c2f881970c211826120856e84b31cec22f82590d462da212cc45f0e761a8c1b280e303362e4c38c82590cda1be4061873d0c121d0e19d911d0e2d1cf63518271163109661b289cf17ee2c9c62882f104b11cee5a5873b01c6066c5c9845f18261be490e899f180a059439886dd182e19d41b98af517821cf45c3474182ca2f2c57f8b9106d61cf610983451df11cee1e88c128e63330c66a8ae08e5f2bac4c9471d8d4a1a8c632471987a2318a38bccd517591c365a7869f16a11c2e24e83c7251d1be651a8dcb0b56171c0de86d08def4934028cdcb0c5e008a026c1db00a201340d5432f8a620cba37ac9730686476a22dc379042a0d3422d823b23a20cca372c049078116a61e78f55079e14046b886e5222616a2378c69116e50f862148b48826312e434440a19e0a04c41f0841b0141101e20392368dcb0f3c78646c984124b048a141cf8b46073a363cc390d3e30ea02fc4b9096e017a362d2a918c108e62978f4280cf0de410a834d225a08e403385da8d8705b48a945a58b4a33da360c9e90d3e279a35ec4a3186a1a7c61946bb8a0212a41e7860f0c2244542f881968d67281434f8a0284eb238c13a46b196ce1a7c5b4460596b21a7c5ab45a98b52181211cc23f0ace08e21a1c34306822692357c27b02121c32356cb910d3e2e3a355cc0b0d3e3032354c40107ea3b32353c4a3099d19fe120867e873709bc18f81c90c9a0e6a1d2c3a50d461a9463a46998bfe16721d2cc250d3e308a1cdd14f07360e92180c62d0d320c0234ec40b0092104234cce6122f11a5e8f1917884830ee42b482408d2b0da41b18a228c13117c4e245cf9d1a08f21e8c5cf229e0f4431281bd0c111a3634f8c14889b10542268c770645175e0e28e008b8b43d48798fbd217a157430981c2881f4774207446d8d4a313a151c5d70b8a008a10bc001054504d6909811908da42ba05ec36906e62cea050c135017a085c0504687894630d2061c2f105e62e1205bc0b7018519fe6e5856f0cfb19442f880ba8adf065c2b782188cdb135c6234663945e1a7c516465d94ae196634f8a548caf17c4307464b8036003c08a40fb804203ec8c6464380360f5a30bc5cf07a2453c0b74205882a185c10245a18bee16848b684b7105e192c322864300ae3cea327c5f51aa21de446e85a1062a19140db80572275156e2ad80228c8706dc34b40c38186007231bc1011645074660c86a318d506ee28381bb0bae18bc0e8459f8a6636521dac3690b3d06761da9274801b06740064633833a1aba318c19d0d59188e3508c6a894b18442d781a5094918366579039229917b625586708b7f0d347c545b582122e922d6c6270c5e06f22cfc36516d915ae5d8821b138d152e34f89ca8a8f136c4e445118d3e1a9460e44ff98361a8c63644fb8246133a263c69f18d106d632581b4897b1bac37686a70e5243da25ac5b30461129677d86828897453c28381ba877b426421443b5802611a20ddc6990c8a06ea1d2c8dd05f50e7e3bc85f50c8a23740cb8606873b19bc30888e30c1e161c0cb430f81c62e4a0e8c1d107690676187819d074a112a0cec30f077a1b9c48c819d0896136c0b2839f073a19d427884b4877b0ef40ce844b09b6243c91088f31986217c6c48cd511210ef61de88be87370b3c8bb8322861f243c25283bd146648046f487791186201c31a844b09de0e7c1cd830e894b358c1de88a11bd222b20a1c64f1c3a1304144814322d617bc2f480571e76008a144c28913dd0ef622586a3077910de21b8688894319dc2d58a3506ae18b425c84b70b8e16ec25f81b7063e187434a85ef00ad0ef6252844b1232243c1de84a1098d129648c81c90bea243a23dc6510c8e008a121c5e90b410676121819d12110f8628280bd03310c3e0958d0718de11ea0ebc66f052218420cec7e103ae0c3c28884a311be0ef42788675093a1a8c45f819d101a0dd41f0811b0246167c45243bd893e2412187c30f12310e861e98383877a102a187c1d7061e244c24e80fd8a0e13b433b81690536324c83c88dd077a1894315838306460b3c2698469003603f40d580ed01e2) (ReplayFast.packedGroup 6 0x57e05d805b081e057c26b8405079e2d6422c84a307c20684359440596ea135c0d085bf0d662d24279836d024615a494f8605021212a42028b38881f016c05d869f081e069c4bf440f89e21a7c02d80bb09ae103c1e78add232a181466184592541103e34f84d7034216fc3598b4706ea366c09186eb0ad21b7c302821b09522cdc202c30307390f86279851509121dbc59c910b03be0f8205dc0bb00b6069c8f243c78b6631d210fc8e719862ca205dc05b075602ec623805b0756087c05d8c62847f13cc5de8bf702124af210fc05b0756016c10f81a1017610fc5238371225615bc1e3823f024615a461a423fa25608fa1e3c4f317d210a409186eb0ad21b7c10d8b98847f069c4ce421f8176016c10f823f0756314211fc21f0176016c6f48c46843f02ec02d83ab043e08fc0d08a56847f016c1d5821f017608fc63a837109e6059c5938213034e273c661824d0dba2ef488581df08522fda126c3470b6619cc66180a90dba1b8c6df872b0e1e3a2a11fc371075631d41a68f8b09e62fdc21481230dd61b7c3d7823f060611cc18f8321034e028c4e7423f977a3354126421f843e016c05d81a10756291a10fc05b01760dc427983ab047e087c1e3842902461bac2b486df19860f3c0d389b0878f0dc411f8405043e13cc1d583cf17aa116425185150ee21b7c0d383c6880b13cc1d583770caa0bf47c581a7062e0b8c08d818d0ad21bac36f8cc3136209062548524847f0dc41d5823f165216fc5fc81230ad21aec61e423f86e213cc1d5840508aa090420740a386924a7c473810501460aec7ea823e88ab2bcc0918569079e2c22207c37109e60eac0d3840f024615a422a899113620ef42548635225225aa22ac4f308521bac36f8371024615a410d86bb1731103e5c2899d0d762f5422c8454880b0eac1bb85bf0caa0bf47c581df034e0c5c574897505c6042408d929e817702ec62180bb00b610140d08a3707a215bc895816716162f5c5cd8d9b0a5a1baa202c69f188a02ee27d869f00b6144c18381a70342164c89580bb0952024c106820f078a103a05dc4050176116461840bba25613c428a876f0ee2442c36f8be51b36255c05d84891422071413245938342069c1b989cd14aa164c61c84a901263f322c9c4590ad211540918bbb03be2fd22b4c4590d4d144e56084fb80b6069c02d85690ade0dcc27881a1225610fc1e8859d0b2613ec22c8513129e0a5c4c392bd132913ee2d4894d130e260c25184fa8b5325244ae804b250a4af22cec3070c22183c2f585c708f606f4312866a8b2705941b984f10cea16741098cc3068a1b74885872b0b2611642d48a091b362de22d4c27b1515164e66186df0ee214542c984a3172916762788a5d0b26116452f4593a50a12222b7c62d1b9628d418180570ca219aa2b4c05b0342016c1b985590abb1a7c34783cf0d7a291427885690aba116428a84cf0ee2048c36f899b19862bc22b4c3770caa0bf47c5831705c6046c2678459186515764d78b071cd22f4a2acc69f0d1e16fc35d86bd04822914278855908b22f4c5cb82972579090635d8dcb0482183c2f8856e8ab313c426785150236048c3b7899b2216122441d8b83019a19fa296c3730cea45ba292c6550a49139e17e8f8b0caa139a292c2fd0cdd0f3e1e784a90c2217ac8d2424d834e273a0afc1a71301017e02f815f1ebe09347ad450f8b1601f223bc97719862b62232c3510c5a28d46c4847306060c7c70a440b89462d4a202c4a318610f1e4ce8cc315e50a9e4f58cc3129502ee4f98cc312ad009e0138d5680bf424c839824b1ee1016e02d80bb00be1a8c3528c4f2402314a02fc05f070602ec02d805f24020f1c15391e50d462d7c5d189bb08de09c41e88b1080b7107402d432fa1fa0cba157c3410d5d085e157821687470ddc1d1424786de091a1d9c3a5183d0d0e19b834287370d9c34a42df880a14b2144c64905110b3e2ae83b2859b15a4292425985da0b32123c127048d034e1ff80d280ef15ec2f2405f9886016e26b805b08b202ec28686a30d4a017c03b920116b230f41538259070606ba12cd20117320bcc1b2819b07a226c458482710e8501de5aa8c3b18720d941cd84af059e2c145e88c9304e20bc464389ac80bf0f3c254840b017611dc02d807708ca12a41e786a30a1e0e9452b805f05be09645de80cd139e349c10d449784e211ba23bc4a9087e117c07182df9ae216a42c382de88cb0d941b48367140910de1b18592878f0d941b48b5e817702ec1e38c0924021aaa1e3c05b078e02ec22c8c0117fe480434f8c02878f12a421b80bb074a01de1e784a90c9a0f1c24b82df08ca01dc34e845181ba007221fc4a9086f0f3c205c41108161b941d4c5650c2104c6084929e817702ec09883838cae01a2098c1311fb50a9e6e58a350b56171c02b84bb037a37d213ec37306ea27e2098cc0500b611640718bfb0a0a0f3c254844f087e365a05dcc090176016c098850d08b22ffc0d7825989520f3c1c1405f946a16ac02f91cf233104c6604850508b22ffc07183cf0b5235c4227858709520ea205dc45f04fa016c1378315181211645ff82cf095210da02dc0bb02621a8c352805b16ea48045b8405b82621a8c05d8b690176016c257921b04b213cc5b283af094201a45a08979054e2cc212cd201140104c65a580bb80b6)) (q (ReplayFast.packedGroup 6 0x39410a801f00ce07847a585fd0c0202e493d874501163d5400d833308b60a2c29985da847f127c26b823f04cb0f3c34f843b177508662638c6a82ef0d346f840279b3a009a0aec4f3054d009e01383830c12009e10c817703420e84013815d0b5609344cf8c1704ca1eec5e08e3501c615a2132c6df19862bd20aec027043205dc0d083a1133e127c26b87310dba1b8436c82650c1e0a4c5c88bcb02120572149c5e30f6e38d45e04265953202ae17f860f0c2217ac2e381070cd618941d38722804f016c10c817703420e8422b8c1d13422bdc66186dd0f6e02ac51a85ab049a171c2dd84b917860dbc07186d10bc617c40de86930c6a009a055c05b043205dc0d089a115ee330c36f877108ae02ac22c8bfd01c62a6c049860f0c2203cc2fc92730c32083c17f86c88157135c28680ab0a2905de10c81771fb509363168a3505f2171c2dd821f820e19aa0bbc05b24e205dc10f850d225608cc62c8a4709ae093210fc05b0a1a44ac119821f04ca254c26b840b0dba1c9450682471435099616986eb0dda1b7c394826519862624123899884cb25bc1ba84d7253a2b92119d12b01b618b4181826508ca477433884ad080e4a1a10fca3f162626f48958cc30dba442c1ca8be082ef016c1b9927109ae087c119834b01b60c0c23981df063e0a4c4fb8a5912b628142d980a9042636fc30f81768527135c2f986eb0dbe1ebc1498cc313a2326c308861f0bd6385482685e085272ca44ba834902f2183c30881050bd616b470a8d5b0bc108ce52384d70466093612686eb0dbe10144e2424d8e3617ca119c49f09ae3e2c1bb8335063209344e28125080a1b74371910b0e1e2b8c186837108aa08cc9058b74846702a42d98dbf052608ca22ac71b16710a4e08482930b2909364ba8ae908761c6c56f421f98da293c58f89cb02ce02a410f86dd22161c6c1ca8b6d17e20dc410981df049a2ed21b9c69f24e2135c336837301b60c0c23981df063e0d8422a89f512b21acc054860f0c22084c2d785ad02ef0d141a592a5057606fc08281770dc61c3c119445585a62f9c37786391c12183a1b9c4d70d3e11541b986110bd6392a22ac6630dba11544ac898f133618e41de437389ae1a7c17e868d12b2157436e860f0e361edc33585e30d6618d41b986928d1b0dd416986ef0f7e3614307466d963a29344e48cc306ea1b7488587b71cae0e5408d8bef05fa3e2c1bb831705c618d433686928d0f0f0c786421987a2086433fc1a10741194609382d084330f44304821900b6143432881af18ca29142df82d30dde1efc5f3867d9c6a19b62f1860e8cc7442c39282d31442091c50946598dde1efc71a4651a4e2135c60d89c918da29342df837517de10a437586ef0dbe1efc3078cd50bc62ecc34983030c6a185e2d6866a8433016c10c8609834e0e8210cc71b0d3e316428681af093e1a7c93885bf0c12256c51181270c1e18442f885cb0432044450a83030b5a0a1466889e882230bbc08846098b7e04942f986eb0dbe1ebc4e2834d09ae1c5c2398303063e0c841b080a28be710a48ea8ae28bcb0e347ed409f813e087468a878c8b874acc63045b58b6a26f225fc3530cf218b451a914f0b8612fa2d4c11b01c61e320aec12702b9167624f8f508b272fdc6838a568ad3178c368455d8b7e077c20544f18d46311a02dc05b09e2310a289c95119aa282a05dccd51735016e05d84f100b644f428940bb834202ea2acc55915fe1a9459445598d461a7c57e415d85de0572292cb270d462bea16dc2110d4a27420f6c5f303d90aae0f5919f05c2046c15582da8177016c34d80bb09e2144e60984fb8d46318a278c71b00b5139e0728e3e89470bfc0f580930419122603485f30c1d11de51586a314ad10fe33186a30d4a2962108c9a50d3e269a0afccc3163102ee0d3805b06f202ec1d5815f042210fc12789e4887f196452c421193820de423982112256093c5d4840f89e6086c36e910b08522a42108c379075631d427984731776086c36e910b0852395c2738bf482bf016c1bc80bb081e057c4ac824f1291057e207805b06f211cc1d580bb02be44ac12789e909ae016c30b840b0dba275c33a805b02ca0d0410889d882bf05941bc84730756296450986750682086c36e815f144208461b7827b0e560844905440f80b60eac05d840f138a13cc1bc84730756135c21f86172256093c20286dd221610a454a443f89e60de423983ab177e086c36e910b08522fe432a82fd1f160c5c17081eb15ad103e02d83790176103c4e1912b049e0dd426b895d024615a421f89aa881f016c1bc847308ee185c895824f081e2df46cd86eb0dbe330c572440f84361b74885883b019a103a23bc37509ae157426b83750ab1115666a8cc315cd103e2fc8e3e8817335466189ec81770eac954805b0d3e036c1d584d70816256c4c884f3017625d40af899d0852048c1b683bd0dd615a431a87af1362326c254910c88171a7c1d58a4701b60eac26b84f30176101436e910b02be10a45f4440599aa330c57442a782460db4098415f86f23e2c18c920a81770de410a920a80b7016c1d580bb16b602ec5b280bb16d2016c0af856f017610fc1e881a12256069c20584f109ae0a9c28a845913f62cf414b92bd16590a9e3b7877122161b7c23b8d9b054d057e05d815f07c32dcc1e7c69f16e1) (ReplayFast.packedGroup 6 0x3c430780fb25822a7207dc06905e6050c960830880230a9407d8333002204520a1c14302de278a0a1c20f0286081a0b7c167153a0e445398247151d050e0fc860e815744ac055413389d217342e9816f0d0902ae62d871b026602ac54e4133815629941be80ab07020e4462d8143174e0e4c0998372872717343084373818609941b941338e6e1b7c099439184e229ca1c1c37d035d0e061798a8086fb0e0c62d40ab8156316a19cc0e31e090cc6540827b151d04ae1ba812b0c721ef471a429d870a03840b585090e9e105414e822e8447330c6204133956a330c4b2412f86c60ce41c8873702ca088a073c0e1172614243a7841508a604cc09791d7016645ec073914b076e0cc2111c10904f6088a1b9c36916dd0c660db866a853b134c24591d6845f14240b5841501c63c142698637222508b627c8f4c84471c7c36f817902ea0a6414e84b1045a088c117430da3162dfa10ec735096645c2026c35d09da42b4026401180220872130c6591a0d093e2e58610837331ec0dc8610849b46e430841b58bde06d2123cdd102430d94176827b0242099210ad0bd21d60fdc77341c3894e19342c7411182be02ec01381a70221057e6ce808a8177009c05d8c42822311b460440bb817628cc04540bb9fb602ec045802706fa093c55940bb8342022c1be847300b6009c0458111093e470c0af8127017602e46f48b9e81730bbc05c415f80b6009c04581112386057c5bd8997143210ec5ed8d1f167d057e6b1808a817302e466a411186fa312c4da8a3909e631242398111173a45ac21e81090bee046c94f837116b905762af81c28223312c5ec89b5147205745ce40fd9bd2022a05dcde9136d022e04580271885022e0458027188d022e04580fd1af2022c0cd80fd0d46009c05d811122563012088ca3705a62e6c3768729048e2f5a05dc6a30116009c02d80ba81fb1a8c0458027034e1aaa05dc1a7180d022e045802709e1022e045802703423012045d1e5004e016c28680bb0116289451e82330d3e28ea045c0bb004e016c286808b04663012045c0bb0116009c35581df188e0b4c34f86ef17ba1efc33e40bb8116009c05d8a25147a144c505869f0dba28ec392912b048e286205dc0271366009c04580fd093e016c93880bb181a2e8c8958109257a2f7a05dc2d30dd61b7c05d40fd8d5603f44dd869f137103f6092849f01fa314c5d1821b021210ec08886dd0b2a2d7c5ef910b05d633646ec8abb019a0c6453e40fd86ea1a7c94e8ba08117016c61f802782be009c04584fb042a02be83c8c930ac6189428380fd064602ba10ac02701160a4a0afc027011613ec352815f0712296c31a824d04c20a4c25f85ab042a127c27786dd0eba16a4071868708f10a4e3528c6084c3296c31a84d71b4209844e08da114b618d41c484d7227a112c2d4843705260b445d4429397022d1424b8aee84c327345dd8bf506c61942126c05b011631520afc5e5004d022e6ce808a81870bcc19b839081170a4c0cd829304c2009c35184d700b60dcc277849f061a1c6c04585ab0c5a28d412685c72512057c4ba8981133a0ce413880e305e2030c230839082bf057c36e875d01c6030e25c86d11e1a06f41e18d570c6a11e40938be88117030c4e280e3080a1b8436f86d90e6e0e4c045811b024e3c141b0838108de2bcc1388b4887272ba41328b3886e71a8c4e5871b16da0ed41e88b1f046209c42d78c87146a030a149c26107060a4a061c2f3018602ac543429380b649c413080270d46135c18683730526498c4ad89f707261c6c502439386ca08c413885af08de28d450a429389ae1bac36f829302be1c6c4c04293a2161cd437586df072609340af899d052625d21c9d10b0e6a1bac36f840512ea2644179826486e7272c5278b1f19861b74885842917e209340558acc861b0f44130429385e20992130cd9d04c1099619c83650725098638e8026847f0c148ec408b85e610d2013c08b004e304a045c1a1003f009c045801f004e143413081af14860c34279829306e608fc1324215842a2702186c05b05260c321b9c3511c3a35f48b584b70c5649248a2430d89e6271c58d8cc30dba442c2148d6317d90a4e1be844a84c3009c00f8fdb00b6290c130837d08e613bc2838d63257e18d45f283bd17510a2e1be847284cb10a457183710aad09861be8a4b04c2099463489c719162c6a132c6dd221607866b181e084c3292c2df847303c2469c2b541e189e610a45f6401f804e007c045c1a71825007e02d8027003e022c0f08c6314860b4c11fc6eb13821b7c10accc3162d078693881d114962c6c1a889c719861b74885842901472fb47888ac88117009c52180271826016c00f8c55011649c40518c628173042413040a38b7e270416986ef0f7e1bb435b8375024a135c94e8be5175218e471a85ab08f2178c1e191988117127c62a401f8a1a0ecc0d3865d00b60864938801f0116019c05185931cca2c9a045c65d0a1a0ecc0ef808a81471a7c1698e651649022e092849f09ae022c22c86c700ce028c2518030814709945de843b16e5022e26b8515099e1dc41ba86df080a273a00fc65d00b6086428683b324e216fc00f80670a1a0ecc239836115c61bac3d786df06420c7c181834d024a135c0518c60803f197428683b3003e08fc033c9cf0d3e273200fc34d06f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c2968bc884ab19cc34f8b5122de2f2a0f9c1ab034e0b6a0d5c24302bd029e89e81a704aa06ac05383188357022c0d381ab07a607cc34f8221172107ce1108b8e8357099c5c640a7851a095404580bf093e066c0d384ef08d60d741e985d9192641e40d584770a4a187c31585c1020a029c19f864b257a47345e3837f020e07cc17282e905d609e436d859c84ab022c05f819b034e088415182f304aa0c6638d83a485471a9435182a30a550956045849f09de0f4c0d58477020a095205ec0bd16a20dac5e54163893a058a189c367062508b6279822c80570a34015401f851a007a013c41d004d0576283844c807b00f40ae41d383a60012189c37506e22d42186d017065e444a124c24912f90a762c58dba8443088414e815e860317e427342db8e3a0e8214ec2211b160a340158d1f0e3a0a3401580db1a3e362c1d0422184420a34015810d227a0e92086c1a7051a00ac08680db1fb50436146802b053a0434045429d851a00ac6b581a10c06099a108c2db0d460842145c3e721c104461a284db02f1042e8f581e881cf039c14e404d8a6614bc32f402b809a077c026822102220c0c1a5801f0516042c0d38473063e00ac18085ad0c1d0c061a58300805711ac286802a86033854308402b8056189c47182bb0cd612b4913809320a50b5634f8a928563288c34f8a2085170a2c11086c4854b2fd434f8bf684cb0b54758410b869611cc1908f76809b099400f804d00fe042c28681af054a1a8c352815f093e125408283b105e2057c6c58c650aaa2f9a152c6a502be362c522410b8a1a06bc5138125093e0dc457186ed0db2057c24a810502b6020c2ce82eb0216362c1d08a99054a1bf410742a5860a18442de85c906310a4e049820e84cb088c03f847081fb293434f8a4e803f0a4c132801f01fa0a2c62b869f18b10a662a589c88527007c1328221069631a434f8c6b060637c2132c01f00b608bc1d5805b064e1b12117cdcb0057184432b802a803f0994013807f045e0994149801f05321a94625429989421a8c626401f803e301a149c05b04cb08bc132832705261a94351824318d90a4e1938c1b0a22090e2fa877911ba19141214265845e362c13286a50d46480463242659b1648041d042438056181a11fc4d909b62562117c22f18321a941108c68845f016c19382238526304a103ca2b0d4a29520e4c4d90a8d031e26d89c0809b07240268207166e1a7c0634207840e072402692211669081e026838d039201fc00f8b2e81fb488407e404d83922cac35186a5166a2ce459b804d02bd07260e48207044237a4358420784420a2c1f041c980fe07240458327047e1c320e4c2070a1a2d2c35281af0942280c5a58555168e0bc409184f302be0d540e484910a9d081e5a682210485072624e82650c9a0ebc0e485e900a219a2063cb351bd22ce203fc1a100fe031c5c6820703360a9405d4207834201fc0638b8d034201fc063808b07261ab20ebcbbd0d3e2eea0ddd221011506de10385d122b905ae543869f1509028625481d680ff01fc111409f8c5e0c8a03fc19b0176142c07192670bfe0e2419c8415089e106403f809f0376495a04fcdcb00a2028203fcd6307120ce40cd80bb0a16038c93385ff082a113c22f925703420a6c03f8419146619e40b5863b045e34540a0809f097245e426584c50a860c140498d5b04160c8c0db82b10c39099e1d284e904cd088e06382230cfd091e1bd8472818f031c14c86a5048e009c5d042998532031c180804d17510c0614c80c70d4a2eec152c50b01c638a2151c3d3177d0a6604580c70d461a945de8393177d099e2d583a484cb127c5b0423f8d461a945ba40a18a0a038c8eb83d505460282063c23f04ca0d5c71682468143030407180c7014109965198292849309c44b8423f84460e341d281110a1a038c2848df923ae16b411f86710582076433583c50dfe08320e5c30503963802123c0bb091a022a121c6a516e108ce35186a5177d088e193808a844318b42d58c9309d202ea0c4c167024612f40c4824b04921c9a0f6cda10765076617f8611034a19aa0ccc59f08d106161b38266825f058c097416f862e3f420b1c1630d5208520b1c3ef07f60ff476841439dce46ec1f48ed8825f3b3c772411580fe04f207dc1471f7d03862b1920f0bc102ae2c3802280af0394136826a802300441e88c5a8023316c00883571aea2c540088c5b00ae15bc119405798820e0c62d80110b5612dc51a85af06ae35e40558c1104622d8c55f80e1070a0c140f6819906020a1402b40ab802235e44df40698bf20762026c4e90b9a1a143128d75062a174c12181b71bc2008a008cb1518b6004491081a100d2013407d80ab1316283c5dc8163044502ae62d8011034201a402680fb24420d4462f80ab022a088c36e910b1b3627fc7a589e2822b0d444bd8f4b12c903ee1a89021157d02ae13d833f06de19d489c82130a5a0c4c37586b91b36088c4aa406981562f8a026c1a700232c545d38c1118b602ac00882f3067e44cc5f1836304f601340b2812f04e22d8c2d0813304461b74370872105320884395867518bd01364df8011962a316c244819b18b601a4055801117162dfc5998a0f05e20994091873522160c3472b83af1771004662d806920f216ec649804d06ba13b40b480ab0cee193c1c58011030a) (ReplayFast.packedGroup 6 0xbea05ec3151e0502ee00a8c5e815f01d41eb4035806a154c06940a7802a2a7203fc01500fd028e00a8b20814304bc0b180a1042a0fcc86240a187fe10e2045c01513c501fe5288a5280fb192429f406789fa134a02dc6a114ad00c629e82e480570bfc10f401f85da007a013c0710279007e19b8e4e801703bc0054015803e009c015807d00620c1c02d822100ce075c1a885d909d21a2c050802b003e00c402d807d0442009c03381d7002a176403f4067803e00c4110802b00b60c1c03383510bb213a4345808b0143083c3d286192295022e015801f0062016c03380150bb2088403fc3510d160c1c0db85910b160e1a033c01f0062069c0d0830700fa00ac013865d00ce13cc10d86dd22160e54152865506ee3c44155831707c20b8c1b88d8c806301f40188221150500c600f803106a23e2c0d081a700fa259c20789e4806301f4013803080fb00ac013801f00b64884110808b003e0884015805b034e01f42f586110b920c1c7c881b70c1e044c148866b0c3e07c4231867b0cde16bc00185e303ba02840d09221004e01fc1bb8f8b03d616dc19a811b0906121c3a391d7019a03bc15481bf0146086c08486dd0dc2094c38887210c0a0a7c188830b04b9028e8e0832309e6062c37587af20aa270a03fc01f0056016c03e82211f2201fc190407d803e00ac02d9221004e088403e808b975a1a7c5d5407d803e00ac02d807d003e00ac02d81a7004e488416d821b0dba442c0d086c1072a0b5203ec3770caa0bf47c5831705c20b8c38d841500fa1ad414e402b804e007c01580a704320d441108bb10116069c27489c70d12086c30f86e10e420abc05140a7804e007c0dd801f004e00ac04581a7053207241108f910186086c1a080bd0dba1b9c88587b5015e49c407e842901760bf40538611036e12940f58b6a814f00ac01380a681872ed434f8bb2817b009c015801f0116069c14c821b0dba442c057927101fa10a41b8818d023602ec1bb82fd1f160c5c15882e281772fc434f8bee815f068400f40a7959a1a7c56540278356007c1d5802b04422ec4015801f075606ac0d389c704361b7488581a103c2292a00fc0a7003e13ec01380af0536016a013c02b003e0744057802705363122057c01f0445029e609801f803e029c09980ba814f007c053802b015e016c03fc0e50a6d007e05380c700b601fc35186a5003e0e4c5ba401f814e00ac00f80c700b602f41c98232817b02f403f80c700b63e44053839306ca15640738210817b01fc1b280a70056007c063805b1f221a8c352850d02d20f4c15184eb0ab209c406187352216066c21f84f3072a063c5fc80cd0a0208140ec91d880ff02f4063807f0a1a0c3c0d740bd80fe00ac00f80c700b605a41e980bf09d602f40ec84150a020b348a540bd814e031c02d83d30a1a0b0203fcb4b0056007c063805b1f22043403f80bd140e26145bb8ae1072a099c8d38110817b043405380bd018e016c7c8815e80ff043405380bd018e016c7c8807f02bf0e4c213855904220d0c13d821302ca086c36e872b0cea19cc613410d814e02f4015801f018e016c7c883d30466109c2ac819b087e059c1ca82550dd5039e26d8496818f00ac05d80a7072602ba05dc0a7011502be28884fe814f193c900802b004e029c35280ae814f009c05340af8486312a053c243180d00ae01580bb06f211cc0868ba9014e043405d80af1382081c89586c48177029c08680af01760884063821b0dba442c1d2808b09d219dc01581ed24c6039c23b40c78a562e3205dc9cf0d46268a057d13d005700ac0868ba902be02bc1a8810d014e031c05d8f110342259c521843b16c902ee08680a7040e2702057c0af005604340eb810d014e02bc03384db07c2057c21d81a10cb902be6b180af005604345d440af821a029c05d8b45015e25e205dc0a7017611ac0f9813f02be0434053824920422f94057827b06d60cd44e6895705de049c3398189230902be26d80ae8493259c26d843b13c907ce0d0815f8056057c08680a703da1a8c0f984db0176022c5b9852b0bb20d9424b8524847f09c40c240bb853602ea103c4db17ca02be24f80ae83e700ac4be89cf131a0d9419b80bb05e6176412480c3030a1cd44ab87251b42296c5f286350e6507b60868c1282d70c5c93e415f821a029c286815f09b600ac24f81ed16e22eec057843b02d62fd20f6c49f09b614343528b4d171a02bc21d8bc702d707b4103415f93461a944e6410d82be0434053815f02d6488405d416b814e05ac7c880ba82d71c6c0af80a708d6143418c823f06ee0bf405d816b03b2184430787230ac60e9c2db88e3005212b40ed829282d70c640f980a70d820b6c26d816b253a10ec919432392b61a7c4ac42b1834a184211fc31903e6057c0538321093e08fc26482db02d602bc21d8a6a847f127c11f82b1129202bc50a869f14250c8618386110c1e06dc2c582e8863306840af42d585aa2a52174ce01036e41340ed800f22850b6e4b5869f12d1099e1338b8682bf0b6c1c9815e846708cc35642db83e60b6a146c5f900d2039493042678212267a0f9c24302bf029c05d40af824e02e2053c1a702be07cc1ae80a709de00ac057808b03360e6424f8477020a0c4c092854d18260bcc15140af815e07ca0afc1f307a6057a0f9c1f3034e088a12ac255184e)) (q (ReplayFast.packedGroup 6 0x204050821703b608d436180b7021d0086000856d00aa1c4c746800703d60374222802101c64974245863681c715b4061849901e500862b680550e263a3400380c303d60374131825f0932020400081f901e603fc09d8333004208d40c140dd8806182c0aa8132818703940e38033000215b402a87131d1a47740618107078a100c2c88081088e110c06e80e3003a119c0a780230f4a169c1d182b50443146c0d741c7a3ba041c076923e820f138c2178449038d030e8ee800100aa1c4c08381010892030c033842f038f182c099410780aa020422840a1820e02820aad1bf2505053e23384490ab504de3058cbf0265041e134815481870404221408d8442033a044c08d0112007204ac01300360252050c1550986052c0a78e9a809702842098174806b0b54008835b09fa00d402581c7011a146c29e820e809700447e78ac0806b004427e82d50a3600d42558010806b004427e82d50a360b541ad8011009604dc89b85d50d1205d4949822309fa06a47e78677018620e432d88dd0cc214f42b8811304da134c01a84410b2209ac5d482cd020e017c7e086f11f85041e14481071e7e3c046808f96820f041c1f882ef1f6201dc7d942899f3a0fc47cd4035859a00d2136c30d04da405a09bc01101de088c27e81a91f9e196c22e84ab02260b3409b4269829205440a68ea2846f443c00b41079f420fc47cf404b85aa0d6c89b8107046e088c078801106b60b5434484fd0a3606a432d86670956083c0258137826e05d2083c1070021088e2ec82230baa0f02111c35b0022176493583968437003c00982c4840f15948c7414384d2050c78582271e4d050e1128229209102e605c8143223e0b420fcc1a305b5075617c9034814f029c350813c826b104409a817483930ea493a40cf881a033c0ba418184f60d9c1798337053105d60ba8bfb035a081a0bac175030230c41038535179a007c0d491192402081c1788c2d030a068c518417582ea30d40e48b53186209c41cf8b02839344f40c0cc3502eb30c400f86a1186505be25c92ac82b70ee48dc828a826f0a7c09b8fa907fe3eb209bc3f907e63ef2083c65b256d039e06f89d9024e278206fc12502462a3200fc01f0c1d00d601a80e6806305bc018407185420042017c1a30021007e00f8010802b00540e4402b827e00a403882ff0129007e27292830956127412b8fcf0cb6139417b82f519263d4c34481130b8e16ec19a801f03aa00bc01589ab052e068c06f8c29023604fc26f810702f219ac37082eb1c41037e255849d034630a426f81790dc21b644ee8f811f0e3de4396815a805f45ec03a927301bd00ae00f84ab05ee0bd47a991b904ae033c0d18119003e12ac17b82f51ea646e406781a30cb63f3c2e38c93022600bc12b802b026e00d40a485b5024a0a340de89d301de086c8898289061104de02580e6803f17e400f4035806a3edc1ed8fac806b0f9417d402b85460c2a00fc2f71ea6171c2dd802b09560bd48dc865b1926044c12b8fcf003e04dc0678297030200d4555858b228649cc0794035819e08240db915d0cca05040ba8f831efe3e1c01a8f7a8303068c36a41759d3e3a5c74c876d1d4d04de647917b0412003c8ae401f85ee3d4c2e385bb00561394344833505ea16bc32d8c93005e127412b8fcf0bc6020c0fc81b705d6060400f8bc113322f5c57682311681007e00f8b8713122e6c57282311661007e13d8137003e305c80d8c0e826f09ec4e2901b1379007e08481610dae1b6436f871f0e7205d409b82231056007a185d0051fe60f7c7fe42fb87e23e9a17bc6250c5606f2157cf5300210a6e7469034851718ac7a9418f867a0d1c0c74143a0660aba09ac1350516050c14d8eda85470a8c1f883e51fe10bb60d682db8e3604ca16ac4e50021086e83e907b04363d72033c4e3082a019a166cba902122702147c359051d0ae620f8faa81771a8405d42ab81761a84154c01103d9043633a86730219028e051818e81d70bdc0754295894e0a52142c353050a189c15c429b85160f94777428b826a050c1fd83e31db9050e1ff83fd051504d60a191bb08020fac86c4119805247e2067c29b026a046406742a5890a100c38442a3a00a3ffc1ed8ff4853f3a7475083f11d490a7624091ac80b7016c52a429b826a0a6c1f983db1db90a6e76883e72165095e25382568533062410e4259a372173a10ec123003e087412c40e18b5a0382132c52f0bb905662718f5882ab0554132815902ae3a5a0aacea91fd605547be425d964e0f1c628425592e23ce44db4253824a049c50f424992c23512119c32b00020ada111c27b02123f62110c4490c1d01de348857b044218f429485210f3601da110c57b0f3e1d9c3c7878100ee147c2cb4015802a44ca10fc0150661004600a8010843700542be4219802a2faa10ac01516fd084e00a8bc4842300545f94207802a30ba102c015148107ce00a8be283e3005460841ed802a31720f0c0151491076600a8c6683af005450e41d1802a283a0e4c015174d06ee00a8bae835700545c5419b802a2ee20c7c01515f1063600a8ac6831700545404165802a2a3a0b1c015159d057e00a89be827b00545684133802a316a097c0151841044600a8a52821b005463940fd802a2dba073cfa91f7a0f7c7da40d38da6014c30640c78dde13e470240c389ca) (ReplayFast.packedGroup 6 0x6400780f30562032a053c31702d6143c17040a380fe005405183771f160bf432a831702d60b8409c903681471844053829101460c0c30b40a78c22168c00880a302ee0c0c23985e10382159c37b40a3834e057c1548015013700bc0458165027a08140c5407f802a0c04176906100470aa40538015802a36741554015813601fc00a830501360aa430881a7039a0d2c06d847302be413430785eb063e178c2d6866b057611ec0828dcf0dbe1eec375802f0432044472b81d71c6a078200ac09b055218442d780a3060e069c0af834909c2367400a866b0c3e1a0c3d687b322161ae473f80c8802b36740d3815f0bd6183c18382a90c22161c05e80230ace158c10782710106127400a8dcf0dba1b8488586d902c2032417781f2819300bc0cd82151b36074205ec64704f600bc10c86351b3a0aa40d3815f09c2183c2f18307022e166c1b08da3037e0684116813104f2085413081ba8147026c03fcd9d00fd026e05180bd03e20bfc30885bf036e183c04d83a7052619ac3388655095902f605182ff0c2200bc008853303e20ddc2df82170b6e07b4014915d0179028e13f80c9014600bc1a581ae81930a0417f860f037a16b46fe40a3834e07c203fc1d5005e048403f81af019204ca03fc1f105b604cc090810d0552063c017801100fe1a84051812f01fa08fc0ec410d82ce0aa4008810d005e01fc350822f0301059e10982a882430aa410981f1050a0aa4008810d005e04cc03f86a101461c6c308816701fa04843078657161a06ac0e581bc850b07c415481330e36195c142828904260aa4008810d0d4206060d5818101f90a26017801100fd0a1618285d684ff0be432486270cd5084620f84231e4104be09782f1042109ee183860f0c2217e42f882e884f3066c1de821084eb0014071809f208109c61838670840b13e415341ed895a09d20d0c1d70c42074205dc0bb013e070c84740bba102038c842402f826606840f8802f1b3a02ea017c02f03d906ae0cd86a10355027604e82048427084c350821084df092c94b420184020f220bdd0cb02f643c2115c22b04de438c08390f084df061c09b90da8457432c85a814f217d08a6212822900764ae20f5c58303d503ee07d822a84db039487c426b94c23522134cf971e7e3c041e58fc884c73a940a78e9e84bf098c12f8189030e3b22131d09d1d8a05d4854425f9d8203948504259a00a06247fa424d830e05d47754247a1e206247794241830e05d4774423588060eea119c9c302122eaa115d0ed21b64a2c8034223849a0b32110d1df05b215ca10ed0a9213a04dc85142179f160c7418d83170b7e007c1bb82410caa140430882e305c2390c337866b0c1e17ac1d38d9108fe17848eb874701de0232102ca8905de29ea0fecf6f03863d8a0fdcf1b1e56070c7944055841a083c647805483f31bfc64782e483d7005c1659250838b19ac02689328103020460c4177869a11cc0d682a9034e0c0c18f836102ee091c2df80db0c22183c2f185ad057619ac082863504ee08640af8dcf0dba442c3db81110d26395c27a81e083730f5c06741b584ee19ba055c60f095617b430885a3015619ba093ca43040a049c52381b913e207e40da41b9840a06b40f58a26836b06b45134127840a06a40d68a2713be254c10281fb13e23f3c52284e10b7227f41b281b9036a0c1450d8a0d004228fc09380b8836b08140dc8a1b05e23f3c52284e10b720714506827b1ce606d40df8e00838b08140e281b50c220a140cb41eb83f607ac52341fb840a16e44fe81a912a6007c52284b5048628da0f5c01f03d507e610281eb1f9e290a0f5c6a11489076e2c4925682230764088917f01f9075600882c08157185405541c7829e04dc860417587f205d20e1c3f502e906261f98174830f0fc40ba418587fa05d20c1c3ed02e905c61f4817482ab0f9c0ba414f87ca05d209dc3e302e904de1ef8174821f0f740ba410787b605d207fc40102e903961ff817481c70fec0ba40dd8502075205fd1f704b102f61838292816f0c7411940b38cb6004204ec2f305e229e2040c62318d1001e5258021138e2fb40038c188043020428184a704fe020422f826f10f2129c29a80210a06193408980dd0a36163c27191e30166480404e926b02ea417462182cd016e03c405e8025241a2c5c0e985c307de3eba05bc0bf016e0ae47e240dd852a0202061c583011d02fe7dd8fa907ee3a8205bc3fd07de3a72059c0810c9a129c334822b08be14d401083ab0b1e478c184926b0143024c209409f87de05d204ec081094e19343344081a40204ca010d201004204ca02ace8d019d008632684a710f2372c04f8668800f2b0489e833b02e204cc17882c3030e00840c28c5516ca1a6443c81c3000e08742fd91e322f22ea402882b280430cec0b8813305e2048c1b682c3030e2d94003803518c219cc0c08189175209e41828353038a0adc0828697253e13dc0e18c54800f001c1388b16800f04cc19d82f106da061458b8c55190e129c6598c42800301542b683c1000201543898e8d018615b42c8849901e6001c1e28403010202fc06080b3086610c43d28137013a0e8c01084c1020207ec1104021888a4972003c56d00aa030c00383c1093210cc07940078ada030c24c80f3004200042b680550e263a3400381fd01ba098c12f84030932))) (q (q (ReplayFast.packedGroup 6 0x41c0d54065809240e2030c06121f643d4056810901e2184479b8423247e310a030c49d0039016e0d7908e808b060c0a78ea08083050c0e980a9020e053c0aa8e93025a3c7a012c0730b610076012801d006b012409680f102c1009600e802501e600d409c4025826a112409580cb003a126c9088071004900d608291f6804b0084030401d803a012c0128035013e038c0778f66806b0094025801d01de07f2012c04b003a07d4025801d01de3dcc0c38f64803b009400e804b0082063412580f102b201140d180b5006a4312022c041003a0634025810f00ea032c0708fcb03360e3c6094041804a007402581dd019a03c4048401d803a012a01cc61303d5007600e8041021e02ec01c807502ae052c0c78fcb000a016c0e180450c7e401202dc025217a46840788701032a07ea022c041021e01d400e803902ae063c7e58005004a02ec1258065038643d42c180f103ca07ec38091550bcd00760208025008a043c05d807500b618fc07c801d012e021c0e180c321e9021e022810f00ea03e400e8097004a42f42bc808e80b7010408780750176009402d8ff3217a05448d0818f0e0203c47e5915503f647bc002405b8082043c03a80250176092c0e1900502a2063c0788fcb03f6001404c803b0252179a020c041008a038c04f802500ca02ec12580a3013603c478f809901aa45e409386cf1fea1c1c554404181c6027c012810f0176016c31f90d101e2160c6808f1e804b00940208087013e038c8354087a0ce070c838404180960104071809f010e043c7d6805b0b22055c10090a0810f01142bf90a102a23fd404d91788083012c04d8041007215fc0c78151008a021c0e191792009021e02291791fe5010608781570296063c0f38ff30386401201ccfa903863ef2012c10f004a41bc02581ff191e43ac01c9003091e43bc2ba80f1000a423487590bb0ac202940fd4039800a42ec2b080410362018c078808703f6460c04c86f30df618cc94a817e804b00940c3804b20ea06340ff9059006a03c479740358ac2089401c4025821e41a40258c8f210603840ff903f218a03d41e280f1002a3c7462180b5004a094401a90c9095e14c207ad083218a07fc81f8245016a03d2068c0d1023a047c08540d1836618cc31887070d9607a409180d081c3012c08780f101de01d40e6811102ca1844307917b0bf203843ce8fcb033e09d405d81a103f606d40e185e71ede41c43798065013209ba0dad0bd20ce3d8c12580b48343027c0718f6720d63c7c0328099049608940e380d4833f02440ac81a3031a08940cf81a3030e15840d0418d831a061c84141a383464162070c671036a03820cfc19f2189073602580f10029072e84b8f35219a3dd483b822921fd025604a86be838f078c13941c585fe050203dc07b055a110a0dfcfad01ca3a720d6c1ad037e061c08390e4837f42dc0a790ce837b4204842814f20fd069e0d38fbc8377053c7fa41b99d5e3aac0c38eb2836f3bd41268ed4835f421c09b9080835b43cc0e390dc8357437c87a8137218506a6836813720cd069e7da81371f51068e0c3903e833f067c83441a1a18a41647b98039884200e20cfc1870af234047b2409183f643ac8468f6d012241ba0accf1d030e3cba01ac07501de03f41eb8159006a177c2a081ce82b3176c1df85a4821f043c0ac417181de057a09dc0a30231043e08780e302e1043e087813b013e42ca087c10f2179063e0c7909c8337427c0c390aa831f42a40e190a6821f043c86c417182b205c40e190ae80030834000820e831b02ec84a415982b242ec858814f218905660ac90d7026e43aa0acc107030e4382008c159002102ae0558010831718a40084181843600420b7c16f002105de8d5801082d7163c008406780ce00420adc15b0021059e12b801082cb117400840d381a600420b1c5ed00210586306801082bf40a4008413d8a46004209cd283002104ce65f8010825f3e24008412b99660042090ccaf0021046e80c8010822f129c008411189fa0042086c19f0021042628c8010820b138c00840fd80ba00d411c40db8a2e0042065c1ad002102f600884e3017a40a424c80f118ed02f605e807b01de032c064c0c901b63bb40c38ef681b705d40c490f48197004420a84e30196036c0828e7b21ea39f40c280fd21f50416008841509c603fc0728e5d21de397c07ec48124dd036e00880cb1dda3bdc0718ef1094e49ba065c011082a138c00980cb1dda3bdc65d8cbd01c6019c14e8ef08197004420a84e3019639ec87a8e7d00ce061414e90fa8197004420a84e301fe039472e90ef1cbe0a7403340c9a1a23b5c07290c2817b02f487390df01ca03bc77140bd817a03bc05340bda1ea05540778ef6814f053c0c18eec8147068c008409b83520042045c4ab002101fe7fa90d108ea42ca03ccff31ffa04dc802405b9f5a3fd40a590c4805f016c5154023802212ac0dc4019875a004200ad14d002304cc0088d9d004500466f4860f002a178c051801100320bac181802f0116059409e821f0256063200cc0a3002200640bb834b08e60c7c00a85ad038900660d3815f002a004404d82a88023028c03f801506ee0bf40ef81a702be006450b811b002a00bc00880790212022c09e8375045a4a7c0b14079802a062a00cc3771f160bf40538653034e16fc81b81f700f2) (ReplayFast.packedGroup 6 0x17c4ed8714805f02a405a402780260a3c0cc87628023002410380cb0146022c00a8117005601e402f8d63011100260048035002a004400486670116045c0d6822b01461a040158a5518d2049403c40098022033c00480e30241002604580cf1d1a00248fb809b017e2c5c12a80411885004600a808b022e004403a80af004603c47e588dd047a2c5c62181d30196028c040802b18c200bc2d98087201900460458117191e0124013808b00120054333801101ca0152008c08b0012005433380111886107c02690ce8093022c00480150cce012402a8057009a43ca02bc175009a430202ac1b7009b1a0463040498116045c64780279d1a082456040158116045c026801500aa034405d80cf191e097c0a4814d023e026c05192270e1201da011c07522f603bc099401581e2013400a8109004e026c01140278116045c0138c8f00920b9402b805b014602261298bed0246292a02bc0a300ad008e024805b004e0134045811705ce1634011825f244e05340a4811e80af015c024805b0116045c013804d01120b9c2c6825f07ae05340a4801b0c36044404d860f244e11042494089991e024403bc05501bd017e017808080af012402d808b022e009c026805f22f601d402b405f8116012402d804d0206015e12f80c3029a3292024c0270116045c0ed810900920c9492f8191017901260458027022236443c3811703b6051422184d308360124307808b004e045c0ed8d912516323c297805700be2d92024c09f0116009c070811703b64a2c647804d0112183c07e8077188603e40788269030e02c402440778116009c070811703b6183c94580fd188618fc6888571191e013404d80f101460b3406c813f01662c5c1618077042202b203bcc4300ee05ec0e5869104b901de0c3807718c216cc869409f8116038408b805480b7013404580bb0116009c08b807522f607e437f805b191e027c7f481871fd9027e688808b013e061c7f09011201e0b1c3488be8813f40147ef9009019a402a02dc08b022e009c647804d1fca3f747fa80bb0dfe01d47fd917b058e01dc7fc4027804e0134065808b022e01e402d80a3181e0494093405b8116013404f838f00b501e603c8119022a3fc2042c0b31926044a013c04d019e045c051813f0212036c026808b0276009c64f816d0202021405980b71ab603ac2698de5045618442e14085809a032c045809b013e01cc02d838f04cd01360458085009a04b490b86d3008a029c111810d021d02d607f8eac815302d47ff80e51ff9013604281710099027604d8112809b013404e80850116029c29380d2813b0214094810e809b0214045810901b602747468117009a0d7c15e80a71a7a03ec90486270052064c0708141082e07bc8b3404d809a022c04e8053236648f414180a905350136042808b022e0424746810d018a0d54087927501ba029c2998d3d009a05f40ae41298322057a017c125005d02760458e8d06520c6c43282b710ca0cb418d816901163a3400185af047618441668b171a5a089c699408582520214045809d010a045c045849b020a0f5c8bd853b0a5e04cc0ce8c79088614743354129822e022c24d812922f60ab409941298116021404ed1110cd5021608b808b0936323c16f8e8d019618fc152858d0416003c93a903902c214cc914835f010a013c0b492bb013a197c69b82430599021619583250109047e2cc811d9d3a061c75240df84be02ec17280c901be0b244ec4119830e041c7ff410f822e022c0874115837601e2053c0a70089043e74680e1041600a409f82dd241219aa053c0a70b32051c0a981551fcd042e23a80ff9d66053c75740a7808a029c2cc81491d66053c75640719dba165c3be915522fa096c05386671dc1011603880451f6e05547de40fb8cd614743dc40f585f20af2022c071008a03947da40ed885646e2071c42d01da05da070c0d101c2045c0c083bb02c203b40af40e1890e035692b81db093614bc099927500263332068c0d1019e121c92b8657158103460518117023101ce03981a6819b0b1c03b40c3818632b40c38c9c818703940c48e22817b045409f8287222d02ee0dc825902ea03947f940b582aa060c80240a9863a019a053cec51d86053c764409f813e087202dc05b037a041c0c39088814b11d476c403ba00a3dbc79590bd21b241c42c28099049600ec068409180ea024204fc09f020e061c852409fa142053c84d409789a6151418d82be812345ec307408f820e4222004c009011e3b7c774814f1de5023e04780e502aa438a047d0f10306436a004c0090482091a004c009011e39c4048812b002210540828481009d02460478e710122023c86540918122023c0048097093643c40c2826d0212120204bc49b0976024404783d502724a2c3698fc7028e4032047c08f01233b4c00e811719620024027849a811f0394047801d012e126c0048090812f039407f83c3001211f404b8e5500cd025e36983b90a5e03ea048ce55009f0484033804f24ea14cc297864308d1023e07290be8093061c0a78faf00923ee2043c187029e3fdc8008049809208d2039c073029e061c7d340739f6e041c7d6407184c63a8201ac4090069018603080710356061c0a790b880e3019405e812c80cb01840538ee301ca437a030d0e700c23bdc0aa90f480c30184873806521a2)) (q (ReplayFast.packedGroup 6 0x30545c88349069d005600980110016184430f800905f216bc051833b002e28545da801524c613843744017867618442d780a3003e00641a78a5906ce005a00cc34f18d9004e00886110016187c00482f90b5e028c007801f00261a84565800901460be4308800b003e003c2d7861f0022004c350801506d2279c00bc003253a135409c4015803e2a12009cc1509c20d2434187ad0f66442c35c8e7f17120b4c50340118012026c007801f133e271435089c28017002417c860f0bc618442d7809b0146003c001816f003e04f403e86350caa194c0d282d7032e01a400c84d50016257c4b486a112d5002e37a800b0b6a05e436e87b7002230746268b1f04622db2008c011076a09f2008c3d914521a84526400b824e049427b8313001631940988bac801f0bf4006c61102c6158c055400b86ea031c16940098012000c308800b0aca33ea005c60f014618440c5801f001e4712004c1110136028c001812f0012007c127860f0bc6002c007800d18ca049c1308c56801b093c007800b0c1e178c065800d0d42049c1308c0e801b3e440658011001a305a008c4e109ba26ea006c9c50736002c0068126801f000c1ce8f910bd6183c30880cb02de09dc09e8d9902d616248f1805107820284184400d824602e4001839d175a0c14562400b8196007c5f38be90d422f02004c01f0c22183c0e08b0d238a197c2b1813c800b04ac001c0090c1e022c00a86670006045c00480050122002c00786650192323c22481db001a02ea007c5530aa206dc07290c0801b15d4006800f0aea165c8ce8016801f3aec0c38eb8801b03940ba90811ec6419c90187908017022c00180150cca045c0048005012203246478667001641ac86785830c26003422481db1ece02ec842904b024a07aa006c60f0011002e0458003002a199408b8009000a02440648c8f0cce183c046917b03b6016405d800b211e41c48798f6f0596092c30981eb024a33b2005c189036e3af475f8e950c26160c165824b03d21c0c38291e70ece035c0928640800b000c045800f000a06f4047908e800b000c0458015019e004403c801300e6003c33381ad022e00140058107007e03dc07780f101463dac792812700c6026421082cf0e7e0034092890080170054001808b019e004c039801100f203dc00786652166434403f858100d603bc0788f671e3e026401b83cd0e9618c40d8800a802300540458117014600aa005c009002a022c00180cf0c22045c051800b0052080c741807905f2039a002c0150006022c067801300e6003c00486110cce06b433281ab21b2184c008907100da00f400282031f961e4c068806f0075004e00a808b013a0c1404d8094802300942bf81ff005a1714002400f8116005400180cf001e053c0d781370aee199c0d685510b2e1df43bd91550eea004c0d4857f03fe00447d440138116005433281ab019e045c00b8cc700f2006c7b1400f802a199c001808b035a15440678665022e003c0c381ab210e15d42cb877d0ef645543ba801320da005c66380791ed2006e0c8802a802715fc0ff8fb50023096c002400f819e42e40de85750aa2165c3be877b22aa1dd4007802501de41946638f60801f010c0238f19205e40ea001c0150cca022c004801b000601940088e8d0cce003c011814f0aea3b8475a855100e2004a011c00900060054007808b0036199403281171dba008c070810b1579008e045801b0392005418286650116019408b8053004e0114085809b0b69003e045801b001e004e0188044801f022c0a3802f014600a2001c01101160054004801b003e199c332811709360354011849b0006039406d801304d6003a009c87b1ae5000e64780130222126c0828e8d001e13340b484d10006320c65b80970d0208ca009ccb9191232446428549197a08dc12d400f820a013c3a3903901da004c007829c80470414045811700a631e481c852f00460f5a008c08b0012006c008803180a60722011d229247d006e10386108023022c08b8011008a351c6a281090936006c0274011801218440459039004e008c00882491945008e65281471ad900460459039004e003c00991b90d9a03b400a8665022e004404d85b500460a740334027802a022c08b81c501c1008e030802f028e0292008c08b2072003c00991b90d9a15940768e8d002a199c3328117060a03d407080db0e8e067414e853b00c200bc3a281471d763bac76c810b0071002600a86670116002433b82d50a7a02cc157808519260c6c008815b059a006e81c800f002615948c780ed008a036c14e874680230054333800919260214157811b0166022c08b80110036008c1668072804702bc011805c8037006c166811c8037020c0c482cd037d004600480a3005200543338c93010a02cc16a86650116045c16680731f06323c01880888013028c04580090022045c01381090035009e05780230471006e00485af0116045c00880272072032c00180db0052005433280bb00be19e4688917b0892110400d80f309a611a42cf80c11d1100a600a808b022e415c07040278116045c009800f235a0f5c8bd852f0a72099411c813302e604148a580e900f5004600480110116033c81c80530d9a03b4019811701b6009c051808b002a033c02980451d1a199c3328117005200bc01a830305fa094c2da4035859a) (q (ReplayFast.packedGroup 2 0x26c0518006801f00840068c628003000456040079ac6001a006c00f02ce0032007c0051886137c001836718aa4a745d480b3001b1a8463040038146049a000c30500060074049804b000204d2005c003003900266ce8009001a0bfc004800302de0884005861f00120be430885af001e007c0088013002a) (ReplayFast.packedGroup 1 0xb0012000404d89c0800300040658c128003000c1b380051886137c006800f00022ea494e8c6b0196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30660 : (runProg 6 (evenMask 217) (s30660,get4 s30660 0) p30660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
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
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h42 h56 h64 h72 h76 h80 h88 h103 h104 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4204,Z7365,(R u1 Z3 1)⟩,⟨Z1023,(R Z5231 u56 56),Z1023,Z1023⟩,⟨Z1838,Z5715,Z1838,Z1838⟩,⟨(R u103 Z2832 103),Z6506,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z130 65),Z4402,(R (R Z7644 u88 88) u104 104),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R Z5347 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,Z5960,Z2220,Z2220⟩,⟨(R u64 Z3169 64),Z6676,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4649 u42 42) u106 106),(R Z7835 u116 116),(R u65 Z447 65)⟩,⟨Z1450,Z5464,Z1450,Z1450⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6116,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3500,(R Z6911 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z710 80),Z5114,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1591 93),(R Z5594 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),Z6288,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3797,Z7179,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,Z7499,(R u65 Z28 65)⟩,⟨Z1096,Z5256,Z1096,Z1096⟩,⟨Z1937,Z5746,Z1937,Z1937⟩,⟨Z2953,(R Z6546 u116 116),Z2953,Z2953⟩⟩,⟨⟨Z244,Z4471,(R Z7691 u116 116),Z244⟩,⟨Z1336,(R Z5371 u20 20),Z1336,Z1336⟩,⟨(R u12 Z2251 12),Z5996,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u64 Z3268 64),(R Z6756 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4680 u56 56),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1490 93),Z5501,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),Z6152,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3566,Z6999,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5142,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),Z6386,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3854,(R Z7240 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4294 u20 20),(R Z7525 u116 116),(R u1 Z45 1)⟩,⟨Z1146,(R (R Z5293 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u103 Z2015 103),(R (R Z5797 u42 42) u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z3023 u60 60),Z6584,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4528 u42 42) u106 106),(R Z7745 u104 104),(R u72 Z289 72)⟩,⟨Z1359,(R (R (R (R Z5399 u20 20) u42 42) u56 56) u106 106),Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z6032,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩,⟨⟨(R Z562 u76 76),(R Z4720 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z5525 u42 42) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),Z6198,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,Z7054,Z3633,Z3633⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5174 u42 42) u56 56) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1763 u106 106),(R (R Z5656 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2768,Z6432,Z2768,Z2768⟩,⟨Z4123,(R Z7268 u104 104),Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4344 u42 42) u106 106),Z7559,(R u1 Z92 1)⟩,⟨Z1190,(R Z5318 u20 20),Z1190,Z1190⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R Z5848 u42 42) u56 56) u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u124 Z3081 124),(R Z6630 u116 116),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4564 u42 42) u106 106),(R Z7776 u116 116),(R u72 Z334 72)⟩,⟨Z1408,Z5432,Z1408,Z1408⟩,⟨(R u45 Z2339 45),(R Z6070 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3454,Z6853,Z3454,Z3454⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5079 u20 20),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1553,(R (R Z5566 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2532 49),Z6252,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3719,Z7128,Z3719,Z3719⟩⟩,⟨⟨(R Z957 u20 20),(R Z5202 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1822,(R (R Z5687 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2785,(R Z6466 u88 88),Z2785,Z2785⟩,⟨(R (R Z4163 u42 42) u106 106),(R Z7326 u116 116),(R (R Z4163 u42 42) u106 106),(R (R Z4163 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4212,(R Z7373 u104 104),(R u1 Z8 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5237,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1859,(R Z5721 u56 56),Z1859,Z1859⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),Z6514,(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u72 Z173 72),Z4424,(R (R Z7654 u88 88) u116 116),(R u72 Z173 72)⟩,⟨(R u93 Z1293 93),(R Z5352 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z5968,Z2225,Z2225⟩,⟨(R Z3207 u128 128),Z6682,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4655 u42 42) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1460 u76 76),Z5472,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6124 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3506,Z6949,Z3506,Z3506⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5120 u42 42) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1595 93),Z5602,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2613 113),Z6362,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3813,Z7202,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u20 20),(R (R Z7504 u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z1111,Z5262,Z1111,Z1111⟩,⟨Z1950,(R (R Z5754 u42 42) u106 106),Z1950,Z1950⟩,⟨Z2979,Z6554,Z2979,Z2979⟩⟩,⟨⟨Z267,Z4492,(R (R Z7706 u104 104) u116 116),Z267⟩,⟨Z1347,(R Z5376 u20 20),Z1347,Z1347⟩,⟨(R u124 Z2276 124),Z6004,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3318,Z6768,Z3318,Z3318⟩⟩,⟨⟨Z524,Z4690,Z524,Z524⟩,⟨(R u93 Z1494 93),Z5508,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2499 49),Z6164,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3575,(R Z7009 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5148,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1712,(R (R (R Z5634 u42 42) u56 56) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2719 113),Z6408,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3866,(R Z7249 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4306 u20 20),Z7534,(R u65 Z65 65)⟩,⟨Z1151,Z5298,Z1151,Z1151⟩,⟨(R u103 Z2022 103),(R Z5803 u56 56),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3029 124),Z6596,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z293,Z4535,Z7750,Z293⟩,⟨Z1370,(R (R Z5404 u20 20) u56 56),Z1370,Z1370⟩,⟨(R u109 Z2322 109),Z6040,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R Z6833 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z568 12),(R Z5057 u20 20),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1510 29),Z5531,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),(R Z6210 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3642,Z7085,Z3642,Z3642⟩⟩,⟨⟨Z923,Z5181,Z923,Z923⟩,⟨(R Z1788 u39 39),Z5661,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2772,Z6440,Z2772,Z2772⟩,⟨Z4136,(R Z7279 u116 116),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4356 u56 56),Z7590,(R u1 Z102 1)⟩,⟨(R Z1196 u88 88),(R Z5327 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2133 u106 106),(R Z5858 u56 56),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6638,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4576 u56 56),Z7789,(R u103 Z346 103)⟩,⟨Z1412,Z5442,Z1412,Z1412⟩,⟨(R u109 Z2363 109),(R Z6078 u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3460,(R Z6858 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5086 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z5571 u42 42) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2556 113),Z6260,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3735,(R Z7137 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z962,(R Z5207 u20 20),Z962,Z962⟩,⟨Z1826,(R (R Z5692 u42 42) u106 106),Z1826,Z1826⟩,⟨Z2815,(R Z6474 u88 88),Z2815,Z2815⟩,⟨Z4171,(R Z7345 u104 104),Z4171,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4230,(R Z7386 u116 116),(R u65 Z20 65)⟩,⟨Z1042,(R Z5243 u56 56),Z1042,Z1042⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5733 u42 42) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),Z6526,(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z183,(R (R Z4443 u42 42) u106 106),(R (R Z7662 u88 88) u104 104),Z183⟩,⟨Z1321,(R (R Z5359 u20 20) u56 56),Z1321,Z1321⟩,⟨Z2236,Z5980,Z2236,Z2236⟩,⟨(R u64 Z3216 64),Z6696,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4666 u42 42) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1477 29),Z5480,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u64 Z2447 64),Z6134,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3536,(R Z6953 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u80 Z755 80),Z5126,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1627 u16 16),Z5607,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2617 113),(R Z6370 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3823,(R Z7207 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4262 u20 20),(R Z7508 u88 88),(R u1 Z37 1)⟩,⟨Z1119,(R (R Z5270 u42 42) u106 106),Z1119,Z1119⟩,⟨Z1968,(R (R (R Z5770 u42 42) u56 56) u106 106),Z1968,Z1968⟩,⟨Z2990,Z6562,Z2990,Z2990⟩⟩,⟨⟨(R Z271 u8 8),Z4506,Z7734,(R Z271 u8 8)⟩,⟨Z1351,(R Z5381 u20 20),Z1351,Z1351⟩,⟨(R u45 Z2300 45),Z6012,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3326,Z6772,Z3326,Z3326⟩⟩,⟨⟨Z551,(R Z4695 u56 56),Z551,Z551⟩,⟨(R u93 Z1498 93),(R (R Z5514 u42 42) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),Z6184,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,Z7017,Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5156,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1736 u42 42),(R Z5639 u56 56),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2742,Z6416,Z2742,Z2742⟩,⟨Z3875,Z7253,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4314,(R Z7541 u104 104),(R u65 Z69 65)⟩,⟨Z1158,Z5305,Z1158,Z1158⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5813 u56 56),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u124 Z3033 124),(R (R Z6608 u104 104) u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4546,(R Z7757 u116 116),(R Z321 u8 8)⟩,⟨Z1383,(R Z5411 u20 20),Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R Z6054 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3390,(R Z6842 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z575 12),Z5064,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1530 93),Z5541,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),Z6218,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3651,(R Z7089 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z927,Z5192,Z927,Z927⟩,⟨(R u103 Z1797 103),(R Z5668 u56 56),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2776,(R Z6451 u88 88),Z2776,Z2776⟩,⟨Z4146,Z7310,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4370,(R (R Z7606 u104 104) u116 116),(R u65 Z116 65)⟩,⟨Z1203,(R Z5334 u20 20),Z1203,Z1203⟩,⟨Z2199,(R Z5865 u56 56),Z2199,Z2199⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z6656 u116 116),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4594 u42 42) u106 106),(R (R Z7803 u104 104) u116 116),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u12 Z1419 12),Z5452,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2385 45),Z6086,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3467,Z6867,Z3467,Z3467⟩⟩,⟨⟨Z671,(R Z5098 u56 56),Z671,Z671⟩,⟨(R u29 Z1567 29),(R Z5582 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,(R Z6270 u116 116),Z2575,Z2575⟩,⟨Z3759,(R Z7148 u104 104),Z3759,Z3759⟩⟩,⟨⟨Z972,(R (R Z5215 u42 42) u106 106),Z972,Z972⟩,⟨Z1830,Z5697,Z1830,Z1830⟩,⟨(R u103 Z2819 103),(R Z6486 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z4184,Z7353,Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4235,Z7492,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5249,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5739 u56 56),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2928 113),(R Z6538 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4462,(R Z7680 u88 88),(R u1 Z195 1)⟩,⟨Z1328,(R (R (R Z5366 u20 20) u42 42) u106 106),Z1328,Z1328⟩,⟨Z2240,Z5988,Z2240,Z2240⟩,⟨(R Z3260 u128 128),Z6751,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4671 u42 42) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1486 93),(R (R Z5493 u42 42) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2474 80),Z6142,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3550,Z6992,Z3550,Z3550⟩⟩,⟨⟨Z776,(R (R Z5131 u42 42) u106 106),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5616,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6377 u116 116),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3847,(R Z7227 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4274 u20 20),(R Z7516 u116 116),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),Z5279,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5784 u56 56),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3018,Z6576,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z285 72),Z4516,Z7739,(R u72 Z285 72)⟩,⟨Z1355,(R Z5388 u20 20),Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z6020,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,Z6808,Z3337,Z3337⟩⟩,⟨⟨Z558,Z4707,Z558,Z558⟩,⟨(R u29 Z1502 29),Z5520,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),Z6191,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,Z7029,Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5163,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u106 106),Z5646,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2760 u56 56),Z6424,(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3881,Z7260,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,Z4334,(R Z7546 u116 116),Z88⟩,⟨Z1167,Z5312,Z1167,Z1167⟩,⟨Z2041,(R (R Z5842 u42 42) u106 106),Z2041,Z2041⟩,⟨Z3042,(R Z6616 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4552,(R (R Z7770 u104 104) u116 116),(R (R Z325 u8 8) u39 39)⟩,⟨Z1396,Z5419,Z1396,Z1396⟩,⟨(R u45 Z2332 45),Z6062,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3434,(R Z6848 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z585 12),Z5071,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1534 93),Z5550,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),Z6244,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,Z7093,Z3691,Z3691⟩⟩,⟨⟨Z933,(R Z5196 u20 20),Z933,Z933⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨Z2780,(R Z6458 u88 88),Z2780,Z2780⟩,⟨Z4152,Z7316,Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4382,Z7625,(R u65 Z126 65)⟩,⟨Z1254,(R Z5340 u20 20),Z1254,Z1254⟩,⟨Z2214,Z5935,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6664 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4602,(R Z7818 u116 116),(R u65 Z434 65)⟩,⟨(R u124 Z1443 124),Z5459,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2398 45),Z6096,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3493,Z6876,Z3493,Z3493⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5108 u42 42) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),Z5588,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),Z6278,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3774,Z7174,Z3774,Z3774⟩⟩,⟨⟨Z986,Z5224,Z986,Z986⟩,⟨Z1834,Z5707,Z1834,Z1834⟩,⟨(R u103 Z2823 103),Z6498,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨(R Z4190 u20 20),Z7358,(R Z4190 u20 20),(R Z4190 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4208,(R Z7370 u104 104),(R u1 Z4 1)⟩,⟨Z1029,Z5233,Z1029,Z1029⟩,⟨Z1846,Z5716,Z1846,Z1846⟩,⟨(R u103 Z2833 103),Z6508,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z141,Z4414,(R Z7645 u88 88),Z141⟩,⟨(R u93 Z1286 93),(R (R Z5348 u20 20) u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,Z5962,Z2222,Z2222⟩,⟨Z3183,Z6678,Z3183,Z3183⟩⟩,⟨⟨Z455,(R (R Z4650 u42 42) u106 106),Z7844,Z455⟩,⟨(R u124 Z1452 124),(R (R Z5466 u42 42) u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2420 109),Z6118,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3501,Z6946,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z711 80),Z5115,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1592 93),Z5596,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),Z6350,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3799,(R Z7180 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4250,(R Z7501 u88 88),(R u65 Z29 65)⟩,⟨Z1101,Z5257,Z1101,Z1101⟩,⟨Z1940,(R Z5748 u56 56),Z1940,Z1940⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6548 u116 116),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z247,(R (R Z4486 u42 42) u106 106),(R Z7697 u104 104),Z247⟩,⟨Z1341,(R Z5372 u20 20),Z1341,Z1341⟩,⟨(R u12 Z2260 12),(R Z5998 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 Z3274 64),Z6757,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4686,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),Z5502,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2496 49),Z6154,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3569,(R Z7001 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5144 u56 56),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5624,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2708 113),(R Z6402 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3855,Z7241,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4297 u20 20) u56 56),(R Z7531 u104 104),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5294 u42 42) u56 56) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2016 103),(R (R (R Z5798 u42 42) u56 56) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3024 u60 60),Z6586,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z290,Z4531,(R Z7746 u104 104),Z290⟩,⟨Z1360,(R (R (R Z5401 u20 20) u42 42) u106 106),Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6034,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,Z6830,Z3359,Z3359⟩⟩,⟨⟨(R Z563 u76 76),Z4730,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),Z6200,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3635,Z7082,Z3635,Z3635⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5176 u42 42) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨Z2769,Z6434,Z2769,Z2769⟩,⟨(R Z4126 u20 20),(R Z7270 u104 104),(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4350,(R (R Z7570 u88 88) u104 104),(R u1 Z99 1)⟩,⟨Z1192,(R (R (R Z5320 u20 20) u42 42) u106 106),Z1192,Z1192⟩,⟨(R u109 Z2121 109),(R (R (R Z5849 u42 42) u56 56) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3082 124),(R Z6632 u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4565,(R Z7782 u116 116),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1409,Z5434,Z1409,Z1409⟩,⟨(R u109 Z2357 109),(R Z6072 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,Z6854,Z3455,Z3455⟩⟩,⟨⟨Z618,(R (R (R Z5081 u20 20) u42 42) u106 106),Z618,Z618⟩,⟨(R u29 Z1554 29),(R (R Z5567 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),Z6254,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3722,(R Z7129 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R Z958 u20 20),(R Z5203 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1823,(R (R Z5688 u42 42) u106 106),Z1823,Z1823⟩,⟨Z2787,(R Z6468 u88 88),Z2787,Z2787⟩,⟨(R (R Z4164 u42 42) u106 106),(R Z7332 u88 88),(R (R Z4164 u42 42) u106 106),(R (R Z4164 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4226 u42 42) u106 106),(R Z7375 u104 104),(R u1 Z11 1)⟩,⟨(R Z1039 u116 116),Z5238,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5723,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),Z6516,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z174 72),Z4426,(R Z7655 u88 88),(R u72 Z174 72)⟩,⟨Z1304,(R Z5353 u20 20),Z1304,Z1304⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨(R Z3208 u128 128),Z6683,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z491,(R (R Z4656 u42 42) u106 106),Z491,Z491⟩,⟨(R u29 Z1473 29),(R (R Z5474 u42 42) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2424 109),Z6128,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3527,Z6950,Z3527,Z3527⟩⟩,⟨⟨(R Z746 u16 16),Z5122,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1604,Z5603,Z1604,Z1604⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3816,(R Z7203 u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4256 u20 20),(R Z7505 u88 88),(R u65 Z34 65)⟩,⟨Z1112,(R Z5264 u56 56),Z1112,Z1112⟩,⟨Z1956,(R Z5757 u56 56),Z1956,Z1956⟩,⟨(R u124 Z2983 124),Z6556,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4494,(R Z7712 u116 116),(R Z268 u8 8)⟩,⟨Z1348,(R Z5377 u20 20),Z1348,Z1348⟩,⟨(R u124 Z2285 124),(R Z6006 u116 116),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3319,Z6769,Z3319,Z3319⟩⟩,⟨⟨Z531,Z4691,Z531,Z531⟩,⟨(R u93 Z1495 93),Z5510,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2503 49),Z6170,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3589,(R (R Z7010 u104 104) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z5150 u42 42) u106 106),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1733 u42 42),(R (R Z5636 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2720 113),Z6410,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3868,Z7250,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4308 u20 20),Z7536,(R u65 Z66 65)⟩,⟨Z1154,(R Z5299 u56 56),Z1154,Z1154⟩,⟨(R u103 Z2023 103),Z5805,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3030 124),(R Z6602 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z298,(R Z4538 u56 56),(R Z7754 u116 116),Z298⟩,⟨Z1380,(R Z5406 u20 20),Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z6046,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3384,Z6839,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z569 12),Z5059,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1527 93),(R (R Z5535 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),(R Z6212 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3644,Z7086,Z3644,Z3644⟩⟩,⟨⟨Z924,Z5182,Z924,Z924⟩,⟨Z1789,Z5662,Z1789,Z1789⟩,⟨Z2773,Z6442,Z2773,Z2773⟩,⟨Z4138,Z7285,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4362,(R Z7591 u116 116),(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),(R Z5328 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R Z5859 u56 56),Z2189,Z2189⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6640,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),Z4582,(R (R Z7797 u104 104) u116 116),(R u72 Z380 72)⟩,⟨Z1413,Z5443,Z1413,Z1413⟩,⟨(R u109 Z2364 109),(R Z6080 u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,(R Z6860 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5087 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5575,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R Z6262 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3741,(R Z7139 u116 116),Z3741,Z3741⟩⟩,⟨⟨Z967,Z5208,Z967,Z967⟩,⟨Z1827,Z5693,Z1827,Z1827⟩,⟨(R u103 Z2816 103),(R Z6476 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨(R Z4175 u56 56),Z7346,(R Z4175 u56 56),(R Z4175 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4231,Z7390,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z5245,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5734 u42 42) u56 56) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2895 49),Z6528,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4444 u42 42) u106 106),(R (R Z7663 u88 88) u104 104),(R u72 Z186 72)⟩,⟨Z1322,(R Z5361 u20 20),Z1322,Z1322⟩,⟨Z2237,(R Z5982 u88 88),Z2237,Z2237⟩,⟨Z3237,(R Z6725 u116 116),Z3237,Z3237⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4667 u42 42) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),(R (R Z5488 u42 42) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u64 Z2452 64),Z6136,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3540,(R Z6973 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u80 Z756 80),Z5127,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1638 80),Z5608,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2626 u116 116),(R Z6371 u104 104),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3825,(R Z7209 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4266 u20 20),(R Z7509 u88 88),(R u1 Z38 1)⟩,⟨Z1120,Z5271,Z1120,Z1120⟩,⟨Z1969,(R (R Z5772 u42 42) u106 106),Z1969,Z1969⟩,⟨(R Z2997 u106 106),Z6564,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z275 72),Z4508,(R Z7735 u116 116),(R u72 Z275 72)⟩,⟨Z1352,(R (R (R Z5383 u20 20) u42 42) u106 106),Z1352,Z1352⟩,⟨(R u45 Z2304 45),Z6014,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3327,(R Z6773 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z555,(R Z4696 u56 56),Z555,Z555⟩,⟨(R u93 Z1499 93),Z5516,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),(R Z6186 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,(R Z7022 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5158 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1737 u42 42),Z5641,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2754,(R Z6418 u104 104),Z2754,Z2754⟩,⟨Z3878,Z7255,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4316,(R Z7542 u104 104),(R u65 Z70 65)⟩,⟨Z1160,Z5306,Z1160,Z1160⟩,⟨(R (R u103 Z2027 103) u104 104),Z5816,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u124 Z3034 124),(R Z6610 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4548,Z7759,(R (R Z322 u8 8) u39 39)⟩,⟨Z1388,(R (R Z5413 u20 20) u56 56),Z1388,Z1388⟩,⟨(R u109 Z2328 109),(R Z6056 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3425,Z6843,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5066 u42 42) u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1531 93),(R (R Z5544 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),Z6220,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3675,Z7090,Z3675,Z3675⟩⟩,⟨⟨Z930,(R Z5193 u20 20),Z930,Z930⟩,⟨Z1799,Z5670,Z1799,Z1799⟩,⟨Z2777,(R Z6452 u88 88),Z2777,Z2777⟩,⟨Z4147,Z7311,Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4374,(R Z7608 u104 104),(R u65 Z117 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5335 u20 20),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2206,Z5868,Z2206,Z2206⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6658 u116 116),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4595 u42 42) u106 106),(R (R Z7805 u104 104) u116 116),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u12 Z1425 12),Z5453,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2386 45),Z6088,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,(R Z6869 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z688,Z5100,Z688,Z688⟩,⟨(R u29 Z1568 29),(R Z5583 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2576 49),(R Z6272 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3763,(R Z7152 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z980,(R Z5218 u56 56),Z980,Z980⟩,⟨Z1831,Z5701,Z1831,Z1831⟩,⟨Z2820,(R Z6488 u88 88),Z2820,Z2820⟩,⟨Z4186,(R Z7354 u104 104),Z4186,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4239 u56 56),(R Z7493 u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R Z5251 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5741,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2933 113),(R Z6540 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4464,Z7688,(R u65 Z221 65)⟩,⟨Z1329,(R Z5367 u20 20),Z1329,Z1329⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨(R Z3261 u128 128),Z6753,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z512,(R (R Z4672 u42 42) u106 106),Z512,Z512⟩,⟨(R u93 Z1487 93),(R Z5495 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6146 u116 116),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3555,(R Z6993 u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5136,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5618 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6378 u116 116),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3848,(R Z7228 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4280 u20 20),Z7522,(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),Z5283,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5785 u56 56),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z3020 u60 60),(R Z6578 u116 116),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u72 Z286 72),Z4520,(R Z7741 u104 104),(R u72 Z286 72)⟩,⟨Z1356,(R Z5389 u20 20),Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z6022,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R Z6810 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z559 u76 76),(R Z4715 u56 56),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1503 29),Z5521,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),Z6192,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,Z7039,Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5164,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u106 106),(R Z5648 u56 56),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2762,(R Z6426 u116 116),Z2762,Z2762⟩,⟨Z3882,(R Z7265 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4336,(R Z7553 u116 116),(R u1 Z89 1)⟩,⟨Z1172,(R Z5313 u20 20),Z1172,Z1172⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R (R Z5843 u42 42) u56 56) u106 106),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3043,(R Z6620 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u72 Z328 72),Z4555,(R Z7771 u104 104),(R u72 Z328 72)⟩,⟨Z1400,Z5422,Z1400,Z1400⟩,⟨(R u45 Z2333 45),Z6064,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3437,Z6849,Z3437,Z3437⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5072,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5552 u42 42) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),(R Z6246 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3694,(R Z7099 u104 104),Z3694,Z3694⟩⟩,⟨⟨Z934,(R Z5197 u20 20),Z934,Z934⟩,⟨Z1819,(R Z5676 u56 56),Z1819,Z1819⟩,⟨Z2781,(R Z6460 u88 88),Z2781,Z2781⟩,⟨Z4155,Z7317,Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4386,(R Z7634 u88 88),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R Z5341 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2215,Z5954,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6666 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4604,(R Z7821 u116 116),(R u65 Z440 65)⟩,⟨Z1444,(R Z5460 u56 56),Z1444,Z1444⟩,⟨(R u109 Z2409 109),Z6106,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z6887,Z3495,Z3495⟩⟩,⟨⟨(R Z695 u16 16),Z5110,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),Z5589,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),Z6280,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3793,Z7175,Z3793,Z3793⟩⟩,⟨⟨Z988,Z5225,Z988,Z988⟩,⟨Z1835,(R (R Z5710 u42 42) u106 106),Z1835,Z1835⟩,⟨(R u103 Z2827 103),Z6500,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z4195,Z7360,Z4195,Z4195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4210,(R (R Z7371 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R Z1036 u88 88),Z5234,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,(R (R Z5718 u42 42) u106 106),Z1848,Z1848⟩,⟨Z2835,(R Z6510 u116 116),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z150 12),Z4418,(R (R Z7646 u88 88) u116 116),(R u12 Z150 12)⟩,⟨(R u93 Z1287 93),(R Z5350 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,Z5964,Z2223,Z2223⟩,⟨(R Z3205 u128 128),Z6680,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z459,(R (R Z4651 u42 42) u106 106),Z7846,Z459⟩,⟨(R u124 Z1454 124),(R Z5469 u56 56),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2421 109),Z6120,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3503,(R Z6947 u88 88),Z3503,Z3503⟩⟩,⟨⟨Z722,Z5116,Z722,Z722⟩,⟨(R u93 Z1593 93),Z5597,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R Z6354 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3800,Z7181,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4251,(R Z7502 u88 88),(R u65 Z30 65)⟩,⟨Z1107,Z5259,Z1107,Z1107⟩,⟨Z1943,(R Z5749 u56 56),Z1943,Z1943⟩,⟨(R u124 Z2973 124),Z6550,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z256,(R (R Z4487 u42 42) u106 106),(R Z7699 u116 116),Z256⟩,⟨Z1343,(R Z5373 u20 20),Z1343,Z1343⟩,⟨Z2273,(R Z6000 u104 104),Z2273,Z2273⟩,⟨(R u64 Z3280 64),(R Z6758 u116 116),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u12 Z519 12),Z4687,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),(R Z5504 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),Z6156,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3572,(R Z7003 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z813 80),Z5146,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5632 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2713 113),(R Z6404 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3857,Z7246,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4298 u20 20) u56 56),Z7532,(R u65 Z63 65)⟩,⟨Z1148,(R (R Z5296 u42 42) u106 106),Z1148,Z1148⟩,⟨(R u103 Z2020 103),(R (R Z5800 u42 42) u106 106),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z3026 124),Z6588,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z291,Z4532,(R Z7748 u116 116),Z291⟩,⟨Z1368,(R (R (R Z5402 u20 20) u42 42) u106 106),Z1368,Z1368⟩,⟨(R u109 Z2320 109),Z6036,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z6831 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z564,Z4731,Z564,Z564⟩,⟨(R u29 Z1508 29),(R Z5528 u56 56),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),(R Z6202 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3639,(R Z7083 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z920,(R (R Z5177 u42 42) u106 106),Z920,Z920⟩,⟨(R Z1786 u39 39),Z5658,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2770,Z6436,Z2770,Z2770⟩,⟨(R Z4128 u20 20),Z7273,(R Z4128 u20 20),(R Z4128 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4354 u56 56),Z7588,(R u1 Z100 1)⟩,⟨Z1193,(R Z5322 u20 20),Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R Z5852 u42 42) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3088 124),Z6634,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4570,(R Z7784 u116 116),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1410,(R (R Z5436 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u109 Z2358 109),Z6074,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,(R Z6856 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5083 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R (R Z5568 u42 42) u56 56) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),Z6256,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3724,Z7130,Z3724,Z3724⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5204 u20 20) u56 56),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,(R (R (R Z5689 u42 42) u56 56) u106 106),Z1824,Z1824⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R Z6470 u88 88) u116 116),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,⟨Z4167,Z7343,Z4167,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4227 u42 42) u106 106),(R Z7383 u116 116),(R u1 Z18 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z5240 u42 42) u106 106),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5724,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6520,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z179 72),Z4434,(R (R Z7660 u88 88) u104 104),(R u72 Z179 72)⟩,⟨Z1307,(R Z5357 u20 20),Z1307,Z1307⟩,⟨Z2233,Z5976,Z2233,Z2233⟩,⟨Z3209,Z6684,Z3209,Z3209⟩⟩,⟨⟨Z502,(R (R (R Z4658 u42 42) u56 56) u106 106),Z502,Z502⟩,⟨(R u29 Z1474 29),Z5476,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,Z6130,Z2435,Z2435⟩,⟨Z3528,(R Z6951 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z747 u16 16),(R Z5123 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R Z5604 u56 56),Z1606,Z1606⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3818,Z7204,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z35,(R Z4258 u20 20),(R (R Z7506 u88 88) u116 116),Z35⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨Z1957,(R (R Z5768 u42 42) u106 106),Z1957,Z1957⟩,⟨(R u124 Z2985 124),Z6558,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4499 u56 56),Z7725,(R Z269 u8 8)⟩,⟨Z1349,(R (R Z5378 u20 20) u56 56),Z1349,Z1349⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6008 u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3320,Z6770,Z3320,Z3320⟩⟩,⟨⟨Z538,Z4692,Z538,Z538⟩,⟨(R u93 Z1496 93),Z5511,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z6178,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,(R Z7011 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5153 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1734 u42 42),(R (R Z5637 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2731,Z6412,Z2731,Z2731⟩,⟨Z3873,(R Z7251 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4310 u20 20),(R Z7539 u104 104),(R u65 Z67 65)⟩,⟨Z1155,Z5301,Z1155,Z1155⟩,⟨(R (R u103 Z2024 103) u104 104),Z5806,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u124 Z3031 124),(R Z6604 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z300,(R Z4539 u56 56),(R Z7755 u116 116),Z300⟩,⟨Z1381,(R Z5407 u20 20),Z1381,Z1381⟩,⟨(R u109 Z2324 109),Z6050,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R Z6840 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z573 12),Z5060,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1528 93),(R Z5538 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z6214,Z2522,Z2522⟩,⟨Z3645,(R Z7087 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z925,(R Z5188 u56 56),Z925,Z925⟩,⟨(R Z1791 u39 39),(R (R Z5665 u42 42) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2774,Z6444,Z2774,Z2774⟩,⟨Z4142,Z7307,Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4366,(R Z7597 u104 104),(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),(R Z5330 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2197,Z5862,Z2197,Z2197⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6648,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4586,(R Z7798 u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1414,(R (R Z5447 u42 42) u106 106),Z1414,Z1414⟩,⟨(R u109 Z2365 109),Z6082,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3463,(R Z6861 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5093,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5576,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),(R Z6264 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3756,(R Z7145 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z969,Z5209,Z969,Z969⟩,⟨Z1828,(R Z5694 u56 56),Z1828,Z1828⟩,⟨Z2817,(R Z6480 u88 88),Z2817,Z2817⟩,⟨(R Z4176 u56 56),(R Z7347 u116 116),(R Z4176 u56 56),(R Z4176 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4232,(R Z7489 u88 88),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z5246,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5736 u42 42) u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2921 113),Z6534,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4450,(R (R Z7667 u88 88) u116 116),(R Z191 u76 76)⟩,⟨Z1323,(R Z5362 u20 20),Z1323,Z1323⟩,⟨Z2238,(R Z5984 u88 88),Z2238,Z2238⟩,⟨(R Z3258 u128 128),(R Z6742 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4668 u42 42) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1484 93),(R (R Z5489 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2457 u16 16),(R Z6138 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3545,(R (R Z6974 u88 88) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z757 80),Z5128,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1644 80),(R (R Z5610 u42 42) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6372 u104 104),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3830,Z7216,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4270 u20 20),Z7513,(R u1 Z39 1)⟩,⟨Z1138,(R Z5273 u56 56),Z1138,Z1138⟩,⟨(R Z1971 u104 104),(R (R Z5773 u42 42) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2999,(R Z6570 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z277 72),Z4510,Z7736,(R u72 Z277 72)⟩,⟨Z1353,(R Z5385 u20 20),Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z6016,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,Z6797,Z3328,Z3328⟩⟩,⟨⟨Z556,Z4702,Z556,Z556⟩,⟨Z1500,(R Z5517 u56 56),Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R Z6188 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,(R Z7023 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5159,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,Z5642,Z1750,Z1750⟩,⟨(R Z2756 u56 56),(R Z6420 u104 104),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3879,(R Z7257 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4326,(R Z7543 u104 104),(R u65 Z71 65)⟩,⟨Z1161,(R Z5308 u56 56),Z1161,Z1161⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z5839 u42 42) u56 56) u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u124 Z3035 124),(R Z6612 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4550,Z7761,(R (R Z323 u8 8) u39 39)⟩,⟨Z1394,(R (R Z5414 u20 20) u56 56),Z1394,Z1394⟩,⟨Z2329,Z6058,Z2329,Z2329⟩,⟨Z3432,Z6845,Z3432,Z3432⟩⟩,⟨⟨(R u12 Z580 12),Z5068,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1532 93),(R Z5547 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3689,Z7091,Z3689,Z3689⟩⟩,⟨⟨Z931,(R Z5194 u20 20),Z931,Z931⟩,⟨(R u103 Z1808 103),Z5671,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2778,(R Z6454 u88 88),Z2778,Z2778⟩,⟨Z4148,(R Z7312 u104 104),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4376,(R Z7612 u116 116),(R u65 Z118 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5336 u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2209,(R Z5871 u56 56),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6660 u116 116),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z406,(R (R Z4596 u42 42) u106 106),(R (R Z7806 u104 104) u116 116),Z406⟩,⟨Z1440,(R (R Z5457 u42 42) u106 106),Z1440,Z1440⟩,⟨(R u45 Z2394 45),Z6092,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3489,(R Z6871 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z692 u16 16),Z5101,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1569 29),Z5586,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2577 49),Z6274,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3765,(R Z7159 u116 116),Z3765,Z3765⟩⟩,⟨⟨Z983,Z5220,Z983,Z983⟩,⟨Z1832,(R Z5703 u56 56),Z1832,Z1832⟩,⟨(R u103 Z2821 103),Z6494,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z4187,(R Z7356 u116 116),Z4187,Z4187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4240 u56 56),Z7494,(R u65 Z26 65)⟩,⟨Z1091,Z5253,Z1091,Z1091⟩,⟨Z1924,Z5742,Z1924,Z1924⟩,⟨Z2942,Z6542,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z226 65),Z4466,(R Z7689 u104 104),(R u65 Z226 65)⟩,⟨Z1330,(R Z5368 u20 20),Z1330,Z1330⟩,⟨Z2242,Z5992,Z2242,Z2242⟩,⟨Z3263,Z6754,Z3263,Z3263⟩⟩,⟨⟨(R u12 Z513 12),Z4675,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1488 93),Z5497,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),(R Z6148 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3563,Z6994,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z806 80),Z5137,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5619,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6379 u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3850,(R (R Z7232 u88 88) u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4288 u20 20) u42 42) u106 106),(R Z7523 u104 104),(R u1 Z43 1)⟩,⟨(R Z1144 u88 88),Z5284,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,Z5788,Z1975,Z1975⟩,⟨(R Z3021 u60 60),(R Z6580 u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4526 u42 42) u106 106),(R (R Z7742 u104 104) u116 116),(R u72 Z287 72)⟩,⟨Z1357,(R (R (R Z5397 u20 20) u42 42) u106 106),Z1357,Z1357⟩,⟨(R u109 Z2316 109),Z6024,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,(R Z6812 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z560 u76 76),(R Z4716 u56 56),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1504 29),Z5522,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),Z6194,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,Z7042,Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5172 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R Z5649 u56 56),Z1761,Z1761⟩,⟨Z2763,(R Z6428 u116 116),Z2763,Z2763⟩,⟨Z3883,(R (R Z7266 u104 104) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4342 u42 42) u106 106),(R Z7554 u116 116),(R u1 Z90 1)⟩,⟨Z1174,(R Z5314 u20 20),Z1174,Z1174⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R Z5845 u42 42) u106 106),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z3044,(R Z6622 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4556,(R Z7773 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1406,Z5429,Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z6066,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3451,(R Z6850 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5076 u20 20),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1536 93),Z5553,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2530 49),(R Z6248 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3716,(R Z7107 u88 88),Z3716,Z3716⟩⟩,⟨⟨Z936,(R Z5198 u20 20),Z936,Z936⟩,⟨Z1820,Z5678,Z1820,Z1820⟩,⟨Z2782,(R (R Z6462 u88 88) u104 104),Z2782,Z2782⟩,⟨Z4156,Z7322,Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4388,(R (R Z7637 u88 88) u116 116),(R u65 Z128 65)⟩,⟨(R u29 Z1267 29),(R Z5342 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2217,Z5956,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6668 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z441 65),Z4614,Z7825,(R u65 Z441 65)⟩,⟨(R u124 Z1446 124),Z5462,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6108,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3496,Z6907,Z3496,Z3496⟩⟩,⟨⟨(R u80 Z708 80),(R Z5111 u56 56),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1583 93),(R (R Z5591 u42 42) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2587 49),Z6282,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3794,Z7177,Z3794,Z3794⟩⟩,⟨⟨Z1017,(R (R Z5228 u42 42) u106 106),Z1017,Z1017⟩,⟨Z1836,Z5711,Z1836,Z1836⟩,⟨(R u103 Z2829 103),(R Z6502 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z4198,(R Z7362 u104 104),Z4198,Z4198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4211,(R Z7372 u104 104),(R u1 Z6 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5236,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1853,Z5719,Z1853,Z1853⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),(R Z6512 u116 116),(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4422,(R (R Z7652 u88 88) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1292 93),(R Z5351 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R Z3206 u128 128),Z6681,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4654 u42 42) u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u124 Z1457 124),Z5471,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6122 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3505,Z6948,Z3505,Z3505⟩⟩,⟨⟨Z724,Z5117,Z724,Z724⟩,⟨(R u93 Z1594 93),(R (R Z5601 u42 42) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),Z6358,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3811,(R Z7182 u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4252,(R Z7503 u88 88),(R u65 Z31 65)⟩,⟨Z1108,(R (R Z5261 u42 42) u106 106),Z1108,Z1108⟩,⟨Z1947,Z5752,Z1947,Z1947⟩,⟨(R u124 Z2976 124),Z6552,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z266,(R (R Z4488 u42 42) u106 106),(R Z7705 u104 104),Z266⟩,⟨Z1345,(R (R (R Z5375 u20 20) u42 42) u106 106),Z1345,Z1345⟩,⟨(R u124 Z2274 124),Z6002,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3317,Z6762,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z522 12),Z4688,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),(R Z5505 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),Z6162,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3574,Z7004,Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5147,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5633 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),Z6406,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3861,Z7248,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4300 u20 20) u56 56),(R Z7533 u116 116),(R u65 Z64 65)⟩,⟨Z1149,(R (R Z5297 u42 42) u106 106),Z1149,Z1149⟩,⟨(R u103 Z2021 103),(R (R Z5801 u42 42) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3028 124),Z6592,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z292,Z4534,Z7749,Z292⟩,⟨Z1369,(R Z5403 u20 20),Z1369,Z1369⟩,⟨(R u109 Z2321 109),Z6038,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z6832,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z567 12),Z4732,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1509 29),Z5530,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),(R Z6204 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,Z7084,Z3641,Z3641⟩⟩,⟨⟨Z921,(R Z5179 u56 56),Z921,Z921⟩,⟨(R Z1787 u39 39),(R Z5659 u56 56),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2771,Z6438,Z2771,Z2771⟩,⟨Z4134,(R Z7278 u116 116),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4355 u56 56),(R Z7589 u104 104),(R u1 Z101 1)⟩,⟨(R Z1195 u88 88),(R (R Z5323 u20 20) u56 56),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z5856,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3094 124),Z6636,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4574 u56 56),(R Z7785 u116 116),(R u103 Z342 103)⟩,⟨Z1411,Z5441,Z1411,Z1411⟩,⟨(R u109 Z2359 109),Z6076,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R (R Z6857 u104 104) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5084 u20 20) u56 56),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5570 u42 42) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),Z6258,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3733,(R Z7131 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z960 u20 20),(R Z5206 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1825,(R (R Z5691 u42 42) u106 106),Z1825,Z1825⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6472 u88 88) u116 116),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z4170,Z7344,Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4228 u42 42) u106 106),(R Z7384 u116 116),(R u65 Z19 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5242,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R Z1868 u116 116),(R (R Z5732 u42 42) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),Z6522,(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4442 u42 42) u106 106),(R (R (R Z7661 u88 88) u104 104) u116 116),(R u72 Z180 72)⟩,⟨Z1316,(R Z5358 u20 20),Z1316,Z1316⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨Z3211,Z6692,Z3211,Z3211⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4659 u42 42) u56 56) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5477 u56 56),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u64 Z2443 64),Z6132,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3531,Z6952,Z3531,Z3531⟩⟩,⟨⟨(R Z748 u16 16),Z5125,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1624 64),Z5606,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2616 113),(R Z6369 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3821,Z7206,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4260 u20 20),(R Z7507 u88 88),(R u1 Z36 1)⟩,⟨Z1117,Z5267,Z1117,Z1117⟩,⟨Z1967,(R (R Z5769 u42 42) u106 106),Z1967,Z1967⟩,⟨(R u124 Z2987 124),Z6560,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4500 u56 56),(R Z7733 u104 104),(R Z270 u8 8)⟩,⟨Z1350,(R Z5380 u20 20),Z1350,Z1350⟩,⟨(R u45 Z2299 45),Z6010,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R Z6771 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z550,(R Z4694 u56 56),Z550,Z550⟩,⟨(R u93 Z1497 93),Z5512,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z6182,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,(R Z7016 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5155,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1735,Z5638,Z1735,Z1735⟩,⟨Z2734,Z6414,Z2734,Z2734⟩,⟨Z3874,Z7252,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4312 u20 20),(R (R Z7540 u104 104) u116 116),(R u65 Z68 65)⟩,⟨Z1156,Z5302,Z1156,Z1156⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5812 u56 56),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u124 Z3032 124),(R (R Z6606 u104 104) u116 116),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z314,(R Z4540 u56 56),(R Z7756 u116 116),Z314⟩,⟨Z1382,(R Z5410 u20 20),Z1382,Z1382⟩,⟨(R u109 Z2325 109),Z6052,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3388,Z6841,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z574 12),Z5063,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1529 93),Z5540,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),Z6216,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3649,Z7088,Z3649,Z3649⟩⟩,⟨⟨Z926,(R Z5189 u56 56),Z926,Z926⟩,⟨(R u103 Z1796 103),Z5666,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2775,(R Z6450 u88 88),Z2775,Z2775⟩,⟨Z4143,(R Z7308 u88 88),Z4143,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4368,(R Z7605 u104 104),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),(R Z5331 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2198,(R Z5864 u56 56),Z2198,Z2198⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(R Z6654 u116 116),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4588,(R Z7801 u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u12 Z1416 12),(R Z5450 u56 56),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2383 45),Z6084,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,(R Z6863 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5095 u42 42) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z5580,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2574 u116 116),Z6268,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3758,(R (R Z7146 u104 104) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z971,Z5213,Z971,Z971⟩,⟨Z1829,Z5696,Z1829,Z1829⟩,⟨Z2818,(R Z6484 u88 88),Z2818,Z2818⟩,⟨Z4183,Z7351,Z4183,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4234,Z7491,(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z5248,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z5737 u42 42) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2927 113),Z6536,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z194,(R Z4456 u56 56),(R (R Z7674 u88 88) u116 116),Z194⟩,⟨Z1327,(R Z5363 u20 20),Z1327,Z1327⟩,⟨Z2239,Z5986,Z2239,Z2239⟩,⟨(R Z3259 u128 128),Z6748,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4670 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1485 93),(R (R (R Z5490 u42 42) u56 56) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2468 80),(R Z6140 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3547,Z6987,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z758 80),Z5129,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5615,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6374,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3843,(R Z7221 u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4272 u20 20),(R Z7514 u104 104),(R u1 Z40 1)⟩,⟨Z1140,(R (R Z5278 u42 42) u106 106),Z1140,Z1140⟩,⟨(R Z1972 u104 104),(R Z5775 u56 56),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3015,(R Z6572 u104 104),Z3015,Z3015⟩⟩,⟨⟨Z281,Z4512,Z7738,Z281⟩,⟨Z1354,(R (R Z5386 u20 20) u56 56),Z1354,Z1354⟩,⟨(R u109 Z2313 109),Z6018,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R Z6798 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z557,Z4706,Z557,Z557⟩,⟨(R u29 Z1501 29),Z5519,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),Z6190,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,(R Z7025 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5161 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5643 u56 56),Z1751,Z1751⟩,⟨(R Z2757 u56 56),Z6422,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3880,(R Z7259 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z87,Z4332,(R Z7544 u104 104),Z87⟩,⟨Z1165,(R Z5309 u56 56),Z1165,Z1165⟩,⟨(R u103 Z2029 103),(R (R Z5841 u42 42) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3038,(R Z6614 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4551,(R Z7769 u104 104),(R (R Z324 u8 8) u39 39)⟩,⟨Z1395,(R Z5417 u20 20),Z1395,Z1395⟩,⟨(R u45 Z2331 45),Z6060,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,Z6846,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z581 12),(R Z5069 u56 56),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1533 93),Z5549,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2527 49),Z6242,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3690,Z7092,Z3690,Z3690⟩⟩,⟨⟨Z932,(R Z5195 u20 20),Z932,Z932⟩,⟨Z1815,(R (R Z5673 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2779,(R Z6456 u88 88),Z2779,Z2779⟩,⟨Z4149,(R Z7314 u116 116),Z4149,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4378,(R Z7619 u116 116),(R u65 Z125 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5339 u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2211,(R Z5907 u88 88),Z2211,Z2211⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6662 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),Z4599,(R Z7810 u104 104),(R u1 Z408 1)⟩,⟨Z1441,Z5458,Z1441,Z1441⟩,⟨(R u45 Z2395 45),Z6094,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3491,(R Z6872 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z693 u16 16),Z5103,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),Z5587,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),Z6276,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3767,Z7165,Z3767,Z3767⟩⟩,⟨⟨Z985,Z5221,Z985,Z985⟩,⟨Z1833,(R Z5704 u56 56),Z1833,Z1833⟩,⟨Z2822,Z6496,Z2822,Z2822⟩,⟨Z4188,Z7357,Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4246,(R Z7495 u116 116),(R u65 Z27 65)⟩,⟨Z1095,(R Z5254 u56 56),Z1095,Z1095⟩,⟨Z1936,(R Z5743 u56 56),Z1936,Z1936⟩,⟨Z2946,Z6544,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z232 65),Z4470,Z7690,(R u65 Z232 65)⟩,⟨Z1332,(R (R Z5369 u20 20) u56 56),Z1332,Z1332⟩,⟨(R u12 Z2249 12),Z5994,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 Z3267 64),Z6755,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4679 u56 56),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1489 93),Z5498,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),Z6150,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3564,(R Z6995 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5141 u42 42) u106 106),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5621 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6382,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3853,Z7238,Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4290 u20 20),Z7524,(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),(R (R Z5292 u42 42) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z5796 u42 42) u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z3022 u60 60),Z6582,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4527 u42 42) u106 106),(R Z7743 u104 104),(R u72 Z288 72)⟩,⟨Z1358,(R (R (R Z5398 u20 20) u42 42) u106 106),Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3353,(R (R Z6823 u88 88) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z561 u76 76),(R Z4719 u56 56),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1505 29),Z5523,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),Z6196,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,(R Z7047 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z883,(R (R Z5173 u42 42) u106 106),Z883,Z883⟩,⟨(R Z1762 u106 106),Z5652,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2764,Z6430,Z2764,Z2764⟩,⟨Z3885,(R Z7267 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4343 u42 42) u106 106),(R Z7555 u116 116),(R u1 Z91 1)⟩,⟨Z1187,(R Z5317 u20 20),Z1187,Z1187⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z5846 u42 42) u106 106),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z3051,(R Z6624 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4563 u42 42) u106 106),(R Z7774 u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1407,Z5430,Z1407,Z1407⟩,⟨(R u45 Z2338 45),Z6068,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,Z6851,Z3452,Z3452⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5077 u20 20),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1552,Z5558,Z1552,Z1552⟩,⟨(R u49 Z2531 49),Z6250,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3718,(R (R Z7110 u88 88) u104 104),Z3718,Z3718⟩⟩,⟨⟨Z953,(R (R (R Z5201 u20 20) u42 42) u106 106),Z953,Z953⟩,⟨Z1821,Z5679,Z1821,Z1821⟩,⟨Z2783,(R (R Z6464 u88 88) u104 104),Z2783,Z2783⟩,⟨(R (R Z4162 u42 42) u106 106),(R Z7324 u104 104),(R (R Z4162 u42 42) u106 106),(R (R Z4162 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4394 u42 42) u106 106),(R Z7643 u88 88),(R u65 Z129 65)⟩,⟨Z1278,(R (R (R Z5345 u20 20) u42 42) u106 106),Z1278,Z1278⟩,⟨Z2219,Z5958,Z2219,Z2219⟩,⟨Z3158,Z6674,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z446 65),Z4620,(R Z7833 u116 116),(R u65 Z446 65)⟩,⟨(R u124 Z1448 124),Z5463,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2411 109),Z6114,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3498,(R Z6909 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z709 80),Z5113,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z6284,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3795,Z7178,Z3795,Z3795⟩⟩,⟨⟨Z1018,Z5230,Z1018,Z1018⟩,⟨Z1837,(R Z5713 u56 56),Z1837,Z1837⟩,⟨(R u103 Z2830 103),(R Z6504 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z4202,(R Z7364 u116 116),Z4202,Z4202⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30660 ok30660)
