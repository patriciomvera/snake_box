import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34042 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 6789149491433807593480) (lf 57349)) (node (lf 15772016811) (lf 12885450816) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 963880277192015912) (lf 119311039013063) (lf 119311039013063)) (node (lf 8929278100447367282850) (lf 1144031961552699470) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3539287) (lf 9076689875064563744782) (lf 109960357789828)) (node (lf 64324987297813) (lf 810733698323644444) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 109962706092076) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040943787) (lf 1130537656016338952) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080563207) (lf 864776894858919964) (lf 972891879862108198) (lf 2080563207)) (node (lf 499755) (lf 9372080982320913285148) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 7896161322331974303790) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194349) (lf 138002669158422) (lf 16175194349) (lf 16175194349))) (node (node (lf 123158188507292) (lf 878297596391964716) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325151) (lf 117658348077086) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 8855446061760190873654) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 1130537660042870852) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3227943) (lf 8560172030501967134728) (lf 1597579)) (node (lf 3154468903) (lf 1080976068271767619) (lf 3154468903) (lf 3154468903)) (node (lf 7969930299079227113608) (lf 1008922871206674472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 9372081013107238862932) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3228003) (lf 9076861015148939018260) (lf 1171471)) (node (lf 6936804533563976614036) (lf 7527055294175667142684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 116559775957036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127639757) (lf 16846028812) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870386419851398) (lf 1135014318951071772) (lf 1107999869891428408) (lf 963870386419851398)) (node (lf 1564827) (lf 7527046288075924013086) (lf 1564827) (lf 1564827)) (node (lf 5973385289) (lf 9371765743541136310324) (lf 5973385289) (lf 5973385289)) (node (lf 16577880275) (lf 1130522264732368932) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414894044026257412) (lf 13087637548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 94563234840616) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 1135012667535769664) (lf 8523603999) (lf 8523603999)) (node (lf 69826975227967) (lf 138003206504536) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 114359275798540) (lf 11074084997)) (node (lf 1071961176664260750) (lf 14227767363) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 42336231399437) (lf 17046683688) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 138001057775643) (lf 6912794663) (lf 6912794663))) (node (node (lf 122893) (lf 3285391) (lf 1107999867609726998) (lf 122893)) (node (lf 135802505339063) (lf 100066027552796) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771141) (lf 98967723868206) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298226494919463764140) (lf 747682759824424974) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 237595) (lf 1008913529518686238) (lf 1062963874557165638) (lf 237595)) (node (lf 4094009373) (lf 9297942726354516951070) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 12080234548) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134705544077493) (lf 1044926383417786406) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005875364007) (lf 98961281540148) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 11677319208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321425) (lf 8855392028460266979400) (lf 15101321425) (lf 15101321425)) (node (lf 16980385985) (lf 1130538761970434152) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 6789068429939049660430) (lf 13355786375)) (node (lf 925737) (lf 1135039055815114787) (lf 925737) (lf 925737)) (node (lf 1062963875027697860) (lf 9371756731943835041836) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13282128667113555558440) (lf 882780298318929928) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5704687637) (lf 3441021) (lf 9076689887159191650340) (lf 5704687637)) (node (lf 35737953558581) (lf 1080949679992717340) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 900815588220796974) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192090799) (lf 747682760227078164) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10551816850382935736334) (lf 109964249595944) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 900806792127774750) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 900819986267308086) (lf 1810525) (lf 1810525)) (node (lf 140204310421687) (lf 1130538758749208632) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57727112241161) (lf 1135007172595253302) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 954863182198259752) (lf 48933166964805) (lf 48933166964805)) (node (lf 106994141370981130044981282) (lf 117661435084876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 6789068426640514777096) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 8560036922513145774088) (lf 77978150488493595035746308)) (node (lf 7315234853) (lf 1144021520621748288) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 1144024264971190312) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 1135039055815114830) (lf 7047258181) (lf 7047258181))) (node (node (lf 13422895236) (lf 3473755) (lf 1098992667818098702) (lf 13422895236)) (node (lf 93091568025198314593222676) (lf 85767141785628) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131956429430984) (lf 8855355984270085161004) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792478797) (lf 137998641561612) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47832447049751) (lf 918841536836894748) (lf 9076843010646034153510) (lf 47832447049751)) (node (lf 516139) (lf 864777994169024542) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 8855401021365870575662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194321) (lf 1130534358420930582) (lf 16175194321) (lf 16175194321))) (node (node (lf 303139) (lf 878307491996762156) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 131951999451166) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 138550679928886) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 972886377069330459) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1089541) (lf 3244337) (lf 972891877848842248) (lf 1089541)) (node (lf 7449468943) (lf 1144026468625399884) (lf 7449468943) (lf 7449468943)) (node (lf 8560262142083443753096) (lf 1144030862041055272) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 9372026971011221946454) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301854223) (lf 3211625) (lf 7969732112650693017622) (lf 5301854223)) (node (lf 9002857884217955877012) (lf 8855220867485170778140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 117659287601196) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057823917) (lf 138004279394316) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3825393673) (lf 107212987236382) (lf 9076861034940148318264) (lf 3825393673)) (node (lf 2056371) (lf 8855211861385427648542) (lf 2056371) (lf 2056371)) (node (lf 123709622509769) (lf 8265006135112823734324) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007157) (lf 1130533259848810532) (lf 2007157) (lf 2007157))) (node (node (lf 125906229436549) (lf 900827139535339566) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 11543085096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587351) (lf 9371909865326282195008) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 138004682899566) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 882796790993436684) (lf 13221798021)) (node (lf 385069) (lf 14362632278) (lf 385069) (lf 385069)) (node (lf 12249052438445024641036) (lf 783720898397323308) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638257831) (lf 85221278056456) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3277173) (lf 9076861016248450646038) (lf 10134659219)) (node (lf 100617327796375) (lf 7822284264148849655836) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 7896026214343152943150) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826572574767) (lf 891797947900542990) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302683) (lf 10940039198) (lf 9076861042636729712710) (lf 1302683)) (node (lf 12953559213) (lf 8264952079822667284510) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 117659824472116) (lf 2056413) (lf 2056413)) (node (lf 1103514964915290292) (lf 1071947981182058534) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1035923583015338118) (lf 1080962874132160564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 900818886352863272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305041) (lf 131954818023496) (lf 15101305041) (lf 15101305041)) (node (lf 139654889996480) (lf 1130537662861443182) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 7969669057857863204878) (lf 11208417415)) (node (lf 3691421747) (lf 16912449603) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556295) (lf 8855256905078282829868) (lf 61028197556295) (lf 61028197556295)) (node (lf 132506789388489) (lf 891797947497889800) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136283283) (lf 3359103) (lf 1071971071530221604) (lf 117110136283283)) (node (lf 3825655849) (lf 116558702215196) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 7822338317239982850094) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773452463) (lf 1130512368053829652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546511) (lf 123151745089571) (lf 10671546511) (lf 10671546511)) (node (lf 4228243487) (lf 8855355976573503766558) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 112162400469046) (lf 6510321693) (lf 6510321693)) (node (lf 140204310192311) (lf 114362363183131) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31338833158153) (lf 918841539252813888) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 1144014369366392872) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876163) (lf 131955086458956) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 6051207670890045292552) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 936849886690082824) (lf 1335429)) (node (lf 130304812884133) (lf 13422362659) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 13690830888) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 1144052852273938510) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3408225) (lf 9076861011850404134926) (lf 13624500363)) (node (lf 134702322573461) (lf 1080949679992406044) (lf 134702322573461) (lf 134702322573461)) (node (lf 7718232147) (lf 954857684640317484) (lf 7718232147) (lf 7718232147)) (node (lf 62129722466349) (lf 137999715434508) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985488007) (lf 954848888547205148) (lf 9002893914660080746552) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 954849988058611742) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 8855446057362144362542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175145169) (lf 1130494776941264932) (lf 16175145169) (lf 16175145169))) (node (node (lf 1351843) (lf 94568939372588) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 139648580960286) (lf 565315) (lf 565315)) (node (lf 6510338127) (lf 918839882334961728) (lf 6510338127) (lf 6510338127)) (node (lf 14020088513050138345532) (lf 1062958374113345606) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 8560262102494514708488) (lf 4630585349)) (node (lf 131403384971431) (lf 1597518) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302214667) (lf 1080987063388209192) (lf 5302214667) (lf 5302214667)) (node (lf 7986815079) (lf 138553498501216) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911367) (lf 3178861) (lf 7969822184643240591382) (lf 96217938911367)) (node (lf 65424767508519) (lf 7084360458003596869660) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 9371954890327439704108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127590605) (lf 138004682096652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5972860937) (lf 810734798842003486) (lf 972891881875374148) (lf 5972860937)) (node (lf 9224227824150015983770) (lf 7084333437505344225310) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123159866687688) (lf 9371810779537410097204) (lf 123159866687688) (lf 123159866687688)) (node (lf 13724936101522781798484) (lf 1130538757407031332) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1026919682161262724) (lf 11678277678) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377215173) (lf 819750793317302312) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 9298239982621621616704) (lf 1843297) (lf 1843297)) (node (lf 17114833137) (lf 1130533263338471512) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 972878680487821324) (lf 4764803079)) (node (lf 532527) (lf 15033983072) (lf 532527) (lf 532527)) (node (lf 114912724082885) (lf 95669054717996) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 1130484879457419272) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3228023) (lf 8560036937906308562980) (lf 14161207443)) (node (lf 135801968320663) (lf 9371810766343270563868) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406036) (lf 7527136368864564609070) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 61030076637231) (lf 138002669092878) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10478164980977407000588) (lf 1134993975838007326) (lf 1108004269548552280) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 7527091324072197799966) (lf 12685058205) (lf 12685058205)) (node (lf 2056415) (lf 9298239976024551850036) (lf 2056415) (lf 2056415)) (node (lf 69826975260759) (lf 1130512370469748792) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31338833174565) (lf 1144013269854871604) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007083520135) (lf 1008905279020367912) (lf 127007083520135) (lf 127007083520135)) (node (lf 1843417) (lf 9372081006510169096264) (lf 1843417) (lf 1843417)) (node (lf 3187075) (lf 891787497707765768) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3539279) (lf 7969741115451901263886) (lf 1122313)) (node (lf 12282388627) (lf 17047249022) (lf 12282388627) (lf 12282388627)) (node (lf 12322848423038629232654) (lf 7527136367765052981292) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 128108541542600) (lf 972852292208517128) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136283269) (lf 3473791) (lf 9076770951952484466724) (lf 117110136283269)) (node (lf 4362543145) (lf 117658213859356) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748167) (lf 9298077843139431333934) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144046262788341934) (lf 1130531059751780372) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14966579343) (lf 327715) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 1008893184392675358) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 1080963973643878454) (lf 8389369933) (lf 8389369933)) (node (lf 1144050111280234678) (lf 972885282054144068) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7046897705) (lf 963875879145463872) (lf 7046897705) (lf 7046897705)) (node (lf 57729259970569) (lf 1008911876090232872) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 9372081008709192351820) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 936831194992132104) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 9076626821371245559816) (lf 1335431)) (node (lf 129754989961386) (lf 112155421147203) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311039013001) (lf 639016) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 9298239993616737894484) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167620109) (lf 3514795) (lf 936838892378947604) (lf 5167620109)) (node (lf 101716973625493) (lf 6420241642551826022428) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 11543363628) (lf 16309199059) (lf 16309199059)) (node (lf 110016824881924623630630956) (lf 107762541953036) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 819742003734659206) (lf 10940022812) (lf 972891881070067768) (lf 819742003734659206)) (node (lf 1548443) (lf 1134993975837786142) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 138550143057966) (lf 6510288983) (lf 6510288983)) (node (lf 7986896979) (lf 891802896575283236) (lf 7986896979) (lf 7986896979))) (node (node (lf 1351717) (lf 1080958479508570156) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 819749693805658152) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 954868679756595264) (lf 8523604055) (lf 8523604055)) (node (lf 16980484285) (lf 1130538759688732742) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 114358738862092) (lf 2483200005)) (node (lf 131404458745999) (lf 139651063988302) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772246155) (lf 16107044904) (lf 15772246155) (lf 15772246155)) (node (lf 7449927751) (lf 139654083887216) (lf 7449927751) (lf 7449927751))) (node (node (lf 95668115988618) (lf 3342701) (lf 7969885235038023893014) (lf 95668115988618)) (node (lf 93696104730989123407855654) (lf 9297969746852769595420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 139649520484396) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007368016167116) (lf 698139315632504846) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261056275651919880) (lf 86866653634590) (lf 8560262135479863541828) (lf 1261056275651919880)) (node (lf 8389140541) (lf 7895990176750040891422) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 112162266251316) (lf 761931) (lf 761931)) (node (lf 134706483601589) (lf 1130511269750145062) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88859811084653856798556166) (lf 1144021519413788718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 95662746484776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 193520556818524) (lf 1080973869248528456) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114734785) (lf 1130533264412213352) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 129756331606028) (lf 4765048839)) (node (lf 7583834157) (lf 1144037463741677664) (lf 7583834157) (lf 7583834157)) (node (lf 130306960662733) (lf 8264952087519248678956) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908841) (lf 747682759421771784) (lf 1908841) (lf 1908841))) (node (node (lf 5704425491) (lf 3219847) (lf 9002839860469435924516) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 112160655638556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 8855301942174068244526) (lf 1761367) (lf 1761367)) (node (lf 69826438094895) (lf 1130533258372415502) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14832345237) (lf 107213926793256) (lf 1108015264664830060) (lf 14832345237)) (node (lf 16980091037) (lf 7527136360068471586846) (lf 16980091037) (lf 16980091037)) (node (lf 1728667) (lf 7527136373262611120182) (lf 1728667) (lf 1728667)) (node (lf 69826975031351) (lf 1130531062167699512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2751782921) (lf 1080963977066709046) (lf 2751782921) (lf 2751782921)) (node (lf 1035937878814244998) (lf 1144013269854748712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942183) (lf 13690847308) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 6789041405042750504968) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598025) (lf 3359063) (lf 8781478919489890746382) (lf 598025)) (node (lf 1482805) (lf 7526983236581629083676) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 9371810775139363586092) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960235) (lf 1130531058946473992) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087049461892) (lf 711654507528044572) (lf 7969822193439333613606) (lf 954862087049461892)) (node (lf 12416630964) (lf 131951865233436) (lf 12416630964) (lf 12416630964)) (node (lf 135804250415303) (lf 1080959575597367342) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584211053) (lf 1130494776001740822) (lf 7584211053) (lf 7584211053))) (node (node (lf 15101075615) (lf 138551552344104) (lf 15101075615) (lf 15101075615)) (node (lf 12819292319) (lf 1144001175227056158) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 116560447045686) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 1062957274601717828) (lf 2056315) (lf 2056315))) (node (node (lf 11745468587) (lf 1008913531800387648) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 1144019866924613672) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 1144030862041055310) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 6789140484234552836104) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 7231871349203642138632) (lf 286725)) (node (lf 15771984011) (lf 13087801408) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 1080973869248479272) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 15033172046) (lf 1876069) (lf 1876069))) (node (node (lf 109960357789828) (lf 3359067) (lf 972891878251495438) (lf 109960357789828)) (node (lf 93089501971846011145191444) (lf 864776894657396764) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 918828887218683948) (lf 123159329734856) (lf 123159329734856)) (node (lf 15772246187) (lf 1130538755527983112) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 878307490923020316) (lf 1044949473900167206) (lf 3691241495)) (node (lf 499739) (lf 774706000279437342) (lf 499739) (lf 499739)) (node (lf 135804653068487) (lf 116559910174766) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107217) (lf 1130522263792844822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033958558) (lf 878300894926897196) (lf 15033958558) (lf 15033958558)) (node (lf 1581121) (lf 9298122870339612098590) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 123157516910646) (lf 14832803997) (lf 14832803997)) (node (lf 2056435) (lf 1130538759554515012) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3309863) (lf 936857583271591944) (lf 1335443)) (node (lf 3154468879) (lf 13690830915) (lf 3154468879) (lf 3154468879)) (node (lf 8560226109437932765320) (lf 1080980466318344232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 123159664394326) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301723147) (lf 3260771) (lf 6789140491931134230550) (lf 5301723147)) (node (lf 9002857885867424759972) (lf 783712102304301084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 9298113870836938735660) (lf 1744981) (lf 1744981)) (node (lf 139104127639725) (lf 118757658394636) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675913) (lf 1144000075715338268) (lf 8560262128882793775160) (lf 1543675913)) (node (lf 2056383) (lf 774706002561171486) (lf 2056383) (lf 2056383)) (node (lf 6510288969) (lf 7527136372163099492404) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 1044925283906158628) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 1135014320024813612) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 954857684640038952) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321431) (lf 8855392024062220468288) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 127557308735592) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 972859988789870604) (lf 13221568645)) (node (lf 1071961176664227982) (lf 14228676692) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59929625468997) (lf 1144052852273938472) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040927463) (lf 16846028827) (lf 16040927463) (lf 16040927463))) (node (node (lf 122889) (lf 3482023) (lf 8560262110191096102934) (lf 122889)) (node (lf 101717107859607) (lf 9297978754052024352796) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 7527091332868290822190) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298240007367613317292) (lf 1130494775464869902) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 253979) (lf 1080950779504255006) (lf 1107999870830952518) (lf 253979)) (node (lf 8389107757) (lf 9371729702649489375262) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 1135006070466002996) (lf 1827037) (lf 1827037)) (node (lf 1135041812513980628) (lf 1130531060959739942) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 127005338427527) (lf 954862087988478004) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 1144009971319816232) (lf 1630279) (lf 1630279)) (node (lf 1843423) (lf 116561655005256) (lf 1843423) (lf 1843423)) (node (lf 16175079617) (lf 1071986464089030764) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 10134610055) (lf 3375437) (lf 6789077437138304417806) (lf 10134610055)) (node (lf 925761) (lf 1135039060579942512) (lf 925761) (lf 925761)) (node (lf 1062970472298815690) (lf 7527091331768779194412) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13282160193960348811304) (lf 882790748243132424) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 46732801187861) (lf 3473789) (lf 972891879727890468) (lf 46732801187861)) (node (lf 31339772813353) (lf 10469621788) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426781003847) (lf 7822320302841473335342) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192058031) (lf 1130504671472320532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10551960965571011592206) (lf 112163272884264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 109961766567966) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 109963377180726) (lf 6510321749) (lf 6510321749)) (node (lf 135805995245751) (lf 891820483057057819) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825541157) (lf 1144014371850010678) (lf 3825541157) (lf 3825541157)) (node (lf 57729259987013) (lf 1008906378532012072) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 9298122895628379537484) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 936830095480487944) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 9076545756577952743432) (lf 1106053)) (node (lf 7315234829) (lf 918844288233209928) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013061) (lf 954875276826345512) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 1144046255204073550) (lf 7047258149) (lf 7047258149))) (node (node (lf 80396297311661228071944203) (lf 3490139) (lf 1107999867072856078) (lf 80396297311661228071944203)) (node (lf 101716973740197) (lf 954848888546983964) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 112161729380396) (lf 1728595) (lf 1728595)) (node (lf 68726792478765) (lf 85222217662476) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615985488019) (lf 85767142006812) (lf 9076861025044543668262) (lf 100615985488019)) (node (lf 516123) (lf 900806791724859422) (lf 516123) (lf 516123)) (node (lf 9076798002144061571222) (lf 117659421818926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177961) (lf 1130537656955863062) (lf 16175177961) (lf 16175177961))) (node (node (lf 319523) (lf 900827139401121836) (lf 319523) (lf 319523)) (node (lf 12953559225) (lf 9298239963929923944478) (lf 12953559225) (lf 12953559225)) (node (lf 9298167940976408625308) (lf 139650191573046) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14020088513050675347548) (lf 972886381565771846) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 872488965) (lf 3375413) (lf 1044949471886901256) (lf 872488965)) (node (lf 61027123585063) (lf 116553870327843) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663051) (lf 1080981565829988392) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 138552827412566) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301985295) (lf 3228009) (lf 9076536757075279380502) (lf 5301985295)) (node (lf 9002857885867424645268) (lf 95667980976156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 9371909854331165917228) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091597) (lf 129752774836236) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5972877321) (lf 774708756708950046) (lf 936857587298123844) (lf 5972877321)) (node (lf 1400987) (lf 94568603549726) (lf 1400987) (lf 1400987)) (node (lf 123709622493385) (lf 8855301945472603127860) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329415253) (lf 1071946881670430756) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810742502000967812) (lf 918841538044854318) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 1135001672419213352) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 123158187999296) (lf 14967038111) (lf 14967038111)) (node (lf 17114783983) (lf 138005085552756) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 882795696851320965) (lf 3547567) (lf 972868784883023884) (lf 882795696851320965)) (node (lf 7583686701) (lf 14362001475) (lf 7583686701) (lf 7583686701)) (node (lf 12249124496039062568972) (lf 7822203208151649861676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577847527) (lf 137997836189704) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3309941) (lf 6789149506826970382372) (lf 12013707411)) (node (lf 135801968418983) (lf 8855301932278463594524) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 8264961095818015064110) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856700463) (lf 1130512367651176462) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 10603749406) (lf 1044953874765250648) (lf 1269907)) (node (lf 12953559197) (lf 8855247890182446678046) (lf 12953559197) (lf 12953559197)) (node (lf 1810587) (lf 123157382692916) (lf 1810587) (lf 1810587)) (node (lf 9298262528114529304756) (lf 1130534359494672422) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1035927981061849222) (lf 12080930868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 98961281417256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843421) (lf 9372026963314640552008) (lf 1843421) (lf 1843421)) (node (lf 1144052859925168320) (lf 1130538762373087342) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 9076473702282449567758) (lf 13355901063)) (node (lf 12282405043) (lf 16913031292) (lf 12282405043) (lf 12282405043)) (node (lf 43435743043599) (lf 100067101294636) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080992019110461640) (lf 1130512367248523272) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516339626117) (lf 3383707) (lf 1098992669294493732) (lf 99516339626117)) (node (lf 35737953542185) (lf 9298113862040845713436) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151174) (lf 7896125293534955274286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144046262788374758) (lf 138002669142036) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12819095703) (lf 123158389325864) (lf 12819095703) (lf 12819095703)) (node (lf 8523341871) (lf 112160789856286) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 9298077847537477845046) (lf 6241820749) (lf 6241820749)) (node (lf 135805189939383) (lf 114362363895876) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57728185999397) (lf 105558351306816) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 918839882200645672) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 9298239989218691383372) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 6124994647185017716744) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 7969822176946659196936) (lf 1597573)) (node (lf 103365704237220) (lf 13422362691) (lf 103365704237220) (lf 103365704237220)) (node (lf 119310502109321) (lf 117653516173352) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 117661971955796) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820593553129611) (lf 3440993) (lf 6789077440436839301140) (lf 909820593553129611)) (node (lf 103916265447589) (lf 10469310492) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151123) (lf 963864884029276204) (lf 5839151123) (lf 5839151123)) (node (lf 68726792429645) (lf 91269867290636) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118208171532423) (lf 1008892084880957468) (lf 936857586492817464) (lf 118208171532423)) (node (lf 1564861) (lf 1008893184392364062) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 123156980039726) (lf 1777753) (lf 1777753)) (node (lf 1085498367919587536) (lf 1130504672546062372) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1368227) (lf 107213927071788) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 9372080983420424912926) (lf 581699) (lf 581699)) (node (lf 8523620447) (lf 7822338327135587500096) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 1130533262130511942) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 9076770936559321677832) (lf 1409392645)) (node (lf 131403384971407) (lf 138546787237955) (lf 131403384971407) (lf 131403384971407)) (node (lf 99740291179273090748661770) (lf 15033172008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 139653010145376) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 3195245) (lf 9076626829067826954262) (lf 783713206178758790)) (node (lf 65424767508503) (lf 810733700068573212) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 131952938975276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127590573) (lf 134150821412876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5973155861) (lf 864777994370547742) (lf 1044949475913433156) (lf 5973155861)) (node (lf 4362575925) (lf 7379481342685233922078) (lf 4362575925) (lf 4362575925)) (node (lf 123159866671304) (lf 109963242962996) (lf 123159866671304) (lf 123159866671304)) (node (lf 13724904574675183108148) (lf 828753601303609382) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1368103) (lf 11677491246) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 864786790262095912) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 138551351017536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114833121) (lf 1130534362850115672) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 114362497417228) (lf 4764852231)) (node (lf 925743) (lf 1135030259721961539) (lf 925743) (lf 925743)) (node (lf 130306155323595) (lf 9297942734051098345516) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 1130485978969063432) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 936849888569131044) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 109961632350236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 864786791201767470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438291535) (lf 972862741193359374) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10478164998020038606868) (lf 1135014319085289502) (lf 1062977069367787624) (lf 10478164998020038606868)) (node (lf 16980091061) (lf 819741998834958366) (lf 16980091061) (lf 16980091061)) (node (lf 1826971) (lf 9372026952319524274228) (lf 1826971) (lf 1826971)) (node (lf 69826975260727) (lf 138002669436984) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 22542605918217) (lf 864791188510081078) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 1080962874132037672) (lf 127008023044231) (lf 127008023044231)) (node (lf 1843409) (lf 954875276826361932) (lf 1843409) (lf 1843409)) (node (lf 3195139) (lf 114358336192520) (lf 3195139) (lf 3195139)))) (node (node (node (lf 73735) (lf 3162451) (lf 8560036925811680657422) (lf 73735)) (node (lf 16308953267) (lf 1144052854756982908) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879339945998) (lf 8265006130714777223212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957033582792) (lf 972862740790706184) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 810733704834072708) (lf 3506559) (lf 9076861023945032040484) (lf 810733704834072708)) (node (lf 106115288719541) (lf 9371909845535072895004) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748119) (lf 954858784151945262) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144045712696983726) (lf 1130533258775068692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8191210140077751713934) (lf 1335336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 1080950779504345118) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 12214452278) (lf 6241755165) (lf 6241755165)) (node (lf 1112522164304265398) (lf 1130522266879852612) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7046766601) (lf 963877535526600768) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745161) (lf 1080969471201902632) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892515) (lf 1080980466318344270) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 7969669054559328321544) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 7305793433487435923464) (lf 1597575)) (node (lf 1062952877763674276) (lf 112163272900684) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 138546787237928) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 9372026969911710318676) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167751181) (lf 3539297) (lf 936849887495389204) (lf 5167751181)) (node (lf 134702591025317) (lf 7527046286976412385308) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 1135001672419491884) (lf 14295916691) (lf 14295916691)) (node (lf 110016382146554406048989228) (lf 108862053597196) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963857191810515078) (lf 10469531676) (lf 1044949475108126776) (lf 963857191810515078)) (node (lf 2056381) (lf 1144001175226744862) (lf 2056381) (lf 2056381)) (node (lf 5973401673) (lf 139649654702126) (lf 5973401673) (lf 5973401673)) (node (lf 16577896691) (lf 1130512369127571492) (lf 16577896691) (lf 16577896691))) (node (node (lf 29140078370853) (lf 1080971124496269356) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 864785690750451752) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 1008911876090347584) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 118761215164443) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 972855590743293964) (lf 4630683653)) (node (lf 855780147877691534) (lf 1080980466318344259) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1053954476615417994) (lf 1135039055815114792) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 139654889193596) (lf 7449927719) (lf 7449927719))) (node (node (lf 95668115988614) (lf 3162479) (lf 8560181045397803286550) (lf 95668115988614)) (node (lf 93696104730989123407855638) (lf 9371756723147742019612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 9372080991117006307372) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298240007368016167084) (lf 698140415144149006) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1261056277933637652) (lf 107212987547678) (lf 9076861041537218084932) (lf 1261056277933637652)) (node (lf 4094074925) (lf 8264925058224903012382) (lf 4094074925) (lf 4094074925)) (node (lf 778323) (lf 9298077846437966217268) (lf 778323) (lf 778323)) (node (lf 139104664461525) (lf 1130512369261789222) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88859811120682653817520134) (lf 900818886352986164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 954858784151683112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556818520) (lf 13422411848) (lf 193520556818520) (lf 193520556818520)) (node (lf 17114603713) (lf 1071984265065775208) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 130855843250188) (lf 9597689991)) (node (lf 925741) (lf 16107462768) (lf 925741) (lf 925741)) (node (lf 130306960629957) (lf 8855247897879028072492) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960349040712) (lf 1130494775062216712) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1946329093) (lf 3375485) (lf 936856485638996004) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 9298077833243826683932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 105564793733166) (lf 52232775720983) (lf 52232775720983)) (node (lf 110621361578709332567834702) (lf 1071941932995690510) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 990895282651873428) (lf 107214061027368) (lf 9076843038133824847960) (lf 990895282651873428)) (node (lf 4362592311) (lf 8265006123018195828766) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 7822284278442500816950) (lf 2056395) (lf 2056395)) (node (lf 13798732086116386390070) (lf 1130533261190987832) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7046766631) (lf 12215148598) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 900819985864507432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843843) (lf 1135019264605536332) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 936826796945555464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899282953) (lf 3408215) (lf 8781532962685419290638) (lf 4899282953)) (node (lf 31339638464533) (lf 7895918118056491204636) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579145) (lf 7527172396562072010796) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906726091) (lf 1130533257969762312) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087519248516) (lf 774708756574732316) (lf 8560118003799113007142) (lf 954862087519248516)) (node (lf 12886417590) (lf 9372026939125384740892) (lf 12886417590) (lf 12886417590)) (node (lf 119311441649815) (lf 11677581358) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584211049) (lf 1130504671606538262) (lf 7584211049) (lf 7584211049))) (node (node (lf 15101075613) (lf 139646432772131) (lf 15101075613) (lf 15101075613)) (node (lf 17114325175) (lf 116558836432926) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 9371900852629469298742) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 1130533261996294212) (lf 1024123) (lf 1024123))) (node (node (lf 11611234443) (lf 1080969471201902627) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 918844280247222312) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 1080981565829988430) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 936838891573641224) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 936839991085285384) (lf 90119)) (node (lf 1417261) (lf 1135012667535679552) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 13422362664) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 1144037459110920270) (lf 7315726437) (lf 7315726437))) (node (node (lf 109960357789828) (lf 3391835) (lf 1044949472289554446) (lf 109960357789828)) (node (lf 93091568025198314593337364) (lf 900805692213231644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131955422757064) (lf 7822338316140471222316) (lf 131955422757064) (lf 131955422757064)) (node (lf 9224444023324234301610) (lf 85221680726028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5838725143) (lf 900827138327379996) (lf 1071971071664439334) (lf 5838725143)) (node (lf 1007677) (lf 783713199668396062) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 9298113871936450363438) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194345) (lf 1130531059885998102) (lf 16175194345) (lf 16175194345))) (node (node (lf 15033958556) (lf 819749701120606252) (lf 15033958556) (lf 15033958556)) (node (lf 1441187619047702584) (lf 9371909846634584522782) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 9371954895824997842998) (lf 16980353229) (lf 16980353229)) (node (lf 2056427) (lf 114362498113606) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3326247) (lf 7969885227341442498568) (lf 1597587)) (node (lf 3154436111) (lf 13691805772) (lf 3154436111) (lf 3154436111)) (node (lf 8560262138234951729288) (lf 14227767336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 131955757547606) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301723143) (lf 3342691) (lf 7305649325995941199894) (lf 5301723143)) (node (lf 9002857885867424759956) (lf 7895990175650529263644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 9371900847131911159852) (lf 48933972369477) (lf 48933972369477)) (node (lf 130307900154029) (lf 138003205521420) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825393685) (lf 1144021518205829148) (lf 9076770962947600744504) (lf 3825393685)) (node (lf 1466539) (lf 7895981169550786134046) (lf 1466539) (lf 1466539)) (node (lf 123709622509781) (lf 864790089736650804) (lf 123709622509781) (lf 123709622509781)) (node (lf 16309182643) (lf 1130531060825522212) (lf 16309182643) (lf 16309182643))) (node (node (lf 125906229502117) (lf 1144021519279570988) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 963864884028997672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114603743) (lf 116561118134336) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 138004280246376) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 747687700647411724) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 1135023665269669972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 7084333445201925619756) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 138003205521435) (lf 16577798375) (lf 16577798375))) (node (node (lf 106505) (lf 3178869) (lf 8707836062781040951318) (lf 106505)) (node (lf 135802102669479) (lf 7527136358968959959068) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 819750794927980590) (lf 134704738771093) (lf 134704738771093)) (node (lf 1957999) (lf 882790748645785614) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 1080971123556745246) (lf 8560262136579375169606) (lf 221195)) (node (lf 8389107741) (lf 7527082316872943042590) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 1144013269854961716) (lf 1810643) (lf 1810643)) (node (lf 1135041812513980596) (lf 1062940781927301158) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 819750800901554310) (lf 1008905279020490804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834058006599) (lf 819754091852234792) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305049) (lf 117661166649416) (lf 15101305049) (lf 15101305049)) (node (lf 139654890127584) (lf 1130534364192292972) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 7305586271203111387150) (lf 11208351879)) (node (lf 11216124835161132335144) (lf 1144046255204073507) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1062970472097464516) (lf 819749695416352812) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13282160193960214593576) (lf 1130511267736879112) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 99516339626131) (lf 3506557) (lf 1044949473765949476) (lf 99516339626131)) (node (lf 3825655861) (lf 1134992876326469660) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 109962840309806) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203907735727) (lf 1130511268542185492) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10551960982613777399830) (lf 5234819107) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 7822338308443889827870) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 8265060179407863906358) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323415) (lf 891820488761327684) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 2751766537) (lf 1144014369366499382) (lf 2751766537) (lf 2751766537)) (node (lf 40136939708425) (lf 12214255656) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 123158993305676) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 7969660047360073564168) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 7231952413996934955016) (lf 1138821)) (node (lf 59926403915789) (lf 109964249645128) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 1008918473160097832) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 16912449614) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3318163) (lf 8781623034677966864398) (lf 11476787339)) (node (lf 99517816152213) (lf 963856087935942684) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 9298077842039919706156) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930637) (lf 137998775795724) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171532435) (lf 107212853329948) (lf 936856486981173304) (lf 118208171532435)) (node (lf 1007679) (lf 918821190502776862) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 9298122879135705120814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507057856721) (lf 1130538756467507222) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 352291) (lf 918828892922937388) (lf 352291) (lf 352291)) (node (lf 1581245) (lf 9372026940224896368670) (lf 1581245) (lf 1581245)) (node (lf 1826911) (lf 9372080996614564446262) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 1130522267014070342) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 1062963870396416008) (lf 1409359877)) (node (lf 61026049777679) (lf 1335374) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 14362001448) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 139652339056726) (lf 1892455) (lf 1892455))) (node (node (lf 43433863667727) (lf 3309929) (lf 7305739397988488773654) (lf 43433863667727)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 123156845821996) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104396091565) (lf 138004547862540) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5973155863) (lf 878296495940796446) (lf 7969885260326791331908) (lf 5973155863)) (node (lf 2056363) (lf 9297933719155262193694) (lf 2056363) (lf 2056363)) (node (lf 1008925627905638600) (lf 105565196386356) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329415221) (lf 1130534359360454692) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1026919682631049378) (lf 107214061289518) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 1144008871808172072) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 9371954901322555981888) (lf 17114587295) (lf 17114587295)) (node (lf 17114718431) (lf 138005219770486) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1044926379994693644) (lf 1105927)) (node (lf 4362461225) (lf 1144031966183538774) (lf 4362461225) (lf 4362461225)) (node (lf 12249124504285601153036) (lf 7895990184446622285868) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911047) (lf 698136016694919176) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3162487) (lf 936839992964333604) (lf 14161191059)) (node (lf 135801968418967) (lf 105563585773596) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 100067235512366) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438324303) (lf 114358738968590) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 13087522846) (lf 1062968273274765400) (lf 1269899)) (node (lf 16980123837) (lf 98966650126366) (lf 16980123837) (lf 16980123837)) (node (lf 1827027) (lf 9371954894725486215220) (lf 1827027) (lf 1827027)) (node (lf 1135041811574325428) (lf 1130537658029604902) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8486322024707295297670) (lf 12080144436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 954862082686615592) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101272273) (lf 138551887888456) (lf 15101272273) (lf 15101272273)) (node (lf 139654084690112) (lf 747672307484426248) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 936838891976294414) (lf 13356032135)) (node (lf 12148170899) (lf 17046986878) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 9297978762848117375020) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957033582820) (lf 114359612276744) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 117108525670533) (lf 3408255) (lf 1107999868549251108) (lf 117108525670533)) (node (lf 4362543157) (lf 9371900838335818137628) (lf 4362543157) (lf 4362543157)) (node (lf 103366625961301253300994070) (lf 8265060175009817395246) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1080995317913796782) (lf 972862741596012564) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14966579351) (lf 131948911853603) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 9298077834343338311710) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 963870381587415094) (lf 8389369941) (lf 8389369941)) (node (lf 1144050111280365782) (lf 138002669535300) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 57727112224777) (lf 107215269249088) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 105558351282216) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925351) (lf 138552156323916) (lf 1925351) (lf 1925351)) (node (lf 3391755) (lf 6789077433839769534472) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 8560117987306438590472) (lf 1138823)) (node (lf 1062952877763674276) (lf 13423370312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 123151745400872) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 123159530176596) (lf 7852564517) (lf 7852564517))) (node (node (lf 1946263563) (lf 3473761) (lf 936831195797438484) (lf 1946263563)) (node (lf 103916265447573) (lf 1134992876326158364) (lf 103916265447573) (lf 103916265447573)) (node (lf 102158438002440724053245970) (lf 1008900880974069804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68726792233005) (lf 137999849668620) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782210711) (lf 1080949679992627228) (lf 7969885253729721565240) (lf 118209782210711)) (node (lf 1548467) (lf 1080950779504033822) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 131953073193006) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 882795697320525860) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 954857689941966892) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 783720896249823272) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 112163071557696) (lf 6510338079) (lf 6510338079)) (node (lf 16980549869) (lf 1130534361642156102) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 9076861008551869251592) (lf 2483134469)) (node (lf 131404458746023) (lf 138551552344142) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 1135030259721961512) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 9372081019704308629600) (lf 7047274535) (lf 7047274535))) (node (node (lf 86871016292486) (lf 3244397) (lf 936856484699471894) (lf 86871016292486)) (node (lf 65424633159703) (lf 8855247889082935050268) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 9372026947921477763116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 130307497500845) (lf 138005084798988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5973155849) (lf 878307491057238046) (lf 1062963874422947908) (lf 5973155849)) (node (lf 4362575917) (lf 7527055295275178770462) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 8265060178308352278580) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 1130504672680280102) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88858040197222780681601030) (lf 13087653934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 900815587817930792) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 139650862661696) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114833089) (lf 1130537661385048152) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 118761215164428) (lf 2617434119)) (node (lf 368681) (lf 1144037461594194016) (lf 368681) (lf 368681)) (node (lf 130305886871749) (lf 9371729710346070769708) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 738675560167014408) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3449251) (lf 7969822192339821985828) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8265060165114212745244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 7822284274044454305838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438291503) (lf 1130531059349127182) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10478164998020038606860) (lf 1144021518340046878) (lf 1071984268622545000) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 8264961087021922041886) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 138550545711156) (lf 1728715) (lf 1728715)) (node (lf 69826975162455) (lf 1130522266074546232) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 57727112241189) (lf 878307492667850806) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789314) (lf 12080021544) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 843877) (lf 963882476215320652) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 972852292208394248) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73733) (lf 3391829) (lf 936849887092736014) (lf 73733)) (node (lf 16308920467) (lf 1144052852273938499) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879339913230) (lf 105564659515436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 131957033566408) (lf 1130522262853320712) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 954848892909928580) (lf 3539327) (lf 7231952430489609371686) (lf 954848892909928580)) (node (lf 105565532897460) (lf 123155772080156) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881991) (lf 963865983540903982) (lf 122610110881991) (lf 122610110881991)) (node (lf 1974385) (lf 1130534358286712852) (lf 1974385) (lf 1974385))) (node (node (lf 12953313437) (lf 548904) (lf 12953313437) (lf 12953313437)) (node (lf 17114341567) (lf 10603839518) (lf 17114341567) (lf 17114341567)) (node (lf 8389369885) (lf 1135007169977630774) (lf 8389369885) (lf 8389369885)) (node (lf 1144050110474928310) (lf 1044942876092203076) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 57728185999369) (lf 1008911880586788928) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101460469257547055112) (lf 12885426216) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1990891) (lf 14227767374) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 8559964864919107715080) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 936856483759947784) (lf 1204363)) (node (lf 129754989961380) (lf 954875276826345539) (lf 129754989961380) (lf 129754989961380)) (node (lf 128107668906121) (lf 139646433083432) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 138552693194836) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3162467) (lf 7969822183543728963604) (lf 42334217805837)) (node (lf 134702591025301) (lf 94568469331996) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 1144008871808450604) (lf 16309215443) (lf 16309215443)) (node (lf 132507057873101) (lf 138001997414412) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963870386419851410) (lf 13087506460) (lf 1071971072872398904) (lf 963870386419851410)) (node (lf 1564851) (lf 6420241643651337650206) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 9372080992216517935150) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443662547) (lf 114360216412196) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274378863047984037892) (lf 11544059948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 900814488306286632) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 1080969471202017344) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 118761215713368) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 972858889278226444) (lf 4630814725)) (node (lf 1071961176664260774) (lf 1080980471888609364) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1679437) (lf 1144046255204073512) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 137998641618964) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 3211631) (lf 972891878788366358) (lf 783713206178758790)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 7084360467899201519662) (lf 117112149942421) (lf 117112149942421)) (node (lf 8855504637150434525356) (lf 738675560569667598) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056277933637640) (lf 954849988058832926) (lf 972891882009591878) (lf 1261056277933637640)) (node (lf 4094074909) (lf 8855220868584682405918) (lf 4094074909) (lf 4094074909)) (node (lf 778315) (lf 1008905279020580916) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 138002669289510) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120685952352403462) (lf 918833285130903604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 963865983540641832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556802136) (lf 1135017065582280776) (lf 193520556802136) (lf 193520556802136)) (node (lf 16980517089) (lf 1130534363923857512) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 1108004263508508684) (lf 10134560903)) (node (lf 532521) (lf 16107044931) (lf 532521) (lf 532521)) (node (lf 8707854109071898132676) (lf 98967589650476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960349040680) (lf 828747552714588168) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3557007381) (lf 3391869) (lf 936857585150640164) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 9371864809538799108124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 9298023799943902789678) (lf 65426915254343) (lf 65426915254343)) (node (lf 110621361578709332567834670) (lf 1130534357884059662) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302559) (lf 105564055535656) (lf 9076861052532334362712) (lf 1302559)) (node (lf 4362592303) (lf 8855301933377975222302) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 8265006136212335362102) (lf 1663131) (lf 1663131)) (node (lf 13798700558169410289718) (lf 1130534360702631992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31338833174537) (lf 12214362166) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 918834384642424872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 876611) (lf 116561923440716) (lf 876611) (lf 876611)) (node (lf 3326211) (lf 7969633025762309292040) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4899282953) (lf 3424599) (lf 936857583674245134) (lf 4899282953)) (node (lf 64325255864357) (lf 86871887822876) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353741) (lf 900814488709169196) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906726059) (lf 1071941932593037320) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 878296495806578716) (lf 9002839861568947552294) (lf 1237015)) (node (lf 12886417588) (lf 138548935098396) (lf 12886417588) (lf 12886417588)) (node (lf 135804250415255) (lf 1135002771931119662) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584194665) (lf 1130511268676403222) (lf 7584194665) (lf 7584194665))) (node (node (lf 12886196380) (lf 139651063988264) (lf 12886196380) (lf 12886196380)) (node (lf 12819226783) (lf 9371900839435329765406) (lf 12819226783) (lf 12819226783)) (node (lf 15101304989) (lf 117659958689846) (lf 15101304989) (lf 15101304989)) (node (lf 1040507) (lf 1071964473856475204) (lf 1040507) (lf 1040507))) (node (node (lf 15772000427) (lf 1080969474624847936) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 109956397858856) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 14362001486) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 7969732104954111623176) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548871) (lf 3359007) (lf 7969741112153366380552) (lf 548871)) (node (lf 3020201997) (lf 1144019866924638272) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125705) (lf 1135017065582231592) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 16107044942) (lf 7852597349) (lf 7852597349))) (node (node (lf 13422895238) (lf 3440987) (lf 1071971070053826574) (lf 13422895238)) (node (lf 93091568007182266614972436) (lf 918820090991149084) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131956429430988) (lf 8265060173910305767468) (lf 131956429430988) (lf 131956429430988)) (node (lf 1941613) (lf 85222083428364) (lf 1941613) (lf 1941613))) (node (node (lf 5838921751) (lf 918820090991370268) (lf 8560262118987189125158) (lf 5838921751)) (node (lf 516147) (lf 819741997224230942) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 9371900848231422787630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192074449) (lf 1130533258909286422) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1335331) (lf 864785697394393132) (lf 1335331) (lf 1335331)) (node (lf 12953575609) (lf 123155906297886) (lf 12953575609) (lf 12953575609)) (node (lf 14832738461) (lf 131953610063926) (lf 14832738461) (lf 14832738461)) (node (lf 2072701) (lf 138002669551686) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 8560181037701221892104) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 1135019269370642508) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443769480) (lf 1135023662652096552) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 9298239994716249522262) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154370575) (lf 3178857) (lf 936838892513165334) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158341) (lf 8855401020266358947884) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057823949) (lf 127553751547916) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972877333) (lf 86865915215902) (lf 9003056044246666379320) (lf 5972877333)) (node (lf 1466523) (lf 8264916051025648255006) (lf 1466523) (lf 1466523)) (node (lf 119311441764553) (lf 7822284277342989189172) (lf 119311441764553) (lf 119311441764553)) (node (lf 9224480056519836713138) (lf 1062939682415673380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125905692565637) (lf 878301994572759086) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 1008900880973791272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321375) (lf 117660629778496) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544365527102) (lf 138004548681836) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 114360215437324) (lf 13221666949)) (node (lf 4362461229) (lf 1135023667417153620) (lf 4362461229) (lf 4362461229)) (node (lf 12249124504285601153092) (lf 7527055302971760164908) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638257863) (lf 138005084799003) (lf 15638257863) (lf 15638257863))) (node (node (lf 149534520999944) (lf 3195253) (lf 9076843001849941131286) (lf 149534520999944)) (node (lf 135802102669463) (lf 864776895597117468) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 7822239238048180518958) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826572574799) (lf 1130511268139532302) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1286299) (lf 10603487262) (lf 9076843028238220197958) (lf 1286299)) (node (lf 12953559221) (lf 810734799580200990) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 116560312827956) (lf 1810635) (lf 1810635)) (node (lf 1135041812513849524) (lf 1130533259983028262) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1035927981531652258) (lf 1008913530995081268) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217785703672605851654) (lf 864790088797028392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305049) (lf 123158724870216) (lf 15101305049) (lf 15101305049)) (node (lf 139654890127552) (lf 1130537662727225452) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 936831195394785294) (lf 13355835527)) (node (lf 1466419) (lf 16912769148) (lf 1466419) (lf 1466419)) (node (lf 1062970472298815684) (lf 8264961094718503436332) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132506789404873) (lf 891787497707888648) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108525670547) (lf 3539325) (lf 1062963872275464228) (lf 117108525670547)) (node (lf 4362543159) (lf 1144000075715428380) (lf 4362543159) (lf 4362543159)) (node (lf 65427317907527) (lf 9298059828740921819182) (lf 65427317907527) (lf 65427317907527)) (node (lf 140203773485231) (lf 891797948303196180) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10551960982613777399822) (lf 116561319460904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 8265060166213724373022) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 8855355989767643299894) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323383) (lf 1130512371275055172) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7046766629) (lf 918839882200670272) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745223) (lf 1135007169977434152) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 9371954907919625748556) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 9002677715489687502856) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 7305739390291907379208) (lf 1204357)) (node (lf 130303739125925) (lf 1080973874818842696) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 1080976068271767592) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 17046683726) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3375457) (lf 9076770939857856561166) (lf 13624270987)) (node (lf 134702322573477) (lf 1008892084880736284) (lf 134702322573477) (lf 134702322573477)) (node (lf 7718215763) (lf 9371864818334892130348) (lf 7718215763) (lf 7718215763)) (node (lf 68727060930605) (lf 90170355646476) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145171) (lf 954852741669879836) (lf 7969876246530466807864) (lf 118209782145171)) (node (lf 417819) (lf 86866653413406) (lf 417819) (lf 417819)) (node (lf 9076798002144061472918) (lf 9371909855430677545006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175177937) (lf 747687708499165220) (lf 16175177937) (lf 16175177937))) (node (node (lf 417827) (lf 918841537910636588) (lf 417827) (lf 417827)) (node (lf 1581241) (lf 138549069316126) (lf 1581241) (lf 1581241)) (node (lf 6510338135) (lf 109964048269376) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 1130531063107223622) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 1071971069651173384) (lf 2483101701)) (node (lf 96218744414351) (lf 639043) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167996939) (lf 1144031961552699432) (lf 5167996939) (lf 5167996939)) (node (lf 7449944167) (lf 131956428636256) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 3342697) (lf 936849887629606934) (lf 96217938911371)) (node (lf 31339772698647) (lf 9371729701549977747484) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 9298167914032467279916) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057627309) (lf 130852286480396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3825377289) (lf 878297595452440606) (lf 8560181070686570725444) (lf 3825377289)) (node (lf 2056347) (lf 9371720695450234617886) (lf 2056347) (lf 2056347)) (node (lf 123159866687700) (lf 9298023803242437673012) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727329169461) (lf 1130537657895387172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1026915284114751620) (lf 963877534318641198) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 810743593928343592) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144037465621446814) (lf 131954281152576) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9408965512754617893054) (lf 1130531064315183192) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 114361557778444) (lf 2617319431)) (node (lf 385065) (lf 15033172035) (lf 385065) (lf 385065)) (node (lf 12249124504285601103884) (lf 8264925065921484406828) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911015) (lf 1130481580922486792) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3211639) (lf 7969741127546529169444) (lf 12013723795)) (node (lf 135802505322663) (lf 9298023790048298139676) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 9371765740242601426990) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826438324271) (lf 114359612325902) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1286173) (lf 1134996726899245086) (lf 1071975472529522776) (lf 1286173)) (node (lf 12685058221) (lf 9297969747952281223198) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 131953475846196) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 1130511270958104632) (lf 2023543) (lf 2023543))) (node (node (lf 2751782949) (lf 13087703092) (lf 2751782949) (lf 2751782949)) (node (lf 118210990497927) (lf 963869282075574312) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101272273) (lf 139651399532616) (lf 15101272273) (lf 15101272273)) (node (lf 138554573062336) (lf 828737101985054728) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 936839991487938574) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 17046683715) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879339946054) (lf 9371765739143089799212) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1080992019110461640) (lf 138002669043720) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136348821) (lf 3441023) (lf 8560262117887677497380) (lf 117110136348821)) (node (lf 3825639465) (lf 8855401011470265925660) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 112161863598126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788374702) (lf 1130522263658627092) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12819095695) (lf 131954482479144) (lf 12819095695) (lf 12819095695)) (node (lf 12953575607) (lf 963857187447881758) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 1008906378532208694) (lf 6241820701) (lf 6241820701)) (node (lf 1144050111280365750) (lf 972885277557686299) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3825541129) (lf 954868679756505152) (lf 3825541129) (lf 3825541129)) (node (lf 48933166948361) (lf 954868679756480552) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990887) (lf 139651667968076) (lf 1990887) (lf 1990887)) (node (lf 3522827) (lf 7305586267904576503816) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 9002839845076273135624) (lf 1204359)) (node (lf 129753983303844) (lf 1135017070347386952) (lf 129753983303844) (lf 129753983303844)) (node (lf 128107668971721) (lf 131948912164904) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 131955623329876) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020136461) (lf 3490145) (lf 7969669061156398088212) (lf 3020136461)) (node (lf 134702859493557) (lf 1144000075715117084) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 1080958476085739564) (lf 14430150867) (lf 14430150867)) (node (lf 110016824881924623630630988) (lf 101165472088076) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782145159) (lf 1080971123422527516) (lf 9076689898154307928120) (lf 118209782145159)) (node (lf 1548459) (lf 10603528222) (lf 1548459) (lf 1548459)) (node (lf 5973401685) (lf 9372026949020989390894) (lf 5973401685) (lf 5973401685)) (node (lf 7852679251) (lf 1130511269615927332) (lf 7852679251) (lf 7852679251))) (node (node (lf 1466531) (lf 954870334929666092) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 810742494416699432) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 9298077853035035983936) (lf 6376054863) (lf 6376054863)) (node (lf 16980484317) (lf 1130537660177088582) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 828740400519954444) (lf 4630618117)) (node (lf 131403384938639) (lf 139646433083459) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 1144037459110920232) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 138554572243056) (lf 7986864231) (lf 7986864231))) (node (node (lf 95667109314694) (lf 3309933) (lf 936857584211116054) (lf 95667109314694)) (node (lf 93694038668630720082395158) (lf 98966515908636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 138550008840236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104127393965) (lf 138005219033100) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1261038683465875464) (lf 918841536971112478) (lf 1107999870696734788) (lf 1261038683465875464)) (node (lf 4362575901) (lf 783713201815928862) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 8855355988668131672116) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 882796796832153638) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811120685952419553314) (lf 1135014320159031342) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747289221) (lf 918829986595848232) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 963880277192065096) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114734817) (lf 1130538760896692312) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 127557308317708) (lf 4764917767)) (node (lf 532525) (lf 1144037459110920259) (lf 532525) (lf 532525)) (node (lf 130306155323589) (lf 7822230229749414133804) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266164902) (lf 1130493675550572552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1946329107) (lf 3187075) (lf 8560118002699601379364) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 8855355975473992138780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834291348) (lf 8265006131814288850990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 61029808201775) (lf 1062934733740933134) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12684861589) (lf 94568939094056) (lf 1071986467645800556) (lf 12684861589)) (node (lf 16980091053) (lf 100066161770526) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 139650057355316) (lf 2056403) (lf 2056403)) (node (lf 69826975162423) (lf 1044936279022436408) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3825541159) (lf 918834384642424867) (lf 3825541159) (lf 3825541159)) (node (lf 963880284776317062) (lf 1135006070465789992) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827459) (lf 1008918473160114252) (lf 827459) (lf 827459)) (node (lf 3227907) (lf 6124958618387998687240) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335881) (lf 3424597) (lf 7969822180245194080270) (lf 335881)) (node (lf 8929043885775664726162) (lf 1144052856904466556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644899552838074382) (lf 9298023798844391161900) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976939) (lf 1044920334828765192) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087519248530) (lf 1335363) (lf 936849888703348774) (lf 954862087519248530)) (node (lf 105565532897460) (lf 9298167905236374257692) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881943) (lf 1008901980485697582) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856946281) (lf 1130537656821645332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15100797085) (lf 1597480) (lf 15100797085) (lf 15100797085)) (node (lf 12819292335) (lf 1134993975838097438) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 1144014369366589494) (lf 15101305045) (lf 15101305045)) (node (lf 9372058511608756486326) (lf 1130531062973005892) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1400875) (lf 1008911876090257472) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123517960) (lf 1135012667535654952) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925315) (lf 1135023662652096590) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 6125057697579801018376) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3211559) (lf 7969876220142187741192) (lf 1335435)) (node (lf 1433647) (lf 954875284275494988) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 963886874261880872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 139652204838996) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136196747268) (lf 3195235) (lf 936856484565254164) (lf 81000834017453136196747268)) (node (lf 134702322458773) (lf 9371720694350722990108) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 8855392013067104190508) (lf 14430134419) (lf 14430134419)) (node (lf 132507057873069) (lf 13959913484) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870385950048390) (lf 1134992876326379548) (lf 1098992670636671032) (lf 963870385950048390)) (node (lf 1564843) (lf 6715389548831227346974) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 100067638165556) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 138002669273124) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414891845003001860) (lf 11543273516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 918828887084204072) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 12885540928) (lf 6375989279) (lf 6375989279)) (node (lf 69826975227999) (lf 118761215451224) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 828744798566531084) (lf 10000343173)) (node (lf 1071952929991475342) (lf 14228414548) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551710789) (lf 16912449576) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 137999849668635) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739465) (lf 3244399) (lf 1044949472826425366) (lf 1006739465)) (node (lf 135802102669491) (lf 7822239228152575868956) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510599237781) (lf 8264952088618760306734) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007368015970476) (lf 1130493675953225742) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1261056277933621256) (lf 1008895937332641822) (lf 1044949476047650886) (lf 1261056277933621256)) (node (lf 8389107765) (lf 95668115193886) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 1080962874132250676) (lf 680011) (lf 680011)) (node (lf 139104664330421) (lf 1130522264866586662) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100617059360903) (lf 98961281417251) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 1008901980485435432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321425) (lf 1144024264971239496) (lf 15101321425) (lf 15101321425)) (node (lf 16980517057) (lf 1130537662458789992) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 1108015258624950284) (lf 11208302727)) (node (lf 7583834153) (lf 16107724912) (lf 7583834153) (lf 7583834153)) (node (lf 990906280989769924) (lf 9297969755648862617644) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 108807456308923179341512744) (lf 1130504670667014152) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5704491029) (lf 3416479) (lf 7969885242734605287460) (lf 5704491029)) (node (lf 1515577) (lf 963856087936253980) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 9371810776238875213870) (lf 48934106488855) (lf 48934106488855)) (node (lf 110620845065368920025317422) (lf 1130493676355878932) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 34636696838159) (lf 109955994943523) (lf 9076861061328427384936) (lf 34636696838159)) (node (lf 4362592287) (lf 105563719991326) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 105565330604086) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421719) (lf 1130537659237564472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57728185999399) (lf 13087719478) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 100060793061416) (lf 1646665) (lf 1646665)) (node (lf 942147) (lf 9298113888429124780108) (lf 942147) (lf 942147)) (node (lf 3350935) (lf 5534689829625983565832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9195012228) (lf 3490135) (lf 7969885230639977381902) (lf 9195012228)) (node (lf 64325255864341) (lf 774704900767809564) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353737) (lf 7822320301741961707564) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943819) (lf 1130534357481406472) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080563219) (lf 810737553593761820) (lf 936857585284857894) (lf 2080563219)) (node (lf 516157) (lf 139648446742556) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 1144009971320078382) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192107241) (lf 1130512368188047382) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15033680028) (lf 783720904101576748) (lf 15033680028) (lf 15033680028)) (node (lf 17114325167) (lf 8855401012569777553438) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 9371909859828724056118) (lf 14832804045) (lf 14832804045)) (node (lf 2072827) (lf 1130534361507938372) (lf 2072827) (lf 2072827))) (node (node (lf 11745452171) (lf 12886237248) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 954873077803057192) (lf 110514274869385) (lf 110514274869385)) (node (lf 1597603) (lf 1135024762163740750) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 8560027915313891016712) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p34042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb237fc6ff0c861bb295cc4d9055a047a95bc619256d4aa61cc92a8a56f1c2c33652b584020cc2959c03124954aa602392a8a563062c32081baa55f192491047ed8fda022a956c6492557064c0e552a988220efa953c21f01794a9642d929903714a8e1c9863d09ba0f22457c8af10494a862e88530a53f041c1e4529da37e216294dc129214d4a664468822a52f181433052958bea1bca27bc4f709e6157a949d245114d4a4611381b8a51f1aec2fa8742a4970e4430984a90751153683681690239143e1cd83ff24951436286854d0a1d479603691e4a51b125c285528b8e36189c300528989560ea2943c6270982493244ec39911394a0615a9280915f20fc457865c85b718f427483c885b30b6418e82daa50b186c3384039831200e2940c18b25014a0e007800b02314a0631a805503750f561cd83d4a4ff107404342ab80ce0f62153c2ab062a0a9a8dec06d2379048627c83d4823b048400b811c85d70bac3a6475b8c62181c38a865b114e235c466875a8e9b0bc46964747819203ca361c74d0bce1d1a35fc6c30bca1afa93ec4790af2119a93dc6330cc112f625e855ea4f31c6c3a242c18e36189c3a242bf85820afc19850598136416293bc37705a5453e064811aa29b453c8a586f7229906760c48035041a067293ac0ef05491dd63c0877f0f911dc63b885ef0ee9073632981cca4e70dc48eb5271816e07ec10d48ef857623bc41ac8d5106949be32587ab0edd49b63b7876d05a21422935c2c70a11126624c8726a4d32164463c8d9118d499e0ca81fb004d499615881baa4c7006430052618c820f1e1c983c691930e4c02c83c891832304464525f84d60cc292ec04701e9496e0c9864f0c014966327805f039120a64698828a4af197c92ac1b924a71bc4453482791ae209a90bc017242d49460fc823aa49f3d7c13d8ef6896312c4470887791aa21da926c3990826492e02183bea49318043c187210abd491e321866c91bb23743f0c7e1112216da1d3c391074d491646b8856a4870ac45ed5241831206723c6c77b0f1948fe02e8080a47b1eb42af871d09761d0a01cc27b0c1600e40cf523b8c120fb4330408d83f202340595239819203d291bc42d0aca112291ac57f0756117a919c14306ca040c0b2523182860da40568166a45f1cec39a86008fab0d0c34a8790889f225c44c88468897112c29c844e81f71f8c40540f781ee003c07d408983220104314829b0361021e044800b010d1f4e00487d50fa50f7603583dca45b16e43d3922ba2d2223a914c8930ff323543fc52138b9e13ec90943dd8736141432883dca44f18741dc52258df618bc33152238c160672910c193244147e61cd91f8a4430b0c0e5521f832619240e451ff85a247fa90ec08d045e02ca90dc1692433046c90bc01d016948560c1857d02f9484e2008530a42309cc198520f84d60b52906c04701f1482e064811e8f5f1e043d74edd8732064402480269197125c2af48bb91ae22ea3edc7db11953b6e76e8edb0abd482640a88a8a40f18ac02483bca40b2234429520382d2046400e80b2902b236440a520182d202e28ffc71b0ee547f620191fb8c8e47d28fcc4fb08020f6a8fbc0cb066123c6022829f01f1206e0b488f08fbf1f7c40d4093829a024a8dac08f0169201e8da880687af0e6c1eb51f587360f628f9c64d0caa08f28f2c39b23c9476e8ed8806a3e31b1412051ef88e247b63f2880c8fd71fac40351eb8c4a1af23c5c77b0f1523c605a801d023121be478886ea3d319e437551e78f02073432786530f5d479632a83d8a3c7194c0e551e1832607328efc0cf02314776064811890d721ac8edc8eb111d476607680e7004d475e0fc8240a3ab15fc26751d38ca247461cd83dca39f46dc2dc51cd873619541ee51cb832619540e651c98af211e422f51c7892e13523f8c8d30fe147163da8deca38723ac43548b591a622d28e0c57908bd46fe46c884ea37b19540e54851916a234c42851bb911e21e64758878a3731ff444847e58fca21ba3f5c7eb111e16e28dbd173112146d647588da90ff226443f51b38f6236ca3f1c7e310f946c6429888d103146be2c28464a2cb0d248c940078bc245944264001800e000430483a70cc246b642788d9115146ae0a4814d016946a641788d511c1469e32586ea91d323a4475882a8ceb07e411e46738ce6178c33a51a58bde17d437551a38bc6179437551a18fce23928cfc68723254676325876ea33703c41db84d6a3070d048c151998efa167436387a2a32f0b741928244a32b06540cb8330a32707e410c51918efe0d5c35b879aa2ef1dec8bb518f801a02d28c6d1790709462e42187fd91be1ff2416c8df105946261ce839f0abd461e06a872909a1461603583d8a30715d43478790a30309ac8bfc1f9069e0cc28bec1410aea054a8bdc0d5027545e68b98842a2ef15d43c7489d8c4e0efa424c8130de3235c40e46ef8dde17b437840bb815245b205cc0b9002a02ea3f4c7e910911f463e8889d0bc123c646188f0a2eb125c268517391be23728b6c77d22d945c6420916f91d6201a8b6c59f02861b1c1b687a702ce45ae479880f9132203a8b4c8eb11d1459e1a78214a2cb235c44e516391d223ac42048038b2216545ba47e78fce200a8b0c5910b7116f60a08569066e054a2ddc43508b914d62de85350b75) (ReplayFast.packedGroup 6 0x207487183e7006618cc78f8f1d03b64954874884f21324b9c09990db21a6153446b88a70cc2198c94b8ffb0c061bd487390eb0f2a0e3c33c86b90f8e116c22a923c8a9b207487180330242076c46990a721ba0f9c0c5863307261532427d2d5006604840ed88d3214e017486e8633103a438c1f3925521d200fc06492b911ae229c3308663252e48ec7fd86030dea439c86d90eb0f2a19e41cc84cb0d76213c07c48d38242437440e90e307ce00cc093812d11a64b6484c90d30c0e182487690eb21ca436a40ed2d5103a215e1ef8086903b4b5446c90a7250e00cc0c5812121ba18cc1c981db24f6229c46b881d10ae06e41e4822509b2486c83648d9a50e00cc09090dd03b6234e0c58633072649ec45388d7103a215c94f81ba915b017403f485b86ee460241ec08725a900ce09090dd25aa433402f803307be0f8c46943a9913220f2019d0cd00660ea2427c34f24ce084a1d4d2d521320e2e01f82bd80be01fa0e5c27901f100ce96a90cd00be048486e863307524c1c42c885b11b2223442788ad0396438c82380332512436c11ac04300fd072e8668121250e196c37a92d500be064c0908f1f1e3a1bf437d90e721d249643278231046a072c15e833107161e649675307a5aa227c876805f02424374319839307920b6c26c90a705864c1a1d4d0d30266438c943812103e217441d45287a5aa0484303860921d64a1c86d43a982424374319839325aa49ec45488a711b2235c42788570792136429785310946104c86d803b0751227e02f889e904b20fc41243cb83e20f2a964c1df25914c7e1be8182a573062c1c9881d10ae06ec95c83c8a63b00fc91f531b886e118a92ac1db031648941139254a633016c040531780fe4c5600680b6a58f192c96352578316089c37d9256a4a7494c32f454d903a215c0dd81b907920ab411284d90a994c1e96a811f001e01fa973c03b247646b4944487d8a8221f4277526583be4994972d2530cc1478e0c982d123c5486e02e921aa31f463c03f489f8326227a948c89110eb237c43a52898722182494444c987264a4225ec4c909794b7e1c883a8a5a7062c0dd52c9831618d497252a583164c1411692a4a58f1eac3b641cd80d2064c16881cca37b064c8de52bf83e60fcc602529189be0f2290cc18b252121f643e88d5110d46f616191bca39b019c8e851858c1218bc37d865e8fc31f8443a50e58e36189c9644ffb8c0e49ea44fc653257d18fe33d855e87b301b48e643cb8dfa197a090d0e50796191c1cd921907be04841ec8ffa82434b7c0ec90e50796191c1cd921907be461409092df056a4b1c87645038a064b4a0dac8250bc220fc452412187964b9c033906d2432439496690db07de438c1ef86470ce20e443018673250a43ac96f804f0316048411290ed036a18fc38a881f11b2227c98344b98972157a8c2d185214d4b1e09092c68a0b0e6c035850507b5048687283cb0c8e0e6c0909218a5bf43941e58647073648641ef92df219922f636f85e1117a236444f530f8afe13421ecc06107b104861ef8120a5cf0f2c90c83df23f6439296fc06d07b148b62c9922c87974c3c02690dd0726439496f8ffb00ba017c02d90a7219a41b40c5864125ce190c32290e921da08b423684e9056a0f2a973d21921ca4b7c7fd90dd25ce436c1f0927f21c54c4e1c1817ca60f1784382870b260d4b7e98790dd243243941f483e521c6436c94d909902464b7c85348b391b222ca1e5c1bd25ae0f2a988c613095e1cca987d0dd24320f7c98790e307d20f847fd88d3a552436a45fc8d3117d4c3e872927f25a94c36105860f088a4b8294dc61d25354c2e0b4811aa613003496e52a98086020294dc4c3255120de47588370621486690c929b00ce41b403080c31ff54b0632392c0a537486487290dd25364b5402f90cd00b641b4112804d00ba429c320818b072649fc87184df0792216442d88d9111a213c41181bd055a0ad417c90ed0c8a4b9c86d812721320a74875924b006e411a983d0e90cee439a96ad2d51ff54bf638d876ca5374a6c869805d214e49fc97e529b9ff64a6c96fc06325bd4c1631c846d078d4c0e2fa86eca5f30abc9585219a1ca4b547fd930124314a6601f8080a4334b547fd90e521ba4be403f9299255e48648665299a5aa3fec872807f007e426493f90e3024e429a90cc64100b2062c006800f208e030483681690166046490c821f055a4a6442d53018736191c20483d8a5ff064c8de44d7898a14ca269c4d30a8a135a971c05925c54bf609690e2a5f7049c97a43bf87320efa97cd0d3010e107497bd0e302664bd684c92f3807e01fa94cd29903794bc633685e50dd94bbe30d92ed8c8a19b2975c5550a9e141a974c3250475209e413881ca5cf105496552e5855e06ea971d2a325ae49960c59264a5c319dc34d40078cee001a96fc0c320d9171e2e384bf0a654b760b480b4a5b717c42f98026a4330e4c1e484d924314b661c982b505b64ac496bd29910b54b560629046a583187496052d389fe157a94dd29b21a54b4602892a2859f0b2c1678330a59f17443e7485391b2227c2f047db8fb6214a462c8c5119b235c46652cd8c8e0ff4965c61d0ce14b26265829d0e914b1e09590e2a58b186433652c38316013c932c63f24c94b061fe866aa57f0b140e552bd872200c41d452bb8cf2)) (q (ReplayFast.packedGroup 6 0x424481a80c520bd13d602483be89e313d4278855ea5bb018c96e53538b9e14b244ec0471139486631d9218a6a3187c9a7c2990361185613e8614a69b186c33553458c8e4d1230ac615033d4d2e21a8684a69309ac16b5347882e19ca9a2c40305554c8e32a81c8a1234c8c8485343874e46b432f53418e2219ca99fc035040e490299ec05f25314c9e31481b0a43b00f41f1819f241249ea8afd3271151457602f9320a2b3178c8fa51498bc606ba89dc34f2325442e30f81aea1e72054454865ea19300f430b933304f6428642a87df033d42468ae909122b24524885915f21e643240148043007e44ec850905f07c212ac103921ca66712ac96f515f80824322885d10b21e644a602088aca217079c0e781e322be442c84c9128a2b3424402e915d219200a40218041007e44ec87990a120be12ac1039159040e4ccc8fd915ea667079c1f6921ca2b30f7c204921d03ce457a864c8ad2123417c864915d018242448ac9332a6770104040533380b64cca997c041042d487630b924123624b7a8acc0c12122016c864915d07be4564202932f08364bcc8a4913b22be428402b84df006e18cc90e8f1ea673192430f9337a55607240d8885b035d4cd631581b0a667020401f812721414cc620c8086a65f010c2078082a65b18ac0d7530180c24c02995c06123f54ca615781baa64f20540cf532580b64c82991c087083245620e5c03d25be067c25181caa643010403f44678c6a07840dc446188c2151c233530d8f564602878c6af0e2523ae11b88eaa15742ac26f90f0897f0de416b44b9897e12e2264c057099147fe32991fea61322a42ea53078b6e1fbc44853058192483297dc26b05414be632981c8a5ef128c29752f584e61262973c2010c014b66454865aa5ab132c1e050a58bda1ae2331c66321494b468d6865aa59f075c97152c98b62060a95cc5b103014ac626680f8a55f468c92352a586f60cc294fc85b05f54a762d8817ea51f01748a7528b8c9a474202ac05525914a262bb84cea50f0c9493b526d8c121982932c0e901a549863038660a4b3184c96f525789860efa92ac225037148f618982dca46318741de52278c8a19c2878c4e921e142ae85484dd2155488e13680d2a443017c0415177a2ee435c0ed90caa43b4a741e450e18afe1996267855508bd198e26f84e121c1175633285d50cc5486e453865a913b132c44e52078b5a05ca8cbc43701253c6678c8f1b0abd208e1bb91968fb31f644115203a3ce182401d88a9237e4b7a8fcc633078d479e304865ea3c719341ed51cba5ae43aa8d9c6070cc9466e31183bca3230ef426a51838e0a19ca8c0d1a5258d45de0f881d721a123ae32781c891bf19541ed48d98ca649b2427c635109d0f2e30283ca91af18d492a48d58c6a4992461c6392549229603192029037018c40d48a38326479a450c05b00fd226637c930c912f0e6494542db87260b6a446c05925f10bae1c182ea9113062491147d58ef61f52443c7b9236522162bf919a82a705040a94161828605820b3c14302cd1e4e3bd8792834306240d0419f8312067a0aac14102a905460a0815087470e441d143a587220e920b2c14302c9058e0a18162837b062c0de43c987260f220dcc18b037106de0c581b68f531df43d447a58efa1e923d1c77d0f45220e3bd91828f1f1dec3c747918ef61e423d3c77d0f4d212e1f688d88117212c045481190962042402c84b10091fd642587f490d3226444b483f913221a23eec83f0fb91f6644687d890cf230c433485f9186217a3f9c8c30fe520be46a882e8fdf237c3f747d791be1f5a3f6c8df0fd9219646f8864907323ac41c483191d620c224ac8d7092910ce46b84328bc322942f0487391461782430c8a10bc115064438540907722242a04839910615023f7c8850a811256439849488672184219431190760c423ebc8390621022e3f7808a80131f5c00447d98fb200223eec7dd001143b63ca8621251d014e0299304a1d7016495850e987d24b42155c39b055512663c18498833b18440ce50e780b24982872c59f246100e60f58038a1c70e6491350dd80d2488286dc06b23f1434e032921c81a7052c06947278f061c9a0e4c1930391071e0c981c688770e7421d415b828e056a0d8c191036106b60c881ac835f06440d741c5832607121ddc39907750f061cc83c08d0b1e1434243db87360f6a13bc19704ed12861cf84a0835706440d54173829205ca3cdc77f0f3543361a29176877b0e641de43b987320ee2853c06923c514163288504a13301a4957506d80da472a469c399240d20f62c2919082430c9418f82d48067048486e803325aa234c02e805310793c7624b850682434b54469805d024246f48698f1d080e4bda41ed06d261201fa090d0cd0242076c09092d5107a0ffc86d840721c60f7c866863511a6017497392f4843b0fb497341bb8c6a062c97281ba842f085c18b821c91a74b54469805f2132438c85390e50065429e96a909921c6234c02f90a700ae4374872c655080e47d284cd2d511a6017c97d90a691a7429c86688d321c6049c84c805500664b5401f904780c201fa445c6f70cb50ea62a083110752222a78fc3ed2511234e96a805511a53c7632a92d500c247d246cc03b2511234e0198407010d213e0ed9256903b19348fa454d807e22b2019c12121ba) (ReplayFast.packedGroup 6 0x14c022804106320cac10c86770df202f474c8e491d0e183c0168e93039218b43248ea703e63a5a016c1d9005902f60a681490416207c2228c47104202f47604821988e154c19081c90ca61ebc64786d91905207e0628e628bf313e416b402d829a0524113863b009e06e440f8821237e22fc01686df1d4602f4742846d1d36048c74f92131d15014e18c832b043223ec2fc8319065608640a58321029a3d14793898d12fe08f40c9802707323e444958fc31d5e1be44cd80530e223a9a7e1c147283d3e46793814711fa0264755497f9e4e05340a4897f1f223f0c11480b31dad3e464bf814d029202f40a5814d1d82064c01383991f214a9e11480bd1d093c9e793941d1d553d162fc8319065608642ae814b0642152c0a684650732009c0c9823d1ef23b044bf8f271e8a3aaa793c20704163c9a760cec1045208947a44ec18aba154c2a585591d8249561138eda9ef305340a480bc9e8b3a4c7428e8f044a08244bf48fb8296053447d45f99e8a0c64195821926ca052c0a685f90412082c7478191004e3a7c8d585f70be20cac190823b1ef123ee0d781910bd2009a2fcc319065608649b28f450bf2152c2ae8465235623ea4c8c35f070926360a5814d131a263c013492b9d3e11147b548fb8656052c190814d029208ec4bf8f91004e264449588fb13193e460a48993131e24b447dc0ad1d8a111474245f986320cac10c93650aba052c0a3854b029a0e6476e802711f617e47c88463131a026474f4f91881a255c7c881e703b63c3a7c8cf23039e3d022fcc14d02960e6401385eb0aba152c1de8463029a052c1cc80270bf217cc19091ab281a3de638486ec9e8b0c64195821926ca052c0a68eab1e8a3de401381911e4e081c0e789569ef30c64195821926ca3d14755814d02920e641cd8f791f2200dc3208059254e3c9c1038617039e490492a8812a54f17a40d752558de249540dc92a71dad4d962ae814b0a9605340c98027073217a423293651d5650840d78f26a843051c1039422a6cb152c2ae839908ca0e6ca1082090c22263ca128e991d3600f49b28ea70dfa18cc1f181e721e622229b2c5e926c950962f48399088a3daca1293651ee9509610486fd0e12266aa10c5e9028e50841059423931e507e04c88fc80a70c6419582191d56052c0a68eaf283e064c029802703ce17a4a10c1af1d1d507e7578eab0c0a0c64195821902960c840a68e93047a089c4bf82091d1e064476e80271d320e6c74d805907c6213a4bfc14b029a26044bf802680a718bc30286f5029605340c9802707320e6c74c8e9b07c6197c453924500a550761048e8e9d2f05340a58edd1d3201040228e491d0e0fc490184af1d6618a409781ad1d2d014e1cd8e9b07c6014c8d58e84a83704140b153378caa01b499b41ad853606b204ec09d02a91a9e34e86a70c0150661cf839b0a11505e2b2809d02aa4dec9fe54158c46188426654138ace46343c8541186b60adc1c288351089503e3c2867f0abd50360ca81930475502e2b49388a81304340898026a80f11ec3558585092e149c1d593e5099a16ec91754058b261df40a085690fdd500e2868511092e14caa00c4970a4e133a9ffc1ff04814ff62b293c4a7f71cdc39e86009b53163c2c98da8a7f317bc2f18748a7ef10a4210864723a14fd62b493dca7e715a49ee91b90b6d4fc62c893ef8ad24f749f6d1b90b714fae054816727d3476c29a47f58fea226a9f3c15b113a11829f2c667079a107a9f1c5550a9e142a9f0c16727bf476c2db53dd8682025c0aa53dba26640ac1f2913ea7b319ec21d53c9891a145c25a42438ae24ddc9e4423f84860c7c11f47d58aca23743ea53d78d561172090c121047912962528838a6fb07dc9be53d58ca6071a9e9c06503894f0e9e188e0a7a30db42d087a6a79f18940d7539b81aa4e6a9e6c5710f214f2e3919368a3e302848f848338fae20cc15b53c98d2a15c43c953c78ae21f529e2c42d08994f0e43b84b4a78306fc93b53bf8d521a7c30053bd86c21e929d2c59d27494eee19f872f0f1d21fe43f84eea773167c1b693a4a76f1b243d353b584d60a929d9c54f08c50efe31183bea763155423153af907e111a8d4c33f23521e3a9d6c62707794eae32781c6a75345a43d353a78936034a9d2c6c70f4d4e8e10993a18c4a06c29cfc3450aea1a1c3c8539d892e14229cdc72905494e662168472a72f03541535395a3da11ca9c9c36d0f4a4e468b58166a71f192c3b6538d8b3a10b49c3538b8db21e9a9c4c0dd02a546a68d48284a70f1e9c4378472a70b0c9410a538386e209029c0c7590f494dfe9bd8448a6fb06cc11e537b90ce200243fc87f11e520fe41f88e4a6f310ec2af537791c6219c2265367808a4d9a9bac04503554dce07e874f05ad4dc60f1936ca6df01040d7536d807a18548d8924aa6d719040dc43a9891a0ea29b4c0cb04ed4c2e031930aa6cf033407953658c861c14336536380ce207292cc4af24b120ee3f2883a91d7019447553038bde4c0a337c7070cdd00b601683ef266513d631584f4a6c313ec8e85351808a4d420e5c61703954d7e00581b0a6bb1c7c13b53378c56012499b535b8392216c9555359808a18a414f81b0a4af0fec92b533f8c164cfa9abc62b00920f029aac5f50bca1d22848c60b0c5e1bec879933ea0bf032414c80f8a06b))) (q (q (ReplayFast.packedGroup 6 0x4c462c393e6a45b1df49164fbb8b063eea791c3e31e453bb61f98eec988f18d462352db8672504a96ac59127d54ace1a09416a43b185c90e52a786d64eda445c62f1115498e30387069cfb014473e52598b36506a92bc5a12725494e19e9388a123079c848449580764cca0a2c3970929022e0a2808a8fdb05143f64433872a10ca04ec34101393e2e2d08f8a9ef30d9c7bc4f37868a3cda920c05926d506b631481aca41715b49dd520787de4aca902c03b24b147fe27e91fea39f011c92b51b18c3e06c216dc05705b53c3e1488f0e9dcf189c773414d87360532879c0492659237e03688dea0d34ee491591609f8715942dc409d8ae602727ddc62503623e46076815a9f170db43d24f85868a15d43fe917302a64e6c8664f7d8ada037c1a281529ef316649c04f758ade4f72799c5731e653dc62c985b69ecb016c11f4ea58b1e15a42db4ea39d4a3a8c2af4f578b3604140b24f498a3214d27a2c5b724561e927a0c34f270a0a8a79bc57502a912f626e9068877f011c25e83be9e6702640aa4f2b89c61fba793c381240d116e22a845b0abd3c8e319860924f600c445488a7237e491496f8f1f8a2e22da36ec6770db93c562cf91ef02c53c3e065935c88cf013c2334eed8c124b4495941cba37e20540e54ee7808e4b52445c60511153b8601e861725bd3b7602e920a9daf2f041288bf49da713e43b84ecf8c9a1baa764c7951d8b17343e24ec18ea2214a75ec00b23e93aee92981b89d73115c35c4eb39f0a3dac1f08f9c9d4f185c01e8ea6918701644614eaf807a185c9204eab8036498a753c3a72362490274dc43d1d3318241d34e978ed21442749c3f91ced3a2e8e787909cef115c4694e5d9c3e37d43638e169cb33a2c73b8e5903be397272ace931caa39da747c76905b91f6e3ed93109d173a2c7474e939d263d040e98f229d2707840f68f0e9d1f3d5c0f08f329cab39640ea8e549d1707d40ee8f409d0f12bc6794e858c961bb2424c849248139f61f283c6829b052c0a6819300da009a724c5a102cd311e30281e10cbd263602d91aa92ff15d41a28790903345c41c247df80da4c8a2acc80511ce1e422a9c44110710c8619085530182030c72445538642323c2a98e491d0a26340318e8b028e052409588191d45154e1908147029203143ef8e6c8643323c02e806100b6154c2ac8c4706423a6c0608ec88ab33b3c0608e9e8aa73a2c0608eba8643323c02d897f00ba154c2ac80610a12051c0a4817f02fa0c84195805f04760c9c26f8e7d05a61f0c3dd86ef1d822ce40818cc89cfb051c0a48e7c92ff25fc7514c8f991e051c0a487de8abb188c021840f0ab939f61c7817c9c9b02645cf46ff8cf21bfa647ce9f018246ac7674181828e05240c046bf84261afa641c147029205fa63dc6490cd9315e62b83e907ca3dc262bcf6507de3e2a54dc7b30f6a06024bfc0c11da524ae40a88a90cb9213e02c884e9173079c99f48b780a20f2240ec67924b51f7e2e9817e8e0f18c433046118c46102c2aec4570779152e38586bc890b052c0a692da86330ac45e241a18dee1972016c02d1d5603048d58ed680a71364297402d80a60c6419582190aba152c2ac802d12fe1f7c45b88b9008600fc23284cf090a1c1c0d08f711ed6106c2028f750c223d92383c20b088a321438380c123563ae2242c5590a96010c01f84cf0aba11943ef820b090a111464287071dda320c40e8ee68e0f051c06f8a9a890b15642a58043007e133c10581a11ee212144958c7b0a423212242c81d1eca18447ba87070909184630886fd03ce18cc1f38c56990715742a583a107c2119463d4c57a1e6067245cc053005a25fc18c832b043222e245bc31906560864029802d12fe22dc45cc7df2356030472648b78fbe22dc45c8c47828e052440c48b980863daa45bc54b0aba010c2328889841622e240cc5cf02fd1f7e014855d0a9639240218041007e119474c8f271d1e3a1c40c8ea70fbe22244958c8a9113190c20d88b68fbf3a1c7478e990632152c19385591d660aa426a87de9033183c37e81e71112206440a920511523c7c74f8ea30832207474d83e30c66197a4c6c0c51d3d25fe06291ab01863a1247dc44507e20e9a45cc445191522de383934c904322dc90283a68fbf12bc1408c568343068402480431ca9068673180411e2900b61958321005a46ac12040bd8b2a4f82016c02d034205340a480c1017a02cc72640bd818a00b60d0831906560864029802d017a3c9c7478e4903ca1f7a40fc04f24311f7e18c832b043205340a492a71729068618c832b0432014c01680bd1e4e068474787df03ce073c753921f1d251f7e30886f90052051c0a49241102e20a47bc8e8504524c4c13241a18a961574029804308ca0c641958219005a02f4793814d029206843ef819d102e22d444c80c101663b123efc043029a052478a8445188e08a40598ebc8343010c0d08f15088a311c11388211e1d068602181e7039e06842228f75243e3cda0d0c1cf0c2200fc37c86770052051c54d869b11721f7c41081a101ba3b8205ecf270aba152c7578f2b103e39f402184651efa11145cf81e7039e02f240fc0c51d5d00b60298319065608642ae814b0a96053476e804108ca00b47be8eaf1cfa11141058b9f03b207cc05ecf49243e3eea016c54b0aba05340a58edd08ca) (ReplayFast.packedGroup 6 0xc841984d119a2230ca8d5d2f3007e005c07a517d8b56044c0b94d11927e1efc688500381320542688c24f04c234425adc3451e6529660f781f303b243ea4fac1d7200524fe49f89f506ea511a4fcc34522f927d63e48389127f534449f89f513f229640c149f9927e1f224fad4a9127e534433a89f513f21b943e749f9a3562d6a4fad4d10cea52a449f89f513f20524a5887cea35736046d64a5586da1684a4193d09283106c043493f871e2954a68893f032605fc0a389410382216c3c087c5266629449ad4941a9a229540bf8147127e53641a781b3170e25042f185ed0c9e192493980a12326529c3dc870f186651f48d58d84a8fb51f46c154a7869e464c0a387c50d721e04a2688a322fd25060a3819303f20d3c9559449003652c43e28781128151f61b28e49101620d41b682e9020601dc15b94db29654d6ea5e87830f0a18028d5c07705d2404252ad4d102920d3c49f819314b21f149998a5504d6070442d947b0f0629443004a55a9a224fc52c814903f246ac12094e314a946ae61994d90326510c2f8864903f20d3c03b94db28e63966a2c8be38346084a52cc14903f21e04a47885b26b6510c0348f26931b0f8c811493f871e534452c81f9047619d449f898d0036006402d8be30f721c14a588e59186d2f8ea68867503f208ec49f898d003638c41a787c50f021b9c3748be3028e25025f1c1f90476018c618805b003619d45f19019248e3964a275019869e06941094be396262f8c5478c1506ca0d14a10947d101126364c691ab14a926360fc834f0f0202d48d580211283084c0d29494927f07e411d86750f3a36043e2893f12822c4c38294b1131a39626c0c36d295929661c794d103f208ec0b48a59186309ac1694a59a9a207e411d80b1299e05a40ba81490cea38c4a718a55294e29646c087ab05d201dc80c8fed056a400252cc78103f20d3c4b58a8f292a30c40d286b5042929563e28a5914aa52c2a71c1f9069e1e743e28701042a064452894b09b032f8c1308d80a8530174a14549f868a527aa3fc3450aea51faa70c20f0661537e8b48f78a9bb335c1278bf0a9b7397c0f88e78a9b3017ca67411980ba0462a6bd2470cda535632287aea9a745cc866408d811a0862a68cd13049e30caa67c34f25e601fc0d182a1064a084a9c2c58327095336198855b0125532e329806503915326322876ea98f106c33954c58942157aa57c59b06da3de40849482a8630da4a574c31868a053ca1891a11861530e14683308fcf23943f38f7ca9830d3c0d180eb05414c5e02d9316a97f017408f54bd8642216aa5dc063011952b60fc823b0cea028436294ad1c913d060d28f40a973070411e54b7848208ec32794b580be4aaaa59c26722fd52c699986e10dc64c8c3c1944ea95f1b24a1c94ada2d64f42a54c383295152561bf9494a95352a43e75283a50622b2a55c37d22fd4cce3549332a95350ac0c2814703f252a43ba885aa953060c3e494a786fa1b94a479448a94b045416b53818b064e0290dc5a124651d5e3a987570fa2486aa51c00b038941b69ea906d038a01a428654a186b60b9c1c2549fa2fa4334a25c0d52895527613680c90541526e19c878ea9331da43d754978c961ddaa4ac6e90dce513aa49c6af042d52462aa8508a91f0dfc374823d291b194ca0d548b86fe16b48c4860128b21ba412254898f2a086a0e6c3810b5a4eac0e6941aa90f1abc10a5485866e3cca9c5c59d271523d69dd88f4a90745ac0b253739f164dcc0b254818a8a15542325451832e5142618cc3126d630328f8d3d123e23922a3fc79123423cdaa3ed1730aea1e44343913aa767150c9d9547b8f0a07f419854398b4250e2a3cc3c508e151de1b48166a8eb45cc3c85473829609b48bf546f8aea0d14a378152a8b302c4a2c483fa78e20fc9f3547181d6056a9dcc0a706d24ee2a37d1a1219951b623d90f0a8d71c543ed54698e860a92428c8510d35519e07280eb004d51961738d82a8c70eac23054618e5249d61a89274a7cf15c434a93e691470d3c192828d042507360e688a300ca3c9aa2fc3ad284d5176192831706564b9aa2dc325062e0a8aa2cc0af004d1c9e13787268fb71f6c902545785460a9402281aea8ab11942058462a8a715c42ba8ad4a8a309b4013544f869e45fc8ca826f0c014e262bf83ab271213327b2c05f1ec915661a185750ab24d92a26c58702b5512e39482a8a7d71d9c9f55449847a510c12054478702060aa22c1ff04894b9e8ca92e70661510e03292aaa883097412b8ba6a87f3aac3008021016d475e1bf91d6a87b09bc198543b87320e6c20f5439814e059aa1bc5e70bc61dcaa1ac331232a07f4300541f869e507aa19c069114550c66068f33151d50be0d28216a85b01fc211542b84ba09445df47218e421802a14c05b1e4d509e214841f00c24742a12c05f0389508e1d5845ca84302a42cf8166a83f0854a0ec28b0661506e2d683810f5d505e39988c110e5504e3748600a7d71d8430053e781364f129f0c1fd26954f361ad918ca7771fa41c253b98b36059a9dbc35504314e6e1bc8330a72704242cd8164a713155422e5385869e4e06077815aa6d71a349e653658aea4f728b3c1f922cd4d36441857523424f7299fc28d04351cae3958852897f09ac25f5333869e0694996c1f904294c8e37086e30c01)) (q (ReplayFast.packedGroup 6 0xa4ca0e52a58f0209ac95254ad82d2034a868d0d12bb2575c0ea81ed2959576686881f503be52b2aebcff903c2432a868d0d12bae07440f494acabaf43ec0e99014a1a3435c86881dd1ffd57562918c04aba7189c3a155d18a3e148c6e155cf8b620612618c06300ca30c25b6c5670aca2db2ad8d5b1173557362b385651b2d572e0949028ab9321a42dc4c45818640a25cdcc45049e09245cd4c45988a09545d955c78bde178c3a155c58a3e2dea598cb3104a209745824b319662093c58455c3a2e64f1aae0c59506be56fe2dc91db02cd0ae61ad82b8ab7b147c6d255bb86d202f2adcc35b199956de2b385650ac6377aa72c15b004e15140695469a9ca51a2adac8690a6956ce28c851f1c2556c612b825104ba2e521fac52300f20fd2ad7c58f09d556b628c8da6a0ef41dc80980bf20a1090e34a83430485569e0a495a702e556ae2b99252aafb1ca4abe55a98c521d12ad3d59f066156961579066ab3f0b34acf518f80b6463aaa9c00d2aa5568e006800b016956860d880170bce09da390d1890e42157aacfc0cf2aff1c8c13b48ef8b3a02acabf4109821223baa26c35528995536081954cab3b511c03f559b8b060d547c851df80d2477aaccc15b26b2084a3d4c3670f5150e61b59438a3db47b49cc55978b564a32aa4c3772a915656979803f2b27005c07c4137826e0592ac8c3330509563e1c18182ab1b0114109558b81aa0664141558982d2142aac3c3390f21503640480d52819088611082b6a4931944924558581c24f22ac1c36506da3612ac0c6af276d55fe36c93988f270cfc3c952958bde4a52abec0d5050950364168284803f007c00c940caaf70d5c19855718afe1194ab88462aaf3189435c5577811e10eaabac6a30d664faaab9c01d002e02daab8c3ab09110aee17282ba8e3f1c7c3a2556f866206641339537867a0374a9b9252aa7b0d14a9e47258e4a127c13b556d86ae1adc10c48ed86e20d24476556b84e60b52ab4c3770ce923d61b088f4a82309a41709410aacf1e0c13a8330a3e345bc8b491f0aacb1cbc2b680e123511ea62cc87a8aac70cfc9b540e381c64684905556185da4a7c929555f8e5a214a3ecc3930fb155760549258aab71b14122471b8e361dbaaacc573278952661bd9498aaaf191c30055558d9611caaa9c00b016d55468b492a6a97b0de4a5e554f8e364fe43b74311905e0c42118c32504611f6602c87d9248155361b2883122de0adc0b081b3014208ea477c3670eb223bc7bc554b859208eaaa4d16f22d24dcc19291f091db07e48cf88ed101247c2aa3c61f042d518e23d9462aa8b54342aa9234aa8715d492955418c92510a071c33d0ade038c0a9553f86b60e128cfc3450aea45cc8cf51f186da47c2a9ecb5b23424daa9c9c3652725467e8cf8790aa770d9c9d2553980924cd2a9bc7ff105e0a0aa9ac61b0e8954ce007801700fd54c60f381e5202954be1cf8399099954b61b093a4a8271b9ca09552b801603d2a94c35329ba1e6a91cd23929f5549e1528045054554960b8918928b1548e2d0836d02c954861a9873f0b021e6a724c36d1c91547e1db80f123a954762bf84650aaa1352a8dc04308c15466a7d804105415196a328d5d05d22fc2a22c5f10c9651140135517879a109aa8ac1ff232d4e5e3949396aa271b14050823eaa2317d42f68772aa1f149c24b950d87564752a84c111278131cea848c72aa17188435d550984aa2fc20d4c1a9054d541e3298772aa0b01a411f55038152495a47ac8f50f4d08c63d58230aa0306540c9823ca9ff06fc9e08063047d53f62d487aea7030d449c05391a7a20db42d09390a81b02d4a0654fb854253940d747a98eb21ea295ac785256908c611882d4a9f3125c293857f07561332a7bc1110216009aa7ad4f100d208eaa79c365284124fe49f8255186550f63c1943ca9e3090411d864f2555232e2bf88caa9df50a404054718b0e0d44a3854eda5e6056aa75c2b3027153a60ba87cea9cf236c3c753738b420db48b7916926e5539615086290549538e1bc82d4a9c301ac08f539b84d64e6aa6ec2a30c4a515a09bc80b0ff204daa6cc5850d561e6aa6ac5ab02e553462cb91c310f211cc29f84eea2f345e486654a584d65292a67c57f08b924fe49f8caca97b16ac08a8172a96719443b754b18ca61dbaa56d0011fee07ac80454a98aae1524267547d81fa04eaa15c5ad23114c7e32194d4a53f462c1c24d118ade51f249fd31f1a2224fc3bf8c83253e50aa9c3c59d270d529e2b7833728fb037c0a9544780b6017c11d531f9a2224fca23942b1a224c7aa23cc83030a1624a238795069e085c14f815aa88f16243bf834f0f36511c1928213069e0a340ad5447869e0cc410782a2a85734448b6d42b29b940661a7828b29c1396606f93c89a2324fc3bf8d111906216c49f834f1a220dc43da87bf03f21dfca23819704de51f48b68e59046e193c955801b00d240640b9881d0a86529c10a4e59869e0dc43bf947303f249cca2485f11cb145b66888371127e0d3c3df87b528fa1dfca23826f03f205fc2c4916d0c9e4aac00d94a7042a1acc40e54a784de0d3c0d2828f103a1e6aa3ec93f0efe511c0cb947303f20d3c33a823b28fa3964a41c5f10bee1baa8b6cb8724e602847198e2f22da380a5f1c34f17c551f67198d81170d511e0fc834f26b7) (q (ReplayFast.packedGroup 6 0x49247418e6f1cea0c8c19492131ca60b7415a96c19cfe396c1968323047a076cb6056c5a6c20fb41f883df22b318a431285e30c120e441559159009a01ac03680611ca6396c73a8e7b1d02393c31a96a51cfe19dc11696c52d623a0ab62c18b0e2a0ad42f0882503794d86b6193611cf20f7caed56c38322187caab536187de0f7c19683231f4a3ebcb588fc124263c149b092ff1e860ad4b528fbd047a0764b60c22717614d86b5883230652479416e45f9a5fe17e446f52b18a92155c0649361256158863c287830736588234bc8b30e561a5ab5fc7090dd55af63c2877f0d7210f472580371d3158ce344800310a5489627a84c32c653ae63c2877f252e175437a92251f523ae47e256bb89fa5adab5cd1ad2d595ade3c187810ca61db2b5ac04520bd5ac63c187812d613a560628e94ad670f8c90256b18ca25abe27c876cad5b18241f892bc8c230124196831b0c2156a63c1877f2b515aae03380b6ab530a6cad456a9818a3aa2b53c38f0ee95a963c2832d06461e04326936304761bca308c61104315a8e0988ef0a3971e0c3c0876d0ede136415691caad43485c985569f8ba63e828e5d1cb1191555e3c287830736555ab4ec135025e3bbab4dc62b0f061dfc260569982663942961c1351e7d22be45792c291f758cc27a402b8056181447d5697888a0e9a260c4c10e854ca60948f069e1b013c46a4ecf8f0a1e047674777809e0e6c3c287830f02064493686010c065a5cb4c8f0d0eee13e4b4d4f0da6523c32b4dc7830aa21e042ab876f0a155a660948f04ad2f1e0c3c096971f823ddc3bb83ef09f23ebab4bc7830f020fcc1f88f831ee613e43bb569587d60fc47b341a18c0a0682b49c1291cf15a467d783eb1ce95a3e3bf87810ba21f12b46d68d1cea3e341f28f72ad1b5a3473283e91ecd5a361f083ef1cd553263c1878129915a1eb438fa0ad173d541f38f50ad1313143a1568787da3db28e7c62b239d5a16b4283e307ce3dcab42cf8d07da3d9ab41c55d1f8d5a067a880591e6959fe79e80591f0d59f62f1876ca4db1e143c18191073218ac30051b38f0a1e048d98f351e9e18d48c291e71eba1bd476751b387361e143c1819123661804316864d24da48947bf567b9f8a46147bd51b38c4a18a4b3c86351e8e3d3437e91b2acf30f2c9308fc6acef174c3e256758c6618d479d56739f2615747c356719f6215747d0566f9f1e3ddc1f28e78acdb18243038f80acd713d423c9356acd3017c99d56678d1a3a2a9b4c28d26d1599631a86609d7718d475d554b864a552ab31c6c924595986053965cacbf0d0c3478e8aa92b1e04a4a565d8b2a159cadf565b8692467aaebc3772bad596605495c08a2b037c4fc91b90a29595e018860f25bd209e02c82272432209c1325655886a118a464c6411191208622280371042226228ac5151d49594e3fe89f8ab93164cae493bcaca315dc26645478aaa151c266564f8afe1332a95c0172a551f862b1858f0fc24f22b26c10306ca4f7aa0ac57d02b545d62bb852522e918fea0a86b90f0a18fab25d5b5108d59261c195cea6971a849a556478d621cec3cd5395815a4e529e1d20b0e5e4f0a90fc065243d4d7e1b58f44838f071c0e285e326bd400e2b990029d931c3c76454538ace514a9c5c36b2715502e19e940a9d17159c745564586a2519ca2882a8ac870ecc932802682ab0cdc0aa564183ce073c88155678296559ab1fd23317d13d0630d8f40a753164c9d485b6abff0e6c0c995feac7b1464654563b86861e3ab1cc5670ad2248287ac5930b2a2c6a806c31305ad055694f815493eb27d487a81d9201927d60f789f4ac6f130ca6756358ffa3df2b19c4c1054956ee05395baac6346849e3562f86be3d5ab16c069229d58ae1a796299f0a589e1928218a8ef029ca3b562599762d6c54f5623818603047e955d9abb216e2b10c6550c0140ee1b6922c9fbb148c6e74fd59faa3f74062903a8407080c3424c45988a420ab0fd12d2c0b407cb02903087b7178c1ed4fd58182030c7ea561d8aaa151c26855c9ab9223ca9d4d3a9111d31e61248c78ac37094412b8c54ac33026c1215617839e079480256158b121e6ab09c36124594be603292f8ac230c941359448ac1f003c13680e929f5583633892270c8e500a932c49b24c9582e03c813c893309bc24c560987e244c29cdc1492735536ea6d81ef03e63d6289cc39f0bf617c43b78506a25b44b489c83e52289581e896901f2c0b0f8c812512d87d60fc489656038ace158c52356018c4a1b02a72c35128ce5144a7255ff8caa1a9a97cd3d325f24d22afed5fd03de07c481855fda02607cc89155fb8c36187c15155f98eb2369aafbc5690ac62a2a4aec95704ae2572afac35327f61e6a7a2c5931e8957ce1588be494b32964af981db03e24002af9ca592012075c80a55f184da0ca413794c4abdf0d44a2882a505460644a3355edabda401c0e78ffcabdb07940ec90ceabd7161c22e55e98b2a1fac0b1526584da49929b7c62526dd579e853823eabcb159c2b4856515b5126639c8498abc714642918dc4abc303c403f40b3801a002c0595435869e50d2575c5670ad2158c5754acd9b2a31d404e8accabbf1ff404e55dda27a452c1f59028aad70dec3b0956aabb7018499d55d9a3b605929efc59527be0592aebd3eb0f5d507602093188527) (ReplayFast.packedGroup 6 0x3c1416d8859237e0e9c2228ea889cf56a47df90990bc60a6486e8c011e86213417c86f1055a07648754053acee0f2c4af89692b5211fc31e83a5036a15242ab84d509ce3efc7789205109a491402988b689cf00c402895a905be18f40da87790c124d4c45488a7237e491495e83a705b622dc8fc856b085a139c27181f323ce5acc71e88390fee04ea8f3c7791c8e3bdc41c80e1111e16d48d6c93f17a125a620c95a908fe1bd431e83a5036a3ddc732966d0cb6229c92288b709b24bdc0da95a9074a3ddcb36863d0dea196c453924505b63bf420c8e65116e136437888a9118e3e0438a847f0a92155c399827912d213542974969a132178c86e82f91e720ab40f090ea92bf0f2cb3b86f50c7a0e940da85490aae257cad489691eee59b432d88a7248a0b6c77e90e91cca22dc95084d52132178c86e8f3903c230124b4d5a90c7a06d44b490e923ce18248d684a32d6a4d3c7409353114e491496853538dea06d432d52d18c7a4b429a7c4a30c121bd431e84af0cb6229c9228e5125a322dc950c4d926a546b68f386090dea25a487495a90c7a0e4c0da85490aae1cc484c84d525423a0472892d124091cc630481b50bc6189486e87311d023f1c7a692bd235a311a398c6090e2a196c45491bf118e5ab496f83a30e6258cc73d51e7874a25a487495a90c7a0e4c0da85490aae3efc73c86130e2a300442691e72542135484c85e30c4a43747dc8f4303161f4433b87091f794a8603b8bfea3cf128c25796b51de1300630981b5240a4af477884a32d6925a62a8874f0aae0f0c28892a092bf0f2cb3b86f50e9e0e941e181b50aa2155c7d7850720be39d44af8f0309d207cc600495f9ee659dc37a83a51f5e0f2c82f8e75036a07cc2a883c30e9e155c283863d0f02479c6048c01114e1d6437890eb17b60b0c79f43cbacee1bd431e874f074a0f0c1c981b50aa2155c1e589691f5e141c7aa86092682196c79f88a7248a0b6c7818e4112be07d4b348e7492bf3ebc37a865b11521e044af8c0918021d44429870f0e123ec433b8fb29c8344a42124969acee1c244b483a52cee0f2c0da870f1f723ef4307897190423aa24b4c3cb2cee0e944b486090dea18f40da89712682196c453924505b64d3ca6d49718c1206d438494db1eba213c20c96691e6925a630486f50c7a0e4c0da87790f02479c45488a7237e491416d89711c823bec8748e5f006222dc73e96ad1d32139c271856b085a20e444785b51d821d4438787090b9a3d6c7ae89690cee214a760cc0908fe30da4b8c63d0dea06d48f388a9237e229c92282db0c124d044b8934f0e1e173476096caa69f43a49a756cb836a182473d88211c953b0631e86f523ce229c92288a9237e22dcb5684d925ed25c638787091f8a3c248748e7f00563ac21e5cf4f074a3ddc7b996770c7a0e4c0da87810e1e1c247bd8f7f0c0a19dc1e581f11152229c92282db1dfa43a473288b712e23b0462056c98efe1e041c785d30f954d3e7628ef8a4870b540ee9242a683016446a505f80823dcc304863d036a15242ab8089099a3ed432d88a9114e46fc92296b305b63bbc82f8f02a1d3010420c923ea13301149a74ec5808210649104eb78832021242bc77f0f023b121d2d341082e215c30f83c3036a1e143c18551064615243c083290aae064475b874f0a0e184426683a51ee63ed484c8eef26a23d540f78c41185a25dc3ac860117ca192416a5099895e4814426924505b63c0c84c8c24874b4d0420b8eb710ae15441e185570e9e141c26e90e910b246fcb6483a5240e04c47a793511dc90e9642b8eb70aa20f0c9a084170aae1d3c283861f0c221374b6490e910b246fc0da8f811ebe0e949a884ab1ded5b260f78c2c874b00c4b2b83a5267610f4b65509983b207bc79f90991ea93ade42b861f2d92031475b56c98c8a5b1e388866ca677155c2a484cd0aa20f0c2838fc71ef63ec499d9034acef1dfc3c096768c231e0c3bf93590c213bd67e493591de94d1e77993591f8d25061138bb490af250430f83c30aa215242ab8e650e22215c74086730cda105c32284cd1cea141c741933b8952137470948578c3e1e0c3bf9359268e1846a548742836b0f7c0da88570c224cec469968d2d8e5a8cb6456cb8f0a1dfc38686b8ad9339bc1f28f6cad8f215c1ef933b11a606d4308968d2d463e1a337c6430cdd5b162ad854908bd5a8e3bf87810b9e1c443e24e779cee0862b4ad6951f0d4cee30883df267619cab4ace6f07d23e8299dc55b0a924cec879845f0e1a119299dc32d06361abc10c4611a676215c0da966f1cf23e3c1f496910c223e929b0d6951cd60f8c732533b836a215c749933b1cd60f9c1f18e750c22399299dc1b510ae3a4c1f883eb07e63d9c3088f8c9d2739bc1f58f868c23184487947d983161f62727cf6d1f420f847c341b587be01e4aed81b4999f0cb418d81ab0362189410c4cc9a6b25a8a662c6770dee1a6a15acf732cda3b247bd41b5836a399473790f3065a0c6c7498218836b0e6c3c2832d0ab61e0c1978551064615243c0832903220e449b0860907e25b14b1092490c0218b4326933b009a01ac033806107a6394c16e82451c9e396c7418e7f056a08b40c58cc9198a333c0de86cd0ea206d299dd36107e20644b62962107be0fb499d8e5b0f061e141cd86010c9a15442a4855b065e))))) (q (q (q (ReplayFast.packedGroup 6 0x308a15ac49500a6035401596c5036a15243bf8557056a18a426a8fa50c663eac2578c2718161a3490142b580563e94319849500a600ac0da87830efe1bf415a449580a600acb6281b50f0a1e0c3bf8fa70c4a1ae437a870b1f4a18cc15ad203094612bc3a18faa80af14ac619405380ae4d642ab854900a6133401596c5036a064415a8fa50c3e12547d386110c27111475046118f0a1e0c3bf878117f6258c29586010cce1f1215ac0570056014cb6284a3056a3e9c31993591f56184c0da86fd08d2197a15ad3591f5606d415a8e6f2d723fea029c02b00a6139e73780c51d41125630f81bb8f0a1dfc0dd405380ae0114029802b2d8a4d647d584951f4212a46124495856a4d640da849524fe3e9224acf531f4e3eac30986332cf211a645491bf1d420e9601b9696856b4d647d586130f0a1dfc31286b90e163e9415a87011f510ad60da884f22ba3cf20ddc70b0d71015e775802b8056144c30881bb0c66015c01583a5078606d4b3682b50cc2229c92284c91dfa11a48948f1f1cc911a628985570a9213340da8e4117fd0ad60dd805700563c8c31981b5056a12a4740912924763c2c453924509910ad601585130aae15242668057184906ee02b802b0a260e941e181b50aa215242ab8f77037613347df84a917fe109489485091e0a137c60f41bb874a3ddc02b802b0a260f0c0da87830efe18a49ac94a91de21d2c255829b17fe0ad4212405780560e9402b84691cf233241d284691eee015c0158513078610940da85490aae13340dd8fbe88d3015c23481f31cc911a61d2802b0a26015c3c1877f29b611a43149359053652a43a544698056144c2ab8549099a0e9402b83c3084a06d40dd81f31d010e2e0f98e7a837712a46e140578056144c308802b0a260e942a48557099a015c0dd82b5856a44a478242b5825a3d620ddc3cb1de244a40938f0480af00ac28985570a92133402081b50c6659b402b8f81037613244568f0a837706d442c91bf092a3bdc1e581f11ebd015e01585130aae152426683c30aa245740dd80fd09be142402b802b03b604b479a41bba2ba44a40ed8ef880af1dfc7158e130e5e12a42568d4905323b92015c1b50056139c02b82b508d23dcc7aa81f11eaa391430386330ef2498445488a7237e1bc492296b30e623bbc73a81bb07163cfa366c6cd0d8e25b43958c228377016402a81bb11923c0c15684d91db911a6234841900ae0ad4273802b074a06d42e686070efe1e043e287750dea11ec1c194db0c66197c45588290efe1e046198c11188230fc2b385930faa4d7c1324469856a015c01581b50ef21dfc3c085cd1b8e373c6e686070c660e4c2b385930b66223c448916922e61e943d182ff06160dac3c886f70cee222c45388bb0dbe11a441c871714221f4215ac02b074a3f047d784e70f060c8c3c08329056a178c3b6876f09fa3c14169887d1d8a39e243ec1291eb10ad601583a51f82139c7ac8faf00ae1e143c182b5008a21f432996bb1d563c1475b969290fb3d640da8f4310fa4cc473c487d83ba472c3258fbd11863b540948f0509fa032498542b59eb23ddc39487850f060c6c2a483290aae064415284d51de206c413f84af002601045e686011cf2194c0ee8f4280af015c1d28faf1f7e0ad47dc8f77036a183c42b870912e23ef215ac7811d91015e3c080570c12181415a405789ce00ac0da877912be22a445391bf0de249144b480571ebe391c7c08c010e623a048748f0b111a2f22398c63300624af409488b71cfa0e9c2468597085a15ac43e405789ce00ac0da81910c524d6402b87311f063d3c7728961083204bc7324961a48a1bc43c287830f02258460486010ca6192c79c8f7f21ce1b649204731a6b218a40da87830efe1d0c25192df2d5a00ec398495f92be25a67da86118c5218424afc63309ce06d471e896900af4d64314863309ce00ac0da87830efe257c7b08f4f1dc600ec3a184a325be21349228e8d23fe5adc77d84d900ae0f22746c633078606d4191878106525a0479a83c903c2136472f877121d20b4a4afc1f503be257c9ac8ec51d0639448ff81251ca538f60da8f5f12d230060fa81df1d022f267628f4c92d3197c37a885689cf139c2e696a692bf4cc472d47f78f061e0432982c50edd1cc69988e5089cf00ac1d283c3036a1e0c2a885490f02155c7d78f731f6e18ccad484cd1f6a139c3988eef2132178c3b6926b0edd1cc61e187830aae1e042a888d91e7e016490284af109a1bc492290e7119213648c087711f660ab40de86d90d96386a273d5a91f6a3dcc7d781b50e62139c3fb8eef12be39d2273c7830aa21e042ab84e711b23cfa4afc1b50a921dfc2ab9359053213347da81f3180e2ffc3978bc88fef3dcc0da85490aae0104044889f099a3ed479f84e71dde4a6414c959289cf1bd427347318dea3dcc7d781b50a92155c2128089113e13347da8f3f07963bbc273c4af03b6480a1e5c04100a70a64a9980f880570e941e196770dea0f2c4af802b1f5e417c212402b92be0f2cb3b86f50c7a0e941c981b52b5210644b4802b1cf23a04304865b1152229c8df92452d660b6c7288e5321325ad42518730805759dc1e5895f12d218f41d281b500a64264301862509ce4d4c45488a7237e491495e82db09465ad4783802b1d19139e84c86250c0600c40da8fb909ce) (ReplayFast.packedGroup 6 0x1c37b86770c0a0cb419185490efe1e042ab83a32cae480c1c58e510dbe4d641d386dd0376100426643a7984e2ffc611869508fe09941c187c8811306d432c94db230a229c45d88a9237e000401d862f000e1bdc33b832d064602241c586dd0dbe06ec2008e75109612a472893591d010e2e10f82270fbe396a044c1b5230a229c45d88a9237e0e44000803b0c5e001c37b86770c0a00ac3bc878100623a6421f8443018602244bd8c3d0dba1b6c3e88ec1043e089c2c88471091e1f7c71f883a811306d400080070dee461445491bf00623a6401d80c3088610fc21e88a7072218bc33b860500560e2c04485d3090d0e2e196832317fa06ee36286d923ca08f45da40898efe11fc0dd859d08e202243f28c35112a16e20ddc8bb0ef2259436f8c150fa2087c11385930b72123c3ef88911c7e1fba044c59d08e221b43f29173112a482c2dc91ac8077001c302802b036a3d9c4108e9c806f00ac7b381b50a92155c0448f97240a3ba41e593310999001e01581b5000e3d9c7c9862507163e3c1d38e6b008206c413c83a91f2a1bec01b81f11ea2022414c8f9700763ba201bce9d006e0e2c7c783a91f2a06d48c288a9237e06ea1d4c3a71cd63a743bf87810e0612540608ecb283a11e43e243a7818a3a721c5ce9d0e1a531c0628e6a800f5b0c0038ea9018a0b6e0298e78800f1e143c08007056b1934b5f41aba3ca5a92003c191000e06acb10862523ca10141c541ab83b607cc72d8053880a576a003c2db000e014c7e2936f1d62031473f4053836a18bc37d9185115246fc15a8053006e3ab2029c2b50c1206d496f8053035e06ac2f186291f8e48149258ef31f620a6420090db1eb64ca48ac4053836a0c6c2a48041008a014c779815b0802037c54242b5836a4f3c15a80291d350b6e0da832d064606447bd8f7f0c4a588479c823d044e235c5da804f080a3992003c39b036a1e142ad832f0aa215240c880072cf646143129621249246cc7e595a924c63f220ddce99087a1c3c24a4007914e1bc445491bf073606d43c2855b065e15442a48191000e3f143128eb12c42492401b8f4b1f964a0478492131f66212c9258ef4800f22a48df8609036a18bc37d80071806100420280530c4a1254b5e843d00620e9a029cfb11cf6212c7769346800f0cb418d80038e1e0862000c02b036a1e14196855b0f060cbc2a883230a921dfc3c081912d8a3e1c7b6839b2d863e940dd80011f4e189435c93bf2c424924316864d1e7a08f47d68fa903b6089c8c28bc3176a229c1e686f1177a1d640db4001837608147b6802b1f0e5b0c7d2860907220e6c0da87850ab60cbc2a8854903221a1c16d8fab000e3d4c0008fa90cee1bdc317888b1152229c45986990e2607c44b687d10e2a1cb47d68bd3034a4922000c02b1f0e5b0c7d286fd037606443c1878500563e1c1cd864d0c02069c0d296c31f4a001c7a981f105b63eac7b681b50baa22a445391bf240a3bac00086350c623cf47d6806d214e3c0409492f31cdd00067d58f6d237e48147758fa50c120e442a4877f0aae00040298fa1099a492c25480030746309c5e686892abd00067a98fa51f563db430483910efe3eb438a83a925fe3cf40c588d505621f44000868917cd0ea6191832905aa0b5c03692b0800f00ac7c396c31f4a0b6c7d581bb040a3db43048e43036a1de40038f3d25fe01b48de82ad058a3c047d687150c620ea47d488eb1da21bf432d88a7119a1d7426c84e123c63e8420380c31cdd0ea631887150c120e4433b86f711161d6c45488a70f421e7c45991bf10a623346628699031a000c0c7875d087e110c3c483a925bd001e0158f8705b63eac0dd8f6d000e069cb618fa50c1206d4234966503c2411c7374007ad863e9431a818b0c120e441cd81b50f0a156c3c1832f0aa215240c89249213218047d68eeb0c9a1c5490280071f510b6e0158f872d863e941cd8f6d036a1e142ad8783065e15442a481910c524d64b1092490c023bac316864d1f521bdcad48fad1e7a182419183291ea60b540ef82b1115e2f6c10e8e6f080e3e820ddd6c51d420ad40dd8fa6856b1e143bf9600837722247b640538f061e04b57403b8c1248143ed91bf0bb24b62015c02b1d4200acb62803b00a606ec7d286111f560ad416d8fa70c6606d43959375053207c47a9472b8c120e948df88a9088a3eac2a4877f0aae3bac26a84af190a377c347865a856b06d431281f303e2076c7378f531e7a010444f9099199e3eb415a8eea85b70814029802b03763e9430481b51f4e0b6c7d486770dee3a84222885107490b6e0158fa70076014c0dd8fa50c1218cc0da81f303e2076c37e8e6f1ea63cf444f864f1f5a4374780865b25260b6a308c1f303e239bc0448f52837700acb62861f0376187c029803b00561e141968783064615242ab81910c223ea439586010c923cf411e822703b2075c7378f53264a02249a88ed11f563bac26a846d1d0d1cae009910b0e2f0cb418d82188c231c143c286430f021baa24ac7850efe55e215ac27928d5014e0158f6c807700ac7b682b50c3e125430780530076035401596c5036a06443088717094652a496f95a9109a3d4c922812f1cde010420e923f244e3c0416d8fac8e2f1e0c3bf87428c2303543c287830a921dfc2ab84d51f5630142578c11184e259c34686010cce)) (q (ReplayFast.packedGroup 6 0x462220ac39d0732117a1e5c4a9095651ba1d4c39b07320fa489543a788f650ea1d1c6790cfa090215ac0e101ba2a2a159cbcd01be2a0214dc3430d1e159c3c8422d899e4eb4268405983ce01620dac1e32235053622b86210772131c25d870f0f2a18fc2df848080b3078c8914051807a4b7a018c0490002053499b40018aae15443c18785036a00041cc90f30c5649b415980511f4201647a9822d094613d49ab829b1f4a07c415a865524b6194c7c38fa928da3eb428386fb00610ad615a850f026a39ba15acf3d03e23e1cb3f92e311ae3eb43258fa88537014400080591ea60acc7d0926d036a5b0c32286491f0e3eb49678f3c845b014402c8f5305663e84000926d0aa20c8c1948557045a3e94b6186450c92141c16a812d02663c0409a8eeb1dba39ba116c05100b23d4c1598fa1045a4d640998eea845b014402c8f53000249b431681b51f5608b40f89260845b01440da800124da54e413c82b31f423eac303822d1f5222a446387330e2a3eb432886531f0e213c79e4059856601447d080012a7209e4936862b21e606d42a48557053642647d584d11dd64d5c25680591f4a181c11690f1056908b6326864f0c963e1cb3f822d1f590ad670b8c250df6076c7d4864f1e79016615980511f420004a9c829b1f5618ac84c8eeb095a15242ab84d109ea49b43c086430cce39747d4405187460ad402c805126b20accb4e9698856b0164000953900a20a6c9ac8ee3056a0e8e000840f010d0ad60988e5e80b30004879805900a24d6415980012a720a6c7aa88d3081e5a7473a4051800243cc15980510c5642642a4855709a24d5c02cc4570e2d014600080512cd613d49ab847b00550146159800124da54e413c81b509460ad4207840d07f2016472f8f591eaa3d7c7a8860700a208b47b0864b0ca63d7446b8f348717132477d405980020ad4206840f00b20b6eb548e7880b3000415a840f081a536c93682db0ca6192c1fc862d0c5606d402c8eb9114e1bc41c58f3b103e3e521c5c8a700a21bc4159838b018a3ac21c5d219258501667358e7f1cb6016446b42db80020ad41fc840d081e54e41949275056615443c085570a0e536c5498c41185a16643bf8c3f0aea0c6c1948f850ba622442dc8c32856b000418d90f3065a39da159c0012a720c6c19481ad0566102c91242b3856a0acc7d242b5835a0004a9c831b0652104494d88fa85670ad47d5860705650ad6b4d8000856719640d68f53000249b431695390c5643cc0da831b0efe1e041948729054a473c2618f8709ea4d5c92683931cde536c02886611152229c92283c705663ea4327864b1e7a4d047d642b38cb21b1437d946d18761b3461e42b1879a141a14cc345231a25fa116c715254649a439941f59d060ac4b6041ad8ba25a9a0c5c5b10f8902263ac8c4080a7105404340379b6e36fc6b094af16c100c626e8c2a80571e043bf87c4800f01849904001805600040188007006e0b6c7c740378c3e5b0c735841b0cde02247ca400780620004003802b036a00dc7b38f8f0722183c30f805326a256a47748f97240a2134b63862d0c8619143248f951f323cec33b871503161f42029c02b06460ca47a880530c8a19247cc8f3b05aa0774af9405380563d4430f80070f0a1e0c3c081910c0207bc388896f0df21bac7ca403b9ea20c8c19486450c923e649218f3a806f5b0c01880371f7a3ddc00080070c1e06d44b84037806e0002018c001005600ec0188f671efe00de3848ece806300ec000800700621bf401581b50a92155c01b80531cd63e547a893311f1a07c42ea88a9237e212c77493591f2e133425487091845014e3c2878100a500de3c28781006e014e02982b51cfd00de0038605005606d47358037237e22a432d86312cea227c7cc403180761964000802b036a01c40188f95035a07d4ad4822d1f2e15242ab8f8d084a133425487091b8107d60158f9500e219640da8f5103ea0a64212870918050a667ca822d8e12215a0d6c6fd000d00c601d8001000e18140da822d2b5206b47e480310dea5b22018c031072218143bf878105323d2c0c5863503c2013c6238eed1152229c7d991bf0de21004b588e9925a6301c6048fcb0d121d5a14cd2ff055a0b147e586310e2a196c77688a71f662334200875d09b2237a0d6c7850f02193437986eb043e1bd40d681f3036a3a540278eba845b00ec00080070c0a08b420081ab080219640da832306523d740fa829921b617e41698f091e962f6c1598776853319543288f4b1e1a3f2a116c03b0002001c14c86350c621bf41c591bf045a3d5479f8fb70252429c781438b8cb201c4a6d81b526110a6632c807129b6001c0da8299237e22a494b42998f0a1e0411682b51f6508b690381351e9e3d547af884b26b23b8a044c0410d8a06d41968551064659a498c80831e763b2c122805d045a33840b980a9166500ee000803b00a6000401d862f000e1bdc30281b5011239940f9865f114e1bc414c8f390caa01b40d691f51e9e100409a8f728533089c23341ad8aa2155c32a92ff00da46f416291f523a2100428540898002001c30281b51042022472581b50c0a208434381f3230a22a48df81ac8377100424141ad836a0cb418d8219035a3ad49028e8905324dd2044c089036a1964a6d9185115620a445388bb115246fc000803b0c5e) (ReplayFast.packedGroup 6 0x520c2c2896f15352486336942c921b4d84b3747778cbe290c0c28a430eee197c2fb85f11666268c48b86ed290624344b7817e921b197c528890d0b2211642c289212cbe459447e49a39666290c3bb865f14a217dc2f883cb17921bb4a418a3527e2268c1a48b6112de11648c94bc99666290c2c2948312de2d8632f817e8903197c52885930b2a163c2404b338cbe121c3bb4a8b92b616e2526ca7707962492521c5f70be2290c3754a478b2616544aa4a438eee197c47dc781090e1eb447d4a3d8f5a28f2444c8890d711dde2f885e907360e643bb866d083d28f644487ce944f0e741cc858708bd287e34892b2942317dc2f4839d0732117c23089df8b0a1aea4e7c12f212d271eb179171132126362d8958e92c30e6c1cc896127b60f8c4b6c3eb203925861cd8399225616fc89f48c78a3204149ef424d8f6209342b38a6a849b25844b6824d028e161c4638a312cb22532126ca2512be0932461c3df11850936518896112da051c3c0824d118e46243d6859114d62534ae085b9014202b444889b522e64f1c8eb89a0849b25b42c1859112c216e4448889b22e61fa40a3878114d6290c9e3920b1342273c42889df10b626d4126897692f7113c1c24971abbe22424b7c149118d25b6b24896092d724744b4c3cb14d506d60f381b492cf1b1423949658f72573a4b0c7b91405257e2b38565144d256e2c88595127524de0559398925346e4a0548fb828e161c8c448df84d254da46bc4c502b523562f885e90036004c03f866d21a225f44ad8929286225ba466c1672842232605389ac918f1e04a1547a18b0a1e82461c5330751211609f87f9108a0e1245dc2ed07091f9e1ce83990d5e1f9a45bd1a911ce0c1c9dd431186220a0a455c6ad2659227e1ef8532911b0d640ad4853868e214a152c3530549222e1cc839f0e7e160426a48898efe051c2c4918890fb462c0a9485384d60bcc152485186725282427c26b05e60dbc169484da37214d2425c0df143d20ee1e580df148d207e1b08f448fcf161c23247db81fa048c0b980a1018d1de691585b28cbf1ddc32f87788f430e741cc93d68ef317c43bc85e90cd91e7e882846d20dd10fe0a3857d087d1e260008f291f723f148488eac8ef30e641cd87770ba6107a3bbc3a914291d5e2d185068e63285c1e589048e570db405493868db7079c0e791068d33168c28445f986e24942222c20d0889147682e84e920850ea628e83a8892b075c8804445888a263a1d4c399073612542e083a90e2217e2347d5b511c917e61cc839b092a17e42e04661a52212ca2e0d12d07d20fcc1f7912e892b0ea424a87110cc21702335c5a90abd19861cd83990d1e17261f083e720410ea61d485c88b830e6c1cc9604892b0e641cd83df0be217a424a96070cd640c224ac5e90be20f7c1cd849507c20fb43359026892b0f7c1cc901f075212241cc839b2d1a12541d4866107c20fa473185c08d1f406c1f690268cc312541d4839907365a343308e690b81198624a83a907320e6cb468c570b8112561cc839b2d1a12542e485c1873a0e7c2e045c9a0520e6c1cc913107ca44f224ac39b0732315c73944158b2a0d94aec43cb879610542e8839b0732172424a85d31d6517261cd83990ba6393a2e0c5c90b82157a2fcc3df0b9717c42f4866a87530ea41cd83990bf116fe1f8898c882b0f2c1ef801b0026021420a83cb0b9616fa2fcd01d0bb30f8481145bf87be17c42f4839b0732407481183e30b7d172e20a83cb0bb2172c448853507530fbc1d445cb87960e648b985cb12fe1a1c230807d12c517661e5807d12d5172e1e583df0be217a41cd83990cc244ac1f585bf8ce24f6a20ac41514a111a623489f88a3b0f7c25644f5ac62027220ac41509ea147444887fd22e625fc34389f901aa0e6486687292a3a290a28ec5350a2617e452144f587960f7c24144ad8036004c04044678a26063e4488534831b06340c787d688870da4b3044158796105428e85d50a690f2e2ec83cb14a1105607184ac879717442e58a15082a13d42218467079620242df868f2d3e1a648c4843f0b4e28a450d89370d9b02a472446998ba63e72347c4f5088a1f9c4bf4443942a10542218a1f0d1e026423f8e9f1d42170c8c445bf873a0e7c75185bf20a91a3ea9e8a3c8cbf0e6c00d8013073211fc03f84208887285432f852b08851a261a3866f84d60bcc7c2465f8bb229422fcc399073e475422b85f88bb315d42ec865f144a13d450a839911221ff48b9846713f243344bf80d50e521a1ca8e846108f628f413089668cbf13d432f88910cc31ff48b98f37088a25fa32fc5750bb112062408a4c8c2302649bf45f98afe54ba2ead635112113d627a857514a217e42ea84f514a202642ba8399144a28c423085910d0e16e48db897e8c0b0e3cb1545d58baa13d452885750bf33cdc3fe88910bb3123c2dc45d58132025c27a8a51142a15d43c385ff0bee17c42f485fb0732289423d87cf14be28c44d091611122596ca1f89b50dda02ac365907a89eb174c1cc8f6d1ed6125220ac4790829131e3ff8877096512ee1b08384882b15e420a44ad927e271a24ac5c30b964622247c59114611206a0c839b227204544aa4469a34225fa233c7fd22e627e425790cc88870e641cf85770886133c22bc72901aa51ba221c399073e594221fc7810b4a))) (q (q (ReplayFast.packedGroup 6 0xa6c52f439d890e020a1ccc39d08ca051c1d38583231205d49c085bd14a2020c243824d0bd217ec1cc839f090616bc29387450999123e1b68f5688cb0e7404185bd0f7e121a1cec0830b7a123c244846502ea051c1d38583231216f41ce8399073e12b42d78527099a1e548d744ad8f6a119624785830bee17a41ce83990d761192247c175010616f4528824d0f7e11ec2a58513095a123a2a5c7bf0b0617a42fd8399073e133426780ef0e8912b629a889122e612b453b8953075228d2256c583073a0e642b383430f221a1c232448f934a24b44c5899306da148c96a43e393364f7448b43cba2ee078c0f381cf21f5020e041839d0732117c2c3858512d50ea61b692d4810b159c2dc408387960e6c00d8013073202141f19141226a020c81683e507510f8e1f185f70bd2152a236c1e300650f8e2fb85e907c61b043df86bc87c702141e5839b0732450489a915307c60ea65059059131502161e583a9010a1efc426846c810b0ea41e5801b002602143c443a9879616f452884ad0f7e1e241d48513091d12b61e585ca88db262c5058691141d0f2e2f48013079606bc01943cb895a11b41e5802d0f6a197c38691551042266c4d286c71325208610690568e1b197c1e582090dfa266a32fc46d0bee17a41e586bd005a455c8a986fb14bd12b61cc839b08da107c28985bd14a2123e5358a251342123c3ea446d8bd20f2c2f8866c887f164c9f943cb8b7a294412683df005a17dc2f4839b00260e643df86c1087e108428981af00660f2c0f2902f1fa6407481684458c1e208221fc013003601fa1e5c9690b2625f21d3c3a7088a25bc1d3c5bd074e121c1ce83990efe17dc2f483a70d76152423243a78cbe10fc1d485bd14a2006c01083a7131602d450693f102ea24121d3c65f095a10fc3bf85f70bd2006c01083a70d8202d423689590e1a0f2c0ba8909107e2682386c77f14d5197e1968323005a0904256843f07521dfc3c0870f1312275432f83a712b225e43868249136d25e64d2898f1302215e216873186d61b6405593868e1b1a5412489aa8cbf262c12489a8895b1c4425644a9800212a2256c77f095912a67908f1709523cba256c7810b7a1f1221fc9792d46197c21f89790efe17dc2f4839b00360e64010870d0d7611ec05a84ad02ea2434398470d8cbe1524490465f92f2215c2fb877f0bd21b043868711071e197c20c84ac8cbf1dfca6d865e8f13282c4c58695142d1c36388846d87323dec1cd8f93005a3ee41f18788887f25e42de870d090e16f4528877f0e1a257c2fb85e90d8200b44bc851300020cb4191878107321bd44c496a3048227544ac85910b66223c8e1843f0c7211b475f8ec7134608244ef443f80021e0401683991efe3cb47de83e30c66082421f89df934a23bc4c049d5805a0cb419182411f8a3b642368229135926261cd89d48e1b0e6c4c48ecb0e1a27567c9839b00023c6c765802d1f2a0cb41918241041208a44c0498992f2262442b839f005a0e742a885491db618e41cc8ec7087a268e37a80011d7e5a8c76a83e3087d26261ce854907321194386c39b005a25e419683230efe17dc2f483990d761c3423d8241095a243450680ab135125e6222896f873215241ce845e92c723743c844458efe17dc2f486c11f4e00041cc80331eda11147504961800208240194959946a286c34a8992926b02ac054892e9207585c019484b8ada123407093c2907707940e781e720111eb600082128f43432c0ec8ff88cbf258c4bc869512b100b60168a510b7b174432f402d8b7a00b43d0895e805b16f401686c51096164cb09922d0b72240c4f4883b111e1eb4a5e91c301424e644f6402d909616f401686c50f7e257c916836d12d605d44a6492580ee3f6a3d0c02d0f7e16f412686c50f41240eb09903b126923ee07c815a91135a24150484b805a09344258a090f7e29dc1e58925069616f451487010bee17c43798a39107e464c4d2484d895a2582425c02d049a09744be4085810a258241dc36106ce27523d6c77d0d8a223c448916923861e9c3d1830b06c227a44f989ed085a3cac23747a1944a280c53885652c251dde1b3922c8c132134a0545c5836208522dec02d073a0e642e285bd0e0257aa2e2c02d0b8a1c243d045c5805a0934362839d073229342c985bd123a15a491685b905fe22443fe815308be15fc41d45bd8e1200b221fc609007a079c9a1402d887e23ec44494830eee144c3d6802d0b8a294451e87cf0b02161429a88910ffa240c4c4896f013a212c2de498991fa265c06f85bc92df096448b49039206262404e89e8805b1e0400d802d231110fea41888913be25bc47d89a3087e060a4d1c8890bee17a435e8777144e268c5284a27a90622244ef896f11f64ae24efc5f70bd2277c35e4a118b2216d247dd48311f61ed44b549a38b9e2842490c39d0732119247dd483087e1ddc47d8533087e051c3c08583231216a429848fb9242520c21f88fa92d325644b187d512f12226a41878112d2051c21f88891346289a444d4830f02051c4448583144f1eb48c44889944e520c2fb843f0eee17a429785a911120d542fb85f123261bb24d1c587090d24862f885e90736006c0098399124125a648e87770ba2520c2fb85f10dda25a40c281f90bee17a41a482190f6a1ae24b4c9a312d1290e2d887ce9347) (ReplayFast.packedGroup 6 0x3e3401784a90c2a07b440985050de2015478144e7800a00ec60284c18002139c2608f1289cf00040f581df1e2113060f581d51e690c6625483e7063112a67aa827d1f690c667cb827d1ea107b6194832305aa3d5479f81ed1f6d0b6e74180011cae397c19183291cb60b540f6c1d1063100ee0f6800500021e0c3bf808705b654d401d96a32d1e1c2c25484c100663d4c13e8faa89830004196831b042a17c45cb44a9800212a472f81e31cad12a600081e503de3c4a01dc0050efe1e0c16d95350076187430c86730e0a1c4426091e509511306000832d063608543c185510f02155cb4684a911b213047a88f8d1e363d9c9b88f968983000499d85ff1e26395c09a8f208077004c3c2878300750b6e00980010f0a1e0c18d8329054657ec2e5803b85b6555c30086730c92191438896950bee00ec73542db8be619c2140c00105023c4c797827f1dbd0a06927827d05023b8a11ac6190469099632494b4846b1c2c35d41ed810e0b6a0f0c89d0c4e0a843a24005800a0e3c2e98774836f00040f081ed1e2106b63c1877f0c4e13020c4ce6f07e63e8204fc061046900d6ae18842800b06243c2877f035a180c27380430cbe1a1c311919b0d7610f437a870124423a841968323047a000435f80330d7a3e9416f877f1e7a22e440b88290fe2204c378862f040e00d4113921918a606dc132800506b60a6404f46bf80023ef47968f4b03ce182c45c863512551af60f381cf1e85197e2738603065a1544191865f00be017402d8f3d02e608ec76882250be231240548b1c8cbf06b495484e68c27156c2a885490aae089492a45f192c23e9a22ec00108ba17c4794445d8412081c75641ad83123e940d680010066079c22e8fa90df618bc7b6861311723a82309c0010066185c495460380020cb418d821288bb1c04000832d0ab60c6c2a4877f08be1afa0d6c18900020cb418d821508ba3c5c7bd820919023ddc0d6968688bb3e9c22e81891f4911762a4855b08ba0004196831b042a00cc0f3861312c22e7a163c4a30d85062600987850f060b1c0c986490c0219cc95b92850c3a1c1438881888bff082464041899eda004c3c187850326180430187f71f4e3eac7d687151f5200040198189072219dc31b87d11162226475045f184163a42163c2c7230617c432381ad256e4a14966932b09530cb4191823d00020c6c10a8f6d1f5212a47d083ef1cdd12a632f84a9041217fc4a08f468953155c2a484cd00023c44254822719c5197e2ab8549099a2e7463f85ff09510b1e0d682c68bff073c0f28e5a8be31c44b6442c7858e17dc2f845fb8bf617fc68486c71a1d17fe36c86cb1c5117ee7008cf50d9237ea2fbc5570aa2141c000832d06360c8c33987050e161c4411e82151e7a17dc2fd85ff044e2ed45dc83c5177917fe0008f2d04123f122fdc001039e00ca2fbc0010bee073c7908f2d1e6213741138c4c8bef2e845ce83c5174917c6000832d06360c8c78d8f3b0ce61c14385823d1f2a08547c982270412073c5ca42c78aa2155ca6485f1058e06b428445f18f061e04322876c8bd3189cb1045cb80021e0c18d877f0652186c44495348b7b0bb44e345af892e1494266415181be054225dc37529f9119619283170541012602490f322764cd215acbd505da2fd2159c2b505650f8e009862510390e6e009956b282509369c5916b21c9020e2d887c8805b16c43e640138026280c12e8976804b15a47b8844f0035008619988ba80370cdc25d40138b7a2944009801b0f6a29ac2b3839a8037004c041802d003600842328013049a00921cfc36d1eae14649f4402594be253453894311369004e00987b502ea25aa009ca71002600942de824d0f8a020c0ba85bd14a2164c0a4802d0efe161448e91890ad205c42dc9273111e55444da4025849a297a009c24d14be004c01286c913690096009824d0b7a00b400d8021090e02dc84380c120b5004e0a4824d01060d242de802d0bfe17dc2f48025002649cc2438a310d8e3ea4a9291930f2e1ae21cdc24d010616f4528802d0036008405a895b0b7249cc447916f22d20f8c2d7839b128a094c497439b8b72223c8b7839b073e2334af4836906ca03f44d39259135e16a474b45af926a232449d439d86de0e722c6c2f3241d152e2c992a6895b0dacb31448186e219d2232c0b524e50e9e0818414849b1efc4b587bf074e16f4528824d02ea291c2dc888f22de45a41f1c083005a006c01080b524e60f8c51c89b921ca25521f1c3e3127650e44d643e38d9a4e2c49743a7810616f4528895f0fce58e21ccc5930b71020e25687bf0732020c47e825b122d020e2de8a51073215a424088910ffa223c8b484ad07c64f7404183a70b5a05fa1d3c9a52816260c2b484651326265c9d2888b05fe03540a940838b7a29442b48083090222443fe93dd111e45bc25683a70f6a269424389930b0a1b348c48149125912062de8a51095a16e429a858d0a261ed424044ad873225aa232cd1105fe0d044cd8993274a26921cec2f326910e6623285bd0f7e0e742328589124211942c487bf07320d2c012801302b605d407c87950f6a0e241c7802d0be217a400d8013035e5374b08826b23c22352232c5bd08ca0e6404188c3142a11ec51889a1144a20fc535446582ea26842de8a510732580c545889122e6119412d8a6288cb)) (q (ReplayFast.packedGroup 6 0x1f141a3832900020a8415187830efe1fdc01f80f10e8657ec31094db102d1fde1a3832900020a8415187830efe1fdc00b80e90e8657ec310845d10291fde1b8834706520004151832d0f061dfc4098743270205fc40c870108ba1fda40cc2412a020c62409c371068e0ca400082a3065a57ec310845d2b3a204a40bc45d1751205603f8813a9b62ea23fbc0010f0a1e0c0d6821d0e0a0f2c4ab47f1800a1dfc3c0968f0f8a174c8d584288fcf20640b247d18aee0eac8e4852b0aaa133a0aac573013205523c4c77b0ada1fba3bac597078a11d23a5c20126951c3636691db22c11c1e03c813e8def14642db46f18b1e17a2360c49f021a142a35fc01d002e141235ec7650ebe068235dc5191d491a9e8b1801a8cbf1654a3b465d86b216247c846598ac62374905463186c20082317c1f90476464c1f182128c2b0cdc43e801a8c270354b29460786c20ccc2ba95608c031ff48b989f9230e1e3a108d39521c9013e94f8d10805f00bc0e9804f10924b4a107c20f04220cc22ffc437016d17de03383d68be3597417f8e8a8bd3158c2db45cd815210b478a45cb8b463c72009c0132bad157600996428a0b004caf744e780265912264c0132869130e00995f48983004ca2844a9802653921f5c01328cd0e9600995748717004ca7b432f8026504a18cc01328b10b8e009949485b7004ca2742c780264b9a157c01328b90a0600993ea84fb004c40e427b80264efa10ec0132645083600994088413004ca0341f580261a9a0f6c01327f5078600991d88397004c93341ad8026496a0d5c013245d06860098600804f004c013419f8c6a013c30581e9005e067c96982e522be59920cfc6350c1607a49724189a3ea17b421d414d8c62181c32e4081808206c201dc4c3260900e6261920c800b0ca43c08323000a00e40c4819f0342020401d84c1010e3a4c0a69360834314141698ed2833f067c0408005007606240d08f3d010e18d426080011d264d8c0d58f5300663ea47d6860b0df622ba0d5c32906460b540fa8e5e834300140c4803b010213040d080871cb60fc40a68f38834300140c4803b01020ca419182d5098206b40d5814d034106b600281890076021c04084c11d060fc40a68f8283571304af9419f831200e4196832304765a3c0d5819f1d8608a47a587091e7906ae002803b031213045e041a19e9e0fc40438e5e833f089430987091da106762b3859312c5053630180390b9a0014000831b06525a3c0d6870f02990626002803b0072479432c800106360ca4b47808729b60204749890d0b9a1c3c0d68603029b0a8c0a68281098614ca0a6c45d172d0206002803b0cb2021ca6d8c0480ab15b49e1405180860eea01cc039000a00043c1831b0efe0ca40f0814d0f02373c02880550076001400087830636154419183290aae0a8c699828123ca23642838dc503120b5c04041898cb24c74a6d40819ac61d641718f6080a305346024039829a015401d800500723dcc8f280011e423d540f5860b0f061dfc7c6921d24f609e425488a9237e20540288eaf09461d2c31082091f6100e60a68055007600140c4819d0c16067c7a78f6703d618cc93d88a9114e20549228039099204d47728efd1cca00fc0348080833f067c7a881e70c66182c791927b043a397c45488a71dc60684922838a833f182c3c185510f02155c0f5936d0356072c7918f9703da00f430587830efe46fc40a80511d5e067c25182790e9618841048f928397182c3bf8e6b1d02487493d8279115246fc1638050835707ac30587830aa21e042ab81ab039607b6454870711b23e620e5d0c91dd206840968efe8357017c0f590c926da182c90e927b04f222a48df805109464a643c1877f1dee3a243a583a50c423bca0d0c0c9007e072a0cec0010ab615442a485571e2e3c6431980011e2607c4791821d1cae4cf476f4189a3ca01520a6c05500760834002803b00aa06240a680010c0e068479081eb23ca19647c686332d2259c40ce881511521bf432e419d80023c842ad85510a92155c0ce8ea2834306240a6872900020ca418d82a307e60f9c8f28f1b063239ac7c381eb0aba3e4c0d58f950c5e06844548815033a3a720d5c0011e361c2430182090dfa316a0c4d1e52d1505360c9814d1eaa5a2c7af83ed2c42189c7a7414d831205340c981ed07ce0fb40d5827b04fa0abcb1096732d090abe31386211ef509f67d596831f0106ae1f683e7032609f4b1082af0c4e06ac7e442af83563dfa13ec0130f0a1e0cb428f971f2a189c92d427b83da0f9c000862f23ca5a147cb8f1b113a07ac77481a1241200e20f6c189029a3ed40f6820da3ca5a120f6c01300023c840f5860b03261e143c18627113a496c3008eef2ce23ecc31680390dee24aa0c4c19307e60fac1f88fb51f1a17a47b9414d832639d474083e707da39ac2f48e6480ab00ec0028001065a0cbc18d83290982021c273818903da09f402a827b1cae39d474083ed1cca22740a682a11ca239ec725821b041909ee000832d0ab60cbc18d85510a920ca42ab83f307e23c847da8f73113a05341508eef1f62086c751820d84f608345cb427d9eaa0fcc72f41ed9cb60fcc79f405580020ca418d87290546130419180551cae39d413e83e705b639ac28282d31ca60abc5e2405580020ca418d8729054613041f983eb1e42) (q (ReplayFast.packedGroup 6 0x524a554889863a552a40bc0012671172e29285ca8d8316ac36044cb86fe132a35fc00f0d7d16361b7858c8b5f15dc2d748158b0a591a409c61b24f10abe18f82ae8103187c0404193832658823fbc6a527c11fc60008e568f43000479247458292522a310c6532889184e1aa9598864f0c9caf845fd863a58422f9c333282117ae000901888bb165ca3c435b8c323d02149c00105250abe19682ae866f05742d88183052e1efc60c87b5187202ec62042a7907a1adca268299a6b2085a14bc567187d0a560fc9580803325ec2db40118032205400889ff04a226c20cac77f2af5008e04c947e8023004400c881513fd004600c819100220d5c4558022802306540a78383002206120cac195032224641aa821284b30dfc19841e58f42073c0f29000832f164c9f6418786ae22aa00cc01912ba097412a8986809f0ddc16e4023832a0644011845d06ae084a011c19503220d34109801880371ff444886ba8023061c48c801b14ce013c0088193032e064401182990fee096418982d50ed222e212cc19105320a544c289e304b21edc4ec4295866e0d6ca9f82a71119008e17889728023299c0c389190bd6004401185fd102d013e5338187123217ac00880230bfa205c533801b0c42246200dc2df030e24642f58011004617f400d874501e645d4309804e8037006c989404f9112013c522401b9232061c00d8a6d10261edc3f8401b85be0d8400d804f10861ff453382df0be64d941a78295052e45d44ca48b984ae32e2444c35f06c20d6c4a78a7311122782426c7291099205e3a280f322ea184a3f8c34f0fe118861a787f6830f061c3db826314b5184e40b862128dd0a9e39488430c260a9a3fbc19703220a8c22b82a085330d8419b8575053117ce1b08337032e06442ba888d2896185214cc88d272e18520c3c919066e17cc0c385fd0eda22e4536836111ee299c52485990fee013c303801b05322234420860d22d21e9c9de86770eaa1d44a0b47f783260b7c3fb82d89173246453688bb003621048b488b891770b9c4ed48b994923de44ed48af83aa396a170c2e106724f343c7489d8b2a48ca44cc567293522368bc838490270524409404f866e013a445ce492a264f42444c3790326065c08a8e8e90fb159c2db484d81aa45d2424c51f0bd1204e3c08381232918863108813138520a627e85308ab31624446445d8fe227f412d898680330e2400c401f88f6508a00cc8290032267400f845d0d0e156448c401f80321e040ba8a6d1292007c516824d136120a600c877f14cd00661c68195032e00641984817902e272a410c1db1ffd207686781db21dd205e3978a3e803300646474815869206540c882129027037448747f78326006401181970236538c08f47f184ae098c4cc466382ba05f215dc1070575188606f80e111fd1766855866321bd172619e9560857709a415d456186ee07e4120814706aa0cc4139862e89971b943d743e3ac463f6c062903885b7026c04c8a9e806f0c8401b427d84fa3fc4857812f212909f613e8fe30252426a13ec1250246404205ec24104fa08ea03dc6212a762d5a01bc4cb10b60dc40fc8347232a1764a39913b04261a1c0d183e329e2028418c807b006e144c2e882db0f721efc357893f0b9216542b080bd0b6e0bfc1b68365112251d46c645618ac2056caf245c9971e1dec2b3880316d62e445ba85b7085a06744488303068a21948b9930714fa111c3c59381094e2dea16dc4cb10b607e41b883e329e20b6ca2185ed22760d1c1098625232a01ec01b85d1034651cc18c85d90b9205fa33cc6b70f8918861308b0e8b9351340ad85890d710b6e1b8834703f2084c1f181a30996216ca789195227601ec01b94730632120433c8701104101ee0d1862506e24ce424086790c860b6a01bc34703f2084c1f1932109960dc41a3919503f2084c0d1947310b60f8ca78831922fe0a3c89d86250bb21724a2192ff0bda194c3fb87f1084e188401b87bf0f861abc1de85c109a624fcadb8dcf16c636ec8f8888f22c100de3f884271036143401b95fd00f640440f8812d1fe900de01b8dcf16c602ec6e447f78f721ed43dd88170d71188631087f18e1e2072310cc050c420ef42e046218d6e513461f8c41162e23b454945c989960dc41a3919503f2084c0d1947310b60f8ca788319227618942408a5905c61fc21f1c34703f2084c0d18371099644ec312943d232a1764a3994470b92205431786790e020f8c171831905b6190c52c881d10421fdc2138621102617045854821868e176489d81f9042618942e888210d721e5c0ad817e9043174440b481d8ba6121c40bd44d02fd205693980650901204e1b881f90b92511c89d83470426189446984270e1631ec92384808fef0dc40fc9447068e084c0d184cb227618948ca94730d4a0b6c0e185f909020c64171864314b21fc22ecc1f909960d1c1b888a326b51726033806d047517062e095dd0bb2172480d41f38fee07cc0f881ef1ffd07ce3fb90d703e63fe23fbc1e32a611fc61b88b170c43360462044cb868e00041968213068e0ca400082a101aa0a8c3948785065a156c3c1877f0f020dc4310817b02f2174c3e1950b0fe21d0c26594cf08ba2a74a378cbb165a32348f887fb20051fc6194834700020a8c31087c302f60a8431395fb0e821fc2310c77f0f02) (ReplayFast.packedGroup 6 0xd642c48391072e17a444888750966148606a815a82cb09fc52740fb84fe0e5c1ca814301f6166c082895d0f1222043f188110b42059418685410ac6295c4fb87b514a509fe13f8a010a421f0c52e45218f7629bc0bc894b017628ba263c5a311ed12de39f883c84ff25a425b886d02ba284c3db8177109a29bc3de8a6904fe15d45258615098e1484520486d929625dc51743d787aa0f5c2f1800b0779218e4628732908b25444b18a3289630e441cb920b0e5e12c2308c74f09d516962f2843a898f131c48d457380f2211207dc59b12ba03ecb1744b790c612dc23f85a50c2211e4510857302ee24522d2c863096e11e430885a5143215cc0bb890a8b4b218c308878d0b4a21b43d98177124521b630884b708fe11e443645a58c2212dc23c85a510ee2234483487782ee218a2d2c61110c615cc43b83390ae216923c6c3610f1921de0bb891e90df0ecca00486d8ae6098c510456f822a1da4acb44b7896e29a430887bd12d1131e5208391072e15bc06f84c7294d12de25b89330a56144c4368a408f1b4e94437895e8b4b0e441ca868d275e4daa25bc5a5109a184448886110aea25bc2d1878d0b4a0e441cb894b14de290406f94a70ffe1ff443b8843096e1cbc4e6838104a221444d989dd0ed2526413594bd022a08dc16e496f8b4a2134525896f1482145c436496f8c222446332888d8ae6288a332c3ab0cca1ca42a3923484ff15d41b0825702820ce43bd8397072a166441c87fb1082236c4fc838504a21e3cac3827f13661a1c4cf913b13991e36446859912de24444998a410282053c3c6496f911a18442d2884d0b321dec1cb8395028215d441c87fb290a27e451180d52a892236525888d122224cc0a0814f14821e342ce8a2e9267169442649118b4a15d42b6891102ee24f2446c5a5111a15d4426488d8c22169430a884d929605dc48d461592e60d8419c8615109a2232308c6110f762802480c7290f221a1c9c4486d8aea0e441cb80df098e3df2308c61102f2218e2d2894a8c2321b42d28a05140e24cc4f586110b3a1dec1c88397072a05042ba883910c625bc48089e692df15d41cb83950ef6050441c87fb087a0d142ba815301aa037c4b7495f8b3a0e4c1ca86c708dd240604c844890db1f04500461182ee24022d2c5a510da257c2d287b312f515ce1c88395290a15cc308497b90da28dc4bbc35f12c7167c1c98395015247bca10487b8b760682436c5a50f7a198e1b68395145e02a452e86c7270d16862d0836d1eae145c33147e787260e5423847898b36050c1cb83950a2e1e24436478d8ef60e5c1ca88390ff63df448d466390161f8c4ae45a594d216944b185a50cc605ec43d891a8cc7198c0a18a0112ee0e541cb878906be0ce43c687e705da095c52089cd270a267a3c6c10502861dec4bb89410ae20e541cb878922e60ce45118a410f1a292a4bcca3b01de27224bbc35f0ba22024421816702ca25ac09685d3072225e44bb913092f30e4c89e497787fe588a3c6c3ab0b5e1ca43c6868724f925ce178897492df27bc3e889e692d70ce44c8487b8ef617440a18397072a15d41a288390fde1fec42088db101227e468892530f1e48cc06a872910f625ac0828125132227bc8ba89f092d7548c0b2835f140d21ee06a887b2a46274442989e490f7049c0918125071e0e441c99115221e0ffc809486d90f625722d2c5a50b3e28ba2d2c7bb0b4a17440a1839707260e544b7897313d611c478a886d01fa040c082878913a627c44b589ee92e702a44f5496f8f6e25a24b5c769251925a61318a5c92c7167c2d08a3692c31ca4a7c495f8f661f04503495d872e0e4c08284ec92b716ac9ce495980ee0bbc09f4957868e497a4aac9550156029c5b9495599f202a459e481dab1a03e236dc6db1039254e32481a0929f0c640b9494d862a464a175c58303c21352162c2eb05690b0e16182c527c50a9613582a48e63246429c87309293245c8dc95aa928b07e41a7821300022f8c0a3933328e645fca1e88a3043a505440c8182873315c41cc4941872a0e5c3f746658afe51bc06a866492771a840d049358a3e482c02a88e50a7621a4424492f85ca0b9c696457b8af61e6a486cd4b1c2a1cbc718403d807a2432496c3fb0a2124ae2c9859516f924862dc891d8b2616545c8491986d61b6491649178aca0e62487c4e109ba42b20eec1dd2026074c86a41dd83a207747fe41e9a19e07a487c40858b26021235ed0ad21661374858401180221af21cdc0110735004e00880128abb00442ae44e78022139a261c011098512a600884a88e43004439043eb80220faa1d2c01107490e2e008838a8c430044310432f80220cba18cc01106310a0600882808e8b00443a2427b802209ea10ec01104390836008820c8413004410441f5802207d20f6c01103d9078600881e0912f004444b41ab802206aa0d0c0110341009e0088026921b3b8430b90a09213075c0f18ff6920b1654b2f48ff86aa061247ec56722c123de24b85250a1523761be819491b316143cd44c1834613020c8c191004e07fc0e59149039118ae315909891ab0d64b0a48d3801e002c08f401b8036502a466c2172a7211820dac1b5006523261268bb691874274091901291770ddc1928273017908c61bd8230803f15fc00f420f8002083a2dec3330b7905462b781509157)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45cc4fc90cd12fe035439486870d375474ab88433875614c4b0e41459bf64d3464940959c5602143e281751c5a223468582050ace164c2dc889122e61ff444791690dea1dec1b58919245a1e943678adf02822d6c79b8f7d13f243344bf809501ae183438a869b116210cc0a28838911b164c4468aa527de3132446c5670b26246444693ef192522362b3888c91670cfcb3348998b72164c700488d92322b7a440c229018d0216042818290fb24043c7487781f60d0c1b685670b7248b4447889122de45a48b986cd1f1658ec3c887150c6e183434588bc90df467c4484085810a38941308c2c810b02143dc8e2c810b388c437888110ee07e41b8887d170247c4447808490ef21dc2b38899167212b45bf488190de05fc44081f906e20a544468b8123e2223c1cc88fd1ba9223614a837103f22e0c6f191f1111e245a440c881111a2266438888f22de50e4685488d9102159c59c891916dd22065c18d0d049a37fa43ecb831c4e02ec6ff487797063434a188e2690e323f46fe486f99520954616486d873a58b42c6484d84f62532422c6d927190886404880b0fae20d411040ad8b3e1b2c05691ed21c920461a492a505e60a040d2945a8f131acc19740cf819e1e223f3c2fd05b11e3606785f911121e26034811e8ec307e41bb885b1b0250f438b81c104f51c9e073950c8cc325c47e1450f82ba05fa1cac6510cc1059600887e281f703ec0b2814f0a1d05961ca8a6901f605942b481410ef628bc2c88941072f224447e4395872a0e5a353c76907390e5e3da8a6e872b05942c980fb0ad20e5c1ca94050cc722442dc4661a3a20f742f4c0671e4d177e35393bc8bbb0dec3b087ae8bb7127439345a1a836125c2d68f270f12142a13fc769099503ee13f80fb149d15062d5820d02e503ee07d891a87f71914186c3910cd903ee07d830d0a810e4630d861911a90c361fd8a6901f60fec1c8884d0a46284c2d08a230aca4e042c9877d0b720e5c1ca888f113620e43f4830b02860c322d0c209145e2974363878d0b422804438817510221b344a545d78b06044c10681e110dd1666793895b00ce023c18c80b68a83147c52043fb87f6252c0ba8a0104ba25d223bc3390ace22dc44c444fa2c2113c42843fb8b2a1dec2b38143072a0e5c41c888f11fa28ba1c8c51914950c364a589cd02ea008450040fb81f6246c1fd8165061a159c3be85990a820e421fac583092e11da1c8ca010ace0e5c2c985b711361fa41ca877d260e0c0c0ce830b1e8a4ea42ef85db10a21d7446788d1116622fc37c85670b6e2244432888f23860e442ed85d70bba094412b86df0d361f9c060923687271efc0c1430d81f6292c1fd816512360c341c983f50a6a223c8e181750f7e250c4af893887eb1efc331439392360c341fd817512a20db4422430d94d20fec0b2891b061a28042f483910726198425193810a6a223c44a889b22d2217c3f48631138254b44bc83f5041226ea330c53501aa224443a8a4107220e5c2b184b28bd30d8406a85930efa09fc1c8839707260e542f485650b66223c448883910ca111c34388d51dce3dbc7b18f69098a100429945e98bd214d450e889b27021fa401089bc861b246c0b28a010cc20c342b28a22861b0fec0b2859306191986a268a0104ae267a2f4c391072e158c33085e887f703ec48d83fb109b29a453787b514021ec44b447e38b52125c1c0820d283605ccacb87898a22149c9b146f18b12125c39f80ef08ef149c26843fb949629bc0b2847707f628042a0c17512950fee0b2856712960fec4e686f10a810fee1fd82df05ce27741c0876929490fee1fd86f18b2228ba30ac4cb0f9d16861c983950b2211ba2ccc397072a050c2ca93068a5b127c08680e5244511de2ca84768a1f09fc0c244b18b2211c223bc143072a0e5c3bd85670fde224443e40fb81f6246a1fdc5670672143a07dc0fb02ca0fec258852d140216642b38a4101fa163c13f8393072a16843e48f27014211dc51945a18b42098c53787b114b916861b09381139a592c01045998b1e0c362db889b0fd20e5c1ca830d260e0c2c1818598861b0c34182859992e60e122a0c33305da143a296c0fb02ca0fec258827f0305143e1cb839500320c2c1869306896304140ba893d0b060d2c0ad80d5270224c429a88930ff2256449344778f1214d21fdc1650b1e0e4c1cb84ed0fc6224c29a40fb81f605921edc559008e3b9c1e0862311a903ee07d85990946136413f83910726158c23b83db1ede3d8c2968407096239821edc0fb08ee158c2cc84a309b209fc1c983fb0a5a3e241ed84b11ce10fee07d84770ac616641c983fb096316dc1c883970726223c448887910ea13b409184b287f70fec7c484131ccd0fee1fd83ff1ce10f6e03083db0a1d11de2b185990efa0e5c1ca930681f703ec13f839707260e542588913124623e42c786150de21d3c447941b238621e436284ed01fa3c9c0508477121512c62a085a10962252a3c4c86b08e118561cb83932b5e46ec37844b182ea15b42588391072e1854259887511221bc413f89c504fe24fa30ac1650b1e17a42b6877b072e0e4c1ca888f113621e441c87e909da0c2c1818125070a28022d0c27f072e0e4c1ca8a5314ea25442c785e9111e470c43c84ed09d603f43a78f27283602843628477146515060b2858f0ac6) (ReplayFast.packedGroup 6 0x235cacb41bb810616c40c181bb0bdb043408a81470976566c08981cb02d60d540b4820d0126156c19882bfa6ba24ca0ddc083097616c40c185ab037605cc1be94bd12661cd415f8d9f1232336a15fc4970c2e0afca59850a857f160c1aa88d6837716c40c1816f0976125c2d58187037602dc4ad85110c2e144c3a7935f19b502de2c1849706aa051c03380b7011e157c3c18001000a49c429383cd04f618fa0ddd59b0b06125c2d58355028e07e405880af06320784ab380d3065209c449185e50bda051c2c184970652157c0f0876f0e3e14441fa8188830f16c40c1816f0976566c2c184970b560d540a3877f0abe023c21d85f50bda1a8c0fe947b281e23543e681872ae602dc13b806700b6256c2888527098a0afc241827c830f125c2d580b10632061c138823d102e1c6c38995970376144225dc5b1030612ec2b185652b6e374c2d8873104ea33a22d2cbd705e2169240fd1e526c619d230bc511103e1422017c617005d248e2d580af129a0c6248ac03f0ab123be07c85588e934c5407c44bb8b621f2425d95bd0b62060c13a892311261fe444791c3124e2454477895901c2254225dc5b1030624e4162874906c209741c283330975207e289874f103d257600e894d893e4de249cc5b104ea1f223a4c84710d2458449c45a586c209741c2833306722f5a13ac1f906fa16ac0a3877f0b1224cc4a6819526ba09d400e849f0e9216942af49519b321cc466a494d86aa051c0fc83770eba1f34356818711aa18a43a4494b8d5a464a4a1c51f1c3d250628f8df4927b09c40ca4939922e3762499c8d50d5a1f32498c1f90425249e6c8891919a1248e2c989170b6e147c6c9491f9a321cc4706491b8e62350225dcbd9175e1cc45e544a5a7564f5425d4447885a129422346598b2219620efc1df220123be5f688ef176524566918cbd10ae3492480c5b10c2605fa45ac69706be1f0471186130d2e0d7c3da88b515e232a49f785931c5922d634b838f116a00dc1af87b50f82184c1a68e2312021adc8c9490195e238b44808de111221ff4ad58d48916b0d7c34b87bf1169184e1af86130f7e1a5a489c017001603e2309c35f0ab222d41af85891226184c45e49138d2e0e3c45a835f11aa22f41b8834d03f200dc1098fbb0197051c0fc881d01960652488c453090d184e0fc8612921748a44ac4907a0aa030484148f983ba401c82580bf20e120660a383eb114607ec0ca469786be1a5c3de8818809f07040274823837e208a38cc0cf04751a5e34b8e228d570d5c35591928d2f1c6434b8da68e3323e440c835f0d5a0d5c8c987191a15240648b8de091f320641af87b11c591c9e24d872691ef3c9ca8a838a903320646d348cf80ee0bbc09e48c58d661a8c0d048c18b2202ac3659398917b22f45d2825b185522f61308255194d22d645a8bbd04c2342245ac253049e30aa439c86527cd218e16787232a0d1fae30687ea90c346dc8b0439996b646e41cc439796b61ff41cb47eb916a4b823d1c1f90e121c3ca2482150bc606c23b0c5670b7246dc9e347198e6237f236fc5950fd6197a1afce2b06be051434bc25704ba2e922e4c6df117e21821afc085028a1a5c1af85c90e321d8440c88d104ba2f3c3038c2e8ec3097454647338e662304439475d8f06484238cc2951031129e1bf878103f251341aa8147094e086c2f3943d0bf701140d844a7828e0d54a26833126d2086a1afc145094e021434b8383103205f42e4835f03f2051c1aa8b810bf621044b58021117a38b43b08d488bf745bca1088f91c020ddc8f8435f86c20d7c5c245c98f6e2062253c145010a17ec3db817704ba2bc44628c131c5a37842ce85750b9205043bd94850132055421687fb10022014a3f82e722d2470c41c886711ce1a4c3d193bd0e321124866875d094e218a462c3611c5922d645a88608d2f233c0a240fb81f61a5a004c0fb00111f7607d87dc90c303ec43045e181f61782439c0fb10e51f4e07d87d2917b0b9c6be45fb9032051604288c51b4e1f0c04288f70bf638943dd8179269a22f40a28b24917b2e044768e2c828b4d340a280bb195517ee47b808502f202e43dd86ef0bf62e0445e890110120e3c2e887fd20f2423409989f89203392468790e51c0123e647c921b0d9a35b247ccd7f29e638023c9c56d0e5e1e4a47bc0850f862bbc04288f914f62b7c05d88f691f305e404248f78f762bca468c6af22752316042817b1b4d22f605380a919e9226635793b2810b021471140958d5e518a042ce2b117a021404a88c504ae233c12e8ca90ace0d5413687731132226c3f488d106c230ba44cd161113123460108bce8ee707e41be81490f0216b426586e5291e0cc433a8723059e1dca467c2511a15231604a881984c6389204ac0951b4d1e8e36987a30c7a11ba136c1f906aa0df40a49333287a2f8c10e824110320394a39826d0aae52b245ec095030921c61ae85c8812b02547114145828a2b7a04ac0951c5602140ba8870916332a427a8de090e32bc44588349233e224443848b19bfa4fc465440959c56021404a8175116122de215847291631ee45788dfd11fa22443fe91731efa27e45ad90cd12fe035439486871162340434d8cea916323f4448917312fe1a1c3fe8b5b1efa22c43658e24916302ac47e888f23861644239842b1c2655c46f0488d8ffa)) (q (ReplayFast.packedGroup 6 0x32c0dd85b1090e06ec0a387810b52162424b855f2702566c1aa855901ca52f40d982f7209e446483a8527017e53bc80840e5870216a40b4808f0572168421d9499279651ea065c5b1030603ac05b80e50196099cade80eb016e1ec432c426781d602dc0728267019715641c083550195099e29a88930ff2039405b80eb04ce3c9ca5e80fd0ab203540d9813a84cf02dc07286170ab103962d8818301d602dc13387b101ca1964ade426786aa051c1c081f9287a1e0445585890ab2099c40b87892835039607580b70b6203943d8848709e20e042ac83bf022620621dfcf27077e1324ae590bc89930f6c2d884c90a6513c649184f105f64462278c3db0b6214cc29a88930ff2156426480d528fa3c9a264c14706aa16241c0855904ce506c2d48781057213c42af849d077e108c1c886ff0c86205c26443bf8ab20e04a148818857319fcabb42678ebe1d9446284c3102e51ea072c52d070216242d48355289a1adc41e9471098a0efc39e8f2703fa039400888d6816f16c405b818283670ae444f40b7836603ac2d882670a2616a40a38781092e160c2af959b0f9e1a7c04781690fc6256c2cc876500ce47d439380b684cf0d5407585a903660e049c081470f02125c2c1855f2b3616c43e782670d3e023c3f1843b0ed21794a3d927927960fd48c8469f8d3e0e041aa854103f60862133c0eb0d3e0e040d99381028e1e042d484970b06157cacd944d052a10dca3180e703c208343f1854129de166401c80650ed2118429a889b0fd2099c17b875a913f24bc6af475b8e2229645fa41b38b62060c0758a430d3e06ccade83552326094428f8d028cb3098c1288d14857324bc15c44cb822e043c01341b38b62060c47c8927058a06ca15cc2ed1a3d099e128892c836723e413189270d8603ac2d4879d0b621f3c0d982ad29321da4384870505fa448488f91192236227c3ad41b38b6203ac47c87cf0b5206cc265853504a2226c3f4892c836703ac49388f907021e041aa81470e9e14d4447889b10621fa412887ab125a07e433a83310366099c15c8d791ae6347c32c8d88925b33344288d18924f23e4521826d02d5248e1c085a929321da4a5e8115123323ac3a448f991f234b46d982bf1b4923e6521826d11e3336c477c24f17e91a7e34f86a900221c04a0d48d78a221434a01855528a917be13b85ef2555225e03281ca816f16ac03381692b36160c29380b7251a02bc35581e10a5a500416083f4902f0c9499f474984d60b72352c6b50d4a068225dc4bb004d1c7e14a80b8830f46c4a9c842481cb5134072947106aa051c0c343bf8d6e20f4478821a830f019c1df81cb287903ae2d88183030e14b40759385289a020c41e87cd11e2524a2e0c4110b811c6e35a83ad2901170620b8460877f51c4a26858706aa051c03383eb039610dc38f821b0d5e1ad435281a1079a0014244845f077e118a14ec25d049e337a0cfccdb02d7097476b40eb81d6156404140eb8e3616c40b585330306061c29687490106060c0b781470efe0f6c49980eb052223c439b873d0992067c24386ad042d067e02d80670846199c3e6416b8b62060c0b581870a5a1c6c3a4816f0106051c2d8877f07b624cc075829111e21cdc39e829d00ce016c03284c90a1a191421290d12baa120c814914b0b824464019819f22011d2604185b1030616ac0b58173063e061c296871b06aa24cc47894888e3f0004a61416b8b62060c0c3852d022605ac04180eb828e03ac2ac45bfa7b616fc4b6912a81d703ac49981cb0522065238dd381030d0f4e2b385651bd9061e2d883d3030d1b062a2849f11f5061e2d881870f911aae1be894e8d470b9c1768d20857f038449a427586aa051c086811302d605a4106959f039653320e4d539264e13320c3c187057e16c40c181470b561dfc2c4893326aa257413a81c906aa1e540ad835501f2011430b821b063e05ca15fc5b1030e16241aa88d7126507262c4877f06aa051c08a810d022605ac27b82bf11de003421d85f504ee51ea0c3c58906aa056c2c481870b62060c1aa81470d4624cc3e6894b0d56244c9fc89430c2e0bf4979935903921b02355c77f0b56125cacb895b0e6a157c328876f035652f421c96aa8d47061c2d881830b560454086811302d605a435588ef001a245402286a303f20bdc4a181c50d8323e415a90768d4716243bf8355028e065410d82770d4612749bc41898312157a355c5b1030605ac089810d022a0afe0a3959b03960afc0ca4617922655cc3a445ff88a60f8a0c3c1870b620f4e1e987c88be7503c3fb45ed876a593a262c11302d2083425dc1cb232d0f4ea268587030616ac35b883d0376244c1e987cd0d56131425d853328aa11ec2aa892d08c113169fc93552a9e225ca5e85ff235d12ee2d586c10a164834a4043d3a89a060c0dd883d0d6e04344788216837720f43bf944d0b0e16ac0a384972b3613142af8437086a08340f081ab07a6256a0c3c1bb0aca159c25d959b0b2616c40c1818701fa0454086811302d605a40e585ed1bb634ec6cb8d6b0e620ccc17685f319e223d40d9955a8bdb16c40c185ed030f06ec2b285670976164c2d88183030e34ec6cb833305da0d841c28841108e45a443487a50a6a1d3c2899596830f16c40c18187297a12ec2c183551266185c38d865111ae256a30bc58306aa) (ReplayFast.packedGroup 6 0x3ce0e380b701724c5c1b9808f071e48040e581d9071e1f7c90f92f901e5072e0e380b7011e0d6c05c80b702ea48041c7931706e60524aa995730692072c29387268397072c0f181fd8cda1864aa341e3879a191428641cb884e019c0e582190426083c9d0828d04f9071e2d88c830b8e071c05b8389071e023c1a481e302fe0f8c36081fd1132161ca2686af29da17fc23180612921125624a911883fb02dc1c781c70b8e023c1c481e30f7e1ee40fe85130a4e56dc16bc4f12b760b5a0fec0b7071e071c2e3808f071216c464183e30d82078c0bf87bf0f720d240fe854329da0184286874f129e205c16b8b3e83fb17cc334866708121c2c28685090e2e08642a2855503fa1c82360c0f5115a1c2c02081b483c716aca5e817303c6044c0e281d88b8f02dc0e3835b8f720e5a13ad2bb04e9071e2d88c83038e0f8c05b8389071e023c1a481e302fe0d6c2c3944d29da15344ae80610bfe241c286895b0b8e1d3c4a095c52a06250a2ffc52708261074aca84610bfe06d22e3c50d0a1200442aa83ad0d6a57aa1adc5b1016e0f8c0e3808f071e0e240f1817f19060d6c37787c50ab22454979854d00c2171c293841d2b2a06d44a685ff9146083a2e3c50d07f606d44a6841f27421bc41ed435b83c60d242e3835b0a4e101c20e81b52642010402f86c104c2235a1adc5a90be6102498f8509273a19b42a2835b2b2a056a2f9c1b5264201844ad89348b8f16a4456928301ea0104a4c86ff0369078e2d58173115a010401981e3056741d4060904e838f0f8c05b8389071e023c2d881c712ba0acc19bc17f289a0cdc14cc7c50d6e0a6441e43378f6a25ba159c43d2a660f7c1a4820502ea05cc262854d0082010ca8785ff0426119415941c7838e25ac2b283371619071e0e380b689af16a4a4c44b9818642220e3c1c7072f306462087311781071e0ba87b5038d07a621384210c3a491a0e3cc19187e2a4c1cb8c1081eb4cbc456408d82d20232079c38f084654e40f940b3a63e0d6c336408f811e16c424480b70f7e1ee40e380b902ea0dcc2d595532ae6021c1a4838f240225e413395d5052e14d44488003064a072c169806728061d3c4b880f31e8a4d7c05940f398863e1454b408f8b62071c05c85ab016e48044bc838f0292021c002834903b25754079897504fa14cc2e384d709721e6c41e808f27b103ce05b81c70172021c2d885ab24020e3c37e81752aa655cc00287c504fa03cc07a835b2c1903d6aa980b7017255cc07a8497010e16c42d5897903b257541b98149069207a4878857f0be64d8c379864b280507a6aa9957301ea03cc05c8149114625d4a3d833103d212e237ec5b1038e02e42d580b7240225e40ba838f2aa6021c3dc87b50ce62964aea89752baa14d444887fd111e470c33985b10a6603942d0875f0eca1eac45280110d4a0ed437e85bf180522964bb86fd233616fc5fe8bb511822fea059c367176102360598349114a52ec0318957274602324bcc7df2996500a4bbcc3b15222d6c6074975a05244644a8c1292179071e04381c6929b1bf44aa908503e241d216bccfb0e1a25a20e3c0b70b620f8c24487bf0f72120c3578389071e0d244a68219042e125c2bf832503f625d4133897702fe51349c2935903c254e40e384cd00d20b5c289874f0a6a223c8b7916912a22cfc7c58d1a92ef52f4a51854092eb02dcaea896f02ea15044b9c1a312e32a4c3048bd492df0a5c4b5496da0ea030c808496b97821b7c58b496997221b7c68d4963918a1f123fac5350fea031a4afc76b05b11dbe24e876e92bb16a433c93b291af255446b9074899f010c01f84ce84eb09d4376495b80ba01849ce49518cbe13c24a7c4f10dbe029c2b3856524ae37c24a6c5b10a6657447ea494b8ec6068249cc3cf00dd1b062d487690a220e743604935a6ae107a47cc4ad198123764a195c50d9a250240cc8dd014e206246ecb7901562d0a0f5c01d001e55cc2a041e983f610ea0ecc1d903de23e20eec8dd03ba07a20e8c033126a07ac0e89102926b446c0ea90f6926707e41a493a322c917fe0198ea7213d0efe1098217065a17fc1df492f8bc64292493c16902fd0e8e1b881f90692459439283a30d711bf637e91530df6455a37ec6f90dfa4552485c17f0712535241dc14b23ed208603b883b10423fda47cc1d7200923760ee900691af25546c395a520dd076e80281db2055227e10990990e4b086431282128aaf155c3928330903302a467f48178ace159467847e38156029c5ba4789867e0cf4567475b81c2147c48585b487db0fcc1f6901c8bab1754424472781ea09f234fc41f0086109a25dc117021e12ea008c7ab002117b63a085ec8c2f1a94a17456f8b0a130a008c7f7002113e62c8842d08e1115ea7c84572a1d09fe2d4827e89e32dd45c88731167d039627c80e4899307e446e445984a2482c66043bf88b2157a05bc0b72b9d0b8e21384210c3a0f0213ac1fd043109663c081f904b1076680881d921ed099e3888a58837753bc13e40eb8b2a56fa072d41b26c63c9a065c6e705c61ba435984c2816f16c40c180eb016e032c0dd93810f6216c424382670a2615bc0d982f70ade0e040dd81470f0216a42c484970abe4e04acd83550ab2413c07380e50b32150483a827503f602fc283819520223c3ca7783ff0999099e07580b70f62))) (q (q (ReplayFast.packedGroup 6 0x13143dc8003015a1bf405585988dfb16642c88fc30dfa09d644887fd04e91de62c8859316f11da65c593c716511d7e9198d868e8b38249e38c968e37148c5b142298e36089e114822720dd1a0e341843a83531d0407881a88d1b1a343488c6c8dff03a40788026815b1bfc26287bf015a13143df86ff000615940ba87450b2616e444887690ffa1d7c3b7caab27e231423b4c8910ffa223c8b48565271612b4570809d192d1d163b287451a2d1d96124825319691d7e551809d18911d1667f8aaf143e3152056c565100616e4447916f22d21d7c3a280ad167e4f4468d40ad8aca12b45c880ad1c1d1a0e34183308ebf2e2470390e51a291d163af874519f641a468d475f895a1b2c70745c58b8a340a3a2cb370d8e2d0a393d64d1aed1c6e8828225210d1bfe3da84c4866f0d5419b46fd86d62112379c38f03e5039627d80e48de31644b2f41458f0e0512162c38305891b061b789568d73145c42546958592477a33dc3330f1119e600188b48cd71e043a240fb8c1a03ea2f8c5950be118be28c87e08bff1c5ca0f45f586ae1ab43cd45f38ace0ce400c45c78ec24f1c34a853d26ed171670b84ad1c3d168628f8ae88b33326470684f515c5162e06f8d268aaf1de49c5443999a6094c6ce42038872080a285cc7919bd131600195b0894f0fac2ac408d83f20232252d5a129e103d62d494990ed203d2207c5272519100e08a87690b410d6e8b9835a8803590401943c180860f021c4c95b099e01fa1add39f2c510cde44f944c85331b2c71c428da06e03147ec42759bde38ec5ad8afe83fb0b04a0041eb84f61c5a0e5c52319c9069e3b7850c83231f8c67d80a9167d03ce2c89398816f0dbc3ae408d837e02346478330800702dc00185b101e606440479164832302dc001832103f20d241b881910eba03cc2d8838f006e072c0d38371069218bc93941cb871e04548b2819304f6258a0c9c1c112bd064605b8003071e00dc0c98191037749cc0d3d5a3126506460c98003016e0e3c01b832101e607e41a485b10322069cad1921704ee179c8d287010b89069e05b800301e6072c1b88349234a18ba0c9c0b70692000c19081f906e20e3c01b855701e616c42d581a724e612040b48193016224cc00785ee83270dc40fc8349032a0cc43e287830e2e1aa4a5881930a21069e05b85ab0692000c19081f906e20e3c01b855701e616c40d382b903220ca42af81bb03971c048b241bb8f8a1e5c8b2419186e207e40ca81910dc61f120d3c0b70b56069c001419186e207e41a492b506621bac380871681e702dc00185b10b5203cc0dd94990ed21ba41b881f906920e3c64181910eba05fc35293b6837703cc05b878100060dc40fc83490b620e3c01b81bb02fe129ca2681c5907620747dd8212837702dc1a485b11906000c0fc8371071e00dc2ab85a902ea523c0d38169289216a43d585110b42142c40f8401080e03dc13e41a786e207e40b9811329e103ce05b85a900060dc40fc8349064203cca4c875d0e4a0cba0c8d4bd022a03d611b82d881e702dc1a48003064209643da87b9071e00dc07983a3242e09dc2f385f50d724592079c0b70692000c19081f906e20e3c01b85570f7216c43da8175291e03cc1d180af02d203d4293858b016610ec33d916481eb0d2419081f906e200dc2ab85a90a161eaca2440f3816e000c1a4832106e20e3c01b82590f7216c424385a901e6207c0b494032afe4f2c00781ba81e702dc3da80030f720e8a047c6af0cf1023613981c1109901960558b0e8007072c05b8389071e03cc04783490b6201943888003011a03d40bf84970a4e160c0c8840f29da5004266805f26b20f2a0c8d59b0a4e1c441c7826703e61f7c9c0818680070e3c1a495732aa64c5c1338897000503d605b80650f7e023c07987b903960e241c7808d08f656dc490888f22de237416b408d8e1e16aca5e8173022603d40e2826680cb16c464180f3011e121c03284972a1e53e42bf9359011a0a64059c7810cd50236488821680cb03cc2d88487039602dc04780b30f8a0194153817e80cb121c41e86b70efe0e241c781eb011a52f408a9553262e069c90f806503e60644ab641a785b24bbc52c408d871207ac2438c83071e069c046931727a6296420b934525de14320d3c175071e242c08984c501ea085c0e281a714b2068c9fc866c816703cc2d88487039602dc1c7808f069216a40fe817f289a02cc3b4949904ea193c32182d90a9a2962059c5a907120e3c05984a5066e1064202828c866f0d6c2d4828d20da100c52c40b3a3ba1534a198913016629620fec0b70b521e0407985b1090e320c0e58389071e023c0fe808d262e0cdc9e988eb29310cde2d48a59082e4d1414641fd82ea16a41c4838f121652f408981cd066e296498f81fc89e709841278d14877f15942b18ddc872f4c7c336861f03b90d6e20b8a58866f106c99083ca83970e5c0e580b90b56052490095532ae603cc04780b70b621e043dc8487066e125c293857f0b32157a19bc0b70f6a072c05c8175038e14d444887fd187e2a4c7be8c24851b1434284871b0021072e05b835b016e0e241c780f3011e16c424383370b62320c05b83490b5605d40f58173022613140e5854d2642543c1098465038e25c20e5c1cb092e543c02283be8397071c7ea84f312e60efa0e3c51f1849) (ReplayFast.packedGroup 6 0x1a1c8b240d78aca184c28c82d6813b02743c480d7054a14643df85650b2616dc44791c322d2048c44842a58aca164c28c85b7111e45a47bc93ef18d614642b285930b6e4fbc44882a50ffa400c06a8949069a317465082f30e990a9643a87fd0a32159424680df02a2501422084b2813b1e2406b8009013a035c57e85930ec22a7204ec5650b2614642db888f22d23de41cc93ef013a31b206bc7890b2614642b285b3111e45a48e188910d22120494e837302920a940fc819501ae048e57c86fd15c5035e2c985190aca16cc44a87f3112221943fe888f10f245a42d880991e66400c4a4815105fe035c06d87a70f4a1b1431b9273090e028405780b122ca031c343807700f201cc09193fd089a112c29f842f007a13b401983c7098221644df87d2854b1e2424085930a3215942d9888f22d23de41528d87095a3332152c78909021a442c985190aca16cc44791c322d222441528af9095a1bf455142a58b2614642b285b311221ff404c90031292054406a82a511f2353a152c2f3054a1cfc2e24691831612063df87890902164c28c85650b66223c8b48f791582223c8b48f7907323622240c349253a052434881f9016e4594354827b043a070424046918f1215943f685930a3216cc44791690d222aaa3f6c399123d1e2600488b48ef3537c447474d8e7e4ed237ec77d085a1b1c8cc93a508de138c18587ee8dbb57e46af45578aca155a348d38b15c51a361b688c68d13336c6da938b1b3d13162628b90813b159434686bb11221ff404e8855159a1a2465b468d916238aa262cd1b1c5a02b61b488c68013000c0568009098909fe13f87ce898b095c64540ad815a00246ca444fa4a6348a079c07705d204f2056c4c502ea002405680f31bd2000c2278dd90b22322c9f786f10f1103ce07984c48cc34f7464444c580122dac00480ad0cc237a42ca80031916597c262466180122dac00480ad1bd202ec6ec463996423dd41a0815316ca035439f88528b8f29e49298b44889f00246f7410195b2494c69c40ad8f7200246f780ad01e705d42c980030012322c9f78ad8815b1ee40048def00121efc2c980f3111e45bc00186f5015a087c2278b6b24660402227c88f001202b44858b6a820335ac4eb887718c503ce40b85b88013002412b844f0012000c1318cb28013113c079856500121ed4080809b1b3e16447e1889110ca4f143488dae82031ed408040098b8e113c00485b129d1171e001844f0b6203cc0c287b50b33166454e85c70b223f0c44887fd16b632da2e3cc9b2a7a325a2ccc5990b221d843308afc889f03cc05687b104fe171c12b80030aca326465b844f18d5171e31c809b0b8e221a31cc7b9020103ce07980030be3095c26bc25d175103ce07984d7001205d401644d781e6135c2f88aff0a7b026c2b293ef013a14f44008867089a1a4471c45f18136164c48b93ef1122219457c869127fa2b8a26bc0f3000632e40018cb3153a245c44887fd111e45a40018f3305fe4e9464c4309829252f408a81978d8208bc42740f381e600240ba800301ff065c63a40f381e6000c2b287bf01fd03ce00183090b22164c07943098aca16e444887fd06121d8404e8afc86131bf4b12419784aa2fd2080c00318e903ce0798c9c81ff36d40cb8acc81e72b9c27a8e1080eb1b1426b40098b62060c03a80090f6a03cc04d85c7171d03ce0018b2b00eb16c40c18009000603cc12d8003001203cc2ca85650b72223c8e180750f6a16542b285b9111e45bc919868d18da17c40548c6480eb135c3628075193103ce3dc85650b2a16e444791c3112e135c3da86c500ea325c3b08e0880eb02a407940098012212c475400980122244432856500ea03fc04d8691278a2dd207fc00300122caa03ac74d171200262d881830e9a000c05687790aca087c004889110ca01d404d82550d224f1460e407584c22eb2004c595112a1fcc4488865111e470c8b785651c16299465a842d284202a49cc84f901360c240b180c70c7211343f6810101fe01d436e88bf00111de644780ad1216223c8b785952466225c2b288988e9b15943bc85b10306244444891730f7e000c3a6494d8b262cac3ea8b8e922316c44888182926b0ddc92f49118f7e22448b980031222228a490d2f32a312446056888f22de1b348b785952466000c1c795491aea1d84632490b871e55223bccfc30b2a1de2475c5650ef123760e1823e8ef31de42dc408d8002023246bcda1057e3662452c77f028e0d641bb826b066207fc0df84a6914738ec9e38cb88e9b2e3c9e38b2a856b0ad4177874c913f54ec58348999b1641a46b94897911e45bc3af4855a4a6027462e484da3864e62330c661196d212e2ca8fc2908b0bcc01b481f8fba2152278cf37013a32ea056c0ad09e233ba40bc5671bd9200e2b48ad88d1f1a3c14d47e3822a0e723c4c7b515b513c605680030492322a262d1c51bdd02b605684c509e2026c68c85c78aca171a278c4c500063142262c4c5015a13c412487888fc3092c71b4789800632dc2b286df0f121f7e0ba8b2a8f2f147c6504789953a54f465944f18f121314056800309e21ee468e8c55107e33fa3c4c0ad09e2000c2b285930b7222448b98d19278e314237eca9d073232da278c4c50dfa05d400187890b223f0c447916f21ca1ee427847898aca1b7c1248b228dfb)) (q (ReplayFast.packedGroup 6 0xd7401040d7ac9201ce04e807301ae002434b95ad01b61ec40a8cdaf027b096c63a40db8b1e12ca06bc22702ea02743da809d0f7201cc2cc40cb9d0a1bb4327858c80e716c4004809d00e6035c3d882270292121cae7858902a2036ca0d86c5019609c206dc0d7013a089c03985b100121ec424395cf02a208ac09e858906ae0e040a48781286e544406d81f904b251cca1e88630cd508ae006800b094d036e2b286790b1e14642da888f00e6035c04e87b12386036c6d74151827a16c433c85190f6215942c785b511261fe42d682f703664464297822b0d8a0a4c2b281508457159433c85190b1e16d444987f90b5a506c88e874f04560a4e09d85588457159433c85190b1e16d444788312386073487b80db19b234ac6c3822b057504f62d886790a321ec42b2858f02921e0409e938110b614bc6d28f9b1f3e1234983842d087104f63d883570702052409e86c504e207e437486e70eba23140d088d50c52086a138c5650cf2054628c858f0b6a223c8e180db1b3a24dc66c413d8b6219e428c87b106ae15942c785b5111e470c2d6838102921e04a0d83a51b5e036c0fc82592b4e09c41fd831905b6453206dccdb1182367a06bc073044e02740048a432b9e0d543b988f08117093c66d4073813a1ed411381750692027411380730b6200243b984870aca19e428c858f0b6a224c3fc88950fe6224443a88650ffa223c2d6838101ae138c2b285190b1e022c2da40d783f2052404c900316b656ac06b87db1aaa00dc16f85ff0526582c09e8687006601dc01e844a81172be457e889122e6558c55b4073844e05d41d184ed00e62aac2b286790a32163c2da888f238613e2039c67902a20c1428c858f085a159418193070926124418085b511221ff45ad8d190aca14642c785b51122219404c923727fa183c3fe900301b62d6c21688950fe6223c8e1889b118224dc0558a610da21b5c440808b0bc201cc3ee41518aca19e428c858f0b6a22443fe888f23863ccc0a884f991822be2276cae30cf2163c2b285190b6a22443fe8b5b1c19089e2d88183013a1ed411342c580122402113c22707461594004835f0a32163c2da889122e60b143b484e584b62caa162c5650a32163c2da889122e6223c8b788c72aba0bfc3a2825b05890e8e3dc809c844f02743da83a3044e138e1c7803685a31ca42764227801202743dc85650cf214642c785b5111e470c2d884870a0a089c5bb8b8b11822d02113c5650cf214642c785b5111e470c3bd8b75044e230459f4227885a02e42c7856512aa2cf4766939909f24c1c27284e3044e419c84582d1023914162b285190b1e16d4447916f2772231c92c955d05fe2554b338cfc8747027428287b907462e3c2b286790a32163c2da889122e62e24ab18b4c874702743dc85650cf214642c785b5111e45bc92c80a1074514163dc86790aca14642c785b5111e470c8b7850516ea2cfc4608b888a0b4ee492c80a919f507ee07e84e51e4e028427c413b81aa03b4073813b01fa1aaa0d2d1730ffa527a0d1c781069e4e6c0fd837b04d60524a3d81a503460a041c5941b12323c9a276c37b0f020d3c1358147066207eca3d82f329822044282839d00d2483a0a8caad2cce2aa206bc141091a34440a880df01ad09d635184ed2a7e095c637409d813a097413a8c4089e3160c0ad44ed866a0ccc6304339869e07e43d688aa84eb002404e8275067217c412e856507061a5cae4875917ca097412880830efe13160a3885b1781020e1c180828673592404e42c5acce326a13ac275013a245c44d87e90c62098c12e8bd284eb027448b889b0fd218c412b827518ba1ab448b889b0fd218c444887fd290a0b1455b844119810b1648b889b0fd218c448d4275813a245c44d87e90c6209d419c85a484eb02742b2800907061a5c28c83610b260b1400c409d813a36d404e827501fd12ce63a87d51b651136220875d0d5209ec10e94b881f320ec07c444186aa464a13ac09d0b621f34004809d04ea36a422086ad00120d5434b91930a32336c2ab8d9e8883027404142dbab3614ba13ad5cf013b027413a82db089a30f412d8bac84eb09d4004861305b61efc220444d84aa32e2220c5650a32163c2da889122e6228a16dc00904ea159416d8441089a05d4309851909d9113600484b30c25110616d800904ea184c2b2858f0a3216dc44987f90902362c004884502ea131216dc00904ea184c22085650b1e146471c8d57116638ec3bf82da88831594220844d096605d428c856509db2c6cb268be8896721140ba8bc3015a2c6a226c4410b1e14642db88930ff212042268d8a8903041c079444d908a05d44b444418f7e163c28c85b7112245cc71d8d57067e1e44343871705b70b6c6c5964d02ea2e4216dc58f0a3216dc447916f02ea2e4426292590142158213ac00904ea0b6c57f853d19710b6e16d844115e62a7c2c787610899110622087bf09e111363df8b0088831ff444886bb1c5909d613a8c4104c238e213ac7bf0aca19e428c858f04ea16d206bc4b3060a154a04ec09d02ea035a217cb2b0733095458b40d781ae00242b286130d1a2e241308b1681af1efc06b42d78eb221fa06bc1750aca0024309868d0a3225340ba80090c2615942c985190b6e223c8b48f790d1a035c5ab8845112245cc2b28b8f169a0a9619f87910247) (q (ReplayFast.packedGroup 6 0x15a42db889122e61ff40a793f309e20d143c78715031914f62b4836b27521b54367935f0ea2164c37a93f31c1a06362c985690b6e22448b993a90efa05041a2819d0f1e06343f5443f8ad2383c21f853d0a3e146429185b30e7e22d4a7c8dba887f15a470785b10b1a10fc28f85190a4602142d285b3895a37ca2d2c569095a382422b8db88b1b15a470785b10a7a147c28c85230cf202142c68c9b0b33115c63e453d86d615a49d486c90a7916362568c9e82cb0edc1da81648acb35043658d4e8aa735042a98d468ab3161439f9521092e116c8e345578216499214cc2991c1d154e2c885d48a97185c0d0453d8db2381a0b5c38302d514de2b38569157114162b4856315d113e664c936515c513c664d93f515c913b665b93f515f908960418d8884472c049fa8cba8443148c29a41618286040c1108161044a088c419431184d20d8c18844d787da40a2262c31524790fb61f6830087cf40acaee83e7204512ce02383bc892301ac08d448f81924972246c6b30e7623520d5c1ab29b11136179826b2bf619b463d86450b19112e2ce884c87230e4492344398e7e53e2140c201234d004e2d686a10d620a04009832f0f2a4bd21ead3030bb90a0635086b105010b7697482dc817b0c9413780bc87a71e54a6e43bf8a4a4e7206bc0d727250e961a2860084bf097c1ea43a385021eba182c35704310c0e1ab86b30c361e6a180d13322960fbc81542d785fa24d417d425f8bee097a162c1f906ee24f212fc64d23ca08fa115c4290c8e1082080c3cd084901ce0128101034a01cc3d8825f1b2906960d2810180e637b42d88009010a01cc080822b1ad2159c04e889b0fd221446ca422b845605d403981010b62002404282c50a32579404e88930ff2120460842c5abca027444891730a32163c6b58abd27e625fc631868722ca330c1278bdc845716c40048085020201cc28c8b6b1ad2205cb26410180e604042258d94820308ac0ba810084574b2401287b500e62dac1628073004a04041158f49111e45bc7ab836924b2028444891730f0237b46f48cef0536158464542c58f720092080c02500e604043d882c504bf37a412f8c10858b1ed46ca41a58f6a00920d1c26b03460d3c0d24101ab9e5794039800906be0274448810115b20ab41814101abca0024039810106bd009601280731bdd020e28c859306ce1d6416b85371e89009604180250059020e1628175001201cc0418de10a32164c18085370ad20b5c55e430180e6027444791691ef235a2041c789058a020c012817500e6200c0398de906e605241a6877f013a223c44891690ffa152c08082f304d64e6c18083051bba322c7ba8ad8860b01cc4228cee8603548439f867d0546083c8f542df8b021cfca9442c580e600241628de100e614642c982df0a6e113416b8b5085bf1a3404e877916a10b1616282df060a146403983bf27020f4c18043058d1a0c060398b6a85bf10e4162c083004a01cc162830110060b7c346809d111e22448b487fd0a96171c59a88450c710c065b48ad70ad21a32041c073004a0c042b38deb0106098cae640838602020caf24301804a16c43e58301010705d40414301801201cc012808306be027444791691ef222448b98519060a37b41808d59074a359a180d1730ffa05246f4854b05360e94562830119a231c4135885b069e00040d24305801201cc012835f013a223c8b48f79112245cc1828abd1ad6359c441897f0a96318c343916519850c16039802500120d7c04e88910ffa223c8b4830515b637ac92983a30a9634ec4228cf0860b01cc04e889122e6223c8b483050a960a6c04e889102020d1c179826b191600dc7c28aa0860b1ff456b866124a60d243378d36810701cc01280090106159c5b68deb1bc6041452a86c71bb5020e039802501061a341828b68874b0d84ac386f927510c16346807304c22c32041c0090c26579403987890d1a2daa012c0731bde020c1df8025074a01cc0048613060a4e0469c84598c62113e42388691e910e9601283a5010600240398613077e1efc6ca938116d616f469c444da95e35a21e9c105091e202c69c8c110ff2233a040c081042d0b5e7bc810705ad0e961e9808380e637bc012808300e60e94225c25d18210e960398009074a0c160398304874b184c34687bf16b1020e04183a48873002430943a580e637bc01280730012184c3468b6b060b05d46ca4025801201cc1828ad91bc237bc28c802505e23042182c073060a15a4af287bf15890e8e9ee8c8c860b01cc3c483050f7e3652182c1011b2a0c1456c430b83fe009a182c09d1122223c8b48def1ef20c0e1a38ded0cde35a2180c44f1589040604e88910ffa040216fcadd0d1a29e216dc3eb02b50aee3979584844f0de41aa814903f2113206bc80f11e61ea204ec58f0ded01ce04e8073044e035a149c26304e3095c659422784c61ec412e8c3883f753fc1f540d780e6159400480d706be163c28c85b7112245cc9e3825d187d035e06b84d700e5035e03983830b621f3c113856504561464039858f0b6e226c3f480d706aa0274004877304a224b4004809d00e6035c115822704a20d543b985650a32163c2db888f11361fa444987f9112245cc8e183550f0233ec68c842d0ef609742628cc108b20bb40108d0306161fbc0fd917b09e108ae004835e81b7) (ReplayFast.packedGroup 6 0x44c2c2877f029213ec27b84370a820ebca788405064a248421141ed8b6212241a0852d04f206341be94d502261dfc18487b503da101695792ad047d07b633c852d068e05d413c818d0efe0c241a0838f080a0df4a6a8113020310e42c294f1064a0804a948921247207b41d78100880b09e40c6837d0682535407e852d0efe0c242c281750cf2052428984f708a6548420245c7814a087c11f86c508de0f2442e8825037203040618fcc880b14d444887fd0a0a14d444987f901e609541308c68868316c424484390a5a1dfc3da867906820d1c0ba8279031a1714184838f080917163cb894127e21682202c5ab04f2063405885b1091202bc96e85c50a6a22443fe85052bfa2484202932104de1434a5883ca8b8b078c8fe81a7834e14221a0c1750b62122421c85130a6a0d042dec8910ffa37d45718f75193116d652c8505abee037e06f8a928683144c28285b50a6a22443fe80df27e2098465940df8682037c61245b59526095454e43419526054c1a08ba88b6708ec8d291a30c9a0aba2d2c06b072914b613c818d0b621a5c004852d0309159624b951e8a5b0df42969471063254542a04223939e3fca0c6c223031a068c04285a50ac908961128e3a8b4b14641b493e91ead020e5ab8083172115962b287b904a62e2229ec7bf06bd088e0428901044614f22c6c7e1196d10ce22b8dba8497159c2ca93df0b6e03f444886a722e60a6cb268d70844706340d180850496068c3dc843300121efc001859528ee20248b787fd111e1b7c2b382210b1a09346e88515044516362788dbd0a2b03bca87443383461efc3dc85150b2a51dc8b7888f0b6a56ea125c5b102fe4e0412585950b1a14e42b184330b4a1b2c10845a5a86237e22c6d5bb12821c344a14291aa1e0a44a7c424b8b6205fc9c087b50886000c1b48595014e059c8b7888f109238641258ca28a7b06340d180850b1a14f2065c0090a265714065871a8b1b068c04287b90acb2e442a9c73116e912b62b484ac8a7b000c29e8b2a8a970a6c58c453d84962e2222ec45d1bed14562b3856307aa11761268e20887f09346da44339be6093470d43d58ace158c6fb43a78ea61cca168c51905a1068e0d18cc085a30b44aae41a3810a068c0c642d1a3b628420d1c5b102fe068c3df8b3f1a32159c1688c510cf21ee43468d1a85a31efc68c85670b2a0b44666826b05e60e9c44788db109258eca308d02874f0dbc9b987b91a350b462b383a6834701cc94e81a3167e345468c85952cbe159c2dc8c51111e224433c9385289a45bc43a868d1a0603549c98d1b27920b44666420b8ace158c68241a39a2a2cfc3da8d1b033f02ec67d418d810a4b22065c57f0756125ca7c93e50bda1ce40fa887a810b032c660818d0416032c0428025010a067c1ea81a302ea19e41ea83470a6a224443a8d1b1556020c2b48ccd04d60bcc7c28d19107a12dc3948e591a050f5628c8d0a834705d429a88910ffa10fc5554085834a16c43da819f010a14640ba843308ba159c04e889111261ff48b987f9155614540d189f912fe433406a86870e521a6c1ea445d8f6a3462219c5b1010a14642c78d190ace10cc04e851527e622444468c4a887f4fd4628443395521a3c54c420b84161ee40c643d5998e12045dd420b8196063466080250f7e34642b385b10f7e067c0428175013a224410586af0c0a2aaa105c5190b1e2aac9f98c50833f05d40018aab18a24fc467d418d8196067a0b5c07904161fd2065c43f019605ac0c683d50866117433c87b50a7a22448b98d550cf21464039858f0ace16c455b8d410aca25fc2a985bd0d0e169229ec09d0d76159c55c443f8196117462e824b087d11760c6845d12c913569f88d4088bb05d4219c0cb02d634b21eac1751a590636065816b08660f540c68d571a9e12b42b48ab6831b0f5433c8d571a5a1bd428c87bf1aaa063455b4433819610cc48d8c6115764fc46a2443f8492316a219c0cb02d60f560ba8d250e6234c21cac3952516506a1c0c3c50eea1174362853f0c22506a1adcaf904962a720e6c66928bd062e2aa84328197062c21f87b50f720e3c2d98175068e16b41c08781029201cc0e6826b07aa032ca3d941b0ece152a0e6c1cd0cf2146400185ad07021354a0d874f286e535c2cc8297013a223c4488a9306b630ec5f38c1b020e1b2c29e44d5839a19e42d683810b1a166414b809d11222a4c1ad8c3e886715fc21984d48b7b16f44358a108b7b02ac23945b5a2c225022d9c7b90492094c65945a5885655c2065c0cb0d021b022ccca59079650a4990458da63e4bc229ec0ab29a110fe0b588ee86d721a45084299849232e20c6c36b0ad23d149d487510eaa1b3c0c6418b831605ac21f82990a7a1cc4571453d82ea10fe6da83458e62367a14cc17515fd062e0b58345004a062c39882990f7e36d214cc73104920a6428c867919710a66377856922c2223c8e18731015616143bf8591029216c421f8765000620f42978737053211cc846842b2ae605c4a62443f8e621cfc41e8764831700940c5856922c2224439882490b6232e43e48e3b0d5e18121a2c345004906362c985690b6e22443fe93f316b606321a2c16b087e0d143df8d9e868b383c21e85b1068a146433c80850492326c28f85230b3232421a2c36b0dea15a49d4935f0d9e1b5429e86790b26))))) (q (q (q (ReplayFast.packedGroup 6 0x1243e2873f110a144c202811f1751016602484d92b6616c42978279031a03a402c85ad0f6a0ac40ba838f006e0a442cc8495072e19ca02cc38f009213643b885b10f8a56cc2978279031a03a4058816d068e163c1be803702ea05c429a888f112216f48e187fd0a0a063c1ec94430c9257f499080590bb1063e2c280a109b21254244818f064a0c9c11e842b12cd063e1ef8495014224841e98a59081a46bc4fa842b08e611c428e8445206a13a4862416d82d203a208fc58f04b64fcc57c40e9871e03a41a38279031a0df42d88037023e3c9c3e282df2a42205405e411f84f2063401b80e9068e05242d8811f04d60b7c3e292a50462579ca0d411f823e012426c8279031a00dc1a380e92c1e52fc1f1411f8092136413c818d006e0d1c074960f023e01a4a5f94e1006e05d41a3837d0b6208ec0b6832505be1f1424483ab03da109452c8513021a063a0f6d5fb29ad043608681e3952a2a4454486f114fd04363fe82a081d30e3c02484d904f206341be85b1006e03a479381730f8a150c0f68279031a0df407481730a9e3c9c086804909b256cc2d8852f0ee2454485e81e309d2097c89e40e984f2063401b810d068e03a41358175021648e4a9390ed08c2497487992fa81d309e40c6804909b200dc1a3837d02ea03a2086c38f0092136413c818d06fa16c401b810d1e4e05cc24487c50a86153c0f181ed84d649dc1ce952903824bf20f1c1750b621f1413c818d006e0d1c1be81e303da01fc8d59447064a53ea0f6c5b100921364ad9852f1fa9078e00583af29e20c941e991ae821b012413c818d006e1364ad985b10a5e0d1c1be817501e703a4135950903d903a6469923901cb0c9438c40498a5a012429e800901ca09e40c680f3015e02c4074852d010e04340b49265071e0c64078827c821b002413c818d01e602bc07280b101d214b404381490b560014465857f00921efc001834702ea0df4228816924ca0e3c18c80f10aca471c025828f066208bc133830908cd03ce00480e50afe14b402487bf04f20634001834702ea16ac1be814929aa52f41c7810d01fa001446584370a8203c42b283b7238e144c39487410e7208749c183250a6a224c3fc889106120d040f1856701e62b0a0f1d1730ffa078a1a0c8930ff222443fe93f51f0a03cc63643098ffa2a4c150d3f51f0a2eaa0f1c4ed2c762a72080c38f14b21bcc97f90f30845039613c818d0a5a0124004800301ca04040ba85c50f7e16c406f81e30a66021c814838f03de44620f1c2a106120e3c0b4849503c6510a184c3090e1610442304309816205961c781b5264243cc1a0816485430bcc3f181150612064c3b185490ab607d423141018a5a000c0ba8049001217143df85b108f61c44299808701be0e3cafe40e584f206342968003068e05d402487bf06fa5354a5e838f022653c419292392a4e2484ae392ab047e036638483e280931e2445a86790a5a09e40c685b102ea040406c8049054202bc05880e9092e1f1449180b301ca021c33982b10b7e05946038a8518064d345ce40e58b56039415586512b1105961c781d88167125c0a4857f016610d40b242a182ea10141484049820214b41a38279031a16c4024810d0f8a15fc24b837d29aa052405984370a8203c42b283b7238e20a43a08739065e506a024c52d01b219e413c818d06fa535408994bd068e05d41c794f1064a48e4a9390ed08c2123c02482a081b30404296867904f206342d880d9015e02c424480e9078510161308255196503a6293950f0aca03a21e1c17504f206342e285b10f8a248c24485ab05220ac41e1838f072f0df42cc841b072d0f0e20b8419071e2962158c237291a510a148c5c50a6a22443fe83c3080a2a4c9fa8f7d1755043624b837d29aa043408985ab0292149c14894f90aca17b495a87390342188415840df8a6a22443fe8aeb01bd03662968101068e05d42d5867904f206341be81490b620e3c3e2878101b210744658565086e150220ec279031a17141be94d5022652f4a78832503db24847ea40d98b6212241ef8279031a0df4a6a8113297a14b41a381750a26484c20b841909fa149ca0d86c50dd214d444888750ffa223c8e18aeb0cf209e40c6821f29e24aac1928a59247200a4a938729078616440f68475051a11cc29f8431080a12d409780d90fb23f5a202cc2718461bc45d141ed8786101423581ec880b03040618fd083db07b41e1c4f909e107b62c885c708de18f432086332211078e0f183cd084e1a7c4504101829216ac13c818d0a5a19e40f68101015e02c420e877f06121ed40ba85c50a6a223c44885bd23861ff42028169071e0f0c21c91fb0a1a19140d343c382d205242d58279031a02bc058841d0142161421c81e3034e0f0c96084b10856117a21cd119229607c42824405829216ac13c818d0a5a19e40f68101015e02c420e85b1080a14ca20ec77f0dfe1562074c0e9004d10162898279031a14b433c81ed020202c43bf830902ea10e429a88910ffa0e3c2828405083a55040ec44058a0a06d499090f30b6a0d0697f842282031dfc13c818d06fa535408983090b620e3c080834104f20634a78832505be57444834341a9aa16143bf85ab029213dc29984370ab203c42a04101871e09e40c6837d29aa044c3bf83090f6a0d1c0ba8341080a04021a0c37d29aa) (ReplayFast.packedGroup 6 0x44604386732bf900f62d4837f25fe04e415e803d0a1a57f40e187ab0bfa07b2072c5a906fe08fc11d87ab064a53ec0f683eb2bfa0f3c941850c819f00ac2d8801303061ed429780bd019e165429a888f22de035e130875e819f16c4009802b0a5e060c3da80bd04c2095459440bd80260a5c29a888f112245bc8b980370b2a01bc05e816706ca361c5cc829b17cd02f6054815f1742092c60d406f8b2a10545ef80a902c500de58a854b160500ae00985b1030609e40c680370b6200ac64186c103fe09ac1b88347256a004c0bf94710f8a161417980bd29f60444067886d261a08fa01bc38f0b6202f445a8013023a56cc2978279031a0dc41a3817f28e2033c01e803700de03947ea406f802609e40c6823f047601bc36292af23460c94a8c81af28ae035436d87290c5e2c445f080d7185104e6034869523ba53ea05ec0bd01d2033e13c818d0b6200ac0a394710026485c08f8117019d047e1b8834705e630c41858934822f071c12a8796819f51c44508279031a0dc400980cf21a6510c2f18649035e1bcc87a8535111e45a408f8117161d047e8b791f12c7d033ea3888a10b621f142c280a104f206341b8834700260e3c067823d064a0f4ca9494fb053e047c86881dd0b8219ca08fd0f50a6a223c8b791691832045c9198e4917d1045e58d889f1629033e05086c504664abc52c8535111e470c87a80cf08e614e462091f10eee2c1a088c3d329f6130c0e183ea81d3004c94e40cf8a6a223c8b4916f1bea158c067888b0e4d033e5bc877716a502fe6c3825b163d02f62d887c504f206341b88347017e236435880bd071e537205fc5b10f8a00ac13c818d06e20d1c009873d0e6e02fc13582f302fe320ca8a82c7094e045c0c940bf871e16c43e287370e7a1e5413c818d06e2004c0bf9471017e00f4074926f019e0f8c04380610a1a104c23040e9a70608fc0e182ae819f16c43e287370e7a1e549378489079e143420c840b127206b421a91ae817f16c43e2873d002609e40c6837102fe51c40d78c830e6e16140158347043e03f4a7a9283293a0abc23280cf0c5a070c06a804d047e03a436286f321ea071c29a888f1126470c3fc813918323f541f1853307be136427b840b085611cc23780bf0792217441281b9209a411490e9048821b09ac49a80010545042e8198ff309d24092080c545276103ce157944881d308fc11d8643055d037e03492aa819f0c2ca784013802601ca02cc2010481012e85e84e92279012637188dc807b53c40ff84a8802701649c085b1030a016401e8557270209ac0098279031a234402484d906fa05242d88347071e4ad4a848921019e14c406f83ab02d20c640cb80f10002012a067c7bf04f2063406780050d8207fc01380f1076e03cc87040df84d614c423d80df29f6009c21b93ff0e0258da06fc26b0352549c39c81a10382037a067c47b07564fdcaf090e0807b01649c085b1030a01642bf84a3002609e40c688d1009213641be83470f721efc1c787712c1e126406780b102d20c6407883b7035203cc87084d90b6214c401e870b01d100f626c85b10a6209e40c6821d0ee21efc389868703ea04041ec842326420f7c0b28033007a44ac89b84e92169040628984d90ee20e3c1a3858f0cae08f420383250202515c14b87290b6e22443fe91730f1613b2079c3b704f206342d8847b0e22578c298825f010e57f429a88852c3e22443948c0729a62a12067c77109320e3c13c818d0b62033c079853104be021c08695e3021504361a38705270608fc19282010c9257ec0d0410babfa577460240f38afe0eac06f83d901ca108c385866901d3199c43d40e580be4c84a7892f308c9037e11f870128c5033e3df834704f206342d8847b0e221c24af18531010e4e0c29a95fd064a0c24448405984f2063402c80b1015e05a406794710951033e02c816904f2063402484d9029216c40c2838f019e09ac0cb92772d6e12fa067c279031a01642d88185071e004c3df87b902d2012446884d92b6616c429780cf01bd016602c8279031a012426c85b100265454a38835111a20df40ba80e51e4e1f24a6c873d0e6e0874120823f064a0abc45281c305f60faca7d40e582ea5454a38858706a20df40a4838b01ca4ad407486e50dc61c042b787c881d308fc03482da80b3004c13c818d11a2012426c85b1030a0d1c3dc838f00b203cc085826b01d249da085c5b1030a1efc1c780df89b21dc4ad985b10a5e42f48a880df09d2125497f913c81e709e40c685b1030a0e3c00987bf00921364ad9852f11a2033e23d8711019d03a625f81c10eda4bf42f39456819f037c04395fc80b3004c2d88185071e09e40c688d100921364ad985b1030a0d1c2978279031a0df4079403787b216cc11f401380e616c401b87cf04f2063400980b1015e129c0c2401384f206342d880370f9a1f3c1a9802b009213640a48f2700260bec16b810b022207fc01394710309004e2d887cd1e4e1f3c2c2835306fa016439f9521102a12dca948013019e063a02cc5b10f9a14bcad98f27030a51c44568fd4806f0e3c13c818d01d205b40a485b10056065c02c9265063205d41a3804906fa00dc0b8811f0f6a0ac40d494d70b32078c0c786bb021a22420c7c32504de0cbc11e411f81d209e40c68037029216c4015816d032e0164932831902ea)) (q (ReplayFast.packedGroup 6 0x33c3a78d9f003e04ec07380ed03660c6447b401f80ea1a5c2c78587028e1e042d8944d031631d42af80e90916007c27583c51b1d02ae03a8cdb0d2e14642c780731b3e02ac6c7825328c636ba125c0f500ea36cc03982631c6e092c68c829504ae32da125c07504a236ca0e2c49701660baa0c6c1490b521e0446580b30a8e06348ea41a586ba56e20c6c0d50e5211da055c0ab0701054e03a92c881eb573c03ac18d01ea1ed427181a502ea063403a80f500060d7c2c783490a6e16e444881531aa9069600987b500ea03d4001835f0a3214d44489173111e45bc0c681f91aaa159c0d293b70d0e1e4417f8f57169906961a48153a33e2ada07ac7b502a6004c03a87b902ea03d40d28c5d0de24d3455941538f6a01d412581c500261ee40a98c5c849701d43dc80131a9d07160098d5482a724140a941a5802634fc55a93f118b503d60098ab918be4fc46a140758f6a01d40ba818d01ea19e428c8535112245cc0d28567054906960ba824a81eb06943dc80f506be071413e8af904de164457141c595fa057e0af8cb681eb163c00d8af901ea597c54e40f58a3214d444887fd09d90366a5e8115071e03d203ac7b500ea19e400d818d03f20d2406c8567067e027444891730f221a1c9db826705a22b8a06cc0750cf2006c0c681f90692069413c83750f022bf4a2681c5276d01d63dc807505120364482826117510a2665b8255187d01d694e87b905120d7c5c485a9028e06943dc87810b2a0a3c2b382bf0b72381c70b888f0152039446591c306ca10ac23980751b0d0a3e3dc8e368513146429a87b91712041428c88930ff2233c61c426facbe09f454e4267971e467c53e418d8f6a06943dc818d010a05d4133826f0cf20d7c13e835b155509f615f940b0ffa201444888e7044209f444186090f2e115c640427d9c2e115c6e4426f831a02140ba87b900362be41298aaa84cf06340ba808515fa15a4a0587fd11224584706424b80362bf20c6c24b034606346aa85670dbe2d32125c24b00060d7c2c781a50f7216c41338567067e1ae404e826f111e470c745868704fa2dec59f819116ea55c436588b684fb159c22182d119f5099e001835f0a3214d4447916f171e197c68c424b8f72099c137824b0de224145ba426f8ace34545c4836901ca381a133c7b90b1a3462125cb2b08863142119c47b2bc614d2118c1f508f6118a112c7ff0ff2256208dc05d0235066e394819a84230ae42af419b8676066c177828884030c5480641ff83f6162a0e3c1c71b6907ee06e80e1159107b6176835d0be50066176801883c710fc6cf41dd8d5a0c12090c377024107361a3844c838f136436e41c38b3e08420dcd61b0a1506b615893d28353144c1f641978ada0aea0a5c14b0589064e0a484c8831f068c65f418d84f206320b8c325094905b62b1875a82cb32643868cb882bf4fc470640198b260d8400c415396962d1c3788b4e829b2e3414d8b92827f15fc26884d309360edc355413988f621f208fd3ed02a50446860915109be450a07dc5e3039903ce65293f11bf103be157868481d754ec5ba40e99b5e597c6d940e5815203aa06ccb75171e2cac3788b8881af018ca8240cb81962ea2067c5ad0c29032e9fa8a92817b159c2b48afc805707c40f7902a8027004c2d88183005609e4271818c805700ac03940838b620e4a037c1c10e9100ae037802b017a159c07480830a32148c30987b90196250c28a8fdc8197004c06580cf01de543c3868dba819f1c344a040cb8e3611ec065408381d251c405e8567005609e40c680830b2a16dc447889122e6033c179954905e61ee41358147068e32e4b1d8729021a1afc19681ff004e047c9e094ff00ba0362067c0bd010600ac06785672c9a1ee46c540cf8ace59343868d72810703a49c0802b0f72004c5c8802b04f2063404182f304d603a4a388147017a159c1a380130b62164c2db889122e62cacb1d872910a6043435f832d03fe009c08f93c129fe132c94787090a5e3112041c02b0026033c04184a3017a159c13c80130b2616dc44891731656251c5ab83432c760d9c0ce8b7527523d14306868b0da60e9a041c02b0026020c067c7b91721020e05e8567005609e40c6843d0dea004c3ce85930b6e224444a889322e6217c3fc808316f62cac4a38b8116ae0d0cb1d8367033a1ca49d48f450d0e1a2c36286370e9e03ec2ed88a9019e2d8c03c80d7095e0fdc12a814c81af53ac09f40cf86e211ec38986690cce03ca05ec02b0f7e03a405e85190a3e02fc30985151c3902f601580bd01d2033c13c818d0a6a0bcc3dc87bf111e552471d40cf8f721efc0678e1d01de0894309950f017e543c06b889d22de3734447822081af36341d48d74819f158c28f87bf2c9a36343868e0c817f148c6e640bd80561efc0098b8e80df16c40098182805700ac039403d8b761baa01bcc19188202ec58b402b805616c4009938102fd00ae2d8801302fe51c40c18347071e320c0158279031a00f408b8036807b09ac95294fb03fe08c40fd4037802600ac2d881830f6a033c01e88b5006e163c29a888f112645bc3fc80d70026120405f40378b1e0a5c2db888f112245bc8b98037020a01ba01ec5b1002605fca388183071e1ed41a38279031a0dfc2d480bd007a2284afe931f2216510caf6403d822251c4a8a803d01c9) (q (ReplayFast.packedGroup 6 0x5d403d8535111e45bc05d889d1ae5000e05980850012007c0128083011a0d2c29a888f019e000c06dc17507321f7a067d16922de161c724952327a23e2c05080fd0d8a1d3ca8a882303c2056a042c0090106023400f802502ea184c0098085073e10ba059c0b30a3e385c04681750a3e020cae280bb1be902ce04681750166020c5bd859302da2c5a059c08306da4b546fa859302da3062055d50f2afa53e2046c02d003e0094004829501fd020e04680ab010602cc0a281750012007c0128295057e033c5c8833f0ace007c01281651c1e23f4054889122e61e3c3c8872929f2373c7ee816a8167159c00f817517220b4470740ab8106023419f82bf0ace1e1c00f80250156051433c8175016624742dc889122e61e3c3c8872929f2036cb2f814d1c16372c054852302d5036e00f8cb88167007c70d8ca51256597a055c5670f0e004c00f80250012163c04e8085112245cc0ba80ab2cbe05341688e0a8157007c59782d1193902360468083003e1efc71d4095a9f2543c19d82e504d22274394940c811b007c71c801f04c23102042c35503f2513410987250bf500860fc83770eba087400cc1f906ee1d7433a81c1011a09ec10a4009803202ac67d80090cf21dba004c009010a02ac00c801b15550066004817501560024042802101ca18c442187fd28162aac010801901ca00240428631108e21a42c980ab012a16e200cc0210b260064016801f004a02ac00480850cf21a5c5cd8631108e21a44248d030412072c29a4021815603d200cc019004200240428459173500660108519005a007c01280ab00120214357944d01aa036c00c946301ca0ccc1768361016615cc67340e58156336a00cc0ab0012021409e820b0666006206dc01f004a0d5401686af004213642c380ab001202142fa8729015a340ca3193110466223c44d91690fd218c43444021805a007c01280ab0012021466f833305da3d24448889b105a1fa401083070372524cac5944c8157036c39880ab01d21efc07280f30a320d7c33c8523003e00942e28ae308663832079c0e50012036c39880850b262b8c00d93f30cf23262074c0db01ca1cc457184ad1c0d039600481750157036c3988009010a03940558d9e81cb00b406d8731003e0094004808501ca03a428985190a46184c0798d9f066618c442191731c1a36ec2b3813881e708246dd40e981b6002404280e92c9618c2074c34501b5039606d87311282036c39885930012021407483d501ca16da074c02d01b61cc400f80250b260024042835929b21ca4074867901e6212464c82471b3103ce004808501b61cc4074867911361fa43188b9a81d302b46fa40e5911e226c8b487e9271618c446b40db8012021400f802501ca1e1c15f80db01d219e41af80f30276502c22b87fd1122088447e8dbe8277007c1248a9e81e7007c0798aec81d3007c00d8afe81b700240ba80da81cb007c004808501b605d407487bf1602006c33c80e481d3002406d8175010a007c0748679053103a600f801b04a62bea072ccbb27e2384206dc0db003e039206dc009010a020c22780da805b007c01640e58cf206e2067c01f1c3d02b6070862e8107007c6da40098106002459f40838012154c09d8009a53a020c00480ad06da34642b380e519f502b600480f4812b159c68c4009812a19e4309865f22de223c40491730012020c067801f015a093411080e90ace0594b1d89611b7503a632f916f111e02b41268e0c815b007c05688fd1c1d02b600f8e3a812b025404180ad0ace092465b409589b2197c053916f111e033c07485b100e61c7c04a82332bc614c484140cf810604fc067820b0e1a33cc0d182bf19f9033e041813f0e62033c0a98567128256ea0a9c01f08b9033e32f916f111e033a09fc01f027e068c68e82bf1a0d04fe00f865f22de223c0678e2111fa37e2041c08301d303a459f813f01d2154a09fc0e90277007c5c840e981d204ec68a413d8346337415f8cd4827704ec074819e827703a407ac01f1a3503a607487312862381a074c01f1c72197c40687e5014e165436f85392aaa383c00fc013003d01d612b8c5c803f01d400f825d17a901d603a801f1a59033e2ca88488167159c2c7833300e60bb428c809d289a17cc44880d5060e20b48b982830f220664343821681572b8c67d856910e1007e03a85b1030a01cc00f87b101560a9c13882630157007c3d880751b5e04f403982a7003f09e407a824b067e0afc0a9801f015601d42d880030166033c13f80e904ae3282074c073016609e419f82bf01560bb42d68567028e1e042d88497119610dc0c685130a4e20a479380b1038a1ca43c782e111ca0dac6b940b384f20cfc15f80ab028e02cc1288d0281670bb42d6833f00e61e0424b84031196069421b8385031a211c28995b4815716b42b380730b0e051c03a87811b4a125c20188cb1b3e06cc21b88fd0166224444991730ff21e3c39494f9238e13346c780d50a261c1a00fc1530b5a092c15f833f0ace03d4039827900ea1e042d886970b1e146404e888f1122224c8e1887922e61fe43c8878f0d0e1ca400f82ed03da02ac067874f01d2098c12b8e17052a3282074c587028e04ec0c5855f091613bc07e813f28aa14c2055cd030cb2095c6288095289a339406a8706803f01d403986970a3216b42d88da50156) (ReplayFast.packedGroup 6 0x941044297820a0672037c3770ed601ba001c0031219015e00180568527000cac1429180065192147c00322d90a260018c4e8507000c59d427f800638c213ec00315ed09ee0018dd684f3000c6f242758006332a138c0031ac909be0018d5c84cf000c6c2424b80062d9a123c00316a908ce0018b488443000c62c420d800634d2105c0031a5108260018d4a83db000c6a641e18006319a0e5c003195d07160018b268373000c64a41ab8006321a0d4c003195906960018bd08347000c5df419f80062e9a0cec0031625066e0018bf0831b000c61a418b80062b520b6c00315e905ae0018c3682cb000c610415f80062a3a0a9c003181905460018d6e829b000c6cd41458006305209fc00319d904f60018aa68277000c67b41398006335a08fc0031a25045e0018e2e8227000c5b840fd800634f207ac0031c0503ce0018de681d7000c71a40e9800632c2072c0031b8d036e29584d2819f509c1e7841e80431aa4190802081971e0c3c281a0817f02fc53f809b150d02fe04b8e4c817b187c33640ad800638ca055c29302a102760019440811b135c0d49609060102160018daa8107000c639407b800630ca03ac70b043101ce0018b86805b000c6c14025800624fa00fc0031c09006e00187bd0f6236b2009c5890bea089c78781928007004c001400983f20d3c19c84c10425000e00d802d09aa000c00d8c5c800701d40018009003e009435791648007006c0428593000601cc03d93ef18b501ee039800300f6006c9a68c5c80e7000c03d808300e9000e00d800300e62ad2042c07500f6006c001801f1576354c9a68c61010719e428c80be80f7006c03d8d5104c22f5a03dc07b0b2600b400d808327de3172041c08500e901ee00d808280e70984540402d8036000c55b401b803601ec289802d0ad202342c980730a3219e41af81170afe125c0af83a50cc50236016801f12863f7428c807306be115c71d402d8a26000c2d080ad0a32164c33c8073153a0cec05e8afd0a46597c5698af908f62b8c430887c803701d403d801b0f7e00b42b4808d0b264fb4a05408d867a007c4a18fdd0a3201cc33c80ce805b000c2d080ad0a3219e40398af1153a0cec2918ad3158209a4172809d105602aa00dc075069a1dfc03d85130036164c0658679011a01cc2c280db022e205401640dba7de58f2046c0cb00ea0d343bf807b0a26000c2d0858100e62054578802d892e00b40a481150b56157c94684350ed6252a00dc07b003e02344a18fdd00360cf428c8073019f033c2c88e0e819f15a4067950f01aa047a067c01f27de32aa065c51900f7182403d40bf801219e41a4886f1d4901ee03d856700ea02342c985b71122000c19f819d0d0e02fc54e87fd04aa032a05fd165001101ee001807b15f902ce0fc8349016e07043529164815b007c57f409d86ce164c8b487a715f21b1c571407b813a164c03d80750f7e01d4042800315f2000c12d8a9c810b00240428072813b1824046401b803619e2046c01f00062bfa042c6b722c901ee2b489290b6d01d600195ce805b4a74001c07b0012007c012802d052a000c009807480f701ec0ba808c805b01ec0ba802c80f7004c0018b4d0b62563c0018013010a02b403d809c815b159c3868d40813b02140018013169a000c0098d4f01763502042c0030026020e00f8d568007007c012800900060bb404280cf01b602b42c983610c622104421884722d245cc43493bd0e9e020c2b385f32936027428987290c26565c24b811303c24c3a041c003015a18c442388690b2621048b493bd0e9e002400f8025019e036c042808308b2184c07280bf0a6902b6004801f004a02cc14a8003003e22e2042c0830012007c01280b3052a1bd4001833305da087c042859306c218c447a88411086211c8b4917310d24ef44248637015a159c96d949b11fa19dc306872d14561722056c0b3003e00940048003052a020c04285930c62211c43488491c39021600f8085057e095c6524085803e095c65d40838012007c01280030106164c3188841108e45a443493bd0e9e021432e80ad0c26033c06d820d2b2e144c29a40ad800611640414085800602cc00f802500120a5404282570f2d020e00f80250166020c05682091fba0212056c01f1286021629a801f004a02cc1ac94d90e52000c19982ed0b0e224444d882d0fd20e1418385212b21020e1ac801f004a02cca6c872900120a5400183830b62184c28c80ad0cba205439a821d0e96020c0c180db0a6a00241be833305da224444d882d0fd20e14042830707160704ac8823f047a035418c8325274d02b600f80ad1c3d03962d585d7081d036e0579514819f263400140b380060e0c016409584c630f2042c013003e09d2041c3590355000e041808d0012000c00f8025052a036a041c009003e009400180850ace020c14a81650e1a095460c4085800601ee00f8025011a00243df82950511000e00185190cf201ec6598255187101ee059808d0006146430981750cf2020c03d8523003e0094042871b16ae2cac172826901d60cec47480aa810b007c01280bb1ae6326404a8dba80f702cc001808d003e009428c861302ea19e42918083001213941a580bb019e32646dd8c191056543ca7c80d50335000e04681750006020c5c4836d25aa381a001c0030a6a223c8b4808d0106)))) (q (q (ReplayFast.packedGroup 6 0x994294807f00864f94a5a82fb264206b41379301079604cc1bd81770e02546c10b80bf209d09be294804327ca168c0d3826f250509962d182230a5204b40d680ab064e07e41b1836b00fe4c8434f821304ca4abc189823c86d702ac19381f900b60ea41c683b686c707e497f83cf079a4c841098217062647a433a412d84460d8c29482fb025a0e721b1c2fb011306b4044412d903604b2044c697026602220d6c3a7072e0f0c1bf87b303f21edc11194b706f6511c450948f035a4c84979804317c6085c17a92c507960f141b5836303660bd4361911e878b0f0c3db8223072e07e41bf837b291e52dc4508043288e4c8410b92c50ba2509a1e1c7b7064d0ede17d813320e902263b880892241071e840908f09be41aa044c08904ba071a111c08704460e9e09982fb0249088e2e98222866f369412e8c248447120c0998087074e0a3c04181f9030606141118489066d0e9e1d383a487530df4a7a81728013049400482f4866f0cdc09243a78266021c23e82fb00f240421d2c3a5187209746d743a584c609845fa43a386fa09bc0b994b70b4e009414882f512d90e7617d813312d9022e76b825d0115053683e84df20cd042e0eb814d02150e361c6826304ba0e721c6c39f01520e345ae439f97da09846ce439d982e02a458a4399978e098c3de8d4e870b1ef41c243978f6e02aa193c659064d0e4e5f98bed0d8e2fe2044c08917c90e361308b08870b0e14131825d18450e166d1826117dd0e060bc80b8855f1af4157911509d24492157c4df055d0dee8c794b686eb023402380e8816f02dc046436b8e5245d41744369918a085a1b1c57728010d76829905509be4102116c57704590c9e1ae832704a62eca1aec32717e50d6e1ef865a86a70f7c96f434d87be0f221a3c3df078d03661f780d8868b0fc406c43438a3603621a0c3e901b10cee1f280d884930f8406c4225844a0922094c12922350bfe8f982fe81f711ec07d42c78b460b1a18ac3152c4d02f632480bc867315ac223416186c605820b8c31d02e10cd606587208577187425941c9808a4d9c0e4412d825a0aea112c225218613a48ad433383f20d241b88330849342ec8a284e1228d04ae341855e814f174c0e14065814e019458240a7814e02a45dc407980f20362087c10f24c903a6074812a824b092480840e9824a03a2193c25d064d0b4606c82b505fa021c1684127a0c2049c831432784c2093c66c430b8266216c15a412b81d2230c093812b1fc108ae115808c825b0c2c09a8950811b023421480d882531bec88e4125824a04b40948fe4861740a40968ff08263466c09883bc85ff0f648e6823a85ef0f1406c425b84b609840cf42dd8f7e0b74151c255039509fe3df82990546047c13f95430ff645a407a938b0f7202b216dc7b901390b163dc82a301390ae638b956f04290a8e1a4802122c907b63dc81ec844705d4111429b86fa47cc17f825f055645f2143c5171b4909be1be881b29e909b601282f684a300b41728208849303148274223852a020a099c2230265082e382823e838b1c2c230407d80fa03620e1c4270572036209ec35105b5039604c955881b3036409e8d8e81b3039406c87c31b91036607280d90f82373206cc0e501b205e45b140d981b2373c072943119ca071447681c2838b0394640934d0385036606c8dc901ca1eec1318d8e838705ec569414da01613847f5413d84ba3012091c42d038500d61b0803480b310ec33f805881b31edc07240b780fe021c030841e81670dd428781a9069201cc0a485ad016604f405b80d904b21e340b940b38292045ca9e8123031e02cc106412381ba047c0918468816702dc05985f882731f0c001401b838a0924141401384fe0c2c08b81850106060c009801b04da082200dc0250415004e2c482c50b1217d4394829b0d5a0354009821703320944137801b027209a4143882b22d24e2c0a6409d84f20a8c056409181220cc2041c09d0105026e0e281751539025e04b809b02ea092a185c1170f7e09fa184c809101620d415b937d0fad08be1b28143106e07dcaa6406380c6453a05bc0d90f721e040a48927071e0e34184941b045e4a1c05b422f845e0b3a184c237261a0b62180c42d08910ba61748c3e85ff47cc8fa42f38bce59f2140c23b050208fa05bc371047a02dc96342eda78e06a2175c20905de01ea174cc250e5e2f52173c0ad0f72045a16ec18d033e057c27a8152844f0ddc16e418b844e061204bc09b012e062a0ffd051207e04ac7e741fb83fe07ec55842e185c20b9c851812b1ff10b9e09681351fd10b8685490d502523ff216fc2df21724454094902485bf0b7c856812b201d0b7e09681351fdd0b46886911307ca4042163c5250b96567c9ce42c586aa056a128c251023d082e0c78251041500d619a803507090afe358893a845719b4115867283c72d7c0f18cda857742bc808812b22310ae61f395dd07e60fa489f413382662fd2158c7490fcd0aa6154826b05f50abe4879116854b0dec1d1422589ba137c863422385e20ba46af413385e20b9c5f241318c4e15ea079c0dd044a27e2075c07302ea05b2074c0e9044604d40998fde81d33fb48588131212500f68f4803c803f03cc074801f107e03aa151c0f510ae047a150c349290d0a7e0a882e501f9059e8b7853b02cd0a6e04282ed0533) (ReplayFast.packedGroup 6 0x11fc024c021030500661aa80188037006c23f83830091006e23f86f5002611ec042809d00360544138842d012a09d4057961903c1025623f801b02a202540428175048e11ec13881230db21ee4133401b812a02140ba847f004a1bd4009847b003603f410682330152167ca798809101a21943f293e727320884057818f0db207b200dc09d012a02140ba814f08fe1bd4009877b0e1211ec19f826905ca0294058801b06e202fc125809b085a025c12140bf8286040ca7983650611006e3bd801b29e60584404813f10e60a22058c085012a02bc23f82e504d21bd4009833f02ea1dec0398161023d02be3879164814b11ec23f82e504d21bd4009833f013a02540428175004a1dec13d8113014a04ec2b88371045e539a04ec47f015e027407a40af88fe00b204ec47f004a082404a808502ea11fc37a80130f0e02741af807305ca09a408482e68147028c0dd80ae813b11fc17286f5002602540428787013902be0ce825501350276394817508fe0094039813900f6167c081836507ea01dc06a8136810b11fc042409588fe0614057837302ba11fc23d87b90dea004c3878095013902be23f817e814b1dec0a880fd053e09a419f816081470a0c127819c813301cc056827901ea10b43954095a8a60c84012829904a203ac041834903f20ae2041c0f504f220fc0d4408181a20462037c37703f2511a014c5f101fd008604a825d04aa31d404a807704ba008c01084a3011600241bc814902ee00a405f87b70f7a05345688ac7159e216c3be859d01ee2ac40fd82ef0cf61cbc03786870d5e1e4c56288db11c2238c3fc882f10ce2564142830f067101be3de84a30d8607e47f39447265e01fa014c09504c20974011808b005201bc0408db1062a064a040c7bd1b6501be0148023011605dc04a825d0292002403787bd029a368442d81810cf634ba037c68700520254130825d011605240048db10efe1adc42d8de91a9e56ac4008111073d00a60458021029200247be880511ce01bc014885a80df008404a825d01c634b2014d39f0e2d008e041808b0012008c0cd826302e1008e12e80848043025412e8085066e022c0d681f902aa169c04a800900420a6c0118115077d008e004808b0046021c03b817704ba1a5c1a1818b158e03cc69240238292001442d4021812a01dc2bb808b02ee05543c385a7001214ac01094bd022a4e74263806f016202bc15a82fd25e6072407882e10b5e079c4099014804300240458155035a14ac04a80770aee07e43bd85a704c209741bc81490d2e0bfc0e08597004227ec09681410aea00a404086651bd202645ad842d00461fec400880510721a1c43388e709161c5c18090cd0abe0e843948546810315d40a0852b0aee05dc3c3877b0b4e0de40a484791bd202645ad842d0ff6200441c87f310ce122c06383010c7e02841d0871702e64a2442d8746805315d40a085970f0e1dec014808108f237a404c8b5b085a1fec40088390fe6219c24980c701ca0c0405280a30d26207c1a940818766002c29585770d3e10845f192f3099e036c38e9534804314ac0fc837908fe00840e382b5039e07741d9869f010210820eed59d0249073e385870103861a7c15e8674829b0c6c0a641c78292180c42d402183f20de40a482fd0bfe0d3c01041c184ba367a0d6c09504aa097463a418b85ee097c81185cf2049055604a825504ba055405587bd18ed055604a825d02aa36ca0c0c6870d5e365c799816fa6f603920aac08b03f200241bc81490efe0e143de81930f660d5c182885b04e60b5c35988c5117607048f981690cea0b1c8c082d8812b022c004814902de060404a8bf70efe05dc541815503f21ef40c987b310b60c14ab68bf907321acc5f5833d11763ccc05087fb073e0e4c22541558f7a02aa04ac16f030202543de8c3e812b098c0c0816f011605240558c3b03f205dc3bf87b3060a2a4418580950d6e0d840aa8de8830305bc0458083033606340fc826303ba045a087c5d3011903c61fc8124815f15dc0fe917480df045403794bd015e02c42d585770a4a4e7408782ab0aba0c64078940082df2fd4045800904c605bc04181718316045a0b7c257011600241d2814902e22ea40bb8a930c0e05bc5ea41718f6e31020b7c85b069e05360108716825b05dc05f40098012174c024411190ce039205fca8304c22b2a024c02500920a3c04181f9001206040c1818502de02c41aa80bf001e566c2208213103a083ca2685ef090e1c0c33a40bf810606141aa8049051e060c05780b102de07e401380bf0f5a20ea05fc083030a0d541478183009205bc004944d0f46121a024c28f010607e400480250302060c0c2837d07520d54a7882410aa216b41988017001605c413b82150e064692004c049051e020c0fc80090746060a004c0490522020c1478009114209b4092400983f20a44006800b2b46002499088ff0425012617d804881130534841404b8222012c27084dd216d016e0e3805b09c213a483f405b897a4192024c0890116099417d85a3044614a409681ad0266012403f932125e6085c021831703f24f94a0a94b5221a00cc88c90f72136413c0e784ab017e081c3e88ba28093016c02e804900c2069a10bc265044614a4096807f00864f94a5a8217047e08f41be95a2842f0bec099821704720aca10bc12d0446)) (q (ReplayFast.packedGroup 6 0x322028d0e3077201441dd85e31d7a070a06ec07b0ce5036e1a182f72279036604380be81ab068410e80ee81930254064809d001a0622001c699000503261168002818b0e0400140c3a382000a057c5cb000502b68ba80028153505400140a7a4fa000a050d1c9000502662d18002812f14a400140958aee000a047c7bd000502163db80028107169c001407b8f86000a03ac7c1000501ce3dd800280e305e4001406988f2000a02bc5c3000501262be8002807b15e40014039a39a0f6411f402d800615e4321803c80471d5c001400f80060d54a0a8003005a003c011801f06aa05dc0a3914f05fa011c01c92ff0366015a01cc00306aa07e401c802d028e008c1678047003e0bf40bb800f229e1a5c1ec82b5055d00e61aa814706520c8c038402d800600b4489801f004606fc0d982f500d201b400b800f06aa05dc0a38057007214ac02440578d2e00ec02b82ae805b000c1aa9414801f000c1aa9415001e0d540fc802d01da2072038c1f900e60cc2007c02306aa051c0078017093e039c064807125560254039c001126101c600185a30ca6195428840238046007c00440638006168c2be81470d32038c2af4057a796096202ad1b5047d01262e782d080771a5c08e8771055d008e0018355282a000c1bb814703f2008c0ca8049059a052c15387bd0afa153401d830d06060e443238245261617442e583db0ba608aa01dc0030092153401182a7003e0ad417e814b028e07e41bb83550eba05dc02a959b091a06c4001854d06d2015c2e7803b0a5602ba02bc0030ba6000c04681c30262545c248405580060f6c2e980a88093000c00f82fd00461ef416c83fb009224542e985d106e9008e001835500465052023c5d1000501162e98002807f043c001402f8fe222bc73c40238006051c0fc837706aa1d74156801f02ee081417e8049001a002c0768045007e011c011821b005e1ad405a824507361f1a017c6c305fa24bc15a92c521a20ba487e90d92222405c8938635005d01261aa802c804b0094001402d83f24e8c8c940258ba2029c00140238cea08743549192803f05ec001401ba5ae0d3200cc1e503de2422009c00b2461000e042801b00921ee4001802300360124641817f0026006408f824f01b6067200cc36f069200640fc85610dc61d740f540138092000c011802501c9000e00d8049004a0be43dc801f02fe000c1288349002600b402a837103f201cc0dd807506f6040c3718a5901be3fb202ac24f023d004e02a801b0dea004c012801f04120cfc0bf82510ef65134a4982952b0203540cc811f03ee015c188814300e5015e041824680ab00b4024801b0dea009400f820904d20944102838300e602b407a82790526040c90d85cd1016026441a8827056d007e024802504a2006c37a80130ef60d240ba8373053205b419e9543028215d4056802d0ff6237c1b38269033220dc0fb82a1003d006e08b826100f5000e001817500aa03741af817b00ee06742cd818d004a069402b80710696030c0b1880910ea065c0b2858302b6006c04b4055871e0284097813500ae0154047815900c60314821408f818a40f2031c05500060d2c0ba808f00c6056a050c05500e203140ff405782f6000c03b80dd06be05d414b405582f6000c03c807701ba0d7c01281a5031a015c02a409781ce4c2c1f140558d720592001c05502f6037401280d901d6000c36184b880ab025c06c817b02ea037428980a1004a0bac03b819d034a06340b280e12aca482c02a830702ce236a075c17b0035036604b852700f1025e06c809702f600940ba80e5ab4624cc05c409781ba05ec03b802500f20364038834b02ea568c90b801b012e161c47d83ab246a1084071c0672369023e038808f1fa903660388fd5071e023e09a807101860a3200dc07b00360984127811701b2047a00dc0e30036023a071c14f01d503763e087bf022e1ed40a780eb01ea02ec05640b38cd21c2c3828203066902767ce8fa3257e39b200dc17b00360c9404e401b803602cc042409d810a0cb4195809d0666047c12780db828a09340b540b38d5e0d2410c409d8f6e05743dc81828107054412682668047020c01187b9013a038c08f409d8106008c0ba816d004a1ed410f87b9022e03749a680b28107027408b825b013a038c04e81170f8a020c18281f901b5038e1298116813b008c0ba816d04fe021603d82550351020e011817502da1a1c04187bf010a027423440838106023e12d811681071a1c012802302ea05b413f8117011e05d4130808281bb06341308085022d036e13081a281b30a5400d4091812204aa063c1750041027604e816c817f02fc898901d068244aa05fc0bf01b20cec89e40bfa046092481440a58bc6029400a91f481630aa417e40afa21a40441a2911a8153174404640918122157a052c5e5076a10ea01acc11187e31045d4803517e9028e0eb81f120e5027606e8298813716942f48394812b07e41bb885b01f1006e00d8482810b1bd4009827d031a09fc151408382a605140d2815f02de56aa00fc32128a605b414c925301ea2004128886705721a1c07282788037006c23d847f003e0614162808305b9007e384847b08fe02143df809502ea053c3dc801f004a028c1b6809704aa072c0dc81ab2842201c1764097833e06340a9883f0289025605782da810b) (q (ReplayFast.packedGroup 6 0x2cc49c8829c8057011c03d8025010a004490a817d01720114013802b103241d484382fb05fa0ab41a894ed009a017c030805d20de41f4044863b069a21744128229037900ae013804700f600940428011242a05f405c80c50322005e0229075210e0bec17e86d90da60ab41a894ed009a017c030805d20de41f40448016804f02e402281911249009605c8045010e009403e81911fb5009605c8065008a021c03c8fda803b01149c082fd00370ad40924017803606f2003c50323a5000e0038003008e005c00e802500d202fc0e1861d03d231ec01382fb064e55a40554025808a000c0238007038619cc00ec007008e011400181c3003a0094322870b00560404011402b808e00740038003018a22d417b802b06864092015c01d00f9009602281c3259602fa00ec003008e001c02281c30cce02fc30e801c803304cc17d803a802f01c403d80170056000c023800700d202fc1d78025017e18749768c7b00320e3c45a82af03de042a00cc0bf0c3a31ec08e81cd030e03ba00bc02b0006011c0038069017e0ebc012861d002e01c41c792ed03d231ec00c90f301be49cc25d808080570374012c003000e0092013c07700d2000c01381d9005602f42364027800601a48084003808e009c0019317010600bc0b98379284a0c4c18e80712a66021c063802d000e00fc047804105f6107c1d5925d28d254e40e8402f805a021c0018027115a0ebc0388007008e107c01e832680230bc40f14003808e000c01f80312a66046c0139317010a001c017938f002100c629e8696805f021c003802d007e010434f82bd083e01ec0be802f21e61002017c03f0006021c020807b000e00b434f807f009a0af407d95330236009c98b86f5289a1fdc0d0862d0d2e107c1d58031213200bc0194031806244640ef80e080630a1c1788030808300b4029803c807f009c27940118322016a001c02d000e000c0298011010e00f401f8619019100fe97692eb018500f6333866901e1004693f80038006025c0434003804e00b40038087083e1a7c00183ab071e01ec039801f0dde46ac98b82bd115a0044094911912aa049a008c26112aa028a001c007005a107c1d6869f02fa22b42868003020200f435782a7002100f601395b08063026c88c402f81d60382013c027005e010c003802d010e0af403f88a108260eb411f805d043a0cbc018823f075a0cbc10e80070a1a0a041bb919c806308fc34b804b014a525a013c02f0086001c013802d06e2021c15e807f1142104c1d6807b0bf208fc02e81af065e0a04286803303ce089445e402f805a021c0038027008e107a013c02d00a6009a016c069010d009e013802d08c2030c21a81a1010e199c11a8075015500b630c8460804f009c016861922ce2332016c027005a1fdc4a9802e805b0874197802c805f07e433a83130425009e020861f006206843218649114208fa00bd2ed0a19001e01f802f075a005c013800700d200f4069809f0de600a201ec03f005e027c00b8027000e1954410402f807e005c0138007005e193432a83d1008e0f2c050854f086a178c034808d071e00f405387c70f321e5497980b0807b0a9417d402f807e029c00b8027000e0afc017803d080e208201ec0a1086e01a401e9427019e0f2c1c787c705f60bf4491813d02f900be1ec92ff00d2028404b82c30369009e32383fd01d9005e01f8069002e0ff40e24017807e03cc1d6801d079a195400b401d807a068421a8230802f00fc03d80f3013e001c86882fd05f639541d583ad011e1d0c1d78069007a00749d9931b002e19441e884e702fa0de41c5809c803b00fc03d80f3013e001c86882fb05fa09ac0178e5507560eb40478743075e11540fa865107a2009c00e84a108b6020c248809d009e0c7c05c8092804f434417e802f1caa009c27380cd01ce116a066c2fb01a2033426280b081e700fc00380a72bfe01a420040f1807a06842dd869d0cd903be1c78018805f00bc0db87a103a63d0a003c0f121e600fc1d6806901a60f341e8800681a700f40d086a52ca9001e078803f01de001c1d7809f23a2121431590f3289a54e414583af00d200f407981012636009c1c780d302fa05a41f140f3a1e618aca9c828b000217ac357944d070e05f4455832681e300fc077806901e20f440239321011903c601f80690062068431280a681df01a432383fd0c3e0684018c4350185001e01f8047000e01a4046803114b100fe02380f101de021c01f40f18c8e19c430f80452602479448140efa59a027c8f2804500fa076a05fc421017d005e01e80cb23a2068400b8435298902ee6da80bb1b3d031603d8d9f04ba3062008c0110f8d026e28990af0a2e136426d84e109be04140838b7b00e2031ca95809b25e60b7a04dd52b23a60f6404d82d9157e356c2ef8d7a8103026404b80c50812141c28680710101031606283e281db4b1405340a9857602a206ac49d01a902be1208317015102b605682c1015d00160468005038503ae305835b03aa229c92290ff0f3e0d1a060c3e307fe0d74060808881cf020c0be40e58ee2192c3b6872305a503868a5913f09be42fa06fc349017207e4ad1821309c646c2064c3ad014d02961bb8280813b0bf43a482fa8027001491881c2800b001400991fa800b01441eb8005092e026404a809d0abe02941de84b30016) (ReplayFast.packedGroup 5 0x100e20082000c00104c6000412e800480030004003800d1712002457c8003001e38e400580751c6d003e039800d82fa00260008007003e36ba003c00d003e2d7c00780110f02003400f825319b6001c00440118002003400f80aa801f003400f80ba801b05f40398261006d001e0a3800680170004366824d101234543fe88ed26ca32ca003c85b001d00160008c3880070314703400180f60004010817c8003001c06280170002021c022835906a2000c023800523f6036406d8051057602b434b4003802e0004043800b0005001e00b8001010e000c003800b808e002c0228005002602fc8f280670415001e0008087002e0114023800523f602a406c40018012000c02480110032005400b80c7028e01141bb801d0132001c28080010636157c0718059001a01fc1f140018046001c16480030022005400c801d0a0201241e6809701320ddc0478017028e021402294ed01221e0c1968001019619a404681f30762574c311810d08820ad401a4007800e000c00a801906ee01240228201269253b400d4007804600440018015003200741e68049012e02641bb8017028e0f7427f82cb004a009c048800702ae0164074800d0579009e0248045063653b41f14025812e02640638049028e000c02295a3016a46d403182370166032c3898623016d008e0018011002a006400e809706ee031c01183dd09fe49dc192832900c608ea011c0030022005400c801d01320ddc00b8049028e0b541588121065214041088888803b0f648e9928b0241006600a80110006021403583d100da0f3c01c800906ee0394158401585f60bf40018377128a00a2008c0110d2e031c0018045002a011c00c80bf03860ddc3828023003a568c060401d802e011c0228015003a0b8a011d6a101ae453c0574015808e031c8c780110092000c00c8377002a1c141208f65062e53b200ac0c700220064a99811b231e005c0018085008a1a7c15e807f002a008c37086e30876089c02b80248033021400c40258092051c179833480473d940014011808a025c01181c30022107a011c0970132031c02481470006199c334870b0e0a032c012855f0a12008c06b90a700a9004604b8099002e02140088043078201fc45685e3034e000c0378028804b155406a401780060a540144003800601c40454011812a125c1c44003832200bc01680b9008e02140158003252a009403d921502fa03140088017004d00be03d8ed6805b0214620808500f60a72015c0850056310401580c5005a031442b8bc0805b2324586402b80f6021401586c50322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34042 : (runProg 6 (evenMask 217) (s34042,get4 s34042 0) p34042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h40 h60 h64 h70 h72 h76 h80 h84 h103 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34042 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z6807,(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R (R Z4543 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,(R Z5376 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R Z5827 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3724,Z7143,(R (R Z189 u72 72) u76 76)⟩,⟨Z1327,(R Z5075 u84 84),Z1327,Z1327⟩,⟨(R Z2077 u103 103),(R (R Z5470 u60 60) u124 124),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2720 113),Z6020,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4147,(R Z7605 u40 40),(R u12 Z517 12)⟩,⟨(R u29 Z1470 29),Z5192,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z5566,Z2230,Z2230⟩,⟨(R u128 Z2868 128),(R Z6264 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4316,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2361 109),Z5698,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6560,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,Z6842,(R u65 Z30 65)⟩,⟨(R u24 Z1149 24),Z4607,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1866,(R Z5398 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z5852,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3769,Z7285,Z300⟩,⟨Z1354,Z5106,Z1354,Z1354⟩,⟨Z2133,(R (R Z5491 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2768,(R (R Z6072 u40 40) u70 70),Z2768,Z2768⟩⟩,⟨⟨(R Z563 u76 76),Z4184,(R Z7710 u40 40),(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),Z5213,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u12 Z2257 12),Z5597,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u113 Z2933 113),Z6376,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z908,(R (R Z4360 u60 60) u124 124),Z908,Z908⟩,⟨Z1712,(R (R Z5319 u84 84) u103 103),Z1712,Z1712⟩,⟨(R u45 Z2398 45),(R Z5730 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3229,(R Z6604 u40 40),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R Z6924 u40 40) u70 70),(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),(R (R Z4663 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1931,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2591 49),Z5910,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3823,(R Z7375 u40 40),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1393,(R (R Z5135 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2176,(R (R Z5518 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2785,Z6118,Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4236,(R Z7771 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5233,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2992,Z6426,Z2992,Z2992⟩⟩,⟨⟨Z980,(R Z4439 u103 103),Z980,Z980⟩,⟨Z1763,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1763,Z1763⟩,⟨(R u80 Z2470 80),Z5770,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3306 128),Z6668,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,Z7042,(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4713,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z1973 u70 70),Z5442,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R Z2652 u60 60),Z5989,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z475 12),Z3876,Z7537,(R u12 Z475 12)⟩,⟨Z1414,(R Z5168 u103 103),Z1414,Z1414⟩,⟨Z2199,(R Z5543 u103 103),Z2199,Z2199⟩,⟨Z2817,Z6182,Z2817,Z2817⟩⟩,⟨⟨(R Z745 u16 16),(R Z4276 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5269 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,(R Z5664 u103 103),Z2329,Z2329⟩,⟨Z3038,Z6528,Z3038,Z3038⟩⟩,⟨⟨Z999,Z4506,Z999,Z999⟩,⟨Z1820,(R Z5356 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2505 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3331,Z6753,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z6812,(R u1 Z18 1)⟩,⟨(R u24 Z1108 24),Z4552,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1854,(R Z5381 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2525 49),(R Z5833 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3738,(R Z7149 u40 40),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1333,(R (R Z5080 u84 84) u103 103),Z1333,Z1333⟩,⟨(R (R Z2081 u72 72) u103 103),Z5477,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2742,(R Z6036 u70 70),Z2742,Z2742⟩⟩,⟨⟨Z531,Z4156,Z7621,Z531⟩,⟨(R u29 Z1474 29),(R Z5197 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,Z5573,Z2237,Z2237⟩,⟨(R u128 Z2874 128),Z6280,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4328,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5307 u60 60) u124 124),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2365 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3176,Z6573,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z6856 u40 40),Z35⟩,⟨(R u24 Z1158 24),Z4620,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1870,(R Z5402 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z5859,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3794,Z7313,(R u8 Z309 8)⟩,⟨Z1358,Z5111,Z1358,Z1358⟩,⟨Z2150,(R (R Z5496 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2773,(R Z6080 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z573 12),(R Z4192 u84 84),Z7725,(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),Z5218,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2273,Z5603,Z2273,Z2273⟩,⟨Z2946,Z6384,Z2946,Z2946⟩⟩,⟨⟨Z929,Z4384,Z929,Z929⟩,⟨Z1736,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1736,Z1736⟩,⟨(R u109 Z2420 109),Z5742,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,(R Z6616 u40 40),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R Z6961 u70 70),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z4682 u60 60) u124 124),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z1946 u40 40),(R Z5423 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2605 113),(R Z5954 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,Z7390,(R u65 Z434 65)⟩,⟨Z1400,Z5141,Z1400,Z1400⟩,⟨Z2180,Z5526,Z2180,Z2180⟩,⟨Z2796,Z6134,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4242 u60 60) u124 124),Z7789,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5242,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2996 u124 124),Z6434,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4455,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,(R Z5342 u84 84),Z1789,Z1789⟩,⟨(R u80 Z2476 80),(R (R Z5783 u60 60) u124 124),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z6692,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,Z7061,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R (R Z4723 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1989,Z5450,Z1989,Z1989⟩,⟨Z2666,Z5994,Z2666,Z2666⟩⟩,⟨⟨Z495,Z3880,(R Z7542 u40 40),Z495⟩,⟨(R u12 Z1421 12),(R (R Z5175 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2209,Z5552,Z2209,Z2209⟩,⟨Z2831,Z6200,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z755 80),(R Z4293 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1567 29),Z5281,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),(R (R Z5677 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3044,(R Z6537 u40 40),Z3044,Z3044⟩⟩,⟨⟨Z1003,Z4520,Z1003,Z1003⟩,⟨Z1827,(R Z5362 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2509 113),(R (R Z5811 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,Z6765,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R Z6831 u40 40),(R u65 Z22 65)⟩,⟨Z1139,(R (R Z4577 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1858,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R Z5837 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,Z7165,(R u65 Z239 65)⟩,⟨Z1343,(R Z5084 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2095 45),(R Z5481 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2750,(R Z6048 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z555,Z4163,Z7694,Z555⟩,⟨(R u29 Z1483 29),(R Z5201 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,Z5577,Z2241,Z2241⟩,⟨(R u128 Z2883 128),Z6352,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4338 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5311 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2384 45),(R Z5717 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3182 u64 64),Z6582,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z6863,(R u1 Z39 1)⟩,⟨Z1187,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1187,Z1187⟩,⟨(R u45 Z1886 45),(R Z5408 u84 84),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2577 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z343,Z3810,Z7346,Z343⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨Z2157,Z5502,Z2157,Z2157⟩,⟨Z2777,(R Z6088 u70 70),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z580 12),Z4203,(R Z7741 u40 40),(R u12 Z580 12)⟩,⟨(R u93 Z1499 93),Z5224,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5607,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2967 u60 60),Z6396,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4410 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1752,(R Z5328 u84 84),Z1752,Z1752⟩,⟨Z2435,Z5748,Z2435,Z2435⟩,⟨(R u128 Z3292 128),Z6636,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R Z6985 u70 70),(R u1 Z92 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z4700 u60 60) u124 124),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1951,(R (R Z5428 u60 60) u124 124),Z1951,Z1951⟩,⟨(R u113 Z2615 113),Z5964,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3853,Z7495,(R u65 Z447 65)⟩,⟨Z1406,Z5147,Z1406,Z1406⟩,⟨Z2185,Z5533,Z2185,Z2185⟩,⟨Z2803,(R Z6140 u40 40),Z2803,Z2803⟩⟩,⟨⟨(R Z693 u16 16),Z4247,(R Z7801 u40 40),(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),Z5249,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2320 109),Z5648,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3011,Z6500,Z3011,Z3011⟩⟩,⟨⟨Z991,Z4467,Z991,Z991⟩,⟨Z1801,(R Z5347 u84 84),Z1801,Z1801⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5788,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3318,(R Z6722 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z7100,Z141⟩,⟨(R u93 Z1292 93),(R (R Z4728 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1999 u40 40),Z5455,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6001,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z505,Z3884,Z7550,Z505⟩,⟨(R u12 Z1430 12),(R (R Z5180 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2217,Z5557,Z2217,Z2217⟩,⟨(R Z2838 u103 103),Z6212,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4301 u60 60) u84 84) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1581 93),(R Z5287 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),(R Z5683 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3048 u124 124),Z6542,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u24 Z1007 24),Z4531,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1834,(R Z5368 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2513 113),Z5816,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R Z6771 u40 40),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z6837,(R u65 Z26 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4591 u103 103),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1862,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z5848,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3763,(R Z7207 u40 40),(R u8 Z262 8)⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2756,(R Z6062 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4178 u60 60) u124 124),(R Z7705 u40 40),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5206 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2249 12),(R (R Z5584 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2907 49),Z6366,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z883,Z4354,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5315 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2394 45),(R Z5725 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3199 128),Z6596,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R (R Z6893 u40 40) u70 70),(R u1 Z43 1)⟩,⟨Z1194,(R Z4648 u103 103),Z1194,Z1194⟩,⟨(R u109 Z1917 109),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2587 49),(R (R Z5870 u60 60) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3817,Z7363,(R (R Z350 u72 72) u103 103)⟩,⟨Z1382,Z5125,Z1382,Z1382⟩,⟨Z2166,(R (R Z5507 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2781,Z6102,Z2781,Z2781⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4223 u103 103),Z7748,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5229,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),(R (R Z5622 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2982,Z6412,Z2982,Z2982⟩⟩,⟨⟨Z959,Z4420,Z959,Z959⟩,⟨Z1759,(R (R Z5332 u84 84) u103 103),Z1759,Z1759⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5764 u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3299 128),Z6656,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R (R Z7011 u40 40) u70 70),(R u1 Z104 1)⟩,⟨(R u24 Z1216 24),Z4708,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1964,Z5438,Z1964,Z1964⟩,⟨Z2628,Z5978,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z463 12),Z3868,Z7519,(R u12 Z463 12)⟩,⟨Z1410,(R (R Z5162 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2189,Z5538,Z2189,Z2189⟩,⟨Z2807,Z6152,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z710 80),(R Z4256 u84 84),(R Z7810 u40 40),(R u80 Z710 80)⟩,⟨(R u93 Z1536 93),Z5259,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2324 109),Z5654,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨(R u24 Z995 24),Z4498,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1814 u103 103),(R Z5351 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2496 49),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3325,Z6737,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3716,Z7124,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨Z2067,Z5463,Z2067,Z2067⟩,⟨(R u113 Z2708 113),Z6008,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4123,Z7581,(R Z509 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5187 u60 60) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2223,(R Z5562 u103 103),Z2223,Z2223⟩,⟨(R u24 Z2844 24),Z6244,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4308 u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1591 93),(R Z5291 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,Z6550,Z3105,Z3105⟩⟩,⟨⟨(R u93 Z1070 93),Z4536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z5372 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2517 113),(R Z5822 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,Z6795,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,Z6808,(R u1 Z6 1)⟩,⟨(R u93 Z1088 93),(R (R Z4544 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,(R Z5378 u84 84),Z1850,Z1850⟩,⟨Z2522,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2522,Z2522⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3733,(R Z7145 u40 40),(R (R Z190 u72 72) u84 84)⟩,⟨Z1328,(R Z5077 u84 84),Z1328,Z1328⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5473 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2726 113),Z6024,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4148,(R Z7606 u40 40),(R u12 Z518 12)⟩,⟨(R u29 Z1471 29),(R Z5193 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2232,(R (R Z5569 u60 60) u124 124),Z2232,Z2232⟩,⟨Z2869,Z6268,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4320,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨(R u109 Z2362 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6564,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z6848 u40 40),(R u65 Z31 65)⟩,⟨(R u24 Z1151 24),(R (R Z4611 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1867,(R Z5399 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3771,Z7309,(R u8 Z304 8)⟩,⟨Z1355,(R Z5107 u103 103),Z1355,Z1355⟩,⟨Z2136,Z5492,Z2136,Z2136⟩,⟨Z2769,(R Z6074 u70 70),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z567 12),Z4187,Z7712,(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),(R Z5214 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2260 12),Z5599,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2934 113),Z6378,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,Z4364,Z926,Z926⟩,⟨Z1733,(R Z5320 u84 84),Z1733,Z1733⟩,⟨(R u109 Z2409 109),Z5734,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3232 u64 64),(R Z6606 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R Z6925 u70 70),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),(R (R Z4664 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1941,(R Z5417 u84 84),Z1941,Z1941⟩,⟨(R u113 Z2602 113),(R Z5922 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3830,Z7377,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨Z2177,Z5523,Z2177,Z2177⟩,⟨Z2786,Z6120,Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4239,(R Z7774 u40 40),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),Z5234,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),(R Z5630 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2993 u124 124),Z6428,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z981,Z4442,Z981,Z981⟩,⟨Z1765,(R Z5339 u84 84),Z1765,Z1765⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z5771 u60 60) u124 124),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3310 128),Z6674,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,Z7057,(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4716,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R Z1974 u70 70),Z5445,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2653 u60 60),Z5990,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z478,Z3877,(R Z7539 u40 40),Z478⟩,⟨Z1415,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1415,Z1415⟩,⟨Z2203,Z5544,Z2203,Z2203⟩,⟨Z2820,Z6192,Z2820,Z2820⟩⟩,⟨⟨(R Z746 u16 16),(R Z4280 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3041,Z6533,Z3041,Z3041⟩⟩,⟨⟨(R u24 Z1000 24),Z4510,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1821,(R Z5358 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2506 113),Z5805,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,(R Z6756 u40 40),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z6816,(R u65 Z19 65)⟩,⟨(R u24 Z1111 24),Z4556,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1855,(R Z5383 u84 84),Z1855,Z1855⟩,⟨(R u49 Z2526 49),(R Z5834 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z218,Z3739,(R Z7150 u40 40),Z218⟩,⟨Z1335,(R Z5081 u84 84),Z1335,Z1335⟩,⟨Z2083,(R (R Z5478 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2743,(R Z6038 u70 70),Z2743,Z2743⟩⟩,⟨⟨Z550,(R Z4159 u103 103),Z7625,Z550⟩,⟨(R u29 Z1475 29),(R Z5198 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2238,(R (R Z5574 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u128 Z2877 128),Z6284,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4332,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 Z1645 128),Z5308,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2381,(R (R Z5706 u60 60) u124 124),Z2381,Z2381⟩,⟨(R Z3179 u64 64),Z6574,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R Z6857 u40 40),(R u1 Z36 1)⟩,⟨Z1166,(R Z4621 u103 103),Z1166,Z1166⟩,⟨Z1871,(R Z5404 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2558 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3795,Z7318,(R u8 Z310 8)⟩,⟨Z1359,(R (R Z5112 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2151,Z5498,Z2151,Z2151⟩,⟨Z2774,(R Z6082 u70 70),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z574 12),Z4194,(R Z7733 u40 40),(R u12 Z574 12)⟩,⟨(R u93 Z1496 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2279,Z5604,Z2279,Z2279⟩,⟨Z2952,Z6386,Z2952,Z2952⟩⟩,⟨⟨(R Z930 u84 84),Z4388,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,(R Z5325 u84 84),Z1749,Z1749⟩,⟨(R u109 Z2421 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3242 128),(R Z6620 u40 40),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3620,(R Z6964 u70 70),(R Z87 u70 70)⟩,⟨(R u24 Z1205 24),(R (R Z4683 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1947 u40 40),Z5424,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2612 113),(R Z5956 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3848,Z7490,(R u65 Z440 65)⟩,⟨Z1401,Z5144,Z1401,Z1401⟩,⟨Z2182,Z5527,Z2182,Z2182⟩,⟨Z2797,Z6136,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4243 u60 60) u124 124),(R Z7797 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z5243,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2317 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2997,Z6436,Z2997,Z2997⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4458 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1791,(R (R Z5344 u84 84) u103 103),Z1791,Z1791⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5785,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3314 128),Z6696,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z7066,(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R (R Z4724 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1990,(R (R Z5451 u60 60) u124 124),Z1990,Z1990⟩,⟨(R Z2675 u124 124),Z5996,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z502,Z3881,(R Z7543 u40 40),Z502⟩,⟨Z1424,Z5176,Z1424,Z1424⟩,⟨Z2210,Z5553,Z2210,Z2210⟩,⟨(R Z2834 u103 103),(R Z6204 u40 40),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4296 u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1568 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),Z5678,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3045,(R Z6538 u40 40),Z3045,Z3045⟩⟩,⟨⟨Z1004,(R Z4523 u103 103),Z1004,Z1004⟩,⟨Z1828,(R Z5364 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2510 113),Z5812,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3341,Z6766,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z6832,(R u65 Z23 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z4579 u60 60) u124 124),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1859,(R (R Z5391 u84 84) u103 103),Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3760,Z7177,(R Z244 u70 70)⟩,⟨Z1344,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1344,Z1344⟩,⟨(R u45 Z2096 45),(R Z5482 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2751,(R Z6050 u70 70),Z2751,Z2751⟩⟩,⟨⟨Z556,Z4171,(R Z7697 u40 40),Z556⟩,⟨(R u93 Z1484 93),(R Z5203 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,(R (R Z5578 u60 60) u124 124),Z2242,Z2242⟩,⟨(R Z2889 u88 88),Z6360,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4340 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5312,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2385 45),Z5718,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,Z6584,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,Z6867,(R u1 Z40 1)⟩,⟨Z1190,(R Z4643 u103 103),Z1190,Z1190⟩,⟨Z1894,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1894,Z1894⟩,⟨(R u49 Z2578 49),(R (R Z5867 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3811,Z7351,(R Z347 u72 72)⟩,⟨Z1370,(R Z5119 u103 103),Z1370,Z1370⟩,⟨Z2158,(R (R Z5503 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2778,(R Z6090 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z581 12),Z4211,(R Z7742 u40 40),(R u12 Z581 12)⟩,⟨(R u29 Z1501 29),Z5225,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5614 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2970 u60 60),Z6406,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z936,(R (R Z4411 u60 60) u124 124),Z936,Z936⟩,⟨Z1753,(R Z5329 u84 84),Z1753,Z1753⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5750 u60 60) u124 124),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u128 Z3293 128),Z6640,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R (R Z7001 u40 40) u70 70),(R u1 Z101 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4703,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1953,Z5429,Z1953,Z1953⟩,⟨(R u113 Z2616 113),Z5968,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z3854,(R Z7514 u40 40),Z455⟩,⟨Z1407,(R (R Z5154 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2186,(R Z5534 u103 103),Z2186,Z2186⟩,⟨Z2804,Z6142,Z2804,Z2804⟩⟩,⟨⟨(R Z694 u16 16),Z4248,(R Z7803 u40 40),(R Z694 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5250 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),Z5649,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3012,(R Z6504 u40 40),Z3012,Z3012⟩⟩,⟨⟨Z992,Z4471,Z992,Z992⟩,⟨Z1811,(R Z5348 u84 84),Z1811,Z1811⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5789 u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3319,(R (R Z6723 u40 40) u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3697,Z7101,(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1293 93),Z4730,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2001 u40 40),Z5459,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6002,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z3885,Z7559,(R Z506 u76 76)⟩,⟨Z1440,Z5182,Z1440,Z1440⟩,⟨Z2219,(R Z5559 u103 103),Z2219,Z2219⟩,⟨(R Z2839 u103 103),Z6216,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z776,(R (R (R Z4302 u60 60) u84 84) u124 124),Z776,Z776⟩,⟨(R u93 Z1582 93),(R Z5288 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3049 u124 124),Z6544,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u24 Z1008 24),Z4532,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1838,(R Z5369 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2514 113),(R Z5819 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3395,Z6772,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,Z6839,(R u65 Z27 65)⟩,⟨(R Z1146 u70 70),(R Z4592 u103 103),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1863,(R (R Z5395 u84 84) u103 103),Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z5849,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3764,(R Z7240 u40 40),(R u8 Z263 8)⟩,⟨Z1348,Z5093,Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R Z5486 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2757,(R Z6066 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4179 u60 60) u124 124),(R Z7706 u40 40),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5207 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2251 12),(R (R Z5585 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2921 113),Z6368,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z894,Z4356,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5316 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2395 45),(R Z5727 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,(R Z6601 u40 40),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R Z6894 u70 70),(R u1 Z44 1)⟩,⟨(R Z1195 u88 88),Z4659,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5413 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3818,Z7364,(R (R Z351 u72 72) u103 103)⟩,⟨Z1383,Z5126,Z1383,Z1383⟩,⟨Z2170,Z5508,Z2170,Z2170⟩,⟨Z2782,Z6106,Z2782,Z2782⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4224 u103 103),Z7761,(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5230,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2302 45),Z5623,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2989,Z6416,Z2989,Z2989⟩⟩,⟨⟨Z960,Z4431,Z960,Z960⟩,⟨Z1760,(R Z5333 u84 84),Z1760,Z1760⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z5765 u60 60) u103 103) u124 124),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3300 128),Z6658,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R (R Z7012 u40 40) u70 70),(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z4710 u60 60) u124 124),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1967,Z5439,Z1967,Z1967⟩,⟨(R Z2649 u60 60),Z5980,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u12 Z470 12),Z3873,(R Z7523 u40 40),(R u12 Z470 12)⟩,⟨Z1411,Z5163,Z1411,Z1411⟩,⟨Z2196,(R (R Z5539 u60 60) u124 124),Z2196,Z2196⟩,⟨Z2808,Z6154,Z2808,Z2808⟩⟩,⟨⟨(R Z722 u70 70),(R Z4260 u84 84),Z7821,(R Z722 u70 70)⟩,⟨(R u29 Z1554 29),Z5263,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z5656,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3021 u60 60),Z6516,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4502 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1815,(R Z5353 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2497 49),(R Z5794 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3326,(R Z6740 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3718,Z7133,(R u8 Z160 8)⟩,⟨Z1321,Z5067,Z1321,Z1321⟩,⟨Z2068,Z5464,Z2068,Z2068⟩,⟨(R u113 Z2713 113),Z6012,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4130,Z7582,(R Z511 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5189,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2224,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2224,Z2224⟩,⟨(R u24 Z2847 24),Z6252,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4309 u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1592 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2358 109),Z5692,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6552,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1076 93),Z4537,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R Z5373 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2518 113),(R Z5824 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,(R Z6798 u40 40),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R Z6810 u40 40),(R u1 Z8 1)⟩,⟨Z1095,Z4547,Z1095,Z1095⟩,⟨Z1851,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1851,Z1851⟩,⟨(R u49 Z2523 49),(R Z5831 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3735,(R Z7146 u40 40),(R (R Z191 u76 76) u84 84)⟩,⟨Z1330,(R Z5078 u84 84),Z1330,Z1330⟩,⟨(R (R Z2079 u72 72) u103 103),Z5474,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2731,(R Z6030 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z519 12),Z4152,(R Z7608 u40 40),(R u12 Z519 12)⟩,⟨(R u29 Z1472 29),(R Z5194 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,Z5570,Z2235,Z2235⟩,⟨(R u128 Z2871 128),Z6272,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4322,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5302,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z5701,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6570 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,Z6849,(R u65 Z32 65)⟩,⟨(R u24 Z1154 24),(R (R Z4612 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1868,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2555 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3774,Z7311,(R u8 Z307 8)⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨Z2138,Z5493,Z2138,Z2138⟩,⟨Z2770,(R Z6076 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z568 12),Z4188,Z7716,(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),Z5216,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2269,(R Z5600 u103 103),Z2269,Z2269⟩,⟨(R u113 Z2939 113),Z6380,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z927,Z4368,Z927,Z927⟩,⟨Z1734,(R Z5321 u84 84),Z1734,Z1734⟩,⟨(R u109 Z2411 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3234 u64 64),(R Z6608 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R Z6946 u70 70),(R u65 Z69 65)⟩,⟨Z1200,Z4666,Z1200,Z1200⟩,⟨Z1943,Z5420,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z5926,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3842,Z7378,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1395,Z5139,Z1395,Z1395⟩,⟨Z2178,(R Z5524 u103 103),Z2178,Z2178⟩,⟨Z2787,Z6130,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4240,Z7776,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),Z5238,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),(R Z5631 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2994 u124 124),Z6430,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4451,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1770,(R Z5340 u84 84),Z1770,Z1770⟩,⟨(R u128 Z2473 128),(R (R Z5776 u60 60) u124 124),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6676,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,Z7059,(R u65 Z126 65)⟩,⟨(R u24 Z1223 24),Z4717,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z1975 u70 70),(R Z5446 u103 103),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2654 u60 60),Z5992,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z491,Z3878,(R Z7540 u40 40),Z491⟩,⟨(R u12 Z1416 12),(R Z5170 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2204,(R (R Z5548 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2822,Z6196,Z2822,Z2822⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4281 u84 84) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z5278,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z5675,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3042,Z6534,Z3042,Z3042⟩⟩,⟨⟨(R u24 Z1001 24),Z4511,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1822,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2507 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,Z6757,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,Z6829,(R u65 Z20 65)⟩,⟨Z1114,(R Z4560 u103 103),Z1114,Z1114⟩,⟨Z1856,(R Z5385 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2527 49),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7154,(R u65 Z232 65)⟩,⟨Z1341,(R Z5082 u84 84),Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z5479,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2748,(R Z6040 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z551,(R Z4160 u103 103),(R Z7689 u40 40),Z551⟩,⟨(R u29 Z1476 29),(R Z5199 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,Z5575,Z2239,Z2239⟩,⟨Z2878,Z6288,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4334,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5309,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2382,Z5707,Z2382,Z2382⟩,⟨(R Z3180 u64 64),Z6576,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R Z6858 u40 40),(R u1 Z37 1)⟩,⟨Z1167,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1167,Z1167⟩,⟨(R u45 Z1873 45),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,(R (R Z5861 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z320,Z3799,Z7344,Z320⟩,⟨Z1360,Z5113,Z1360,Z1360⟩,⟨Z2152,(R (R Z5500 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2775,(R Z6084 u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z575 12),Z4196,Z7734,(R u12 Z575 12)⟩,⟨(R u93 Z1497 93),Z5220,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2290 u76 76),(R (R Z5605 u60 60) u124 124),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2953,Z6388,Z2953,Z2953⟩⟩,⟨⟨(R Z931 u84 84),(R Z4392 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,(R Z5326 u84 84),Z1750,Z1750⟩,⟨(R u109 Z2424 109),Z5746,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3245 128),(R Z6624 u40 40),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z6965 u70 70),Z88⟩,⟨(R u24 Z1206 24),Z4692,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1948 u40 40),Z5425,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2613 113),Z5958,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3850,(R Z7493 u40 40),(R u65 Z441 65)⟩,⟨Z1402,(R (R Z5145 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2183,(R (R Z5529 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2801,(R Z6137 u40 40),Z2801,Z2801⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4244 u60 60) u124 124),(R Z7798 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),Z5646,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2998 u124 124),Z6440,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z988,(R (R Z4459 u60 60) u124 124),Z988,Z988⟩,⟨Z1799,(R Z5345 u84 84),Z1799,Z1799⟩,⟨(R u128 Z2478 128),(R (R Z5786 u60 60) u124 124),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R Z6718 u70 70),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R Z7087 u40 40),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z4726 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,Z5452,Z1996,Z1996⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z5998 u40 40),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z503,Z3882,(R Z7544 u40 40),Z503⟩,⟨(R u12 Z1425 12),Z5177,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2211,Z5554,Z2211,Z2211⟩,⟨(R Z2836 u103 103),Z6206,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4297 u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1569 29),Z5283,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2335 45),(R Z5681 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3046 u124 124),(R Z6540 u40 40),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z1005,(R Z4524 u103 103),Z1005,Z1005⟩,⟨Z1832,(R (R Z5365 u84 84) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2511 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3363,Z6768,Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z6833,(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R (R Z4580 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,(R (R Z5392 u84 84) u103 103),Z1860,Z1860⟩,⟨(R u49 Z2531 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3761,(R Z7180 u40 40),(R u8 Z249 8)⟩,⟨Z1345,(R Z5086 u84 84),Z1345,Z1345⟩,⟨Z2107,(R Z5483 u103 103),Z2107,Z2107⟩,⟨Z2754,(R Z6052 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z557,Z4175,Z7698,Z557⟩,⟨(R u93 Z1485 93),(R Z5204 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,(R (R Z5581 u60 60) u124 124),Z2243,Z2243⟩,⟨(R u49 Z2895 49),Z6362,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5313 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3195 128),Z6588,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z6876,(R u1 Z41 1)⟩,⟨Z1192,(R Z4644 u103 103),Z1192,Z1192⟩,⟨(R u109 Z1905 109),(R Z5410 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z5868,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3813,(R Z7354 u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨Z1380,Z5123,Z1380,Z1380⟩,⟨Z2159,Z5505,Z2159,Z2159⟩,⟨Z2779,(R Z6092 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z585 12),Z4212,(R Z7743 u40 40),(R u12 Z585 12)⟩,⟨(R u29 Z1502 29),Z5226,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z5620,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,Z6408,Z2978,Z2978⟩⟩,⟨⟨Z957,(R (R Z4412 u60 60) u124 124),Z957,Z957⟩,⟨Z1755,(R Z5330 u84 84),Z1755,Z1755⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5751 u60 60) u124 124),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u128 Z3294 128),Z6644,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R (R Z7009 u40 40) u70 70),(R u1 Z102 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4706,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1956,Z5430,Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z5974,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z3861,Z7515,Z459⟩,⟨Z1408,Z5160,Z1408,Z1408⟩,⟨Z2187,Z5535,Z2187,Z2187⟩,⟨Z2805,Z6148,Z2805,Z2805⟩⟩,⟨⟨(R Z695 u16 16),Z4252,(R Z7804 u40 40),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),Z5253,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3016,Z6508,Z3016,Z3016⟩⟩,⟨⟨Z993,Z4472,Z993,Z993⟩,⟨(R Z1812 u103 103),(R (R (R Z5349 u60 60) u84 84) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2490 49),(R Z5790 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,(R Z6724 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3708,(R Z7120 u40 40),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1299 93),Z4731,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2002 u40 40),(R (R Z5461 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6004,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z507 u76 76),Z3886,Z7578,(R Z507 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5184 u60 60) u124 124),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2220,(R Z5560 u103 103),Z2220,Z2220⟩,⟨Z2840,Z6220,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2339 45),(R Z5685 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3050 u124 124),Z6546,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z1009,Z4534,Z1009,Z1009⟩,⟨(R Z1840 u40 40),(R (R (R Z5370 u60 60) u84 84) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2515 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3399,Z6773,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z6840 u40 40),(R u65 Z28 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4595,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1864,(R (R Z5396 u84 84) u103 103),Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3765,Z7241,Z267⟩,⟨Z1349,(R (R Z5099 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R Z5487 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2763,(R Z6068 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4180 u60 60) u124 124),(R Z7708 u40 40),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z5208,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,Z5586,Z2253,Z2253⟩,⟨(R u113 Z2927 113),(R Z6370 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z906,(R (R Z4358 u60 60) u124 124),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5317 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2396 45),(R Z5728 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3211,(R Z6602 u40 40),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z6910 u70 70),(R u1 Z45 1)⟩,⟨(R Z1196 u88 88),Z4660,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1924,(R Z5414 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z5886,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3820,(R Z7370 u40 40),(R Z352 u103 103)⟩,⟨Z1388,Z5129,Z1388,Z1388⟩,⟨Z2171,Z5510,Z2171,Z2171⟩,⟨Z2783,Z6114,Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4227,(R Z7769 u40 40),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1506 29),Z5231,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2303 45),(R Z5627 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,(R Z6420 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z962,Z4435,Z962,Z962⟩,⟨Z1761,(R Z5334 u84 84),Z1761,Z1761⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5766 u103 103),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3304 128),Z6660,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7020 u70 70),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z4711 u60 60) u124 124),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1971,(R (R Z5440 u60 60) u124 124),Z1971,Z1971⟩,⟨(R Z2650 u60 60),Z5986,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z3874,(R Z7531 u40 40),(R u12 Z471 12)⟩,⟨Z1412,Z5164,Z1412,Z1412⟩,⟨Z2197,Z5540,Z2197,Z2197⟩,⟨Z2809,Z6156,Z2809,Z2809⟩⟩,⟨⟨Z724,(R Z4270 u84 84),Z7825,Z724⟩,⟨(R u29 Z1555 29),Z5264,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z5658,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3023 u60 60),Z6520,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z997,(R (R Z4503 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1817 u103 103),(R Z5354 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2500 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3327,Z6741,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3719,(R Z7137 u40 40),(R u12 Z161 12)⟩,⟨Z1322,(R (R Z5070 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2070,(R Z5465 u103 103),Z2070,Z2070⟩,⟨(R u113 Z2714 113),Z6014,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z4132,Z7585,Z512⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5190 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2225,(R Z5564 u103 103),Z2225,Z2225⟩,⟨(R u24 Z2853 24),Z6256,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4312 u84 84),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z5297,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2359 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6554,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u93 Z1077 93),Z4538,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R (R Z5374 u84 84) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2519 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,Z6799,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3460,Z6811,(R u1 Z11 1)⟩,⟨(R u24 Z1107 24),Z4551,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1853,(R Z5380 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2524 49),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3737,(R Z7148 u40 40),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1331,(R Z5079 u84 84),Z1331,Z1331⟩,⟨(R (R Z2080 u72 72) u103 103),Z5476,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2734,(R Z6034 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z522 12),Z4155,Z7612,(R u12 Z522 12)⟩,⟨(R u29 Z1473 29),(R Z5196 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,Z5571,Z2236,Z2236⟩,⟨Z2872,Z6276,Z2872,Z2872⟩⟩,⟨⟨Z830,Z4326,Z830,Z830⟩,⟨(R u80 Z1638 80),(R (R Z5304 u60 60) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2364 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3158,(R Z6572 u40 40),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z6850,(R u65 Z34 65)⟩,⟨(R u24 Z1155 24),Z4616,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1869,(R Z5401 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z5858,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3793,(R Z7312 u40 40),(R u8 Z308 8)⟩,⟨Z1357,Z5110,Z1357,Z1357⟩,⟨Z2144,Z5495,Z2144,Z2144⟩,⟨Z2772,(R Z6078 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z569 12),(R Z4191 u84 84),Z7720,(R u12 Z569 12)⟩,⟨(R u93 Z1494 93),Z5217,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2270,Z5601,Z2270,Z2270⟩,⟨Z2942,Z6382,Z2942,Z2942⟩⟩,⟨⟨Z928,Z4376,Z928,Z928⟩,⟨Z1735,(R Z5322 u84 84),Z1735,Z1735⟩,⟨(R u109 Z2412 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3235 u64 64),(R Z6612 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R (R Z6951 u40 40) u70 70),(R u65 Z70 65)⟩,⟨(R u24 Z1203 24),Z4668,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1945 u40 40),Z5422,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2604 113),Z5942,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3843,Z7386,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1396,(R Z5140 u103 103),Z1396,Z1396⟩,⟨Z2179,Z5525,Z2179,Z2179⟩,⟨Z2795,Z6132,Z2795,Z2795⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4241 u60 60) u124 124),Z7785,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5239 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2995 u124 124),Z6432,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4452,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1788,(R Z5341 u84 84),Z1788,Z1788⟩,⟨(R u80 Z2474 80),(R (R Z5780 u60 60) u124 124),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z6680,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R Z7060 u40 40),(R u65 Z127 65)⟩,⟨Z1254,(R (R Z4722 u60 60) u124 124),Z1254,Z1254⟩,⟨(R Z1976 u70 70),Z5449,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2660,Z5993,Z2660,Z2660⟩⟩,⟨⟨Z492,Z3879,(R Z7541 u40 40),Z492⟩,⟨(R u12 Z1419 12),(R Z5171 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2206,Z5549,Z2206,Z2206⟩,⟨Z2828,Z6198,Z2828,Z2828⟩⟩,⟨⟨(R Z748 u16 16),(R Z4288 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),Z5280,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2332 45),Z5676,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3043,Z6536,Z3043,Z3043⟩⟩,⟨⟨(R u24 Z1002 24),Z4519,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1826,(R Z5361 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2508 113),Z5810,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,Z6761,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z6830,(R u65 Z21 65)⟩,⟨Z1128,Z4576,Z1128,Z1128⟩,⟨Z1857,(R Z5386 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2528 49),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7156,(R u65 Z233 65)⟩,⟨Z1342,(R Z5083 u84 84),Z1342,Z1342⟩,⟨(R u45 Z2089 45),Z5480,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2749,(R Z6046 u70 70),Z2749,Z2749⟩⟩,⟨⟨Z554,Z4162,Z7690,Z554⟩,⟨(R u29 Z1478 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2240,Z5576,Z2240,Z2240⟩,⟨(R u128 Z2880 128),Z6350,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4336,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5310 u60 60) u124 124),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2383 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),Z6580,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R Z6859 u40 40),(R u1 Z38 1)⟩,⟨Z1186,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1186,Z1186⟩,⟨(R u45 Z1880 45),(R Z5407 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2576 49),(R (R Z5863 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z3800,(R Z7345 u40 40),Z340⟩,⟨Z1368,Z5114,Z1368,Z1368⟩,⟨Z2156,Z5501,Z2156,Z2156⟩,⟨Z2776,(R Z6086 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z579 12),Z4200,Z7735,(R u12 Z579 12)⟩,⟨(R u93 Z1498 93),Z5221,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5606,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2965,Z6392,Z2965,Z2965⟩⟩,⟨⟨(R Z932 u84 84),Z4400,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,(R Z5327 u84 84),Z1751,Z1751⟩,⟨(R Z2433 u103 103),(R (R Z5747 u60 60) u124 124),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3263,Z6632,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R (R Z6984 u40 40) u70 70),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z4699 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R Z1950 u40 40),Z5426,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2614 113),Z5960,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3852,Z7494,(R u65 Z446 65)⟩,⟨Z1404,Z5146,Z1404,Z1404⟩,⟨Z2184,Z5531,Z2184,Z2184⟩,⟨Z2802,(R Z6138 u40 40),Z2802,Z2802⟩⟩,⟨⟨Z671,Z4246,(R Z7799 u40 40),Z671⟩,⟨(R u93 Z1531 93),Z5245,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,Z6496,Z2999,Z2999⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4460 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1800,(R Z5346 u84 84),Z1800,Z1800⟩,⟨(R u80 Z2479 80),(R (R Z5787 u60 60) u124 124),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 (R Z3316 u124 124) 128),(R Z6720 u70 70),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R Z7099 u40 40),Z139⟩,⟨(R u93 Z1287 93),(R (R Z4727 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1998 u40 40),Z5453,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2677 u84 84),(R Z6000 u40 40),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z504,Z3883,Z7546,Z504⟩,⟨(R u12 Z1427 12),Z5179,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2212,(R (R Z5556 u60 60) u124 124),Z2212,Z2212⟩,⟨(R Z2837 u103 103),Z6208,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4300 u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1580 93),(R Z5286 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),(R Z5682 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3047 u124 124),Z6541,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u24 Z1006 24),Z4527,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1833,(R Z5366 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2512 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3370,Z6770,Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z6836,(R u65 Z25 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4584,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1861,(R (R Z5393 u84 84) u103 103),Z1861,Z1861⟩,⟨(R u49 Z2532 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3762,Z7181,(R u8 Z261 8)⟩,⟨Z1346,(R Z5087 u84 84),Z1346,Z1346⟩,⟨(R u109 Z2110 109),(R Z5484 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2755,(R Z6058 u70 70),Z2755,Z2755⟩⟩,⟨⟨Z558,Z4176,Z7703,Z558⟩,⟨(R u93 Z1486 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2246 12),Z5583,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u49 Z2901 49),Z6364,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4344,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5314 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2393 45),Z5723,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3198 128),Z6592,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z6890 u70 70),(R u1 Z42 1)⟩,⟨Z1193,(R Z4647 u103 103),Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R Z5411 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3816,(R Z7362 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨Z1381,(R (R Z5124 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2161,(R (R Z5506 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2780,(R Z6096 u70 70),Z2780,Z2780⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4220,(R Z7746 u40 40),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1503 29),(R Z5227 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z5621,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,Z6410,Z2979,Z2979⟩⟩,⟨⟨Z958,Z4416,Z958,Z958⟩,⟨Z1756,(R Z5331 u84 84),Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5762 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3298 128),Z6648,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R (R Z7010 u40 40) u70 70),(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4707,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1962,Z5436,Z1962,Z1962⟩,⟨Z2626,Z5976,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z460 12),Z3866,Z7516,(R u12 Z460 12)⟩,⟨Z1409,Z5161,Z1409,Z1409⟩,⟨Z2188,Z5537,Z2188,Z2188⟩,⟨Z2806,Z6150,Z2806,Z2806⟩⟩,⟨⟨(R u80 Z709 80),(R Z4254 u84 84),(R Z7808 u40 40),(R u80 Z709 80)⟩,⟨(R u93 Z1535 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3017,Z6510,Z3017,Z3017⟩⟩,⟨⟨(R u24 Z994 24),Z4477,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1813 u103 103),(R Z5350 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2493 49),(R Z5791 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3321,Z6735,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3710,Z7121,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1304,Z4732,Z1304,Z1304⟩,⟨Z2003,Z5462,Z2003,Z2003⟩,⟨(R u49 Z2682 49),Z6006,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z3963 u60 60) u124 124),(R Z7580 u40 40),(R Z508 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5185,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2222,(R Z5561 u103 103),Z2222,Z2222⟩,⟨Z2841,Z6224,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1590 93),(R Z5290 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),(R Z5686 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3051,Z6548,Z3051,Z3051⟩⟩,⟨⟨Z1042,Z4535,Z1042,Z1042⟩,⟨(R Z1844 u40 40),(R Z5371 u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2516 113),(R Z5821 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,Z6793,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3500,Z6841,(R u65 Z29 65)⟩,⟨Z1148,Z4596,Z1148,Z1148⟩,⟨Z1865,(R Z5397 u84 84),Z1865,Z1865⟩,⟨(R u113 Z2552 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z272,Z3767,(R Z7249 u40 40),Z272⟩,⟨Z1353,Z5101,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5490,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2764,(R (R Z6070 u40 40) u70 70),Z2764,Z2764⟩⟩,⟨⟨(R Z562 u76 76),Z4183,(R Z7709 u40 40),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z5210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2255 12),(R (R Z5595 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2928 113),(R Z6372 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z907,(R (R Z4359 u60 60) u124 124),Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5318 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2397 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3228,(R Z6603 u40 40),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z6921 u70 70),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),(R (R Z4662 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1930,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1930,Z1930⟩,⟨(R u49 Z2590 49),Z5902,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3821,(R Z7371 u40 40),(R u8 Z354 8)⟩,⟨Z1390,Z5131,Z1390,Z1390⟩,⟨Z2175,Z5516,Z2175,Z2175⟩,⟨Z2784,Z6116,Z2784,Z2784⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4234,(R Z7770 u40 40),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),(R Z5628 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2991,Z6424,Z2991,Z2991⟩⟩,⟨⟨Z979,(R Z4437 u103 103),Z979,Z979⟩,⟨Z1762,(R Z5335 u84 84),Z1762,Z1762⟩,⟨(R u128 Z2469 128),(R Z5767 u103 103),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3305 128),Z6664,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R Z7029 u70 70),(R u65 Z117 65)⟩,⟨(R u24 Z1219 24),(R (R Z4712 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z1972 u70 70),Z5441,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2651,Z5988,Z2651,Z2651⟩⟩,⟨⟨(R u12 Z472 12),Z3875,Z7532,(R u12 Z472 12)⟩,⟨Z1413,(R Z5166 u103 103),Z1413,Z1413⟩,⟨Z2198,Z5541,Z2198,Z2198⟩,⟨Z2810,Z6180,Z2810,Z2810⟩⟩,⟨⟨Z741,(R Z4273 u84 84),Z7835,Z741⟩,⟨(R u29 Z1556 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2328 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3037,Z6524,Z3037,Z3037⟩⟩,⟨⟨Z998,(R (R Z4504 u60 60) u124 124),Z998,Z998⟩,⟨Z1818,(R (R Z5355 u84 84) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2502 49),Z5800,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3328,Z6748,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3722,Z7138,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1323,(R Z5073 u84 84),Z1323,Z1323⟩,⟨Z2073,Z5466,Z2073,Z2073⟩,⟨(R u113 Z2719 113),Z6016,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4138,(R Z7597 u40 40),(R u12 Z513 12)⟩,⟨(R u29 Z1468 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,(R Z5565 u103 103),Z2229,Z2229⟩,⟨Z2867,Z6260,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4314,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),Z5299,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2360 109),Z5697,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6556,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4542 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R Z5375 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2520 113),(R Z5826 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3454,Z6800,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34042 ok34042)
