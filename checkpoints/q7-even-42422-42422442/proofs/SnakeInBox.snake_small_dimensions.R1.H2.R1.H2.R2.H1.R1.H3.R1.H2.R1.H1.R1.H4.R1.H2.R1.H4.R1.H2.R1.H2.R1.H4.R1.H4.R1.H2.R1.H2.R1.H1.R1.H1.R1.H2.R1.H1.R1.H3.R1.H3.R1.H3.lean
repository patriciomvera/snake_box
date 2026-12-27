import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s26530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12215148598) (lf 57349) (lf 57349)) (node (lf 11068532865973856059428) (lf 8265105209906579554348) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5302231057) (lf 1130531059885998102) (lf 5302231057) (lf 5302231057)) (node (lf 7584211049) (lf 127554355527716) (lf 7584211049) (lf 7584211049))) (node (node (lf 109960357789828) (lf 8264916043329066860560) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 138550143057966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 8781316786604770230280) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719085) (lf 134154915053656) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659219) (lf 7527055295275178770462) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 963875879145553984) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668568) (lf 78074720927756) (lf 140752589668568) (lf 140752589668568)) (lf 3522847)) (node (node (lf 105014031999119) (lf 1135012667535654952) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023060679) (lf 1008922871206674510) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 6789140490831622602772) (lf 132506789404873) (lf 132506789404873)) (lf 3187075))) (node (node (node (lf 1597587) (lf 1135017070347386952) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 98967723868206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396716473472877428808) (lf 16845946950) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 16577896691) (lf 9002983975657512042532) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787531) (lf 7084369458605781860368) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015777091751) (lf 1008905279020580916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 6789140484234552836104) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106334) (lf 1044936275599589432) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3691241495) (lf 7527136360068471586846) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 7305586271203111387150) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 319523) (lf 1008923970718318632) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 17046683726) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930637) (lf 90170020102166) (lf 68727060930637) (lf 68727060930637)) (lf 734173610343907344))) (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 105564793733166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1130522267014070342) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 8560262118987189125158) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 43433863553039) (lf 7822338300747308433424) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 864791189248278582) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 135249057988616) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002353) (lf 972886377069330500) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 963870386419851398) (lf 9371864810638310735902) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292319) (lf 13422411848) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 8781397854696597929998) (lf 16443580645) (lf 16443580645)) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 7527082324569524437036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 138553498501216) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 129752439291926) (lf 139104127590605) (lf 139104127590605)) (lf 878301993499017246))) (node (node (node (lf 13355835527) (lf 7084261372214724771856) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 963865983540903982) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415315) (lf 1153059509825962102) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050111280234678) (lf 14496235588) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 783713206178758790) (lf 131951059927056) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516147) (lf 117659958689846) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 7969885227341442498568) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 9445840970003470270552) (lf 3350935) (lf 3350935))) (node (node (lf 5973155861) (lf 138549069316126) (lf 5973155861) (lf 5973155861)) (node (lf 140750441906360) (lf 8265096220299510841420) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577798375) (lf 8560181040999756775438) (lf 16577798375) (lf 16577798375)) (lf 3514795)) (node (node (lf 57728185999399) (lf 7896107278036934131756) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871693) (lf 1130533258238197772) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735787) (lf 9076689879462610255894) (lf 140203907735787) (lf 140203907735787)) (lf 878307491996762156)))) (node (node (node (node (lf 1138821) (lf 918841539252813888) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856010252) (lf 9298167914032467279916) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7584096335) (lf 16845668388) (lf 7584096335) (lf 7584096335)) (node (lf 8657969257) (lf 135250937036836) (lf 8657969257) (lf 8657969257))) (node (node (lf 9597722763) (lf 783705505234534416) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 6789077433839769534472) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345131196) (lf 130857453863016) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161207443) (lf 95668115193886) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 1135012667535769664) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 127552744914956) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 122058542669974) (lf 963880277192015912) (lf 122058542669974) (lf 122058542669974)) (node (lf 1035945575462789314) (lf 1008923970718318670) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108541542600) (lf 9932668948) (lf 128108541542600) (lf 128108541542600)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 13691543628) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 7527091332868290822190) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396716473472743178256) (lf 16846274670) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 9224480056519836713138) (lf 101166210285606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743109) (lf 8855256889685120040976) (lf 95117487743109) (lf 95117487743109)) (node (lf 135802102669479) (lf 8265096207105371308084) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 91268592222216) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 8560181064089500958776) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 84023517546408279781031942) (lf 105563719991326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523358271) (lf 138551351017536) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 6125057700878335901710) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 1466531) (lf 1144037459110920232) (lf 1466531) (lf 1466531)) (node (lf 5973286981) (lf 9371954912317672259668) (lf 5973286981) (lf 5973286981)) (node (lf 139104396091627) (lf 8560027923010472411158) (lf 139104396091627) (lf 139104396091627)) (lf 864780748316999696))) (node (node (node (lf 1543626759) (lf 15033983072) (lf 1543626759) (lf 1543626759)) (node (lf 3691421747) (lf 7822320302841473335342) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 1153059506604736582) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 9076843010646034153510) (lf 2023543) (lf 2023543))) (node (node (lf 87420906365067) (lf 9298077826646756917264) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953542185) (lf 900819986267308086) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353237) (lf 7969822176946659196936) (lf 16980353237) (lf 16980353237)) (node (lf 141304358904001) (lf 1044953867785797700) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 5972877333) (lf 10603839518) (lf 5972877333) (lf 5972877333)) (node (lf 17114325151) (lf 123158724870216) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 127552879132686) (lf 16443547813) (lf 16443547813)) (lf 3293511)) (node (node (lf 100617059360903) (lf 98967589650476) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556839325832) (lf 139654083887216) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298240007368016167116) (lf 140747555733526) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 89620801503262))) (node (node (node (lf 7305658333200028598407) (lf 8855148803294062952464) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593222676) (lf 1135002771931119662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 6124958618387998687240) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 16375513156) (lf 1024123) (lf 1024123))) (node (node (lf 1140973577) (lf 819741997224230942) (lf 1140973577) (lf 1140973577)) (node (lf 1564861) (lf 138550679928886) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9445624753240890982408) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 9445840982098098176110) (lf 3293449) (lf 3293449))) (node (node (lf 5973155849) (lf 1080958476085461032) (lf 5973155849) (lf 5973155849)) (node (lf 1630403) (lf 117661435084876) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 9076770939857856561166) (lf 16040911047) (lf 16040911047)) (lf 3211625)) (node (node (lf 57727112224777) (lf 9371846803936382615596) (lf 57727112224777) (lf 57727112224777)) (node (lf 129756131049612) (lf 1130534357884059662) (lf 129756131049612) (lf 129756131049612)) (node (lf 140203907735727) (lf 8781713111068560949270) (lf 140203907735727) (lf 140203907735727)) (lf 1080971124496269356)))) (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 138550008840236) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583932489) (lf 16845684774) (lf 7583932489) (lf 7583932489)) (node (lf 141303419347177) (lf 9002839860469435924516) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624270987) (lf 9297942718657935556624) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508503) (lf 900818886755680308) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008925627905638600) (lf 8559964864919107715080) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2089087) (lf 134156257230956) (lf 2089087) (lf 2089087))) (node (node (lf 5704687637) (lf 7527082316872943042590) (lf 5704687637) (lf 5704687637)) (node (lf 1581245) (lf 9371900858127027437632) (lf 1581245) (lf 1581245)) (node (lf 1876131) (lf 9002839847275296391180) (lf 1876131) (lf 1876131)) (lf 3457325)) (node (node (lf 532511) (lf 1008918473160097832) (lf 532511) (lf 532511)) (node (lf 1035945575395639430) (lf 1144031961552699470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 140747421515796) (lf 15906726091) (lf 15906726091)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 131954482479182) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 1130522266074546232) (lf 14295916691) (lf 14295916691)) (node (lf 13724904574675183108148) (lf 127554489745446) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 112711552868493) (lf 7822284257551779889168) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010591510958326464662) (lf 123157382692916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395)) (node (lf 70927023841345) (lf 8781623057767711047736) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 100615985488007) (lf 9298059819944828796958) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 7822338331533634011208) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 7969732108252646506510) (lf 7047258149) (lf 7047258149)) (lf 3522881)) (node (node (lf 88255274414891845003001860) (lf 17046683688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 123159664394326) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 91269531746326) (lf 139104127639725) (lf 139104127639725)) (lf 1080971122617221136))) (node (node (node (lf 4764917767) (lf 1135039058432458864) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 9371846805035894243374) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1130533264412213352) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 118759604551736) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 96217938927759) (lf 1134986279256702992) (lf 96217938927759) (lf 96217938927759)) (node (lf 106115288719541) (lf 8265060179407863906358) (lf 106115288719541) (lf 106115288719541)) (node (lf 2072797) (lf 9445561702846107680776) (lf 2072797) (lf 2072797)) (node (lf 141304224555201) (lf 1062977062656868420) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3825393673) (lf 8855401012569777553438) (lf 3825393673) (lf 3825393673)) (node (lf 11806492703664705601592) (lf 139651399532616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 135249460641806) (lf 7986815079) (lf 7986815079)) (lf 3244369)) (node (node (lf 1035927981531652258) (lf 7527136367765052981292) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772262603) (lf 137997836648456) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 9002839852772854530070) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 10940039198))) (node (node (node (lf 4899086345) (lf 819734300642836496) (lf 4899086345) (lf 4899086345)) (node (lf 103916265447589) (lf 8855401021365870575662) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 9076437670186895654920) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 127556637229126) (lf 2056435) (lf 2056435))) (node (node (lf 139277) (lf 1008893184392364062) (lf 139277) (lf 139277)) (node (lf 1564851) (lf 918839882334961728) (lf 1564851) (lf 1564851)) (node (lf 794713) (lf 9445705818034183798792) (lf 794713) (lf 794713)) (lf 3277079)) (node (node (lf 12617678988) (lf 1008905279020367912) (lf 12617678988) (lf 12617678988)) (node (lf 97926681115943860034904130) (lf 9298167931624653324364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 82473304375316) (lf 15503777959) (lf 15503777959)) (lf 3285391)) (node (node (lf 11745468587) (lf 8855355984270085161004) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 1130504671472320532) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017710) (lf 91270471270436) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 95668451000366)))) (node (node (node (node (lf 1204363) (lf 1144021520621748288) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 7379508373079091216430) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583932433) (lf 1130537658029604902) (lf 7583932433) (lf 7583932433)) (node (lf 140753663541484) (lf 8781541981979301953572) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 42334217707533) (lf 810727102998806544) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 8855355988668131672116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866671304) (lf 9076473698983914684424) (lf 123159866671304) (lf 123159866671304)) (node (lf 141304358953199) (lf 140753461313646) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14295408773) (lf 819741998834958366) (lf 14295408773) (lf 14295408773)) (node (lf 16980091061) (lf 9371909865326282195008) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 9445795892225754628108) (lf 1892515) (lf 1892515)) (lf 3375413)) (node (node (lf 532497) (lf 639016) (lf 532497) (lf 532497)) (node (lf 57729259987013) (lf 1144037459110920270) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 9002983966861419020308) (lf 15772246187) (lf 15772246187)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 139651063988302) (lf 11074084997) (lf 11074084997)) (node (lf 131404458746023) (lf 7822284274044454305838) (lf 131404458746023) (lf 131404458746023)) (node (lf 8929188018558074372242) (lf 138004279394372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 135251071254566) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7527046280383705464964) (lf 9371810759746200797200) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 9298239976024551850036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 127552476479496) (lf 8389402717) (lf 8389402717)) (node (lf 70926889525345) (lf 9445777902016500924472) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 819742003734659206) (lf 8265060166213724373022) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 9371864833728054919240) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 9002749776382260445198) (lf 7852564549) (lf 7852564549)) (lf 3227973)) (node (node (lf 810742502000967812) (lf 7895990184446622285868) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047028745) (lf 139652339056726) (lf 7047028745) (lf 7047028745)) (node (lf 132507057823917) (lf 10066886678) (lf 132507057823917) (lf 132507057823917)) (lf 1144021517400522768))) (node (node (node (lf 11208302727) (lf 17046986878) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 8855355985369596788782) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1130537662727225452) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 134152767569976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 711647915559436422) (lf 117657408552976) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12886417590) (lf 1008906378532208694) (lf 12886417590) (lf 12886417590)) (node (lf 8523604055) (lf 1062924286098440200) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124213952) (lf 9076770970644182138950) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 466965) (lf 9298167906335885885470) (lf 466965) (lf 466965)) (node (lf 1153027620231151800) (lf 13690847308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 8781478919489890746382) (lf 7449927719) (lf 7449927719)) (lf 3391835)) (node (node (lf 31338833174565) (lf 105564659515436) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 1130537656016338952) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 1062931982679834646) (lf 69826572574767) (lf 69826572574767)) (lf 1144021518340046878))) (node (node (node (lf 110510650499205) (lf 1080943082922639376) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702591025317) (lf 123156980039726) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 6789068426640514777096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792889672658419772) (lf 135253218738246) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 79724123619464) (lf 8264916051025648255006) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056371) (lf 112163071557696) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 9445777875628221857800) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408159)) (node (node (lf 120958896734348) (lf 1008906378532012072) (lf 120958896734348) (lf 120958896734348)) (node (lf 47834058006599) (lf 9372026965513663807564) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 8707538824106122330132) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3252619)) (node (node (lf 15772016811) (lf 1008900880974069804) (lf 15772016811) (lf 15772016811)) (node (lf 61028197523471) (lf 16845553686) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 101166076067876) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13087653934))))) (node (node (node (node (node (lf 90117) (lf 13087719478) (lf 90117) (lf 90117)) (node (lf 11068532857727317475340) (lf 117659287601196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510207049) (lf 1130537656955863062) (lf 6510207049) (lf 6510207049)) (node (lf 8657969263) (lf 129753378816036) (lf 8657969263) (lf 8657969263))) (node (node (lf 109960827576454) (lf 8855211853688846254096) (lf 109960827576454) (lf 109960827576454)) (node (lf 9002857885867424759956) (lf 139649654702126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 9445399573259522048008) (lf 5973401685) (lf 5973401685)) (node (lf 141304224653533) (lf 135254426697816) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013707411) (lf 783713201815928862) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 1008911876090347584) (lf 4362575917) (lf 4362575917)) (node (lf 140752589652184) (lf 90169349013516) (lf 140752589652184) (lf 140752589652184)) (lf 3195173)) (node (node (lf 122606218043535) (lf 1144019866924613672) (lf 122606218043535) (lf 122606218043535)) (node (lf 118210990497927) (lf 1080980466318344270) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 7969732111551181389844) (lf 132506789388489) (lf 132506789388489)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 112163272900684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9371756733043346669614) (lf 1433647) (lf 1433647)) (node (lf 12396644405983100600336) (lf 16846094424) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16577880275) (lf 9445705833427346587684) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988683) (lf 7527091316375616405520) (lf 11610988683) (lf 11610988683)) (node (lf 105015777091735) (lf 1080962874132250676) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810635) (lf 7969732104954111623176) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106302) (lf 1098979471933341752) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5838725143) (lf 864777995108745246) (lf 5838725143) (lf 5838725143)) (node (lf 4362592311) (lf 131954281152576) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 7969669057857863204878) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 1351843) (lf 14362001448) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 117661971955796) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930605) (lf 6789140491931134230550) (lf 68727060930605) (lf 68727060930605)) (lf 878288798419763216))) (node (node (node (lf 1006706695) (lf 1080987066810892384) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 9371810776238875213870) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632852) (lf 1130533262130511942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 9002983976757023670310) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 43433863667727) (lf 8265060158517142978576) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737953558569) (lf 8265006136212335362102) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 140746616209416) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002337) (lf 1044943972181000260) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 188437) (lf 963857187447881758) (lf 188437) (lf 188437)) (node (lf 17114325175) (lf 1144024264971239496) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 101164599672846) (lf 15638241445) (lf 15638241445)) (lf 3211591)) (node (node (lf 30239724216359) (lf 7896017206044386557996) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906121) (lf 139653010145376) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 130851950936086) (lf 139104127590573) (lf 139104127590573)) (lf 864780749256523806))) (node (node (node (lf 11208417415) (lf 7526983229984559317008) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 1008901980485697582) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 76974940848136) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 15570108484) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1187857) (lf 9298239956233342550032) (lf 1187857) (lf 1187857)) (node (lf 516139) (lf 123157516910646) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 8560181037701221892104) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 9076870068527682142312) (lf 3449251) (lf 3449251))) (node (node (lf 466953) (lf 139648580960286) (lf 466953) (lf 466953)) (node (lf 1597507) (lf 8855392030659290234956) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 9076689875064563744782) (lf 15638257863) (lf 15638257863)) (lf 3195235)) (node (node (lf 57727112241161) (lf 8855337969871575646252) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629901) (lf 16845488142) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192090799) (lf 8781623039076013375510) (lf 132507192090799) (lf 132507192090799)) (lf 900827139401121836)))) (node (node (node (node (lf 1204357) (lf 107215269249088) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 9371954890327439704108) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510206993) (lf 1130504672546062372) (lf 6510206993) (lf 6510206993)) (node (lf 132507192107241) (lf 140748495257636) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 8264925050528321617936) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 7527136372163099492404) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 675614715459846152) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513900345000124) (lf 134155988795496) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161436819) (lf 9297942726354516951070) (lf 14161436819) (lf 14161436819)) (node (lf 8389107757) (lf 1144019866924728384) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 122058542669966) (lf 13422362664) (lf 122058542669966) (lf 122058542669966)) (node (lf 963880284776317062) (lf 1080981565829988430) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131957033582792) (lf 118757188632596) (lf 131957033582792) (lf 131957033582792)) (lf 3441021))) (node (node (node (lf 2483134469) (lf 13691805772) (lf 2483134469) (lf 2483134469)) (node (lf 11142328842320922066958) (lf 819750794927980590) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5839167571) (lf 16846323828) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 11140628518) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787525) (lf 100065222246416) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669463) (lf 116560312827956) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 6789149491433807593480) (lf 2056415) (lf 2056415)) (node (lf 2105473) (lf 8781541992974418231352) (lf 2105473) (lf 2105473))) (node (node (lf 100615985488019) (lf 9298023791147809767454) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 139650862661696) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 90169483231246) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 1351717) (lf 16107044904) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 131955623329876) (lf 7047028805) (lf 7047028805)) (node (lf 132507057873101) (lf 8707601875600417259542) (lf 132507057873101) (lf 132507057873101)) (lf 878307490117713936))) (node (node (node (lf 2617368583) (lf 1144037461594194016) (lf 2617368583) (lf 2617368583)) (node (lf 12282405043) (lf 8855337970971087274030) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269854716114) (lf 1130531064315183192) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826975031351) (lf 9445777892120896274470) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96216999387275) (lf 1008885487811280912) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362543157) (lf 109963377180726) (lf 4362543157) (lf 4362543157)) (node (lf 1810645) (lf 8560117987306438590472) (lf 1810645) (lf 1810645)) (node (lf 141304358772929) (lf 1098997064119550020) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 188425) (lf 1134993975838097438) (lf 188425) (lf 188425)) (node (lf 9371810785588483047582) (lf 131954818023496) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1099008067021611172) (lf 129751902421006) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3342663)) (node (node (lf 127005875364007) (lf 9297969755648862617644) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296258696) (lf 9372081028500401651824) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007368016167084) (lf 7305739397988488773654) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 107212987547678))) (node (node (node (lf 1122313) (lf 86871082516496) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 1144009971320078382) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 78074452492296) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 16509747268) (lf 1040507) (lf 1040507))) (node (node (lf 139279) (lf 900806791724859422) (lf 139279) (lf 139279)) (node (lf 1548467) (lf 900825483825446976) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 8560262102494514708488) (lf 14967038111) (lf 14967038111)) (lf 3326217)) (node (node (lf 10330573028832359645192) (lf 1135001672419213352) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1663171) (lf 9298122895628379537484) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 9445777878926756741134) (lf 16040911015) (lf 16040911015)) (lf 3228009)) (node (node (lf 57728185999369) (lf 918828887218683948) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472097464460) (lf 1130493676355878932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773485231) (lf 9076870023447705403414) (lf 140203773485231) (lf 140203773485231)) (lf 11544059948)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 139649520484396) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167980561) (lf 137999849914406) (lf 5167980561) (lf 5167980561)) (node (lf 1153054011731837160) (lf 9076626836764408348708) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624500363) (lf 9371729694952907980816) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 109963242962996) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687700) (lf 8707538817509052563464) (lf 123159866687700) (lf 123159866687700)) (node (lf 115457138711704186634616894) (lf 135255768875116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12147925139) (lf 8264952079822667284510) (lf 12147925139) (lf 12147925139)) (node (lf 16980123837) (lf 8265105220901695832128) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 9445561705045130936332) (lf 1925351) (lf 1925351)) (lf 3359023)) (node (node (lf 794655) (lf 13690830888) (lf 794655) (lf 794655)) (node (lf 1646665) (lf 1080987063388209230) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 7969822183543728963604) (lf 15906726059) (lf 15906726059)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 1335374) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 9371765740242601426990) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 1130537659237564472) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 129753513033766) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11610988677) (lf 8265006115321614434320) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 9298167918430513791028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967398977738) (lf 9127362568) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 70927023743073) (lf 9002983986652628320312) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 118208171532423) (lf 918821190637289502) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341871) (lf 8855355999663247949896) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 8560027918612425900046) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 88255274414894044026257412) (lf 1144052852273938472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 131955757547606) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 8560036930209727168534) (lf 130307900154029) (lf 130307900154029)) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 1135039060579942512) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 918829986730311726) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 1130534363923857512) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 127555697705016) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 96217938911371) (lf 1143993478645661712) (lf 96217938911371) (lf 96217938911371)) (node (lf 105565532897460) (lf 8855355989767643299894) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 891787497708224520) (lf 1826911) (lf 1826911)) (node (lf 141303419248833) (lf 1153049056546455620) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 5972877321) (lf 117658348077086) (lf 5972877321) (lf 5972877321)) (node (lf 141300197744825) (lf 963882476215320652) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 140747018862606) (lf 7047274567) (lf 7047274567)) (lf 3424597)) (node (node (lf 1035923583015338118) (lf 7822284272944942678060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 1130512367248523272) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 9076626829067826954262) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 13087522846))) (node (node (node (lf 4899282953) (lf 79170072018960) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447573) (lf 117659421818926) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 9445372551661757775880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 129755660517446) (lf 2056427) (lf 2056427))) (node (node (lf 139273) (lf 1080950779504033822) (lf 139273) (lf 139273)) (node (lf 1564843) (lf 7896125303430559924288) (lf 1564843) (lf 1564843)) (node (lf 1056865) (lf 8707908112678497615880) (lf 1056865) (lf 1056865)) (lf 3375385)) (node (node (lf 14765162636) (lf 12080021544) (lf 14765162636) (lf 14765162636)) (node (lf 97926681079912863791333380) (lf 9371954907919625748556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 6789077440436839301140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3482023)) (node (node (lf 11611234443) (lf 112161729380396) (lf 11611234443) (lf 11611234443)) (node (lf 5302181903) (lf 1130512368053829652) (lf 5302181903) (lf 5302181903)) (node (lf 1080995317913796782) (lf 6789149506826970382372) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 107214061289518)))) (node (node (node (node (lf 1335435) (lf 918844288233209928) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 810743595673223214) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7584096329) (lf 1153059504457252902) (lf 7584096329) (lf 7584096329)) (node (lf 140753663541480) (lf 9002902910864219226148) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887797105876965343236) (lf 8264952072126085890064) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957927) (lf 112162266251316) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 9445408580458776805384) (lf 761883) (lf 761883)) (node (lf 141304358887647) (lf 140753863966836) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14295670933) (lf 8264961087021922041886) (lf 14295670933) (lf 14295670933)) (node (lf 1548461) (lf 8855446067257749012544) (lf 1548461) (lf 1548461)) (node (lf 1990891) (lf 9445399576558056931342) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 794641) (lf 963886874261880872) (lf 794641) (lf 794641)) (node (lf 40136939708425) (lf 16107044942) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 9445705824631253565460) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 14228414548) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 7896071250339426730030) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 138004547862596) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 140748629475366) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1171471) (lf 8265042144118633463824) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 138550545711156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 129751499767816) (lf 8389369941) (lf 8389369941)) (node (lf 70926889525313) (lf 9076870042139403075640) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 963857191810515078) (lf 8855355976573503766558) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575583) (lf 963880277192065096) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 9076536752677232869390) (lf 7852564517) (lf 7852564517)) (lf 3260741)) (node (node (lf 1026919682631049378) (lf 8264925065921484406828) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745161) (lf 131956428636256) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091597) (lf 108861718052886) (lf 139104396091597) (lf 139104396091597)) (lf 878296495940796446))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 112161863598126) (lf 64324987412517) (lf 64324987412517)) (node (lf 103366625961301253300994070) (lf 1153059509154873452) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805189939383) (lf 135252279214136) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 783705509597364358) (lf 8855446040869469945872) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12886417588) (lf 12214452278) (lf 12886417588) (lf 12886417588)) (node (lf 6376054815) (lf 1098953083654275080) (lf 6376054815) (lf 6376054815)) (node (lf 9482770506746634698944) (lf 8707908146763358076998) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 729109) (lf 131951999451166) (lf 729109) (lf 729109)) (node (lf 1153027620231151800) (lf 1135019264605536332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 9445561706144642564110) (lf 7986798663) (lf 7986798663)) (lf 3490139)) (node (node (lf 22542605918217) (lf 7527172396562072010796) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315497029) (lf 16845471756) (lf 7315497029) (lf 7315497029)) (node (lf 62129856700463) (lf 1107967979624628246) (lf 62129856700463) (lf 62129856700463)) (lf 1335336))) (node (node (node (lf 79174032212100) (lf 9664004112) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702591025301) (lf 9298167915131978907694) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 666607516205088776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 140750776959046) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731948684) (lf 8855211861385427648542) (lf 9731948684) (lf 9731948684)) (node (lf 2056363) (lf 9298077853035035983936) (lf 2056363) (lf 2056363)) (node (lf 123709958095064) (lf 8781713103371979554824) (lf 123709958095064) (lf 123709958095064)) (lf 3440927)) (node (node (lf 1302559) (lf 12214255656) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848834) (lf 138552156323916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040680) (lf 8781325800401094754324) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277175)) (node (node (lf 8633859947400709554314) (lf 11543363628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231113) (lf 1130504671606538262) (lf 5302231113) (lf 5302231113)) (node (lf 1974385) (lf 11006410788) (lf 1974385) (lf 1974385)) (lf 1144021519413788718))))) (node (node (node (node (node (lf 155659) (lf 900827140743299136) (lf 155659) (lf 155659)) (node (lf 11068532865973856059404) (lf 8855446056262632734764) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7583948873) (lf 1153059503383511062) (lf 7583948873) (lf 7583948873)) (node (lf 7584194665) (lf 130852890460196) (lf 7584194665) (lf 7584194665))) (node (node (lf 109960827576452) (lf 94567664025616) (lf 109960827576452) (lf 109960827576452)) (node (lf 9002839869819446395028) (lf 9372080992216517935150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 6124994647185017716744) (lf 6510288983) (lf 6510288983)) (node (lf 141304224653501) (lf 140751984918616) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161191059) (lf 8264925058224903012382) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 1080969471202017344) (lf 8389140541) (lf 8389140541)) (node (lf 942183) (lf 101164465455116) (lf 942183) (lf 942183)) (lf 3309861)) (node (node (lf 104464276177038) (lf 918844280247222312) (lf 104464276177038) (lf 104464276177038)) (node (lf 127007083520135) (lf 14227767374) (lf 127007083520135) (lf 127007083520135)) (node (lf 1080992019110461640) (lf 91269397528596) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375485))) (node (node (node (lf 872488965) (lf 1080976071694614604) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 7084369475098456277038) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716463577138528272) (lf 16846225512) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577880243) (lf 9076843009546522525732) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472331) (lf 819734302253563920) (lf 13758472331) (lf 13758472331)) (node (lf 135802505339063) (lf 12080234548) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056413) (lf 8560027915313891016712) (lf 2056413) (lf 2056413)) (node (lf 9445881521099733975230) (lf 1153022668267094072) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5838921751) (lf 7822284265248361283614) (lf 5838921751) (lf 5838921751)) (node (lf 4362592303) (lf 9298239982621621616704) (lf 4362592303) (lf 4362592303)) (node (lf 1597603) (lf 9076473702282449567758) (lf 1597603) (lf 1597603)) (lf 3391803)) (node (node (lf 1368227) (lf 15033172008) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 8855446078252865290324) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722466349) (lf 7305649325995941199894) (lf 62129722466349) (lf 62129722466349)) (lf 878296495001272336))) (node (node (node (lf 2617319431) (lf 1080987068958376032) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 7527172397661583638574) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530389) (lf 1130534361642156102) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298262528114529304756) (lf 9076770953051996094502) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 81605370651179753903570950) (lf 8855355968876922372112) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4362543159) (lf 105565330604086) (lf 4362543159) (lf 4362543159)) (node (lf 1843421) (lf 828737102790721544) (lf 1843421) (lf 1843421)) (node (lf 141304359002305) (lf 1062958370958917700) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1543675913) (lf 1008893184392675358) (lf 1543675913) (lf 1543675913)) (node (lf 12819226783) (lf 116561655005256) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 9530015758) (lf 16443613413) (lf 16443613413)) (lf 3227975)) (node (node (lf 88859811084653856798556166) (lf 8264952087519248678956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127557845983430) (lf 9372081019704308629600) (lf 127557845983430) (lf 127557845983430)) (node (lf 130307497500845) (lf 134150485868566) (lf 130307497500845) (lf 130307497500845)) (lf 878307491057238046))) (node (node (node (lf 13355901063) (lf 711647911196475408) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 1080959575597367342) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 6789032397843495747592) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050110474928310) (lf 15838576708) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1140973581) (lf 138548129792016) (lf 1140973581) (lf 1140973581)) (node (lf 417835) (lf 9371954895824997842998) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 8707754990291166740488) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 9445840978799563292776) (lf 3547567) (lf 3547567))) (node (node (lf 729097) (lf 918828887084204072) (lf 729097) (lf 729097)) (node (lf 565315) (lf 116561923440716) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 8560262105793049591822) (lf 15638257831) (lf 15638257831)) (lf 3309923)) (node (node (lf 31338833158153) (lf 109962706092076) (lf 31338833158153) (lf 31338833158153)) (node (lf 129757137707210) (lf 1130512367651176462) (lf 129757137707210) (lf 129757137707210)) (node (lf 140203907735783) (lf 9002983967960930648086) (lf 140203907735783) (lf 140203907735783)) (lf 918841537910636588)))) (node (node (node (node (lf 1335429) (lf 963877535526600768) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 131952938975276) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583948817) (lf 1130537657895387172) (lf 7583948817) (lf 7583948817)) (node (lf 141303419363565) (lf 7969822192339821985828) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13624254603) (lf 8855220860888101011472) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 8265006135112823734324) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 7305586267904576503816) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513899808129212) (lf 140753058660456) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 945853788350218387) (lf 9371729702649489375262) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559221) (lf 8265096213702441074752) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 134149814779916) (lf 1990885) (lf 1990885)) (lf 3391789)) (node (node (lf 999903581552427150) (lf 1135017065582231592) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1035937878814244998) (lf 14362001486) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957033566408) (lf 127553281785876) (lf 131957033566408) (lf 131957033566408)) (lf 3473789))) (node (node (node (lf 4630618117) (lf 1135019267223158860) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 7896026214343152943150) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430150867) (lf 16846340214) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415253) (lf 108862791794726) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11611021453) (lf 9371765723749927010320) (lf 11611021453) (lf 11611021453)) (node (lf 135801968418967) (lf 8265105214304626065460) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 7969741112153366380552) (lf 1728715) (lf 1728715)) (node (lf 70927023841393) (lf 9076689898154307928120) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 118208171532435) (lf 900806792127774750) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 9372081002112122585152) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 738668408778031118) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 29140078370853) (lf 1135039055815114792) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899512329) (lf 138552693194836) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873069) (lf 8781388851895389683734) (lf 132507057873069) (lf 132507057873069)) (lf 107212048023568))) (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 109962840309806) (lf 12148170899) (lf 12148170899)) (node (lf 990910679573217428) (lf 1130533263338471512) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13798732086116386390070) (lf 12348588088) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 87420906365063) (lf 1080943082922950672) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825639465) (lf 918834384776822838) (lf 3825639465) (lf 3825639465)) (node (lf 16980353229) (lf 8781478916191355863048) (lf 16980353229) (lf 16980353229)) (node (lf 141304224686305) (lf 1108004263508508740) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 466967) (lf 1144001175227056158) (lf 466967) (lf 466967)) (node (lf 1581121) (lf 9372026963314640552008) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 130851414065166) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 127005338427527) (lf 7379517379178834346028) (lf 127005338427527) (lf 127005338427527)) (node (lf 127557845983368) (lf 139654889193596) (lf 127557845983368) (lf 127557845983368)) (node (lf 8855504637150434525356) (lf 7969822184643240591382) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 963877533244899358))) (node (node (node (lf 2751537159) (lf 9297870661063897497616) (lf 2751537159) (lf 2751537159)) (node (lf 101716973740181) (lf 8265096203806836424750) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 8559928836122088685576) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 17180917828) (lf 2072827) (lf 2072827))) (node (node (lf 1140957193) (lf 918821190502776862) (lf 1140957193) (lf 1140957193)) (node (lf 1548459) (lf 8265042170506912530496) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 8781623031379431981064) (lf 17114587295) (lf 17114587295)) (lf 3195149)) (node (node (lf 253979) (lf 1008901980485435432) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 8855446073854818779212) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 9445795893325266255886) (lf 16577781959) (lf 16577781959)) (lf 3309929)) (node (node (lf 1400875) (lf 7896125292435443646508) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 1130494775867523092) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452463) (lf 9445804904922567524374) (lf 140203773452463) (lf 140203773452463)) (lf 1135014320024813612)))) (node (node (node (node (lf 1335431) (lf 1135012670153392192) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 9372080991117006307372) (lf 130303739076749) (lf 130303739076749)) (node (lf 7584096333) (lf 1130522264866586662) (lf 7584096333) (lf 7584096333)) (node (lf 1153054011731837160) (lf 7969885242734605287460) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 909820592747806859) (lf 7084360451406527102992) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104730989123407855638) (lf 9371846808334429126708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311374647496) (lf 8781325793804024987656) (lf 119311374647496) (lf 119311374647496)) (node (lf 115457138711704186097745982) (lf 140753327095916) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14295408787) (lf 98966650126366) (lf 14295408787) (lf 14295408787)) (node (lf 12685058221) (lf 117660629778496) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1152998479011282956) (lf 1990887) (lf 1990887)) (lf 3408175)) (node (node (lf 4362330129) (lf 1135019264605519912) (lf 4362330129) (lf 4362330129)) (node (lf 4899528773) (lf 15033172046) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 8707691946493453205524) (lf 16040943819) (lf 16040943819)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 1597518) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 7527136368864564609070) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 1153059505665212472) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 130853024677926) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13758472325) (lf 105562780467216) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 9371954894725486215220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 108860778528776) (lf 1810525) (lf 1810525)) (node (lf 70927023743041) (lf 9076770962947600744504) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 118209782210711) (lf 7822338308443889827870) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 112163608428616) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 8707601871202370748430) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 99517413499013) (lf 6641611587432091074604) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047159881) (lf 9372026971011221946454) (lf 7047159881) (lf 7047159881)) (node (lf 139104396091621) (lf 8781397859094644441110) (lf 139104396091621) (lf 139104396091621)) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 16912769148) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 7822338317239982850094) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 1130537662458789992) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323415) (lf 129754720993336) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96217938911367) (lf 8265096187314162008080) (lf 96217938911367) (lf 96217938911367)) (node (lf 105565532897460) (lf 112162400469046) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338135) (lf 972852292208853000) (lf 6510338135) (lf 6510338135)) (node (lf 1157564759124345056) (lf 1153051255569743940) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 5973155863) (lf 8855446048566051340318) (lf 5973155863) (lf 5973155863)) (node (lf 141300197728441) (lf 1008918473160114252) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 7305739393590442262542) (lf 7047274535) (lf 7047274535)) (lf 3424599)) (node (node (lf 1035927981061849222) (lf 8265006130714777223212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772246155) (lf 1130522262853320712) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 9445561710542689075222) (lf 1957999) (lf 1957999)) (lf 1135014319085289502))) (node (node (node (lf 79791760605864921497911300) (lf 954842291477217296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702859493557) (lf 9371909855430677545006) (lf 134702859493557) (lf 134702859493557)) (node (lf 8191327264458147414166) (lf 5534689829625983565832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 130855172161606) (lf 2072701) (lf 2072701))) (node (node (lf 79724190736521) (lf 10603528222) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056383) (lf 8265060184905422045248) (lf 2056383) (lf 2056383)) (node (lf 141302345490649) (lf 9003056017858387312648) (lf 141302345490649) (lf 141302345490649)) (lf 3424537)) (node (node (lf 14765490324) (lf 864791188308672552) (lf 14765490324) (lf 14765490324)) (node (lf 97926681115941660810297348) (lf 131955086458956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 675621312529612820) (lf 1908841) (lf 1908841)) (lf 3277173)) (node (node (lf 15772000427) (lf 9371864818334892130348) (lf 15772000427) (lf 15772000427)) (node (lf 7449731087) (lf 1130537656821645332) (lf 7449731087) (lf 7449731087)) (node (lf 1144046262788374702) (lf 7969741127546529169444) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 1008901984982138926)))) (node (node (node (node (lf 1597579) (lf 109964249645128) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 7896017207143898185774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583899665) (lf 16845832248) (lf 7583899665) (lf 7583899665)) (node (lf 140753663525096) (lf 9445624768634053771300) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731940491) (lf 8855247882485865283600) (lf 9731940491) (lf 9731940491)) (node (lf 101717107957911) (lf 9298077846437966217268) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608356753915930) (lf 6125057697579801018376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358887615) (lf 140753998184566) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 954862087049461892) (lf 8855256897381701435422) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 123158187999296) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 6051207674188580175886) (lf 1925315) (lf 1925315)) (lf 3424565)) (node (node (lf 794689) (lf 1008922871206674472) (lf 794689) (lf 794689)) (node (lf 5973286983) (lf 1135039055815114830) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 9445777882225291624468) (lf 1941613) (lf 1941613)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (node (lf 131404458745999) (lf 8265006131814288850990) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610181) (lf 138005219033156) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 8560118003799113007142) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 25840603766799) (lf 109960827043856) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 130851011411976) (lf 8389369933) (lf 8389369933)) (node (lf 70926889394241) (lf 9445831945212029468728) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 963870386419851410) (lf 112160789856286) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114341567) (lf 1008916274136858696) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 91268994875406) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 1026915284114751620) (lf 9297942734051098345516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 9298240000213807661152) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091565) (lf 118757322850326) (lf 139104396091565) (lf 139104396091565)) (lf 783715955963707422))) (node (node (node (lf 10134610055) (lf 1144052856904466556) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 9298077843139431333934) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1153059509289091182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050111280365782) (lf 140749837434936) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 783713206245908618) (lf 123154966773776) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 499763) (lf 8265096208204882935862) (lf 499763) (lf 499763)) (node (lf 8523604047) (lf 1107960283043233800) (lf 8523604047) (lf 8523604047)) (node (lf 1157564758318907584) (lf 9445840960107865620550) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 3825377289) (lf 9298239963929923944478) (lf 3825377289) (lf 3825377289)) (node (lf 140750441922748) (lf 1144026463994495052) (lf 140750441922748) (lf 140750441922748)) (node (lf 6912794663) (lf 1071934784022282254) (lf 6912794663) (lf 6912794663)) (lf 3539291)) (node (node (lf 57727112241189) (lf 900814488709169196) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167947789) (lf 1130522263121756172) (lf 5167947789) (lf 5167947789)) (node (lf 61030076637231) (lf 7969885235038023893014) (lf 61030076637231) (lf 61030076637231)) (lf 1597480))) (node (node (node (lf 900799099506311300) (lf 1143993478645350416) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702322458773) (lf 9371954891426951331886) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 7969660047360073564168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 127557845188696) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731948680) (lf 94568603549726) (lf 9731948680) (lf 9731948680)) (node (lf 1126004373065187498) (lf 9371864829330008408128) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1153045214564942040) (lf 9076870015751124008968) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473695)) (node (node (lf 2080563215) (lf 1008911876090232872) (lf 2080563215) (lf 2080563215)) (node (lf 98531217785703672605851654) (lf 139651667968076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 9445408587055846572052) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309943)) (node (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 6510207053) (lf 891795194289283094) (lf 6510207053) (lf 6510207053)) (node (lf 7584211053) (lf 108862657576996) (lf 7584211053) (lf 7584211053)) (lf 12080930868))))) (node (node (node (node (node (lf 1106053) (lf 918839888039215168) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 123156845821996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302198289) (lf 11006148635) (lf 5302198289) (lf 5302198289)) (node (lf 8657969261) (lf 134151425392676) (lf 8657969261) (lf 8657969261))) (node (node (lf 1138699) (lf 9297933711458680799248) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 8264961099116549947444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288981) (lf 82472499068936) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131228) (lf 129757942218856) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013723795) (lf 8855220868584682405918) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 12885540928) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 108861046964236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 122056462221454) (lf 954873077803057192) (lf 122056462221454) (lf 122056462221454)) (node (lf 127008023044231) (lf 1144030862041055310) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957033582820) (lf 101165002326036) (lf 131957033582820) (lf 131957033582820)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 1080976073842098252) (lf 2483101701) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 7379517380278345973806) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716473472877395984) (lf 16846258284) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16309182643) (lf 9003083054849314373668) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940485) (lf 8264961079325340647440) (lf 9731940485) (lf 9731940485)) (node (lf 101717107859607) (lf 1144013269854961716) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 9002749773083725561864) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 7969885253729721565240) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47832447049751) (lf 7896071241543333707806) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 9372026958916594040896) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 9445408583757311688718) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875)) (node (node (lf 1400995) (lf 1135030259721961512) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 123159530176596) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 7969732112650693017622) (lf 68726792233005) (lf 68726792233005)) (lf 878297594512916496))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 900815588220796974) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510599237781) (lf 1130538759688732742) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041811574325428) (lf 9445705834526858215462) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 81605370723245044590043142) (lf 112159850332176) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3825655849) (lf 9371810780636921724982) (lf 3825655849) (lf 3825655849)) (node (lf 14832804045) (lf 7305739390291907379208) (lf 14832804045) (lf 14832804045)) (node (lf 141304358904033) (lf 1153030364848504900) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3825393685) (lf 1080950779504345118) (lf 3825393685) (lf 3825393685)) (node (lf 17114325167) (lf 117661166649416) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 108861181181966) (lf 15906676901) (lf 15906676901)) (lf 3260743)) (node (node (lf 88859811120685952352403462) (lf 8855247897879028072492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746303624) (lf 138554572243056) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127393965) (lf 135249997512726) (lf 139104127393965) (lf 139104127393965)) (lf 918841536971112478))) (node (node (node (lf 13356032135) (lf 8264852992934283558928) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 11677581358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 6051171642093026263048) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372058511608756486326) (lf 15972810820) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1140973577) (lf 139647641436176) (lf 1140973577) (lf 1140973577)) (node (lf 94905178124558540946620442) (lf 131953610063926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321375) (lf 9076689871766028861448) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 9445804952201567518828) (lf 3211529) (lf 3211529))) (node (node (lf 729145) (lf 1008900880973791272) (lf 729145) (lf 729145)) (node (lf 581699) (lf 8855401037858544992332) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 9002983963562884136974) (lf 16577847527) (lf 16577847527)) (lf 3178857)) (node (node (lf 57728185999397) (lf 9298059827641410191404) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960038027404) (lf 1130533258372415502) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507192058031) (lf 9445705825730765193238) (lf 132507192058031) (lf 132507192058031)) (lf 107213927071788)))) (node (node (node (node (lf 1597573) (lf 1008911880586788928) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 9372026947921477763116) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510190665) (lf 1153059504323035172) (lf 6510190665) (lf 6510190665)) (node (lf 141303419363561) (lf 8560118002699601379364) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11476787339) (lf 95667175669776) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 105565196386356) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622493385) (lf 7969669054559328321544) (lf 123709622493385) (lf 123709622493385)) (node (lf 9335178535360133824700) (lf 130857722298476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220629) (lf 7084360459103108497438) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 116561118134336) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 140746884644876) (lf 1876163) (lf 1876163)) (lf 3440941)) (node (node (lf 253969) (lf 954875276826345512) (lf 253969) (lf 253969)) (node (lf 8486466154191170060422) (lf 1135024762163740750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 1135019269370642508) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 8264961095818015064110) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309199059) (lf 17181925504) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 118758396592166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13758505101) (lf 7527136352371890192400) (lf 13758505101) (lf 13758505101)) (node (lf 135801968320663) (lf 117659824472116) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 8560036922513145774088) (lf 2056403) (lf 2056403)) (node (lf 70927023841377) (lf 8560262128882793775160) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 118209782145171) (lf 109961766567966) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 918844280381472840) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 7305649321597894688782) (lf 7047258181) (lf 7047258181)) (lf 3473729)) (node (node (lf 88255274414894044227608610) (lf 16912449576) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57730333745221) (lf 8855446079352376918102) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639757) (lf 9002749780780306956310) (lf 139104127639757) (lf 139104127639757)) (lf 1008895936393117712))) (node (node (node (lf 2617434119) (lf 16107724912) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 9298059828740921819182) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 1153059507812696152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798700558169410289718) (lf 108863999754296) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 96216999387271) (lf 9664315408) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362543145) (lf 7896125297933001785398) (lf 4362543145) (lf 4362543145)) (node (lf 1810637) (lf 9076626821371245559816) (lf 1810637) (lf 1810637)) (node (lf 141304224686273) (lf 1153040260453302340) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 729111) (lf 116558836432926) (lf 729111) (lf 729111)) (node (lf 8657575993) (lf 138551887888456) (lf 8657575993) (lf 8657575993)) (node (lf 7449944167) (lf 134149948997646) (lf 7449944167) (lf 7449944167)) (lf 3211601)) (node (node (lf 819750800901554310) (lf 8264961094718503436332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302231115) (lf 16845438984) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368015970476) (lf 8781478923887937257494) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1008895937332641822))) (node (node (node (lf 2751602697) (lf 9371657637358869921808) (lf 2751602697) (lf 2751602697)) (node (lf 134702591025331) (lf 116559910174766) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 8707502788712033533960) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 118760544075846) (lf 2089211) (lf 2089211))) (node (node (lf 1140957193) (lf 86866653413406) (lf 1140957193) (lf 1140957193)) (node (lf 2056381) (lf 109964048269376) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 9002983960264349253640) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 12684796045) (lf 900818886352863272) (lf 12684796045) (lf 12684796045)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 9445804900524521013262) (lf 16577781927) (lf 16577781927)) (lf 3342697)) (node (node (lf 3154485291) (lf 8265060173910305767468) (lf 3154485291) (lf 3154485291)) (node (lf 129757137707148) (lf 16845537300) (lf 129757137707148) (lf 129757137707148)) (node (lf 1144046262788374758) (lf 9445840933719586553878) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 864786796906020910)))) (node (node (node (node (lf 1597575) (lf 1135014321366990912) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 6715425586424339398702) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510190609) (lf 1130533259983028262) (lf 6510190609) (lf 6510190609)) (node (lf 132507124990184) (lf 8707755005684329529380) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1155085) (lf 7527082309176361648144) (lf 1155085) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 8265060178308352278580) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687688) (lf 9002686722688942260232) (lf 123159866687688) (lf 123159866687688)) (node (lf 115457101795695841518534718) (lf 135255903092846) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12147925125) (lf 7527091324072197799966) (lf 12147925125) (lf 12147925125)) (node (lf 1548469) (lf 9298122889031309770816) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 9002983962463372509196) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 6510092319) (lf 123151745400872) (lf 6510092319) (lf 6510092319)) (node (lf 48933166964805) (lf 1135030259721961550) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 9445561709443177447444) (lf 16040943787) (lf 16040943787)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 138551552344142) (lf 10000343173) (lf 10000343173)) (node (lf 105015105872015) (lf 864786791201767470) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309182611) (lf 138001997414468) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 134151559610406) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13758734477) (lf 9298023783451228373008) (lf 13758734477) (lf 13758734477)) (node (lf 9076626847213796245654) (lf 131953475846196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 118756383326216) (lf 6510321741) (lf 6510321741)) (node (lf 70927023611969) (lf 9445705844422462865464) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 118209782145159) (lf 7896125284738862252062) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575607) (lf 9298077857433082495048) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 8781388847497343172622) (lf 7315693605) (lf 7315693605)) (lf 3195205)) (node (node (lf 125906229502117) (lf 6715398563727063498796) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286921) (lf 138552827412566) (lf 5973286921) (lf 5973286921)) (node (lf 132507057823949) (lf 101165136543766) (lf 132507057823949) (lf 132507057823949)) (lf 1135014318145765392))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 8265060175009817395246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 1130534364192292972) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323383) (lf 130854232637496) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6420178585566483398790) (lf 116557896908816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416630964) (lf 963870381587415094) (lf 12416630964) (lf 12416630964)) (node (lf 8523620447) (lf 1044909887320522760) (lf 8523620447) (lf 8523620447)) (node (lf 1157564759124345024) (lf 8560262136579375169606) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 172041) (lf 123155906297886) (lf 172041) (lf 172041)) (node (lf 106115624304824) (lf 1080976068271784012) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927751) (lf 7969822180245194080270) (lf 7449927751) (lf 7449927751)) (lf 3490135)) (node (node (lf 8486322024707295297670) (lf 8855301941074556616748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 1130531058946473992) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574799) (lf 1044917583901917206) (lf 69826572574799) (lf 69826572574799)) (lf 1144003926154002462))) (node (node (node (lf 110510650499207) (lf 1008885487810969616) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716973625493) (lf 8855446057362144362542) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 81372987424776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558125) (lf 134153707094086) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 79724123619464) (lf 7527046288075924013086) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466539) (lf 8855355995265201438784) (lf 1466539) (lf 1466539)) (node (lf 141302345474265) (lf 9076842994153359736840) (lf 141302345474265) (lf 141302345474265)) (lf 3359007)) (node (node (lf 14765490316) (lf 900819985864507432) (lf 14765490316) (lf 14765490316)) (node (lf 1630279) (lf 9298239989218691383372) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 7969669061156398088212) (lf 62129453998121) (lf 62129453998121)) (lf 3162487)) (node (node (lf 11745452171) (lf 963864884029276204) (lf 11745452171) (lf 11745452171)) (node (lf 43435743043599) (lf 1153059503249293332) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788341934) (lf 8560036937906308562980) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 13423370312) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 8264952088618760306734) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7584096273) (lf 2056260) (lf 7584096273) (lf 7584096273)) (node (lf 7986913395) (lf 8560262117887677497380) (lf 7986913395) (lf 7986913395))) (node (node (lf 95117487743115) (lf 98965710602256) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669491) (lf 963869282075787316) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827037) (lf 90169080578056) (lf 1827037) (lf 1827037)) (node (lf 140204310388959) (lf 891813885987291192) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1237015) (lf 100066161770526) (lf 1237015) (lf 1237015)) (node (lf 2072765) (lf 9298167925027583557696) (lf 2072765) (lf 2072765)) (node (lf 1925283) (lf 82472901722126) (lf 1925283) (lf 1925283)) (lf 3473717)) (node (node (lf 303139) (lf 14227767336) (lf 303139) (lf 303139)) (node (lf 7047028807) (lf 16912449614) (lf 7047028807) (lf 7047028807)) (node (lf 68726792478765) (lf 6125057705276382412822) (lf 68726792478765) (lf 68726792478765)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 14362632278) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 8855301942174068244526) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 140754333728836) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 9002839861568947552294) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 43432789811215) (lf 9298059812248247402512) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737953558581) (lf 7527136373262611120182) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 134149546344456) (lf 15101305045) (lf 15101305045)) (node (lf 70926084087873) (lf 9445840952411284226104) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 963870385950048390) (lf 9298077834343338311710) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 1080973869248528456) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 8560036925811680657422) (lf 15906709733) (lf 15906709733)) (lf 3342661)) (node (node (lf 1026919682161262724) (lf 7379508371979579588652) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502125705) (lf 9372026976508780085344) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057627309) (lf 127553416003606) (lf 132507057627309) (lf 132507057627309)) (lf 878297595452440606))) (node (node (node (lf 11208351879) (lf 6715326490739862650896) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 9371864819434403758126) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 1153059509691744372) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280365750) (lf 13288128580) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 783713206245908614) (lf 9371954874934276915216) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 499755) (lf 8855401025763917086774) (lf 499755) (lf 499755)) (node (lf 6375989279) (lf 1152996279988027400) (lf 6375989279) (lf 6375989279)) (node (lf 1157563658807279808) (lf 9076870059731589120088) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 5972860937) (lf 9372026940224896368670) (lf 5972860937) (lf 5972860937)) (node (lf 140750441922744) (lf 7896161338824648720460) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040927463) (lf 7969885230639977381902) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 31338833174537) (lf 7822320301741961707564) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315496973) (lf 1130531059214909452) (lf 7315496973) (lf 7315496973)) (node (lf 69826438094895) (lf 8781541974282720559126) (lf 69826438094895) (lf 69826438094895)) (lf 864785697394393132))) (node (node (node (lf 900799099506311300) (lf 7527046280379342618640) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936804533563976614036) (lf 131953073193006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 8707529810309797806088) (lf 1777753) (lf 1777753)) (node (lf 114852565098911132447113276) (lf 130856380121176) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9731932296) (lf 9297933719155262193694) (lf 9731932296) (lf 9731932296)) (node (lf 1548349) (lf 954868679756595264) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 9445804897225986129928) (lf 140752589668572) (lf 140752589668572)) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 12885426216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 9372081008709192351820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 90169885884436) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3449251)) (node (node (lf 59926403915789) (lf 116559775957036) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583948877) (lf 1130522263792844822) (lf 7583948877) (lf 7583948877)) (node (lf 70926084202601) (lf 118758262374436) (lf 70926084202601) (lf 70926084202601)) (lf 13087703092))))))
set_option maxRecDepth 524288 in
private def p26530 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfa79ac2a71e69417e04684b2a0bb01847a2502d8ade40b27dac58f1f69416e7968fde8edf1a042e446eb8ede1baa7fec0651ff9111622284b2a0b30da40328471071d0e361b4805b0719415e01b8080a0ab1b1c3cac4e509fd1c8e3ca872305cd414e19e86c906b94146310865ca09f14fc2c7860b0b99413628d85f2a0970da42b183c1071941260d28f34a08f00dc03d5045861e0862821c4cb02e5410628585f2a07f15842c3503d85ee08fa81dc035010140e6176823ea06f0cdc15882eb06ad40d6155813ea06711b4155813ca06309ec2248642a05f0b6c16c834104db09cc13682fc8c9b187c3264ffd8ac60da41de8ffc8ec71e0c3b185068f03176c5e447778f021dda816c2a903a940ae2c785f2a053182c2af85f28e6f07e417e46e78dce1cda813c5651eed40962b29023834a0752810c0870045407e1b3855b08a60dfa80ec349203713b40c450199e6e1d0a80bc00700264056224827b0239404e33086630ace3dfa807c749201e15e2808c4a907c9119e28d85f888c7119c23184b2a01f1d7c3b6500d8b96402e28d863ca0130d9429c843d06e9401e34282fc88f7233c47085d711cd11e623c84a708f53d5e0338f56a00b10b423b50038ab611641bf46e98ebe1ba215cc05701010ade15b82f10571400601a80f51f8d3ffe2a08588805f067c01746ef8ef21bba7fec46b071d3fee005800702713fe6003813a87130da41c446f18ee21bc27fbc3c301050a26030838c850b0a2417582849feb12fc7f9c4e309f53cd60338f349fe311a41c44301860a0c0418189ca93673fc435e86b713653fc64d386b113510506252849f06861a9209ec141002604f27f7c2c91fd53fb60d1803d03713fae1678a8e9fd312fc323c48f09f51906323850d0c81174e00c80a50bed173e2e9850b0b9d3f9e26186cd09fd3f9626083ee9fc708143b9c78d0e231dcc3884fe189f6139436b85009fbf154c2bf4fdd83de08b27edc6210c7d3f661748fd789ce062a7eac2a5053e0bf27e9c33f05613f46080813a9f9f063c4ad4fcd881a107c20c8b549e0708b43358f028edf1ca43b74fcb820204727e4c08901b53f1e04480b88ccb19bc33686d88cc3198428a86649e1b3c342594fbf822a3efa4aac18f033625520ebc56f03ad3f060cd8fc09e930ce47a44fc58fa2065440845038336066458e45018a06127c28047278f3e0b9c39987269f870a543cc87218efe1c827e0c18f12ad3efe26581749f7b197c32e82af08e93eee0c7819912513ee627384fa9f6f022406c4d0181d603c46804fb58d3217ba7d9c1a703e6008a7d8c33906ad3ebe00a85269f5b15741bec36706f93eae1b3805306fd1dd63b887749f53092c17e4fa7834a15ac2934fa58212118c21c4fa381f6020a7d0c56b00b2074a373c7830dcd3e7e2fa87668e9b1d043a64f9d87720e7c5e94f9b83e208fa439c409083e21ca619cc3304ba2fd27ccc78b0ea71dfc3a94f978abe161a7cac32506a119e6182867886e70d941b9437b86ce0dea3a0c7810e8119e633486789f27015c03e4f9182ae052c0b18d729f1f19a418486789f1b0d9429783ab06e53e2e2f981f105f900be12e8531005e06c231dc63b0d153e260c48349068a037a7c3c4ed06921a9a7c2c4c707cd3e0e33784e90cb21a927c0c30b0b4e19f27bfc4e50cde1b2c7bec33d0d4d2c6e3568bc28d1b1a345908b1b0d5a2c7a346c68d177e1ac45de468d8d6a1aec5e24361899a1a321afc66d0d161a3431085450a4d02161b082e906bd020e042800701053dee02b80829ef316541eb439180ca0e4237ac77f0de90e461b484710ada0e427bbc1a5054e07527bac3430d453dce2a085869ee3094c17e4f6f84960aca7b6c01902753dae080813e8d5319bc3544f6983e2086239ec75f0e791c0e3c187029ecf18843314f658ac63d7a383c10305f91b8637087069ec7024406c4f618a9e154474b438b86d20e2a7afc36907193d762b4857104813d5e1b48f569eb7163c2f74f598cde075c2b5856f0d513d5e2b8838c9eab15bc0ea4f53834a075a7a8c10702713d3e08081389e9b13147784f4b823204540114f4983e209127a3c56d1e8b0da41c84f4386d215c41c84f4186220d7279fc31306b93cf626083e69e77130c18c8f398cda1a3279bc7830e6d3cd62b881d48e1b1e2438647578ec21d5a3aac6c116511b8e37187549e67133c798c31102ed1c1639e875f0e093cbe1878f169de7133c7794f2b89a23caa351c66f0d453cb639b87830ed13cae18f81769e53163c2e54f278e3a1dfc3c54f2583e209022c6c5610b09162e2c585090b193c8e28a851b0bdd3c86284850b0bdd3c7e3c987849e3b0c3c1ab4f1b816a05da78cc1a703520bf278bc1f1043d3c561e984b29e2719b418e85c70d1d3c4638483509e1f03540c54f0d8212062238dc7890e353c2e1b5836d09653c26215845c9e0f092c782c1f1062a0bf2384c7870e5917de0bb8173062e04722fac7810e11037e2fa85130bed037606e801101bd1cc63cf83510dcb1b943984f038d2a3c063cd87178ee61c5a389c7950e253bfe08080228f0f1e243c34efd80aa036237bc7950ded3bee3ce86ff8ec21bfa3c9c7950f253be618683569def0c5410d4ef58f261e543954ef3816e3bc618d81769ddf0f441f24eeb9dd62dd4776c3fd17353bae204841516b1) (q (ReplayFast.packedGroup 6 0x1dee0028059092e0fcc278814f0ef60abc3bf477b8ef6053c3bfc1671b451dee3bd81671c251dee23f84530efe2cf45c4474b8a2617223a3c5970e17022c0fd40498092386224bc49700091bc67968578892f01647a18dfc82530cec1ae4005800a34aa062c5671f7900166f88d3700060e4c00283c320fe1d2c38587450ea21bbc07583f31bfe37ec2788e0d084e0f6c2fd8e031e0e157402680c504460894702855f2055001600183931a6e01341f98dfb092e00d400240c58ef6031a002ce010a5e41fc3a087670e8e1bc43a286ef0e863cdc2ae80eb009a0fcc2bc8d311fbe17ec30086091c063814705858f0ede35fc0028da100ae34ea002c6011c0a01341f9817d018e031411181c3000a04a422c8e090ace25da69dcfd1020205ec41a88331a751dbe018837306ea0f64220876f1c0d3e8e7908f969a6f000c69b8dff077e37f269bcdfd1a6e3c1e0a78da09a6f015c69b83f51e8a15a47024d3780ae13c469b8f068ef705ec3bd81a09e0f056c6bf4e1d8abe14fc30585869c3305f40634e1787b63e3270ad09d084938367d6874d0845369e29f85869b4b10544704d9f898213e26c1c34305f936064a1812115ad34ee81080c49a6f2cf45ca4d3585da05da698c52b0c0a15e2697c0571fa10a7614e813e9a5b15a47a249778bf618242f886991c1524c62788426925b0d24276818a91d713041f2477f8efe360c0b38d808eff05640ad8e0c80073e8c00144979c0237ec7838d02809f00b48424003a16e4244001909711d634bc4968d370106038c694855d1a3a013c24b837f029e1d1469887510efe34b42c585fb0c1610a41ed8d34892f157c22c84551a7634c4859850d092e125432e9063097e1a7c27f492d91d6000c84b8d2f1a52424468e90b71f5a1d143a8808301c6053c4988d3091d742dc848892d07e625dc4758d9e92ef24b484890b7000625dc1f988ea959314e41ba4977a0fe1d143a883f30106038c6d389318b16125c2fd90ba925b424485b8003212e24b470c855f1b4a05f47ff814f1c3638542c58497092a183c305909b097e387470b86870cee24c2496c003212e424485b8da511d72cec0928123159242bc49640039a56424485b90991b42020c07180fb11d600d46fe8789010205f40a1814f1be20fcc024907f0e861d1479b86ef018a000c7008d7f1bfe405c703852d092a10ec1ba8dfa91d725dc85788eaa17713bc21349899bfe115c70448eb9312048c4754977931204944bb4fa380b23e8c04050b985d20aea85bd0b7072a37ea85bd0991bf942d625484fea16715842c450b1862205d2845c33b0309369e1f98da71b3e13c4845907ea15f0d040c250ad849a0432855c56120a142a6128810c8f131e246fc50a7899e05ca852c4411661428e0168553210a40641bf50a189820f9c84fc4a909f53c1e01690850aa63c1a84ec7510e71426e27381869c330fd41f98e18a133016c1c5509780b61d9284ac4ed0319424e1e98094a1230ae47d1c0351f45423e1ee8372a1133cb4844508b8b161d142fd908aa11b154c1be508b8ea2109a844c52f0af9421e3a68426a10b0f747c650838c1e162a801cd371a5e0fd470c4fef813a008a7decf230cb93e0679190629eb31b4c0424b3d82023f4409f8aeb86823f5a548caeb033a0b2c59e8a911e37131418b81769e1f13140b94d3787e60fc469b47899c0207846f847838ad6074a3bfc4ef092d1dee145813c8ef315c41c7477181d634aa3b2c563071d1d862b78fbc8ebf06947ac436786ce400a3aec34d1fdd1d563348f808c7719b431d467f8d921d521b8c4cf1e350d96334867e835f067c0d741b3833e06ca0d8c19f0361071e1b2837082ff05b40bf41a18342071a1bfc36706fd07160d081c48e670d1478746978cd61a5a349c66b0d2519ee334867a8cfb19a433e46958cd61a52380c7330e011d663b087588e931d7c3a4471d8efe1c72392c7890e490b9e3c482e68eb71dc43bd47518ef21d42376c7830dd9141e3b28506893b1d7424e47598eb61272392c75909390b9e39282e6a01b1a042a2900ca103146c2e5507f8aba014c1f9837ca0fb15a41c4507b898a3ee27fac4891fe90a261b482889f4306947d04fa586da3e927d6c0531f593de61b58f7886c319b41b0402f83ce00ba78ec3391e393df63378f7c8c5319c431441fb834e07ea350c66f0d411a9633786a48d4f19bc35341d3834a074a0e8c1a503a10f5e1b583d68383068c0e041bf834606fa0ddc1a3037506f60d181bc839f06940e7459b8ce6166a345c66d0d151a2633686888d0f19b4343438f86d20e3a12bc1a904ad10e61b684388373068c0dc468f8cda1a3a157c063055d41662b69058a04f018c8134f8386863e0a7c3c66f1f0d3c4e2668f12a0f30bdc17982b2a0ef0b5c18682d8a0eb10b423950738192008a110c4cb0239087610e82ed044141c602d8f44a0df15a47af506d8b1e1722783d01906f908e619f8f0683ab01640d28fa10ad608cc11c81d4a0d7096408e472980b240b2385c7290e1507560ea906985360bf2831c56720c53e7e7cf857c9eab01ec00480da855f06941578f548ba7133c2e9502d834a40b27f8c56d1fe141861b390609ecf15bc1548f66a0cf01947a1506580ce3d0a3b7c5450edd0dd61b28374a0c71a6432e41d780c6069415781d69e6b069479a506188aa) (ReplayFast.packedGroup 6 0x47461e18588a39f15942c351cd8a3617427dac60d0ace3ed28e5c04706fd3e9e2c78fa6a39315442bf51c78a2617428e2c53f0b11470e55d86b1157947061b986e700e946fe2b281d28af71c0c3b4857a8c77132418c863aa37b09e40dd51bb8b5616dc29351b98ce6165425951b79e5600ec8c551b5825a04cc01151b3885a122c22651b186d60f928d7c5b50b52149a8d6c6350c72149a8d5c1ef0182469209ac34109d604d40c451a98a2a142432151a7879a0f1c2b18f44a34b0ccc2ef8f02a3470d040988184a34302d40bc4209895a12a423b420384120b7c101519f8a2a145c28c86431f7e008a8cec395075a331a7ccc5090a26174430b48bf925e064445f4443897618bc1b28f990885466e2c883d6a3330c7c34544438856120c22148bf917e2bba8b9c33522e5459e2689166a31713448c542478a361912121c24705e6090a8cbc5bb07c9465636391918bd246428c9c6411d3541e683c8240a3230d1c353518f815e3caa8c6c4c309ca1b0c27f518b863e05d28c4c0af02e52cde2618b36a30f1aac042518586263ce28c1c3130da20d728bac4e1066a192c8ba518180be073a3a9c7530f1545fe19a84e10d2945c619e86c506b5457e72a86811cb144462a381bc917f24bc88891710622063c0c98b49117a279426290dd22d643dc0ba88bf166a2d448af8b4f061612f4356867d0f0a1e4c8a98b40966f1b4479c48bf898a0c442d185a5117e1b4459b517d897a19f28bdc1c905ad188e3118438a2f30a9c0318f4ea1ab189486a5177861a44028bac1270d2e45ce77d817ea2e344444979171062213140ba917322bf1b448af868aa2e745cc5a547958d961e528b9c311098a05d4369910106ba140482a84ff06420cdc26984e3092a046c5a889e502da2d3c5268acb16822d1c549830b03de177c393517183262d2245fc59d0b46169479c88bf015e2cda8b7c5470375089e0e18226a1e712fc879516d837615242a3868ea2d702bc79951698b4e12f41b25167863e3ce23aac4bd0ea91c3e10282670e3a1c3a8b2c62f227d458e24a916189c613fa8afc4ff0a02138c8aec4490929456e27286a88ea71d4c221515983923f4a8abc5b90b5a149a898c4dd22614556184862f0cf54446888892e88bb1d5c22e5119863a4462054c4c109f5027e054809ea2a7137c19a9130a2a3176434a409f813e008a8a7c4a907d51e3e3ac878ea29b3c4433d514b86a21c2433e514989861a2a8a3c0b101fd45163638500a287139436184fca283092489fc3091e4e19ea88cc4c3223144f62b581d0a27713140ba51178636445a89cc7930d2944de218810ca26b076c71851198d9a4462899c6cd0a0144c62eb8694a25f137c061817ea25b0864895c547037d44a619e830f0d8a0d72893c42d08e944960568f2aa24702b40b85121a13e0faa88fc05f0045447602a80e0a23316f479c511183260c6c88c9110a23702c410f51199692445e26290eca22b09ec320511380ca3d3a888c18f1179300e5ec814b18051c9e335864b04921c9a887c313220143e61a290f8a21b159c32e510b8ada0e22884c5df0d29441e3258bb29e4f3c9c1335105867a1b2c1ae5103823605d2393c7270d2d440619c835ca1ff0ce412250fd898a42c287dc64b0d25129e253844aa1e7138c87950f981a23f5a87bc6cb21eb0cf47a050f3891213f2878c56503a11d5e3ab879c871b15b41c650ef87ae12ca876c0ad02ed43ae10c90e983ea1722873c5450c7e146c2e450e5866e3be61688ef8a1c7112432050e1807e06e286fc543037543762628f30a1b706ec0dc8509000e074a86cc4c502ed435e032838aa12f00e40de50098782425a0d8c03303621c148044eff80ba3bfa86ac10304ad34ee02f8d3aa197103420c90caa1a7139435250d180c241ba564c44115912cf602f8b3ca19f15542bf50cd86220d5a826c5152099432e1b990c9a0323eb285bc03f216d0fbe29e83eea18f13ac0c550c58a863e5a7bbc0631eed09f601f854904fa06fa7bcc08d1ef1430e0fd82fca183165c0fd50bf8a36142c32150bd820209dc08e40ed81da01d285dc46508be12ca85bc543215f09dc0df41b184be06c2848c0651ec914ee29e8372836314ec0d8508f8a7a423a844c24b056942162b18288a0ff0ef42c450738ae2074a108c271042141ae1df8080a0c315240df46e180660e6437081b0a0b7092c19f82b4a09700e4040502181620fa27dec05501011cfe2a181bc8dc31c0c3b48fde84bb00cc29e8fbd04ba1cfc37081b09f7b10fc1ba4211842206e2498c0eb12613e0602b807a9e8700e40dc4f2d80b6412a70cc0f500f50fbe0198375036210ec83543e987d2128c1f74e138d323e026d1c52f20b6013a69dc23b0ad63d4a69bc10120e63f4259ec23b0f05111e844804e888b111c22249778a5e1bc4027494380a241823adc61f2012193c3ad873a8007000c695477f85fa083e10785930e151dee3008e048edf15bc0e946ef890a23620fcc1f90a4d125e0be84591285031e3a6837c800b403c1be400381d61dec0018005078637fa024c03500f500167008497009a0fcc002805900060e4c2a9837d0e861d143a08f370dde1d9c6988dfb0a5e15e42fd86010c12380c7058e050ad6163c0e9876f044635fc02480c71b4205ec7e8477b800a125c1bb800308fe0f143bd90271e0d))) (q (q (ReplayFast.packedGroup 6 0x4a0c5df531986763cfa860c23521813f0e197864b1f8643ea98bc6c924c108be2a3822ea62b150c0df42e383d2394a117c039037d08ae11782e304554c4e2a1821ca6231594916530f8a1218fa986c33906b14c2e005801300f54c2610f821b20c300f48305307807a00ec13f530586324ae41ad530395c62f0c980c64b17614bfe19c8f3e8bdb0ca489845eb8bd617b293ed2f124fa02e297ec1310ecd4bee3048cb8a5f33edc030805507914bde141803f05014bd62fe8e56a5e70914120805f1f6d4bc6008800701713afe3308ebea5df0d1494c80d500ae0612976c3930a753ec61868fb0a5d7169c5b652e987020f2a973c3f50d29424e0fb80a521254b963588a0aa5c7146c2898662a2b304c48ac52e18a8a172a96fc06304854b760d381a504814b6e27486a88d2f192c34b47378ce61cda7e9c2311fa54b6629f858725af144c2e552d5826204ac01152258ce24892969c56b2045485690a8b1ca5a30c3482952cf800e036a966c00900f54ae695c9198a183023c86052cba5962f02932c4d122ce49942c78f86a343133c18b91a0a5972f0c3588b1ca59310d42595235a4120c5c26783710ba648d486552c789b2192c87d84830856049422e52c584fe152414152c380ca04fa905c24b24154b0626685bb0d1d4afe02e8138a57b0f6c29d422d8666176411652bb8676062a902c30b22d21dcc9024caf83ce38c2655cc6b1a86079469546138a8a15043094c9d995632740f38caea57309ec8c552af89a2462c13d868ea26b4abc700913519714abe95781e303d237c295bc5810c2d493692692a912f94ad602a8059047d499633691f51f0e13b42b39264a4d749ac58e52b38ace11f2958ccc31c76076c705529f862a09ac94f52af993e077465452ad8a2e14742f752ab86760d6a954c2c715c54a1e2b092870cbd4a9e7bb922d03094a9612582b08cef371433b8dc0a54736440a28dc8a543070c654529f841a0bf294ec18900ba062a94dc315022e02cc0b8529980f6012401b8170a52f1e143c990faa52b3f240c25293979e30740f58c24a523015c09c528f9f2e161c2b086a8a51b01547e44d278246349a945cffb1f014a2621c84b2a50f14342c352858bbe2e4a941c5db17313d5602a8f54a5033adc6f3815119e149fe02b813ea4fb002c09f527b839609023b7c0590edd49e6122823f0ad649de02c90228aff0e4c2bf52759df645fa939c4d922a149c613b8218a4df0d147824f0989063c22936c133030d485690a8bc0a4d70b3c4d25269872615e2933c6b517754996785835e86c316ec1b0510989ba4422931c1a9246d49862f48f86a4bf072c792514f893e453a92ec03d1f8d496e1268f04a483035492051a1822e468292cc18b0112487a92bc06303a549565d88483174d494e047921ea4a318f4141524f8226045c011524d858a2b8a925c4c707c949268da8188a48f163c10d524587a6487a820c50920810b0e0e182c31c51490e17b82ed03f149060698022a47f0624786813ea47b093c314523b85020a0c422c03f0379210e42188450a4d48e62d189eea46f093401151fb80b247ea908c6572421440e267831722060dc40ba87330ba648d60898022a46709049168244a4630f441e981faa45705d4915817683f33c640fc82fca45f00f439f5227864a489a816c05f205948b602f9022a45700ec05c522982ee05d401d8fc6a44f0c8c5175225849e0bf2911c3690789488628685090cc5487e0c4818b00ba036a90ec019027d06be38181aea0e30f3483883c4a43701640e75219811e07ea90bc26b05f9485635d8bbaa42713b41a486a88bdb17b429352118ca6149a900c4cb240110be217844aa40b169c902520f863602dc10f520d8176062a905c34105f9444618b82830502045c8885209862e440a903c4ad07c945f62d0917ca40b026410250cb862e05d22f1c5e30bce149a20ec41d21950a661cc82988a57155429546e18a7a1b826d1c39f1b45428e1cf90a28ba700242e95151866645428eec52d239146ae02391dc88870c24221508f89ba46aa015c02b211d0a76083829ca3ff13848ff50fb865e43ea29dc0330a7546f62a491bca2ab12ec8aa5171862645c2564c031159145a61859168a1db0c6c87651038996440a8a1c4c32285084601e82109fe30da47f8436780a20d9a901c33b1fad2cde1898b36a33313448cc477980ce1de2900c17502ee02247a551ff866a1a4a87dc4d921f547f627283430d4947ee02a8242a3f31b7c7c34bdd97ba12ca79fc6cf1e7d47de27386d309fd47d627683490d49472e0c588bea23f09041228089223d348e2298d22a12b133c0bb476786924252170c5451f4d0a662a9852f1fbe00a43b487671e6e1d041ba848323950a5e14c82e1052d0fbe79b870307dd47ce02b8f6aa3e331ac6a481e31a7947be6958d3d03b631aa8f6c123024a247a8f3c5690bdd3e7e79b91e6838b3e7c0e251eb80ba03828f4c0b10b913ebe00b8faea01b184480651e78a5e0dca10ac03d0429474e29f91d2a3cb019423951e38eea18c2432c0eb07ea219210ac547042a06f28f0c3c1078611ca8efc5670be547761cd837ca3b7076c03a44478ab218041d581dd088d476684e83728a5714ac0f1857ca3af017c070507380ce41ca432c17d10c9475621e883ca3a718442c344438222110a814c58f2051) (ReplayFast.packedGroup 6 0x22cc6138c4d8ce619b499644259166307c62685fb2766307c10a8425276f0f745ed4425983e0fc44598c250a5e0ddc9d48b2f07924edc1b98f3708494ede10a802d17b510961f8855727521d0c3a7837d084a01040719340a76722cc60f8617189b0fc433986710346150c626854307e219cc33693b30b92309c9dac3db0bfa2d5a9d9d3a90b022d029d8c0f52681313641a852697bb01341f9908c931b263460f47dd8fba262a4d9cc4d042a2f723eec5810fb926364c683db07ba26ca857c21517b526ce4d98bda8fbb1f742934c3ba72a4e6a4d9c215184d2636459899283c330440f08c1c930326cc4c04987931a261c317896e93074c2c08e4981930625f43578980800b2f9c61d804d0a5e00125a6c03f215d1bd637a816a967f2cfc2ed85df16992cfe5a185d9167d4ebe1d0839517a130de5e983ad186d22ce25884a507ce08541f24867a69e3eec459819110cd4ea69d48c2127570e5460f53a987264ea482593aaa7534ea407683b918714eb69bb8c10a3c7187c8f153ab97a24ea61d580ed075a2f5c1c9904b80b6412a076c1a30a8603b29d3c6710cde15b49d34e178052385a9bbc6730ce20da49bb531d8ce219bc2b7865ca17b00fc85e51738ce219bc8b94ac987322b225eac3b517a945ce2b684690cb930061e6846b02963002528c4e122e503b6339867106d24c72012c02501d9292e52885d714954e9e234866697f70a3c1498bfaa74b0bbc17a866d0cde0d5c36b53a388d6435a9d0c39f075630da9cfc601185114ce284865c838f14cc21e83db038d47661ed853523b210a29c2c3132709238e9cf88e30b4e23129cfc5a50b4623229cec31102e107162aa81c4a737062445f539989ce0cec0c4539785b60ad2830c27920c14e5602b905699074e54678816119054e560b4815d1b354e4e05783e8a3b7076471d4027804e476a7d5c55d1f554e46664814f19114e3e01981b2a71b06b41668df8a7170c4495f538983ca380a9c3c05903a525ae2d2896aa4930cec92453858da21a2a9c1c2491f854e0618986cf06c14b762b183888ea745543178752a557017c8df5267866a05fa196c6b724cd049e19681269713135c5c4510986224aaa21bc3332211095612a8436a33f14248cf511fa5ba447a393c32f0e4d34de02e8d36a6ff0c5c9279263050d4df61978a24a6f311ac9bc537b86520c941918a32a6c30da40d2936099d733541d58cea8cf70c2c33d4c7181e603ac638537980ca0e3a9bbc5710a4d0abe1578472a6eb33141cc8cc687373a841cd8ea8a6cb4d8c66a936519d54dce18c868ea6e3006400580b8a6cf068c9b3536f89a21a3a9b6c1e318214dae04782fca6d3493c0ba5363a6c63b241cd8ed6a6cf069c10d5365873233829b1c3a707663b029b0c5712375402e2a2900b0ba14d7e2a0854305014b0618c92aea51309ec96052178c962c528e6c319235a1a3a631c0f301e2318a8e3cdff1c5e076c65b5059899a0f92127c24d049d390628691cc849f0be4127928885070c5c93182830502068c9274e3d899e0f9270fc0ab0045383e2a390969bef14248e34df5a4260d2482c81889be70d0c3544d8385e20ba41434cad849a0a1a652c037050d01fe02d803900fd09c61389216994319bc1258d82993b32946568ca103ba07a464e4cad994a07ac0f08c9c994332840f18df2994b329465681d903ca3272656ce3d03b6332a652ce0f1bee077c6524ca39c3e328c0ee81e91959328e65181e31be9387e70f8ceb03b639029aec54f0af94d6e17b82ed050d11c62388188a6b34d647148e3103d632a29acd35919720784658535983c6077c7295353a6a62c529abc05d00be4a929aac317246f3c6491b82fca44b016c07e50958a2a142431e47d5815e42523e3c3170a36486491247bb8f8e1eec3aa87d4a6a71204587534f9f76064c0ce8860a58b0b3c16288709b174d3c65b815d1b1549469629250a6a312142438ba2a69f3944658815f1b0d4876008921c89b7132c876412789b6049c0bf534d8a42143c321534b843e00fc895422983de08a29a4d16f1fda0fa29a3cf1f0cf94cfe7f690e102e14afe26581769f5f4cac7d785268383151c0e040d781ae4afa932c3490cde0c7c78c9264855b0ab499f4c6581e203cc63252cd80aa4b3406c52cf80124b3a9a2c009000e03629a1d30b24fd4d0601c807a81af006400980d69f5f3ebc00e80d6a67f041c3128256a6774cec281533d835a2692780c33706b919162a286448e631cc487d47098e123e52115cf0104554cee5de8fc0a49313ac9245339a2aa2e0299bc2c916394cd60f18e3a8d2f0cbc34b5333844a38ea998c03f04313c9e182867c86cb3c9c1b2532f886612ca922c4a924894c6e284931aa5d716fc907436586120d92233c51508cd48e6004801902390b9e8c591b70239080638682e704b608025dec31102512dc691c8b71141216945de5239a5d6168491c52eba5d62812996c5470b914cae00d801501ad4ca600c801301b50a5616082949f1f1e2c7c742bf963a0afc5715327867e3c9221bc4370c514c069808ae2a27f18bc25d8111227d2e2626c84dd17111a5e26c8696a2fb0c248be531b8a1617e2942d285263629f2942d28514ee4c962eb8a62a50b17649424fc3824a3f0a991c25105694c8619d931f861e0d7215fc2bf15614c762b18526a637)) (q (ReplayFast.packedGroup 6 0xd0c276818923ea0aac042435b85a20d6a3d5c80b08161eaa3ffc6cf1e7e021419b92b905ad1df628785210c7e482431e4763815a03ea3a4c31d0b7a1a2239ec1ad1bf10e9e2668e1687370e9c1cd8cca8e070dac26786dd815e0f9a327d125231e1732316c021002e0a2c162864b024a04fc6e9461f8d9e17762de91848b3f0c7c0bc43b3899e46221d3d375074e0ecc74f453b8dba4cea1b6c30522990d9e1848f1122a90d8e33684d11e1506ce12582d1066e0ac20cfcf0b189e0d9c21d819f09fe124a0cfc45105de001417c8367087600840078c3f08822fdc08e82811f1a313c29c8369189219b428b801706da3e6c1c9848d1092215c31685dd08fa31842ad861f033e1d0c7d590231835067e61f8005181e00cc0cf866d0a3a143c1b18f370e061d8c29d81b30b3e0f640fe85d118b5187e2ad828b054e193c60d877d0e923eaa2eec66f0a2e148432f82d10a0f06744094367989e20f461f8005181e14e433785170a420d9c12c8f9b0726122c295865d0e76478c63043678ffe0014607819f187e14e41b48c490cde147428b83630042005c290825f186a3e6c1c9848b0a56197439a873d18c217d43a0855b0c3e0d9c2838c05027e0a9c1458c1b00a606847d682230bba17e462e4f9b903e0da46248395187d3e360028c0f0042003c12c8263023a2fda627cc3f06da112c8ea8c4e98bf0dac1b68c5f09653a0e3d8840b1061386642d86b110ad385e1b59196874b13147dc87d30a020e943698191102536f635d8812901b130c336836b06da20326a0c18f03321f12698c3f107e6350262bc4c517c1315628e850f182e300677985ca874b0e9428785170b0d1fa63ec80bd0ff51f963f288270b4e1fa23f2c5a10b461f921d2c3a518012f7e5ef8e6e98a7138c23a4c4d8676431a1d8c3391f350e961d883a507523132628c4c509f931361b4839d076a3b0a625c4e309f1203627384b28f9b20340c887cc87630e4c28b850f06d20ec462585891dad312e1b483b107563b021d8c3930a2e143c2c483b098870c3c82943b1873e0e5476443a58726145c287858887474d8c1d283bb07623b0a1cbc3970746335a60cc3450315305e26091b09803488c40f4bed89ee13d47854be986921b24186835c97cf2f9c411841510612f9e1fe8409104d20ae41583fd10692f963d1840b0f952f8633784e51e1515261f8854897bf3a0c22c8dbc8de3013c1d586f085430a8483445938b1e164c1224b338a12144c2e649e3862244024d9c30b0b4612e433e498d862248024c2c617043a278a459c8b311e925de20a8409165d22ce2bb895a8ed712fc27d4579810a0d5c18986d48a930e5486492bc8a5700cc1ba44f189864e12212cc4307e2315a20bc64b1361071e1f983f117d103b620b8b74800b13c421280670ae203b4002806b038e3d5c6008f44838f068c278842526ee15242949049038e03b4002806b11664ea43028c1f07b6385c79b8769185614ac94982a9185a15442bc452b930a47741e691731859109660f81c72752001427880ed184a181470b8f370ed214ac60841c7984e071c10a93b7183d071e60f84f101da3094002802900d613c40768977079a22cc9d4852f1f1a3cdc3b481c7084a31343b585fb26b9109629781c7275210948678c16884b071c27893a903464ddc2a48c5923ba10924bbc8b3275226140e3c4f101da00140d18c25184e078c2a393ac800b00140e380ed1841071e0e384f092630fd45f244f1800a30820e3c1c7184a2f3c2788c270ed70da433986710346151c2938569185113c660f854f0c024ea429784f10af21da479b804f0ed612c425584a5095e26ca3b5d3a90a9e180429785790ed23cdc027876b0ea2016c01c90af17c238645f383f5126113c601c93a909560bd41df82b92735071e1b488b3275219cc33884a5095e068c4bb8bcf038e30e462983db0ad2149c2a48c55131a312c225843d189612ac25284fb09e22d824c6c4ab05ea26320e3c1c7183d26361df90d12395071e01c81c700b641aa0e3c1a3038e4ddc2a48c2b0346071c9bb8549095e129422583db11662d9421e8c22838f0f6c01c836911664ea43398671094a12bc0d18c290ad2149c2a481c718322ccc4c68c149667306402d84a5095e0efc82b8bed089e42920e3c05b0aaa30ac0e3906b1845071e59981c692ef2f3c45993a918a215244bb4b339e6e2f7a4bbc5fd0baa167425284af183e185c61583db16660efc4bb8c2298a300e42fe85d50b3a22cc17a866f03464ddc0de8c1f0c2e3c941ed8b7914b2177c5ab4bdf8ed234c24c6c44b087a2d924bbc44b087a2d8a212d1731d25001660f88b30ce619c40d18425000a150c2af852712ee309c1ed882a92ef19cc336860b0b91001660f897707b60f740028c51042a2f7a002cc1f12ee0f748578425183e25dc1ee898d0aa60f6c99685fb27522f8c1f98004a65b22cc6268c51131a403a4bbcc25116625dc626842506ee4ea417d82ef0cde403c4c68097043e4cb401c8f2103794cb661383c90c0a2cca807c67305f60bd433785ef01be15ac11f4977984a10944bb85fb183e4ea42a9852f131a403c5f1498d967a2f6c608898d03c64cb45e7500fa01e2f724bbc977183d4ec62b585f892ef17ec9d48c250aa625da996c0552761109661488b3183e0fc421293b526594ece07a8048a65b) (ReplayFast.packedGroup 6 0x102a00bc4e50d41003e007881f06c621241d2800f002e19b45f6801c802f071c29280171b7a213a00bc1c7001e143c1b18849002e0e942908369092a18f4271819e802f0e9429284f7002d067e262819e86d30d8c424800f038e149425f8be10dae0da427387cb080a1c0c1fd882686d312fc7cd8f0a838f071c4248363801e1c0c20141c7801e0d8c36683a509ea0e9c88b870317da0bd417790d906d20dac07a818b038d0da628e850f0ba20e9c1b4881d0f5a10921b5c3690ccd0d8e1d383a5001e147428784c5222e1c0c27f84e3092a385c316401d874a130c27f84e3231645748cc400f803a003c28383a507860e9c30d83a7074a2fb417a83631fae071e0e387ca86c71b341d284f509ee0f0c1d3851d0a1e0dac07a86170fce3cf42e840218a5e1bc200ec5070f9a0e9429284f709ea0d8c00bcbe10dad003e28385170a420e94246800f231a19740108017101a04ec1b483a7091e1fcc00e82e701fa038482d864f0f961fe47568ce702a237823fcc3f11d7633f40a88dea801f0e9424787f3001e1f363fd852509ce1f344094281894a12ac27f400f8a1e148431e83a50042003c27b8bed05f20bbc0028281023a05d23f9c52506d20b6c3fc83c9078e1fcc308880517da20d41d3836918520fc461047cb8a4a1f2c40548058a4a212460792c10db11fce29282db05b21fe41b483c70fe6316c402884890130d0c3534805874e147428791170e064ae431647cb83221f2a3f9c1350fe6200e27387fb898a13fa3fcc5170a1e0da42c383c88fe7482424945078a4a141c42447d389da1f4a3f4c49f243d1f1619b87c48fcb0b447b747e389ae45423f0cd5326663a623eec3391e491f6605682188fa71b147be47c585a242223dfc33921991ee672a938919751eae14e82fc8f131e243d581d9195d1a8e19e86a28a4b1ee42928e8310911ee68b587b88f7708c415047b98a4a20ac42447b18daa0d723d6c81b0fc6169c41045258a3a143c1d285250da61b4427b84f50f5a172c60b87e5184e3c2a3d6c30f074a149427a84f70da21b4c28e850f0f5a3bcc2e447ad9e161e9e17d8d768a4b131429247a58c12180c771477d873e0ee466941c7838e0e9c1b489311889199e9d78c368a4b1474287831102ea1494333877d0f4730042e4477d874a143c29084f120620212333c3112202199c59b877d0a4a1e8c41887b118aa100441347a3803a005c06d9203074e3dfc3d187b90ff620e43f485db0f751e8e00b801d01b6480c3d287ad0f761e8c3d380bf0f7d1eee1d386071add1e8e06180c10f451eb63d2801d002e036c1d388370fe61eb43e586ad017a35ba3d2c5d90bae1fca3bec52522d6445c28e850f0b9a2cdc3f28667874e3dfc28b85211e820bd419b8f0b09c6199c3278e928a4b0e9c28e850f0ffe149488b87030c5b174430c45258c5a3c2c27383a513c60c440ba83a70c3602141ae8ff7216e0cdc292464f9006216c32588408a4b005c00e80e10a4a147428b850f0a4216241c988350fba005c28b8f53074e0da43279003074e0da40ed8d311c59193e00b85171ea6200c95087f88c5b0c4417a835c874f147428b864f074e212462b862d0da61e92316c3a7109213143dd862d0d5613fa316c3a71092315c3be8819098a1eec785800505f60bbc316864f0baa1f4c30688230436305c3e287e1101245fc78f87548fa71df41d38849098a1eec785862d0cea0e9428783690a42067c61f8c49072a1f4c402477d874e212426287bb1e1618b433a87cd0fb21ac4411877d033d208e1d38849098a0bbc0bb8c571046001417d864f001e0074306821b182e02e23ecc3a710921f3462b882303321ee23e9c48f0c791f360c887d28f770e9c4248c5709ce18b433a882f1026134c2ea81910f761f643c2832922711eee1d3884909ce18b433a81911a821e8c88b87030f751f0625d842b02221d4a316c857074e21242628c57074a193c28e85170a1e008400b8521101a0d8c18f86cd09c605d434585f9027619748188449269a416c40985170a4219743e681910fb218b43e0419f833e317a417c82f1c322062417c6b11025208e1d388490a3a145c87c85f88fcf3c2c17782fb0f6f001410c47ab9c520774729440f81c203f20eac30f03a9100e2018823081e2072201c3fd0806206a1d3c3a710551e964f185f8874f0dac1d38e3c8817034460c43a78e06102c32783a70f4a1abc3db47a58c9e303c429440b8f56193c2df859d074e303c38188530f6e20bc3cb8787097219f418587a508161f9a417c5d522fe2f9240bd34722fd1eae381864f0c1a0e9c6078bbd0f56205c42e86bd1031205e35b86af102d1eae32783a70b3a16fc3068bbd0f561edc25c882f0cf91eae327860d177a303c3c287930f56214e3dc840b10711eae2ea84d70d2a0ca43d5482f860a0c2c3f047ed85da0a9c11f464fa55a315c956851d0a1e21243f6882f0c9e306a417c84906d641645f347ed9092147428787ed0b9631742e447ed86d638f45f347e58fca214c3f685a5105d3a0e0cd87b49c2f4664224918a9b7b36f442b4d77800a086a0eac3b103aa3c72630c00505f60bbc10d4c5d86d6133c05b83e698b7064c3e9415d82ba35da627c0d11259306e6078e830812107c3d64c0f833a204c602c33d0d923d025fbc2d701091ede41b840b0f6d131e263844e907b)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c78c4ab982b231d2538cd8b02b605940b38c789497058c0a58dcc948f10dc77a8f9493970bbc0ba49c7898244824e0c64b05291fc6006801b22320d8405c47c98cda0c7c78c47bd8f921ef405f87f08f9302f406087c8909b20cc2eb884c93370cdc4c6c3111e31238e40888878d7a215214ac2490529166e2d488870d4e127c2548f3905da166a443c2e905e63ce4251859a8d431b9c7ba46558caa1a8243fc5e90d511e9e381892c8c9f238c43f88830b42221a1d1c2450c9e08fa1cbc3a326ca0ea41cb8cd28d3f001417d87a70432183434f498b8676460a4c2c5c7241d1c9633484bb0e4925d6273881292df0d140688184926304040ba48e9868a20d242ec0c9001d212618884c521b221240ba485b83164a743704857886a04b423b48538032004c141484f8caa19440f04849a732207c901484183e208fc78b8369043120e627286cb067a1a9241bc4e70e651a8627486a0906b139c7eb800f031120c618c868a84bb139426186a504ba1a9a012c3ad004920be8138f35078920ae153921a8427083410982fc904f139406f429185220a3471c428f9b8e0a3c6d84823873e10843a6908c904300a41d680452381207e044803b001d20760c5852b85d205da12ec5671e72163c12e443f8a7a10fc295481b80c20e2a40cc4e320e9204e26084fe901b198c650865c9017164404683d6801f003c77f4805801e26323fdc00f24911fe600793688507003c14147f3801e4dfa3f3c00f23991f3600792628f97003c91b47b5801e4d523d6c00f249d1d8600792d48bd7003c2f5475b801e48d23a9c00f22051c0e007924083f3003c0fc46f1801e490a373c00f24211b8600792008d3f003c88f464f801e3e9a170c00f05c118b600791568bc7003c2f1457b801e46d2293c00f235d113600791ba888f003c8d643ef801e3d2a04fc00f013d0d7e0078d3684ff003c7d9425d801e0d7a0f0c00f0a4d008e0078022838b0e7c8438bdc805f1b3470b9132804f009c3da802f038a09749d093a327420bd417c82b1274e07841d58c3c83c309fc5fd82f505f20ac40f0897a84ff0eac609425d804e1ed413f81c584ba111c12e83ef0f6a12ac17a939b089a01640e982b9006a0bec1778005043215d425884a50cda0f9c6fb81c5273e261212ec25d0f691136339866f27610fbe3da8f5707de3e741f784478f6a15d4013929313150fbe61780270f6a0bbc17a825d06ae199404190f9117d09767ab93a0836310ac25d8752805f308c226802f0f6a009c2bd862d183e30740f381b104ba0fbc14c8c2087df14c43368bd317b21b847ef82590ed23cdc327852a84bb079c2988671095619bc257844704ba1da48e48761188d097612e83ef17e5111e0f3825d036214c4252866d095e1b847ef82590ed20fbc2238bf487df12ac17a939b020200dc1f7462d800a059c605457b9eae00ba226c7b5005e0ed47ab839f188100be3da802f0eb61ed4013827f83c2262a12fcf1f23fd00be01380050f6a18b412f827f272a07842fd869f181230445f785310aaa15ec017427f85ea0bbc1ab81e109560be4158818904fe113434fc3b51861113634f828d076a2ffa13fc4ab094a25d4474819709f625e212fc2f5004e1ed40f084ab1876009c00282ef05f209fc4b7844d04bd18b601393a5185d1136252866d095e111e226864084c7098c22389c10b42271a223c5a70b462a62131ca9d1396169455c4261806e015c080813f1fea047212fc00504be302c606826117d5097e619825f04c62fc221ec53f005507160028c0917b607fc613407d8c5a3082025c56524ed00ae30885ca804b00ac3738024804f00143da80270a623022013c04b0e0610f437887ad0f6a4db4608807d0eda1ba40228005181203cc013407d8aaa4e7c2be404b979e1ed43d6843d0e061bc403e8005182230246148be3273e14c40ee82250096071203ec055000a01f407a8c111812111c614407d800a01f46088c09185200d4223cc1f088e2f6a3dac43d18491eb621e87ad18491bc625582f505f2309460887b50de20ed4868856918462f8c8b99379031630b415d8bf902fa0a4c48f47b5984a00146048c1103ba262a3adc3b917a91c0e21e870309560bd4612875b23961eb61d58c1e8eb712ac17a90d11a761bc4153939a8e0710f43818c290eb630841f88b408eb71c0c25582f51e6a4e6a381cf570de34e84612469f876a3052333c0592075193e21d8640887b30bc21e856523a6162c25284b107ca183c7ab8c2918424eac6138c1f07e20f6c597444b80661d6a21ecc2f0c9e158c25884a5095e199c8e98fff08960f946118c27183e30ac1ed83a9087a2cc2333d1731ffa158c8e984a509620f9417c82f5057630446138c2d183e2fe41ed829315a9193e6178c210b16183c30885250c5b30446138c290a92307a292c005181114860028c111812076c5e7451d8a3a148453885d714e914862ef85db176914765c88a610bb22e2a28bcb3f1496291a287c1051e1a0ba40ba4507801e46dc8da44878d3e1972242c66d0cde1b5a101c1ad0405109600780a11c3d100e00780a71fdd0e9e7c88c79028632221d2c973059625fa1b5c36b133a12144cd436b890e120c4d0419fa6a6067a1b4c00f0a8e3e9a1b1c00b1ff1071e5be86b715f1067e58684831625003e00787b50a4a0664409401d89d6) (ReplayFast.packedGroup 6 0x4ae416d401f803e01f418787db0fea147c28c81a5001a00540d18285226a2f4c03d87d7181e1eba142c5190a22161c00f807d061e1f6c9b3851f0a3214440d285230346182c3ee82850a42263419d82931f5e1ea48f74293803e1f6c0d282850a42263419d807d061e4d9c30587dd002a006c2074285850a007c03e830f0fea003400a8081078612ba142c01f00fa0c3c9b3880f0fb606940068015034617c4958807b0f5e03d43fb860b0fc106a62629054803f1f6c28c8511034a069c0d181a9003e250c16d82d904e63e0c42a8c2f0be24ac47ea826d0b120f0c1e082a308f1007e14281a90fb6146428881a5034e005400f852303463d144a182db05b204ec13d82730516201c1498e0b1c7617c49588e7b1d363724406855d0b123a741c983c31cda11642258e84900f250c0d487db05b609cc16c85190a2206940d18c0110aa201a4a1c1a912861f6a142c1a90fb60a144a1c9430cbd2f963ed81a5034637f471681d91c9d250e0d287db03461e2428c8511052621545f2800d003e2ffc08e42858352069c1428293185e40ba142c94310aa0a1480e49438fb6146428881a50346201e2f892b1100e1622142c2d9055647f20d4c43f0fb6069400681a7002a068c00d81a90f122f4c42a828505b20d0c3da42858fb6068c0d282db0f1106a621f8c1503521f6c28c8511034616244a183c3050a20443ae8bf8835306a40d1894305b60c5c1434c15887e0a4c42a84e518a1250e28c85110a460a4c42a8be50c7910fe6c887db034a068c958865f0be238ec70585190a22005400f858907260f0c1e08e6d1d0a39ec21f80530aba1cd43a0894306fe407c6e48451206a3a72609c3331e051ef622284948f671b7c74a47a98f7a1eca3d0cfc50f5206443d047cf90221f260c887d08f871f3c3e145dd8bba1f22608c07d1021303e2fc861a981b12fc24a4c0b89ce3f9a40ac2db1cb1203e0d381a3208a01f23e7c19d0f9e06443e14807878614023f7c3170fa908b60f7822c8fd720443f58846844308840b847c38f86064c40747df8fde1f7c40a880703de0c2c2d38fe30ea930267238e2303b633c2600c66f06863c6242ac85510212ffe288800d002a148c00d863d05052fee18a8ca091c7030c467429391c60a4c4074bf9834a068c59f42afa0920aba5fac61b0b1e18725f9c48d1fe52fc60da87cc97db40645c840d780ba2fb406b4bef87b64af42fe8e1497db036c0c0936a893b12f41e7849c97d70c7c9b74be78a8214fc3434be589ca12fc2c48587091e1b1c27c452b830e061424f852a97c7002c003813e92ef26c44d786b112fd05166c981451991084e00282128837106c4bb4be185824e0a3f1c6b30fc5166e360859a97bb00dc7c048198912206242bc4eb10ad21fe1a3887e90a7002c42947e5866e1f922f6c6b50bd92e461cf8bdc966314f49c74b2f89c2499a17dc2f305f5202e1f0880a93671ae44d94201860e08024cdd29d247d21762a191ce909b487493e472789b21c9a3fcc3170ff1212e002929e8de313b46fa4271800a09c217dc2fb0de1210e274884f0d4920fe19b8f3e84fb09f410e4833a0362174496482d83e24baa12ec6c304b9200618e85c722351fde006801f0fee440419c869f0fad16f618e85bc8feb069c0d4866f067a0bf23f8c34705f91f6618d87d88f5f147c28881a7034608648f493668bbb17743ed46438a7a20822f8c1a5172238ec0ee8e8c8bbb0ba42f885dd0a3e144441691250faa173495782da8be31774892807c8bbb1ecc2ee88110c86038c3d745bd8b7a4d9a2eec0e3003617c43679381062613442ee922a8be3190c59787c90336038c19c932b0a3e146419e85f10a22148c3fa87cf1086212c05e85d91a991f5e19c8b308c87066432186d11021190e8cc87c9063e038c33685110a463cac3f88811177a266c0428339067a4ae432190f30fae20cc42688010fa220fc3fb80c122e91f5e0c787d697b70cfc15d4b2f8cda2cba3f8c6cd0fe12f669b391d317a52f5636391f490ab215442c41c587e60712443c4e7031121563588854907713047dc482989ca46523b5c48d0a01129e3b584bf094d1ebe0cc819d0f5d2096124913e8fd71adc42c464789ae1a522cfc66f06923c62149c887108d0a46268859e80fb01f419b864706720cec00a801f027206943ed87d10fee070c0908db0851f1fac148828f1b6d0a4614982911c511fae72d82911b8d12be2808855095e211a323c64700f9197e0d281a31c16476c72e4647866e20022e5c60b1c090f962ef80c322e901f64c6866d05de0d7428f807d087a2f5203ec98d00fa211c25884a507ca20a41fe8832895f1abc42c407d931a0bbc1ae87eb00fa14444c6866d0962129428f86ab0da6009c2e584af07ca2092257c5110a4619b431f84ab094a3164323883a80fb2634177835717b214642888589131a12ac33784af034a148c168865f0fb630b442c88010c9620fc8f085208057146428885890b0e19b428f81a5034630242908c2f0782183c015807c97b326345eac7db17a706940d18c2518120774608485189ce13fa416c1a3034a1e2428c85110b0d209641288510b4a20b2412c5a70b4620920ffcd0d03fe381a41dc85510761ff25dace071c6e076c65f4b918346382a59fcdf91962076c714483b8c5e20ea598c1a703520c3c17e4b2f8676)) (q (ReplayFast.packedGroup 6 0x233a742c8d711ca18bc44f45c584960aea2d9c5c50b66007a076c41f01d93a0e194833326f9391e0518e469bab3adc6ea815319a1391e05981a68c53128c04a4291806e0a42219c4330c51388e00c843521dd34d60518d349c3f0c6c25084351de205d4059811c9c3313ac1a2818b031204b42234d919b2237d46c884ef1f81385e4a7862f122938564b086b912b5381e4b186af12c121a60c9886890c7064c4314df5832621aa6decda5118d3646275831b1b220d140f8818b0312034c0d380b3266205c26c9c219043a14fc8744d919b2213ac19d8189025a31346de8d9318b136f619d929d0636036c92c80090ec24e726c9c4eb06760624096929d253609fc92c8f31273a12941364d918336067445a482585822092115c5df045610da6c5c337263d35de78082d69adf004c003811c930700dc4c14d418032040c8614d3b83c218625edc1cb17b534de12882ba9a6b02cc00d4d318bb63f72686c50d2101339e8739308995f10dc5c64b5f897612f45af4c5f8d56278a5d1cba3155d30fe1948c3e982717646094c5d8daa3d0262dcbe51e652e8e3178ba298b30cec8664c57893e48a262ac5a10b4627b2628c083193931261658aae988f19c47b84c4595c204844a947fb898a1fea620c6b11771126e24d819911b1126e46c849b031e254a2b6c56d20e119e618b8c2e893730cc2de8b1484031e1c3348f270cf2126c1004c3f864a29d214ac32b052930f692d8239027d30ce6198bb0987703541f74c379e660dc47df80a50a222122619c19b11b11ec618883390f6130c68c081cf00c6422a617c4c521b205d401d8c2d86821f2c0448fd69857462c3508f2a98530d7c3ef461f89a2187a613c6cf184b4ae40424c23898247da610c2db056d307e3648bbc930b07c44c24c1d8da6278a60ac56d1829306e355835c982f160c30e4c159e8a0e440308766982307dc2884c0f909e062a600c3430ca61aa22cdc5e10b352ffe32c887e97f31b7c99d485b867613ac42d8c4c831b13ac0d3818c97df2f642c34be5814a02d400d4bd98a8214fc5f54133899604cc03e91b28dc30d243704bd389d610b42658187031620740d382f520bd29960f78c12931b3ccc35090b092870c6c891485989d6213c0c38859103919562f2865491d313ac626833b1e56462c42dc6a10311216604e81a68e131c243aa4855886a04b408990ac8a5714ac427c0cd0192006a424c345088e06123e8c8470682132c0c2818b025612a420187d11065211e06691a290871aac5de4835a3e603f2419c07d20851ff606687fc903f0c4419d85dc902314448f9480f86760a4c858429783860a5a403d01d1e56462c350892c900b138c05446f1925a434437847fd819201f41d947fb86363d340518175016617c212ec34704b91fe61a1825c8fef0c347d447f58fea030405e89468feb299405f89068fcf4b2c3f386bd0d6e2f323f3d2cb0fce2ca23f9c20b04e11fae315867a8fcf1abc59547e1a546330a3efc1f105d6094410d8f17007a006a3aec75d074916be2d7801e8fb70b041628a8e8ecb01843b247d789861a3a3e8c4031a6a02523e7cab1174e18bc5e047cb89ce1f2628881888f870c0c1a8450f8a1e12ca3d7c59d0d56459a3d6c96f0a2d1ea65f182b88f4f484c1a192db06c51e8622b84531b951d8600d811d01464afa3adc03f26291d4e12491648e0744948c78b3322cd1b9e6e58dd308a63732318c5450b22007a296c52d0c61003600688428dc3003441946a1801a207a32fc00d0d4118b6006884e8be3003447445eb801a20d212ec00d04b9178e00687a68bbb003442d45bd801a2122283c00d0a0d100e0068402884b0034212400f801a003a2cfc00d100915ee00687fa8a4f00343fc4523801a1fca28fc00d0fcd146600687ac8a2300343b044af801a17aa226c00d0eb5112e0068752888f0034381440f801a1b9a1f7c00d0dc10d7e006862c83c300342f141a7801a15ea0d2c00d0a4d068e006844c813f0034223407d801a0fba015c00d013d008e006835e803f00340f0401b801a008a00ac2130379003600d8015034e00340d287db00fa103c225801f00f6148416d84af0f41007e288801f00fa1f6c355851923a6068c0d3840f05b63bdc015844b0a3e482c3e7451180fa103c16d83170fb62f4c03e840f0a220b6c22581a72416007c29186cd002a00340d186ab00361f6426287b50faa05dc19f80970f921f7a291c07d081e0b6c225801f034e147c65085dd0dad147e03e840f062e0b6a288c7db17a601f420782db089601f4207800d034e005400d87c3095f0d043da444b80fa103c16c443f9b6207746df407d8a3214440d287db03461e242c48393003e161c3078611001a005403e8bf91bf2395472b807b0782038c7268be507e22fba03ec7db034e068c16782cd10221ff477b807c881f007c3ed851900fa0c3c5ec801f06a62632149c49f0311065e26284fa803f065c2ee801e832f007c2de807d10221f6c0cb801f0b7a01f432f843f05b609ec8cc41978526007c2de807d032e1a4489987ea832f007c18f8293003e21642cf91430fa2065c4234293803e16f403e87db0526103c0d281a30f120b640d382db0632328430d851f0a320034336801500361f2c19f85f8881f146428891d08527007c2de87db18220a4c1678bf88527007c2de807d050b) (ReplayFast.packedGroup 6 0x4c8c08e425384a6311c2dc835f03c249ea3efc7070239094e0f8834106363c5c63080a304a60bf411f80d50fbd3a6e0cd88e6896f12dc74d445d8c9611723e2c7c50fca018c09d5069841e3c0a26ac49f09a93bb619d80ad21da4e7424f929d1ed6062225bc4b7082a3bb2657c0d10c59317619b912518b9301e8728a20973f19b45c3cf2b236e41ac04e851112dd12de25b8fe2970b061c07bd1f301ed2a9e90b8ac48c5b0d040c58185093e420225bc7ff096e18b43acc0d1081625bc24f908109ab20d485844b7832632bc316931920d212dc26a83fd1741135698c84d507fa2e7a26ad0690eb2482426a8aa7024a43ec32587970f321e1c37187551e1227fa553c3fd15b51d6619d82d7219912de18890e5108e4cfc80184b7179a0ff455387c1170d12de26a84b7170a19ac5cf8a8114222eb455d89af079e10dc21581ad0f3a301c3ac4b8587fa2a943e08b84a10f25844a787c1122932be4a9931920d22ee465787970f0e0ff44fb8755171d420642387d10256100c2fb80f7006e05ca83ad1b71f96462a835cf2b013a462c18f84d10682211c201807d0a4e35042d48f02a0d30cec05690ed273a127c95d81890192003c82fc03701fd32be6578a72a0b706b42d18e029b231acc5ba47ff8ffe36440cd905b003a231a82dc1931b2224f282cc5a51649364674d8d910c5941160d68e02a06b4b24173495d91f6169c4ae4fa9867e3ea2486c5e7121907360e68242843f0cfc18d81f1015a3c5c10f8c4706be078492f4feb8652258a08cc119022a3cd606580cf00351afe55d875513910cb62778f35065a1afc5e443a5874a0b347f5501fa1ca07c4802501b83e209c4802500386224e2c7df840284e302b41384fdfa4120b5a3ffc7ff1fee3f7c80f87ff11993a6e0cd8e9a9dd7064c0cd886a8fff3f7c3ff9003026a3bac364901aa05f064c48450039fbe25543ff4229865608a24aac193180a10544ad47ff8ffe25547fbc19b118d218e0cd886292ab25546c8d01f1fbd08a60e1822892ab1ffc466c193127921a6277895510d11ffe7ef87ff1b22210c0cd83fd1fee10544664ff787fa13ac40f813511d214ac20a8ff68fef462c3368311066e1fdc38382e69b2310543ff819312b51ffe3ff8d911e4f066c4474d919fbe407c0c989090fff3f7c3ff8d909c0f021495c90029b233f7c6c8902f177936460c989630326381c6c88f26a05f3f7c0cd902f1d36407e188901ea05f064c6c8896303261aac793c961032623f43aa8f270f0907ce0f980e09b2336447ef830f0c5a407e2958f808c5b064c3164bcb8b4e2f2a80dc33d20330d7483b8084a0233d0405682f3010a49c49ce5005862202b43ec934b27390a5e1638296a0073d0419b8bf69ff33f2c0b84f3984da4332793c793086e25222ccc59907ad29ae2b5925691ff16842d288fe921b160430d45998b320bf2481c9030bae2432437ca6b10dd1276334849c8c87076c32140158a8e005273ec6bb1e4d36f618d8e7c81db03b46de475d869a1d723fbc3370fed1f2e1a087ca8f83120c3e04689865e1a22243c567090d1af635e92148d1b3ce434649c180aa4eca138cf1d03e20ce418782708d3f0bd434f4689824a270204fc6c10b36027a316c3fd1291027e18c868b013e128434485b5034a18b491e4ff795ce2e74551882517053f7e0ce8fde9fe7064c7f7c92107fa248a345c319013e1a2a7f1c3fd160d3f7e58383fd15f12bde7ef8af707fa2c127efc409082a2bc27e2c4ef0fcd3c9e2d08f269f670c6431c86889f5f069c0c4430386063e52384c3050e112f4e26584eb17a6029c40e452b89d6215429580a7013a213c0d381868a5713ac42a8fab0a56069c42786289f5b064c4944fab862e045c0b84fa789d619b48b384d11e5646dc405850f10b13e764058f029f37064c4904a15833622d2507ca0f0b422852444c8cd111217644694f4b8bb22c12314c18b05e618a440e4291806a0a42129c1f104a5122e245900490df224c43780c311a52f6643588e391c6223a0fac1f50be516165ec858494ff2e6c53f85df179134f67a58a67017e242223cc4790b0d30a66958d4903ba34f20fac1f5248d1a0e54086b914fd094e0e4825305f916c634185b121dd094e12981cb185109c613882189f1b14fc98944798702158423c4f8b893e40427c0c33b026a0b5c1ab4e7d9f7e34d2717cdff1c5e077473e4f7d817a3df2535cf81017a29aa7c0c94d0182243275bce3b1d1a07747054d978d5e2dda641cc8319a2365c75b4f2f83e20c3c8968f2e8e9714243a54f7d817e29a27bad0eb0439365e0af8d969ee3186c5fa85f8843f087c2a382189c3f10b470f4a6b817e29aa7a5c0c1017a252257dcafb0d5e2bf235ecf4b0d7e1af45e34f399e721afc35b86bd17953d2e59186b916513ce679c86af0d662c9279ccb270d722cb279acb2b0d662c8a792c4e923212fc625092068a3f2fc410c44cd899a147a5ffc4e917fd385e70b8960968b354c0748cc288db11b480e4a93968a455454947f18cde07c43f84f19843e087401f827e9e231424286850b04ae3e2a786c05d1e9d3c2e2d88f03a17e2faa77ac59501220f5a3edcef50fb62b1277ac7db1de93bfe09b812f00353bd61658a888b5b2a3c594862f161d00361a485ad0b7218b4006860d24253b8e21b88ce9d7734d47784e9b87fa))) (q (q (ReplayFast.packedGroup 6 0x1f3c8c94863a66e2692430c3431ede422453586a890bf175c40b48538a1616223f5c4c30da213fa3f1c4bd102d1a960f791a488db2f5423691448cc74a5c3aa44618d4e1a94826856723be198c23091b88fa713ac7d7453b8a76201c5fc47019bee471224ec70109391f4617681f724551d263a483888f630c5c86581130f57100c0bb468f9e924bcc9a28f2e896f14ac25b4541881e1aa218ec31d0b86150434747a79ebe0a24912477385b63ea416c474990361c0e2b48f5704851ade72683dd1a091ace75283dd1a2507560ea8f488d5f34d47a64653897a39f21fec3fd23e918a620d80d71fed106e06b819d15f2064c2f0841b038e035c3ff833d127a13b420a901d08164a7490e8be30f9a146431446258e0607ea2f0c6530bc2071c06b880710c5178606b86530bc206740cd88ae8bc31ffc329849b038e035c2f084ed103e1892329c41b038e1ffc2f0834909da3fe480e840b253a48745f1813f0dc2041c0ce81c701ae1ffc57c8629869219bc188939d05fa07ec3a390ac89af049409189168837071c33780d7083606740cd892d0c520c5c125920b0bba023c457908d05a2135a314c1c70836201c0cd819d09da035c3ff84ef0c5230cc44b88af11921f0440f88c08c53106c0e387ff01ae201c3af8b690c4b2dec3148a9a8bbb4074423892d0256100c7d5884e89af4c1c7d5441b81ae106c0ce8f9a88bb1b042cd868b05071424141441b838e106c1a18ef88837071c06b87ff033a064c4318937122224842ee8c0511da24fc49d87c1126a136c9c588f7012e168c4d9877304050696329840f034a3eca141c5e50cbd071e31281c70506067457b42838506071c06b87ff0bc21abc5b4819b09ae035c3ff8d910e921ec406b8f2b013a13443ff84ef08ba48242938493019a422c02b8065078e106a357c5e10506035c0cd88c709a23cac892875f108e32bc04e87f7041e1c2c2938f028507071c0ce8af70336035c0e386af09ae1ffc35982830e921eac3d886b70f4d1ec645190fb17c204943258799112e1b8c9048f0911811ade77686b721f6102456647ab89362dac5678eed065e2d4c4f691311e3e26ca3a4cb6715a643ec5f081250c961e6454c86e324123c245b1428381ae0a0c3a487a788122d6a3a4c28301ae071c359819b118e13bc62e8caf0d6e1f8c2048a528d6f1e5c3c389b3081227aa141c7ff01ae071c359819b0d5e13bc5b38b77118a12e43af8c5d108e32bc5ab8b6313e229643e0843715321e5c168824b05061e1c3f546b38326035c0e386af09ae1ffc43189370d66245c87d8be1024a192c3cc89110dc6482478489348d6724fc49d84ef18ba23dc4d987850f261f8c3d889008d5f1acc6cb445d95362f8456a4297a1f6049422e41c78c4a0a5c06b86b70d5e064c3a481c70bc11d263558afb177a24fa0e3d319038d0a5e06b8b7d052e035c0ce81930e921e9c61389208e931ffc06b819d03261d240cd87d1263222bc54587ab17c22afa3e8c193033a035c490891117c23cfc19b89168e931d2449b47ab8cda44945c347a7a6322be23a4d31915e50a5e0ce80d7052e2df2312c0d716f90a5e31280d70ffe2da457c87ff01ae066c26b85e1118e4394904875915aa43ec092864b0f321c843718f0914aa0a5c4c7462581ae189454d819b0326035c5f0893d118e2b5406b875f16f618a63e08b648c4b1ffc5b4435b861a0d6a2f0c0d71199074699081d087fb198c7c385e124c247d41a4866f0c4218943a482fd03f648641fe41798a3205e2141c31725ee214c1418403109e05dc24f86288ecf04943258f088ebf211c3e880c907de20cc03e82eb014e100c288913681af13cc06b435985da0d6225bc31b015a41ac5c2425386820c6c0f88252882b0c6c05690ae81af067406b43fda43a1d9a14ac4ed0692494c49640ed824a0a5206bc19b0ebe035c7f184b70ffe1e9c60f80ed09da07441a4929d125a19bc62780c907fa14649ce80a7211a1ed4381870a87fb13b440f8c1f07fa10545c18aa30f822e723d3c4b70ffe307c1fe90a48ebf3fcc4aa84b68e07430485646a3824a048c42f45dd980a0c4419e866f0d8a459c8c58f2b221e45c4381902b041e1a8c17e8fd521a907462768349253a4074496866f06261f4c8b890c10f55035e06b81d1116a12dc0c9929b062a02b40b886e11251074606b8193096e1ffc18d81d109362254430834909da201c2ee88b70f8222c20e8c31b096e1ffc05684db224a05c40e8830fa0be1b820e8c90f124e24943e0892a81af064c25b866f0ffe13bc19e8c430f4e035c904929b22524d4424981d110d613b480e929d243a30f43da875f0a324e74105934304e3471c43d41d1861e09c477680ad219a4e7413b8f751b2614240e88e2f11e9035e621830f067a064c3378da510d213b4496901d253a04fc08387f101ad36968948eed210d1e9e87284b71886064c3d38da490d3105443447a7896e44a4621830f067a1ffc80f80ad219a136c9ce9087203a1b8415590bd0f4e07d42848f74a10f254c26d9086a15f40744968be3004605c2856d2e32425429620a8b8a9ff302b418d901d09b62f8c7fc508d8a224072840c1f71f512e1694d90ed02e2127c089884f170941ae056831b25363bc40b88847094a044c13f920a8f6f0c540f887b724dd12de0ce84b698233044905435f9f96) (ReplayFast.packedGroup 6 0x1a2e3178b7a8ca3168c5bf448185921cf21adc8b3125d073644485df0bae22320d8c4810361067e5858409164d03e60e680f90c52482412c833d269e13bc2258aa3031a134c27680d52346126c0ce819f033622e44508911116103e63f78628815702ac03c80f884e33e2c0c441cd84b20cf432881cd003a1d620e6c259067a194418681cd09da24b480e873301a6294c225851902e2439442641cd8ca2096419e8339061a13bc9048a5325de126c13892ff1f624d44249835b033618a422684cf2342004c06a81cd21622124953827703ee471c2ea887d10e2179443a42718ca20c345298259067a4bbc90484ef26a2124c13886d5221233c40cd862902ae052c2268d9b1bce018c13b8c0910f509c6904830d14a613bc249935104b20cf4977866d231646dc79581131092304409f884d00c61334422819b04e1194620d8eea86b70ce41688a6b06b5107e20f88848b5313448b385a90d15116e50789f487ef0fdc22d44e989d221fc79285e90c2e160c3284a6b9f621b620fbc05d25bd032e19f81c90b8902860e585c4812b07dc06583d301420252328c3470d32194453544cd8a12142c2664ad39dde17ba560c12310d52a8e26785d30a4d2a667ae905c94d70bec91949f1807232924afccc3266a3a32486d35f2475179e48681a3182e34ea0e6c5e70399255602c807a90ab46843da432d80ca0cb20c6c34510aa4684223909303190cf606b833c929b14640b8449d893a232219ec33d12aa071a19ec94d061a414c4a6833d0326257c35593051c29257e3148955929a45ac775494d833a064c9a787ef1fdd05760ae8c8e883745ac20d48d18b46205a421c8430bbe176c4af4843929a17644a3422783de089a3ffc0c3017a23423fec0ff1f7a03ea362c5f90abe1872341c0fb223a03fa2f0c0d7205d0a56106820b07d107469948a6a81af0a540ce85e10d8a28843f780d70ffe071c0e886830c51035e06b8a348bc30a543fe85e117d228823fec2950d8a210c51046c5852a3c9a2f0c295033a290214ac7fd052a2b044f88aa30ffe17844aa81d18d8a07422f0ca990d72178254cc0d715312a8e560916b15452b3628a930e93e31ff46028ac08d7f1afc54d47fd954627c456046278ebe1ff408a818524fe03e212bc62704ad2b0614a819d151d2a8e14a819b113d2a7618589c895173f2c6b7929490232044403d28d211510963c48f4326b10cb660a8d2d24250a561968295096e14ac403892d01920d24276929d0849131e25684c694d7023c00d4295865a13b41a4892d203a4a7414a8317089a4ca465087ff027d29662ef8f4a865b210c19649f1a2d6071a421c7ef038d0cb60ce89f1108606744f8832d033a3f144f84a558bb62c2a4f8c9f11429294e4d987fe93e30c3419d84ef0c523a6c9048ef3089a133c858817713664d44249929d093612ac4f8866114a6177c0cd8a5513d63b7a52ac7471e71294e0cd88ce93e30cec1689357234527ae32588aa9367133c858885b02ed263e560813516010c3e057830f0765255606b8a9c8f9b033497e4625805603fa212c5dd0a3213b41a4929d203a2f8c3e6892d062e48243e3862524a10d860668424865b1aac196831906c225524bed18f0c511e063c08ba092ab49940e34935816216fc1f446258cde0a7431282fc924f1aac93087e691db02bc07d48c9866244ba460c311267d18560dd931b22de437c30a483f91da37e42ba8f4321b64d6241ac50b207d078e0f18d288f931ff45e9476786821f22100c2010e591d5e38c8cea85d70bac85c4727a5ca282238cc3a9076a0edc66b463b80ba3db48f5463791f2232448945d180f201dc00d42478a8a091c2e845e582821d5c34b45678ace007a2e1c1dd1c690ff62e1863717d5027e892809e834b02ac07f414189b21d9a04fc1a5013e309c393409f926a069441a809f0282493431d8ba70d223e9c33093011762124c95c84831d69050638c8934813f069441a89350e4e05045e183191f0e027c2f283fc906b24d40d287270d561b045e1871915c614ac9048bb1258e2e9a38ccb9f0e4d19ae28c918a82831c9c0d281411785117618381ef08b9184e3818f5e84cf184c32f41a5940e20d439381a50d9e4c646028f4109a242c44f19199010a0c84087862b057a2f0c55883070492099c38c8a790cd607bc391816d12ad20d641f8ae2834b281c41f918b236e24d40d28e1901a220d44b741a5907e1c6c16a924d15623cac04b918b021e2554183873d131e249c0d288c0926b24d458e4955a71a25f241fc727107e25524c7ca1f0e7a25b24aac2db24d61c6c5038ab10e7a2692212c42507d124d60c88956924f25c41248978924b2ccc6d34917922e058c0a68c94922f33340a58dce8fcb0b44125935f0b0e473c2b087e4922310ac14b48cd919a4a0c53e48f194fa2b940e189a891db394c86f8df8919b176499248c9835a23c2462d04d1801218e4318ab091834cf41324727863e1f5439348a385fa08cc15d47278e4e2dba266c5c109991ebe16287308e4f228c5dd471fa07a0aea38dc31f09a245b232bc1d30575195606880fc88bb177c3934205835a25e20d2c1ef0e3e1c6c388872d040a1ebc181409f8d82195404f41418b361b0422e81410cae0692457c0df1dcd228e1ff8b948e630ca4398447988f2162a44bd1a91ee5225625e914a90d3)) (q (ReplayFast.packedGroup 6 0x35c57a4a5781ae2bb24e2c0d71389295606b8a969137035c44d4a5381ae2aa2527c0d71559292606b8a8c947b035c5594a3b81ae2ad2440c0d71101273e06b89ce9413035c50448f981ae23e24fcc0d713f127be06b89ee93ab035c4ea4a0581ae28124fec0d713f9268606b89a092e3035c4b8496d81ae25b24b3c0d712cd25e606b8978934f035c4d349a981ae26a24cec0d71339264606b899090ef035c43b442181ae108251cc0d7172528de06b8b80944f035c56c499781ae265a465c0d71195289606b8a56943f035c53b4a1981ae28f250ac0d716d9282e06b8ba4940f035c5dd494581ae25124fac0d71541274e06b8b9492b3035c4ac49d181ae2c824d2c0d7177d263e06b8b72931b035c5e248df81ae237a4bec0d714f9255e06b8a0a9177035c45d4221800e004c1108ef080cb019402b83c889df2a3c2778aba929726bc4d586bb12fd24ae45a8927832221aa491c18f1251243e36b90fd0da920162728501181a13fa1b0c48d10090cb6064832d069204ac2e88361079214fc947490b83c2241e17d82448ce714fc83646718ce219cc00f48a1a58a0b1c450438f80b60e3a46ec4c5219522e60308d2c916f2a6c456c3ff154922a606b89c5141245544fe472781ae1c9a44ec0d7172e4ce455048999bca05f46b340e7997e039c6a747c3a2621e7c37287c29107035c3e786411cb121f607581b08eaf035c4e28a0906ce27f238cc7570e320ee41d68ec890f3035c32087cf1d7918de06b863690c7035c431427f81ae2d2210cc31b04fe34d410c487381d6350a14cce8b05323a02434ca491432289c3a98a4e853339a465f82991ced1fde06b88688f6f035c571479b92421004491471b8e361e6c35d86b117911e6e59186ad16551c6e5e38bcd0d6a2ca2377c0d712f226a433189908c8f035c4d2462981ae281a279c0d712ad13be35d8ab68973035c558441fa13606241749228838f035c56c840115a102fe06b81c6817b035c05f80bd14c5106e06b8a78845b035c98142058b4616844e841c7840a273a0d8c0d711b9067e06b8b1c833b035c5cc419b81ae2c0a0c9c0d7178103e65e180d7833a08b420d84f301ae067c4e981c703363bcc07c889f0836071c26790b1021e066c0c989d309e6107c43e849b036213bc5f08a391155095e03183b0833f106c0e3819b01ae241c7d640d7845a106c12b819f13a6071c0cd841f0676035c4a59245061218a444789d3097213cc77187970f0e19f42ce924a8c53067c277c9d308363a6a20fc9d31dd5067e11684f31f5a035c50a8629033e107c4878627161e20942778a25026a28ea277d155104a1e143c98437131d107e0cf8a151f5a08b449384f30c52035c18484b90666296432387970f0e19f42ce9392833f13cc50a86291f5a038c06b822d0836067c45c8b190f9204d45888825115908b60cd822c881329644fa422d845a102451b840909e622dc314890f0faa02bc49583b3162e0ba43e485d320be1f4a204c4f312164e04314422d8f6e08b451b822d164a1024584422d89e625f44858a5510fa126c1168a6b01f2107c44e8be11151107e27988ab17c2102444c422d92fa21f418f91b71e56106c27984ef0dde29ac07c871b045a4bbc0e380a5143e14443fb8493211608c48e3887310f108b62798a6b01f225f418f8f2b0836294c7df8a8b17ca468c05d888f06662634771879b0e2e08b47ee8882845b08b420f4a8b89e618a2535c4f31de618a252ac97d1be9294e19b831f23163cac33682e70fee41a46a0490b92fa22d23dbc19b0f6d22b620d8ac713a622b23dbc41b121625f44e98b2c8a3f07c418a851f0f6d122e3369034826713ac099848a947f034c8494a3990d6287c46b4a3793a62392483c9071169287e1888c36941f192c48f49f5947e175c51b49eb9eca185a313c7c90c4d26362ef88889173106c279890f033a22e24a5c33b099e0c4479990b106e22a2a485c41b11cd21b6436894b12151ffe7be87fe820b041408e497d89e625f220dc41b09e618a40ce8193033624a418788b4883713cc20d8eeb09e618a449684cf131a4072347c1f10d1d274e279841a9297030405e894a936734f45ec449d82da127249ac1ed21fd22464f588e68fff1ffc44848b180ae04ea353c6ab17ed1a1e7f690e102e509a618381ad059a09a232fc8b11655166e1c590d700c20612133c3430b361a9c133865f093e16d4343492f893e05da487c92f126a18a40c9819d22d61fbc48749358c5224bc48380d6925f18a4497830f180a06747d6492f925e0c243e0862908a2064c0ce916b125218a43ea82e91de645ac05784b9120e189c4e98b1114722bfc19984370bbe1e5c3cd87870e2e19f42ce8fdd229e4832313c7d505d20ecc05786269257064c0ce892a925f18a48b5819d12fa2ca2483c0d111d9210e05788ed00aa03fa14ec29d06ad1cf6421873d120d249e51b8409147d244652c8a5486573a0c521832b158d240e19f90789167249c35e47e5861a1f9214bc4d9052d1d4e25d87529163114455346b98d722c6a113c32b044d22362db8c1690fb0c445294875a6a24952438c9352691178618889b28507144c141433d8bc2287a12bc2590679042e08582568b6319b42d847ada03a1eb234fc2ef0d3d21167f68f4301fd1d662d290448e7b210c481463f8a8a18fa399c5a720b1) (ReplayFast.packedGroup 6 0x32ca0c1c64700de32fa076c33b004a13ac0c4881f189a178485e925d273903060128c4d0bc202dc0718bbd0d2203040768c631f8e216c307833b09d6062462c902711d216f43148193004a0c442f08c4d1f020cec2de80e3259e09040f6935b0c56060c2008aa2830748145544107804a13ac40f85e10b7a2a342008a3681db02dc18880250bc2038c626922909420cec2758189026a16f415791350c8d03065de802511d216f436a40b7804a0cec27581891c8e318a047c037006a4e72012c08f004a07ec24d85bd018202dc453888b1196192c2ef86970bca1e6446a8721241203b444d40b781820cec04781fb09360094083921d243e134c08f85bd177a1aac0c180b7038e28ba0c1c0c10676023c0fd849b004a041c90e921f09a6047c2de8a270c962f8487d89f50f3248243718f09146d02de5de86ab018202dc01281fb093616f42ef908f139e2f842f289c52412095a098c2770d0d0306083833b011e07ec012921d243e060c24f90b1016e0a4c2de84ed11be25f40ce80c11e6220440798c6a820f023c01281fb09360cec2de908b0312407424f8f311f92201c02f810704a62a3c092813084a716f404780b7020e2ef4355802504a6289c517908f139d094e12981fb09360494083833b0312134c05b85bd0c962f8487d87990dc63c2412b920913ea423c4e2425793fa423c51b425383f6126c092833b0312134c80e808f0b7a25f40e3c64b17c243ec19e879924121b8c7848a6c826323c44d4806f1909041e19d901d004a07ec2de8311114e306c09840b7804a0cec18880b717c602cc4978188816f07ec0478025067616f418880b7020e4074403822d0cc20a72083c3110676009405b80a303f6126c04785bd038e1a8402e87e91a6a36f408388d50416120c618929910ee124c8e341c786220cec01280b7014607ec779808f0b7a4aec496849f216220445de86ab038e04c41168afe8263023c01281fb093616f4465888b0262237c2ef920904a5023e012833b0622023c0f880b70166028c08388491a6a111c12b4293804a07ec19d831117c60dc48458c570311023e012833b0622023c05bc1770526127c94e408f804a07ec24d85bd011e00ec05b9209022621242f1813f243a07dc2bd85d5114e237c129c5e511a904c6453889b17c2237a05bcc59004a0b5a047c02503f642c440784cf109900960fd833b0b7a0c44012908b101e062424f8f31007602240479319016e094c61d844725de124c08381131fda08c43e78641176a0dac74040b783f6009419d8189093e3cc42de81b1026202dc551840113a50a76660814b1b8d04c62de81fb004a407419d831106ba1aac07c81b10c52106c84789d2811f0cec012901d03f616f4188808f1de604c41ae86ab053a269451c8a1f140a423c46d429d867600940c4901d0b7a04c406b808f1de6134c84580bb03f61aac14e88df11022994445429d8b7a023c779829d081a27e214ec6ab0b7a009480e80f9004a422c19d8189026240742de80d709a602ec532841a8263023c779802521160cec0c4849f1e620224407803b03f616f41888c3b088e4bbc083811304623fb4249887515ed023e01281fb0b7a0cec0c483112116127c9148f3115ea236c46183ff1195009619d83110262009495d849f09563cc4858803b0a22022c14e82fc804b04ac0988c5b0b7a30ac2cf8025273a34d4800849310ea29c416887cf0c8233bc0ab8d98804b04c42cf8c2b03f616f418886a102ee129401284d5011e1462012c2d1054e42f424988750f9e190472190471c4233bc7658d17008a076c01244d590ea124c7e587cf0c8200dc67781631d6507ee32b84d503f6422a26ac1fb09aa4aea0fdcafb1dda0344053809d109e041c3a381fb019a167c2de849310ea4b8c9098aac95f70cec188817102ee127c95d818901922f8c007465786760c4432b817102ee127c95d818920be008a32bc847195e0cec0538403015a0274288908d020e09440fd851b0a26197432b4aad8676038c2de8311045a198414980a708060274083820f03f61d1c74985131dbe3d4c7a28ecd1c8a3b641ed839507e22ab2149c17102ee3dac14941c7838e229a2bdc57b0a2247cc57d84ed0b7a08b424f8f310d422bfe3308c7095f70cec95d800f03112bde8e386468fd3038c051833b0fd242c2083c33b06222bdc95d8189020e003c17e84a521612bde19d8311093e12ac38390b095eb02dc50acfcd1472100450a408f811e482a576ca5907fe066a572c3f308452b8e50c81c3152d2b46182914a8eff0eb4568465b97d60c7c3bf8f2a81430cfc32d80a095bb02ec56cc4dd0d49035e06b9284919b035c46648f181ae23c204fc0d7013d1f3e06b87ce9047035c41141c581ae0712568c0d723b12b1e06b8b70857f035c15f4ac381ae493255ac0d725512ace06b926a9563035c9134aad81ae3832453c0d7114d222e06b888a9377035c4dd490581ae241253dc0d714f5108e06b842291b7035c46d4aa981ae2d52551c0d716dd230e06b88c28853035c214442781ae109a517c0d7145d2a1e06b8a869543035c5684a9781ae2b0a547c0d715c9235606b88d4951b035c5b04a8b81ae2b7253ec0d7161929b606b8a6c94f3035c5d44a0181ae280253bc0d7162529ae06b8bae9273035c49c491b81ae246a489c0d71225298e06b8b1e94b3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c2fd874b205602ae05584610c5103de1ff8a588157009404f85fb189e1a34068801d12de03dc16e89d1033629dc2058a9707fe296404a80ab0a21102e16f80250cc62f8452c87ef14910b7620584a9189e0b7c0fe845b0ca6009404f85fb189e1a3416f8caf05b9194e25d84bd14f2263c0578f8488b7102c2548c4f05be168c1858025013e17ec346832908b6194c3c886e515660d42329c6530cfa2aa425d80af1f0a28da22dc32908b51a5e0bd82028cbf445c0cf41e9859e2c8a0f1c1e318da34fc0ed8d3283c7078c63481dd18cd078e0f481e2818f010c1f980c70ca9195e337871b004d19561d08ae48ca3385c0c885ac8af71d045c844098af6102459345ed8bda059c0a68de28bdb3ac40a78dce874f0b6c1d344df89be25fa1d3c3a5074d103e1a1840f0b8a3082143c28704960b622f2c2d917f60b6a2f0c7a11d5915061a185408b1b16341d5877c858f0b3c1638ac48bb3135c090893689bf0b3c162897a86630cc426f80c302fe177c93a45bd94ce175c541458d8b1a0eb41ca8ce28b1b335c1d08ec2802f3fc483e80168af710244888a428af3213c84d4549894642d228cc4a3213d145e4908afd146a2bcc57883e5157d141e0c8895a89ab10b421a811c8917130c418432d862e436446e892d0d42407201fc03f0dc10b7e04f819284571aac04f883d0d7903de04f80f704561ab40c9422b813e1ae44c640f781ee17ec115801d12de0b7c5f182b906590dae4e2895714022f844e7432d8caa08aa16fc96f01a20cec04f86d50af21fb41ae422b8bf6027c36a85fb045503de04f85fb0d1a1b6c07b822b919a037c74c40f781a20d14015801d0c5a061411583b3015e03da16ec95713a20c8c54742999d2a181474642938d1a1b6c74c428d880603fa115c40508222aa20ebc5d90f0105ce553865f163100ae0128aef04fe00ac49680c909ce0d2494e86f1203a19bc87c85fb045604d409588c50a224634262875f0cf2100c1b28495087219040b984b3006e3bd41eb92130a16075c155858d26b2261c14c422b95960b14015834904fe43e427385fb052609fc1378325005624b405d8b4f16821aec18285db1f2a1cac3898fdd222e2792015c48b00562d4435a822b15960b145a3873105ba3f0a115c27f051a130c115812d05bd0c863c9843716810b7e8db8858851b09fc01285fb0dae25d4196402b84fe09bc2458325045643e42fd834102563f5c28b80bb00562d0c14689e91fba1c5c39783ff167225d43558303059619e454a428da22e09fa015c27f06823f5c05d8847026a09bc01286b5051a2cec26c9273182629943cf82df13ba1b947ca802b15210a3635a827f06823f5c05d826f09ba0ffc352828d026a445c3af918f0cf2277c4f389e10f8226fa146d11713b508ae5a88b4107fe2cd413f826f09ce0624190834109162d041b5818705e617ec3d68f89004a25d436b80bb0bda1374115879f0d4a304c37282df06a2370c400828d1399122e0128aee88c3102c24f90ec88b72acc3e143238b460c2c19182c522950dae35a8b50865b2d041ff8b3484df43e4137848b08b6299a137c26f12ea43e4196426fa1f209bc196c46106d509be87c8a67098209bc36590f915060cb45398bf308b50cb613790f913160cb435586ad12ea29a41ff8a5c865b0cb42158483052e09bc4c590f9150228c43e08c0688b71014526426f84de122c87c845b1499122e2738fe888b743e42028a6684df09bc196d0f914dd09be137832d08b6135409a843b21f217ec88b852b09161c6c28382c50596285a283d37b0a0e28cc51587c3136d141e28388251446286c3e189b48a0f2a1453487c31379122e29584c509ce19b48c782e709163cac7ce8e2289ab43e453a8c3f0d6a445c4dc84d50f86298226ac2c5059628b433c8a1c88b70cb422d826f065a135421d85fb0a0e1aec27390f9069204d4149892d01921f4c80e812d0de24a74262852b08061f6c16a8173021e00dc434858b0735141e87c892d019240742838a8089ab116c252c4c517e5116e87c8a72865b0cb41b5d0f914cd0cb619683ff06d50cb680e892d09ce0d2494e8451087643e42fd840508b611841968f6b076511861ff8a5a88b743e422d83ff1489116e24a883a86d7116c1b58fd688b743e4174834108b61f5452f445b8bae17943ea8a2886d7032487c8a8321f217ec2eb85e514b643e44ba8a310dae46dc3e5436586823f5c2738189026a20ec19684948527130c3618461228509be87c8a4084af282404f888084a7138c36988128407009427941fba49612a47f441618a124b5a0afc3a71f222ae20aec15f02ba05a40b08c7482bf32246e6815f1ae507b67ad8ad2838f116c0e385a50ca1071e5e58b78833b23fc47b85a3127d060e4ae893a820f048c092891c816f168c101408f858209243178364804b009419d84eb031204b494e8c4d016e213c201808f01fd02de05b85bd036103b66c78157197502de01285bd0bc202dc0768c1f142903b64c78401033902de071833b004a13ac94e8311253202da060ca7b145e209419e40b7804a02dc42d8c62816f0cec01284eb0312038c05b8c5901da03042358107062217846269229094a207c94e88e9026a16f47c081830c8e01bc63b84411965060e0c1826f212a402c17e90232182191c0378cbb197a327c65a8ca90a92) (ReplayFast.packedGroup 6 0x2f605e84f28133064c0cd80990a05024e04982fc83df13ac60c41298446073c16140cd89d603349364099940e19640c9867b140e027c0d88c250c3e0c4c8809381025223e4489891b127224140f78099060e459c8cc918b04920b042ce862b021e1c3a33dc2df031e06c232cc6cf032518de04884448bdf0bdc7e945d99b1a18146c7450d82320ce428682ed1fbe0d5a2a5cbc9220e2b9a299ce930bfa3a5a286d0030672033c11f920922f6433208fc11f135d135e7ae8f5e87f3048c092891884bf176426b8ace84b70ce480c81198672138408c41379af2052c63f4119826e43dc08c42478a1a14ca103c77b1c01071e5669050823304dc86e809721fa043c19c90cd057a406c8b58c1d2306439408c8207178d046680d8339026e460c60e916b0b9e0c44872933f0a9643e408c864907f2091c0e3825f04b5152e09b8339230643e408c864921ca317c2a5891522d60c4480d933f21ee1afc12f81c68a97307409b44e18d563d020fcc67103f104de09b82df0232192419c916b1e82406c07c82030d5647fc3cb8787154612663aa8628888727143aa8a5487df1ae4503413793c6046432c82df013e439436486990f7e0aa41aa87dd0486033c8b5813707de2b1c55b8a6b0886282a219c4b9059a191a08cc433013e04640c944338672460c08c8433183a2f1a219c1190672460c87283f9935e2aec2fd916b0622406c99f8b7b0b9e1d6450842e59d0e17f4744429b956e23cc0d688fa84cb130c04f411f933e18bc4b94119823e278c36986ab107243e433a86db057a439480d90dd22d6230448785cf012e043c1188207048e04640e3425ba2fa264c82d89f2838f173c55e89b1038e41145094247922a23d447e819d2089081e1188ab716ea26ac50685a70eaa1a943c5878d0e3a1c4413282e5040d08c61848a9c82330cd427086db067e439408f883913c61aac369916b21ba029c33a901b121e0d54134825b0176046479a90010d42091c081878505761bdc118817f0542052c5e7425ba1ca1b6c08f883913c61aac36990dd014e131433a890f203623048b5835501fa096c80180570dc9096e134810f10720cfc6b78fcb023a415c32b810317e6072c39b80030bde24d412d42698cea2a941318a9b0bae1f8a12dc33502da19a412387850f161e4c391871d22a6096c4cc826913f5091e8be915516c907fe1b18080823f278c872811f026f17ec33a901b22d6230456385cf0c5212e48228646823f281c355867521ca04dc08f86e5048e406c46090030f9e190431484b90c8e06b469c814b0286329c13489c10e3a07fc7c742478db6047c05d86570536072c372896f21ca0cfc80d88c120061f3c320867b0866242c1fc814f048d0fe605d84990b0603f41df854b0c1a05f431b89451c360fe4713467b8c821f3c43a8493048f05f431b8e20826f1b6c33a90e5004a091c05d81370cf61b9480187cf0c8221d42498de48cf7406c87288c1054e090c30780fd00ae34bc80187cf0c8221d42498e2f1b3225c4088899c826f02ec33d8137025e100c07d467ba1ca19d437290030f9e19046e242478db60d5482990e50cf61b9433a901b22d6230480180f90f9e091a372c6db21ca45ec0678656848f19d43728629048e29540d689908dcb34746d780cf07de1902123c6750b4e45a43c286f7165e18dc6d58d1d1b5e033c1f782468cf70d5482980f920361aac872820322d619d459786f90dfe1e1c3ce917f0baa07dc80187cf115219ec3aa84bb15191b6e19f90cc8dab29448a946c39ca6393c0e28d428d4b2adc0d68a0c8d1b1a34352896b13291a962d185a112c91a365ba89690b4e26b233ec60d0b9d195e19f871e8ca702ac4ac446187ba118402745af805a0f741d680ef06e6118684e842888b7163c6fb85f88817158c7cc43338cda195a187c8e1061e22d2194cb4f0d622d42187c6b511cd0c0e0cc85ac85bb0b746ee8ea702a2338216ec2dd1b96054c66342dd82aa05a464642c5891220641569126852729245318a7d104a2a5a115c22b14320ccc4e8422b86520c944be40c1818229b20cdc09f036103de3f386d910f1035e2e085ae815702ac012819b04561fbc07b40ab84560b7c3f79209015612ec25e8a8c815708ac16f85fb05ba1aec14983250156035c1918aa107fe289a06bc305013e273c3f78ac713de0b1444a40ab85be1aec11582dd0156009404f85fb0fde177456385cf0db6035c45742938156106a115c02501560b7404f85fb04561af418189bb13aa271419282cb0eae2f4c3e480c9019a2b1c2e7829300fa102c6c74303804a0c0c52485fb013e08ac35e82df026a2a5c4128a7d0f922bb2181c2df0b4600942fd809f04561af4055813506062a1c19184bb097a294c3138a54860704d4558830b059608048a58367097a29b43138a2484030c940f78201060508ae115830f004a02ac04f82928457009416e809f0bf62b1c2e7822b0db61a3474a422b85ba009404f85fb158e173c04f901d0816363c3708be304561eca205c92d01920d24276929d013e043c07680f510661b7c35e87f6852717ec14942dd804a027c2fd82dd01560a4e06b80df05250b767798025013e17ec337834905ba407420a831b015a00fc096852b1eea3c448fc42dd85ba1f3480e8943063602b40958f18807f00fc4a142dd804a027c2fd91f91de6)) (q (ReplayFast.packedGroup 6 0x6740c144118c2e0b9447043e381fa06c2172c3e305c90fbe07f81b087c718043028e8e879b35240748cb887971a8453842cb83a2434430d427b916a0b2c44f41ff80560e9416d808304f507360e688890bb6224a0afc05703fd051e02b927f15d604ea0a2c145028e057a1e4c3c902ca053c64a43c99bc6052c67641d78016004c040415d812203ea0a9c5071645052653f81d70b7905160ae81450292054c63c439b8c6610ba1cbc5710aca07421bcc27b00550d962c581d086531cf4091851c8607006400980e085df027c3688084858f1c641e6802a858310440154271997a076c71a415183d226aa0a3c14702aa054463e42658862113a12ac6011cad022e04f808a845b0994261808a831717ec355933b0362027c0c586bc83f7370c2ff8dbe83df419482e823e83171aac87a818a831b0de4015418b8bf61aac99d81b1013e0fbc0c940018842208c3a780011f3d05ce83789ea82671b4c12d40f791222362069c0d10266034c27382c281a7034c07b83e107c60d140c5818913361a844e540d381ee0f841f180d3005613ac0b98581070207ba0b9c5b702e6068a099c17b05dd03de012813301ee07ec069802b106e09c2099c1fb01ee09542fd82d9045903de069802b03f60b041c180d102f6012416383030652080c2fd80990cea034c01582d9055e28fc0c6813301ed0ca624683cc86070b1c069802b03f60e0c1de885717c90bbe6118202858f07ec275834508e10b061c084e8845b0b1c11642719a5a4adc7a2425589da305443f41fb8582034c015834504e209fc01283291052139c2608fd703f63f9c3308189088e2704350825481ab03541814255868a034c015844b02ea1904177825513360f440e885810b06007a194c329086617ec04c867501a600ac1b2822d09da24b443f85e3049240744e092211fb60404267850f098e124c8d3432981a23ec4161427f804a0b62116c22d04fd09c6160834517c609c2160c0b51c3107be069802b079200d470c41738ce24cba06ac19902e5034e06980d5098247dc16c40d581a607bc06a8697089a0b52069c32903de034c06a82c1098247dc29387da85832acc7d887b7058212e2194c32907260344041436f91ca239c35888b4865307bc06a839304f643447b286f10c3603541c98345073643442cd84d70c2e13ac17685bb03120d5c9d180a90db10b1e33a8098845b026433a88b283df0d147eb80d103de0b1c24d83930e9217ec04c8675116624b433a822d0cc21b6476e837913a50b1e0f783930e9203449019317093608b433089d306f239e2157c2c709bd09ee8ce8cc507423a7a039c073005506161e5818481a3009487c80d1125a027c13d427f8db22b0c1168ebe84f722cc36c80ab04f632bc30f427b95660b6c72e41d1879216340154185872e00aa045c6750362022c04c85fb030a1a5c29d41859f8206c2045c08b21ca219a045c24b063219b40459081030a456433541858cda022c11c8319241606c416884d1231614ec94487d081170d04125866d0116462c13d865a811746dc336831924160d040e8818b030a127c288808b02ed07469ab81d0843b0dbc01542018b4608020bcc31702f100fe2df861c801b02b420a800d007e0872015c02b16a209fc1578aee84ff009445f402b84fe00ac87b8aee805722fc13f846d0d8e2d2c015832888db0ca445f827f00562d2c2368804864313943658812855f0abc13f88bf065243e45268321166a2d0421b87970f0e09fc19488bf00562d2c6058b4f0fde189c549432184fe0ca445f802b1696302c5a790f9149a0abc88b89e50eaa0c843c24329833222f2157c27f0d221aac19484c310a222fa147c28f1c9e39341ca8aca851b012c121401d854e018c811801d093a409c153806325d215c42b78397055e13ac23984a1004a04b427584fb14ae066414688ba855f04e4084847309c609fa00ec49d054e007415784eb1ff620bc15c401d854e018c24e882b021204e4417801d01051276832902709a60f2c24e827f20f622fa277c34722b5134e81382a7078a1ea224ed027054e0e4c3d4839687ef01ec041805b07890f3e33483cf0f1e45a21b2c66f0cca1f9c61a4323886e265a181c0f3198108c618182310f9e06a48e185ad154a0c0c355823115562aec3e784c5004a278c27f91611c2e28842698ba3085619ec091849d15350c0e1188abb0f9e0c0c36983231c2e43f486e84c513c635bc91c803b22c22a9451080e11f962e8c0618d2686470094181c3230606227a191c7cf0462194487c8a210352445c5528abd1392177c21b84dd14ca1e5c05d87871fb21f5435f4231864608c444f802504d3063c70b42318646009470b8ab715761f3c87b911722d62af411886ad04d10c8e2d683230322385a191c4ef0b5a2adc55d8aab09761f3c3528a9b1de627241918a89026a2e8c1fb83650332227a352c8ad156d0fde1fb8ab70f9e139c40988b687ef2af436b83f7004a385a1fbcabb156e2aac2418123154a05b426c842b0d5a454c36a87970f321c9437183f68cf71f3c6118e17031e45ac7424659956e2f1c3178baa8c3f0264189c2c30cea14ac25b920910ea124c18986d9045a19843f38ee086270c5c295866f203a0d241248c4f17c648743da894d0e16165c8564307860a0c2c4ea42c38a0606c2124d01d00ba24b205fc0bf150d) (ReplayFast.packedGroup 6 0x746f88451000601140778dfd0ab222e470240ef88a2000c0c58dfb06ea340c0228dfd078222e40778e00808b07540228df886eb11440018055009107d60c580431bfe11546fe83c1131211442b641d58086059c6ff4045808637fc228845503aa010c6ff845308aa011470441d5a68636820c5c043072503be103802081d3010c0b28dfe80eb1d34213404585563682021c1f507de07440fa8c9f03160fbc02182070a2a12340a58da100ca34b2021c1f5193e14540c5848d07de38040228d2b01d2010c0e28dfd1bf614bc0149065193e14541f78e011be244d42aa80750dd61322022c04501de37f2022c3ef1c0207d40229135167a07548168f611c0a327c28a804707e20df4223874481df07d41f78045226a14540c5848d20c901160fa8c9f0a2a062c24680451be20dd46fe906702963682022c1f5193e01141f78e010aaa14546fd852f005213243b686e901dd0dd60fa83ef06ee07421aac0dd01b601749cc41f587de380428a83bf1bfa154c0c5848d000637ec24789c11a060f7402787350e820dec59e8df100a60dfc0fa84610bf618247058e131c1211646d0835500f2008c7874355a61610ba0fac9c101e2340a0eac515031612341f78e0103ea0efc0018dfb1bfa07543c489c1167a340c3bd8e0507ba085a0eac3ef1c0214540fa83bf1bfa37ec0c5848d000627040ea41f59bf2058c64f418b9bf614540c58dfd077e327c01483ef1c0214bc0fa87691e6e0dd421d8515077e327c0a58da108d6124a0fac35503ea062c6fe83ef1c0237ec297851507c6382423488b90ef638142a784c887c70fbc7008dfb0a5e07d428a85510afd0d5628a818b1bfa0efc1aa8c9e83eb14540c58dfd077e327c1f78e010a4a44d40f583971bf207d41aacd2b01d20f8a0fad04920e6019c59e87bb0ef6281c30d861706aa1a1436c8bff1e89062e6fd83ef06ee07440c5800303ea270468141f587de38041ee81f5167a0dee3bd8e05042f0fc400041f587de380401684d307de37c402a8e010a5e17ec20e81b10afa167c24941d59b46340a0c5c3ef06ee07447008dfb06f634ac43e80e303161dec0e2418b87de0ddc0e884511bf638041bd8d2b009a428c6818b910e8a1d441f985150a4a038c04f81c5084617ec0c5860507b215f47058e030cfa1d2c10b81d503e90dee28a845107de38042a989c11a06013c851873500a61d046f8837b167a0fc4702451587de38041d58dfa87df031c64f83c30b3237f41ca8dfa81df03cc03a40c780d6031c68180ef07de031c68180ef0b3237f41d08dfb07ba166c28a8f970b0e38142a683f1235616363a684228a2b031c68180ef1bf6166c294853f1f1a16bc7018fe50bfa38142c68f21231a193a223c75100de109a063c5991bfa0e842d6848f0b3637ec079814b02c6055c6d08df91afe040481386a100763f2c6f88d2b202a157406383d907b6380c4928da7014614543a58fa5011613d4223458d80d616322d6c06b01e616340d8459b8b3237f46fd80f30b3516962ab855d1c0a2cf46f8459b8bf611cc2cd8e030aae172a2cdc5fb074211cc701860b1c0a0fc4213874d235516661de8f2d193e0eb46fd458d993e03f407f8157029635fc3508da08afb062c04f86df1c1515de84c881b01f9159e77286011dd108966d88dc3044a347a29dc6e70a763a9c22c8eb48a7711542f04527a59a49e2288c3fb118d0fde1fb82c687d748c438583ea8a1f23ac10a8f3c898f063c26345078cee3722281c6ef134113b604f8653013113a6274895689d741cc878921b03a113a621b89f889bf064427944d78c42159a0cac5ad1c2e065474244d381e21182123c247216513462019042872737fc1d48dfa80eb0e4c03a44c9872615f2211c393084510a61c98428884f0e4c213437587260dd21b9c39306e50dfe1c9837e86fb0e4c1be437b87260dea210c393084100ae2bb802a875f0ebc0154413882600aa203c40700551016202802a87f70fec01543ad875a00aa1d5c3ab00550ede1db802a87430e84015439f873e00aa1cec39d00550e661cc802a872b0e5401543bb877600aa1dcc3b900550ed61da802a84ab095472941ef9eba07ba000c39f0001131e1018502818f0e8406342218636088224ec7d510cd0b1627182c488c30eac230448b81d21952239c0290efd099e3608266873713241cd44718c1619ca195d37b065500be017809e88db44cc04f408b8916022a137c26f0155113e605809e845b08b49b9444b867e228a223c5c70b6110ce5be86b116f510c61678992885f131478780370bed10563ff886c87530ea401543319caa1814729422794a245fa0e6cbdf08aa114c6e3419d9b762f7c22b8e788283073447041278b3212ca061c0c3024e126a061d0f7098a43b40a086ab04b60a2c3308025027a048406181211b8d030e3258a0314e62e3446480c30dfa1c5c11389a2828343dc1458661004a04f4090814104b637bc3258a7306622e320a0d16b098a43b41458025027a048436886d3033a1b4c368916b098a43b487b8140833b2f1c5068b750cc62eca0a0c5cf051619846e3864b14062da42d28dc0824f063c22890fd024e43ec5f087990dc6050408d412798be049c0c788e2824f049c0ce407180e200aa0cec18f21ee239a093c49b024e1bec37187210d1205040c790fd0237227c08d88d68307))) (q (q (ReplayFast.packedGroup 6 0x281c15f82d3060e02fc14981ab02f613b404f82c3039e1204066812913750c1e04f8021107e21c416142c981a202ac503809f004a1d7c09a83070d5608ac4228020845708ac14983090592269c4ce886306cd0b2616481ad0ead0c2619e8a3d13ea218c182430784561854010829317120c1c4c087270d6206b451e430780420c1c15e875706a21cac39687930f0e1a5444e85df067a06b44b6430790c63972124c27d062e009416d827d062e00940608863125a0324124809f060e01f44198d871382055c6584307862e0094431888284fb023c00680c1004a05ec13e8309060e0d3c2ee831309d90d3e04f832b90c61f3c3208814860f003404780c10faa034404f8025060e26344ab89a912fa263c16787e70e110c1e060800d011e0344012832b060e2b0c167834f0c5a25b456e8996860f1f54012809f01a209f4184830706561ec425a822b0326034401286b106262b4431685a70176289456c8aa886570344071896704ae26ec167830513f10c1e115933f10c6008416183070e4e1d5a184c4cb1f7e1eaa183c1ad14aa0cf42118a3c858726444b389a712da2604384427d8faa05ec1248847019a09f4276429392ae26a40d68a3a84fb00941838313267e0b4c0e7895713524e3451d41cf804202fc35887af06d6140c9c68a4e830f06640d8400d830e0034060c0250585023e012819e801b009426d8943013e43b405580ad021e127c25a8a07096e218c91c80c105be023c4b88979133a1d4c00689808183417c3b3408f8156281c25b80d1015a027c4a184db004a0b7c0068d6f039e0b4c431810f06560304149836d14fa2924571862f0612023c71f859d04f90db6358812912f90a4e54b86b1151d03061698293018204a41b68a870c5e2a2a0c3d117063630bc28680250a3622847a680a3016613140ba85eb0692139c0c382d9196205940398e51091a198428ec0f71cb5146e286806f1e9a0c6c2628175222e00942738187185e0b641578cb08a1b14340cc802512fd143688b887a830f27045ee818688cb11941d583951db51196768839f1d89112e901892d1fb21f5c36b43ed9f6e3d8c1f6441788ca0e221afc73d031e0502196cc87028631da192c19116510bbe73383951ce909be137839507423362137cec5075a339211bce63072a39c2100c4c521da080411b85fb064a0a1401282ef06be09bc90490e517722edc1858c550d5a2d7c4a980c306590d7e4fb83ff13d90bbe26290b121da1b4459b84f105de15142e6851b20621402137c237064a17ec10084c521da173c13780df0a3a2edc62a8e8e84df13148768237064a09bc14290b1021e009428687bf04b6046415e86ab176e0c2c5578c5516be2e8c8a08953065b217c56b4285850a2c52192c28522d62c52142c2370bf608041a68285015e463c36b85491e790a165b4823707fe2e32137c201177108de5d98201098a08dc58a8bb90da647dc188835d12a60cdc0618ae0846f08dc16789a2846f09bc5db8bb30aa2153c0688a73060a2e32017d18b0d9a4664795809d005e105c23691b7063e113c3368285046e01dc2e883c31a5e11448cf81030c3641442258f70846f3cac04e9199236e462c017844f01fa008c18090ab0b020adc2d491d7046e0d7a180c61b11720742137cbb3089e153a100c525040243dc2a78b14840324b405d832d21ee463426290ed162a3124297826f064a0c047ca872b0e26155450183251a6208045c74555953e34c44e1455183522ee22a7c19112a514be35d8bb68a4b06a45d94287850e0b6a28ac19112910f7e1ef8ed488d311a41d683ab1995134e79585ce88d333141dc8ea088ab33441d68ea488a70eb46eb4451898a1ec2182c3050d62291a1c8c48f21410ace1c890650565111e6d48c9103b636ca21bc43708770e541d08cde886f33a41d68ec688670eb46794427884e2ca2049c0930965109e57c85a713b1021e04389a288471ac438442c1880a0b0457842059652081421189d6826f04dc0ab81431925108e2d1873316e9105e26186cd22c611b21f7c3ef1d9e0eb467843ef87520edc66f43e388662be2050c0a101c10f2e2b187a6873303d41e5407580ea39841d68cb687273bec21b437f8732331a1bdc3d30d050dde31d80fc847307c419f82390fbd0dd61d9884300f9081e174903883eb0fc41f98d5883ab06b4010418b9c2e063c742414f867e07c495a412f825e053c22b84591abd053e6918d20825f358c6b484551a4903be16c82af10e503a607483b5073a3582074cd5f073e359204dd07d03a1021e20b897a80eb0edc1d48cb2808b1a648f3402d80ea0df2010c01d01d2327a00ec18b008637fc0108d03003a01dc0a7815b1b4235fc0808402803b0084681801d005a1dc401a8055093602247db8e1901b500b600e818b0362129446c40219bf600740c580f107ba00840d888d906c2231a010c0431bfe062c6fd815b1afe03c404b80fb004237f41e28f070316169401b83dd005a0074080800f1e6a021c9558df100a60dfc3a186ed0135008604b80fb031601dc0218dff1bf6056c6bf803701e20f0470084610bf6081c30288b90ad2380c7ad902b029e1b8479a8da1025e3d3a00ec18b008637fc2288003003a01e407a8d031bf6056c6bf80231b4211546fe83c120ca22e47008df1040e1554010401d808607546fc81f51b42) (ReplayFast.packedGroup 6 0x10b41cd91b30966007c1ea807c831704f40b8416781320594247848d1e8a004c17341658132003c09482d50fb644640b2858508d1059616a87db0ac611a2007c09906361314007817481e7059c0b280f282cf059c0b8400f8132003c0598f4c801f3bcc007417f83e244b478b400f82520b6c007417182ca4e42007c099063613140bb80a303e20cfc6238241047e003c77a82b705620be412882390ec201841629063090e111427e412981320c6c0f890fd067243dc60e8f1d1de6460c0948171264e3c848368b4d043505c604c8c1d06360ce48c18ef303e204a467390dd0166028c78e911721fa1fec4aa81c9054245e403e818b180504a616b8f1c82271a6c34c8860813304a426381b122d6274c04c8a0707fe2a8a07cc6011d3102f62ac83f100a605ea05dc021167e07640f28ca8815b1e241179358813302ec35584c7036204a407c8099061a404204cc647017602b4355812901f20c343db80bd156a0264986841b227a070c7144099817617ec05680990c521aac26381b1025203e43db80bd0baa044c8bb841b04521c543c3916922d62a8a089c0bb0d5604a407c811304ee4e7409cc215245e1872089c62b015a02ec3db800d09e61aac26381b1025203e409080bd1e82278c6c1841b227a044c0e1817f1b624a4407e40f9815a04a435380ba817b191c05680bb0f6e003427981210252131c0d886ab0c36186405e830d01f240648bb82f3083643c40b880fb01fa089410a805702723d3c0cd8cac82e31aac094901905e602f40bf817104f2066e263819b036245ac90487d9201505fe3db80bd0d5604a48bb841b0386003427981211e1a36c20b8cd83042a4e7207cc129230e02ea05ec6a7025102ee05e800d09e602b42fd8099025203e40b887b70242131c0d8916b15461d54314901b0ec6106c05d89d307262cba0b8c0ad0f6e03e419781290f0a080c090817f13a5049e3628618815b04a48728129066e138405e84c7025206c408c841b015a0c448b5933f0972049c3c2879302e207542744171864626a2093c127088612644f781d51321049e263819b147a269c0ea8256817b301409440ad898e06c405684db017902b60f98315024e131c0d8800d0336439455986d90fce127410f80ad0ec64a6c52c8683060605c4008821904ee1aca0f9c4c7036204a408c84c7036200340568763200a08840f941cd815e3de20bfc4dd0dee1e4c973817e83570fc41f98e57167a350a0d3ce2b03b632ca0cfc009000e00d4419419d804a038c041858b06b60f3440d81d081e703cc6474193829217b20c3cd6f01b106060308f6281cf09a4073416582ca292a05cc1810172041c6f541818a9647b40fd8dec82f716341be40918122022479e4163815e174c341413f92ee009a096c3b7073a0ea466940f3829a332205ec12925a203cc05e41179172102c82e40e9860203f205ec5fb01320b7c0c3867f03260a0c0d88117001a099c2f480dd017a04b4074849320e103a61c4849101d104b63059166822f17ec08b80991f061b040c94117822e04a60cf8127801a137a08bd2d101e7301433a832a81df10a484e83728193120c46b40b98f4a159a049c093024d02d61ff88e0814b064445a408f8332248c006c00d011d027e68280e51a8502360e6819c801b00340468ef3099e0f6401280c9013e0dc486c8c2f02ea02942f585f1016a1134904880305b20bc427580ef213601840e8873f121a0abc010900d1caa14dc05c40ef869206040d382af0cc203bc28e40b5801a133c7dc809f185e0094169808d02ea0dc486c80a50be217ac1a484eb016a426c06d8d6f00c2122424782af01a7198414740b59f9604040d3848f258607fa04fc00d011a032477984e7099e009417482ed1fb20c5c94e81890d0e027c05a8be5185a4ca409682d307b207bc0e893110482034c1578f970a5202e67148b3f1c9a32c40798820813f0c5c00690a705d2139c0c48101253a0c7c7ec82ed011a032477984cf004a3ee4401817b026a04a2046c0af0faa189c1d980ff05d2174c01b85ea801b023c04f88dd0226045c006852b109e15e40a380fc801b04fc064809f11ba045c33c831721b21314006822b245202e442681631fae023417a8462827f027c33c827e813f027c006808f045604fc02e81ab098a48a40b780c9004a02ae16d80aa827f0034047822b0192131427380251fb22074617817524564bc49b882d3027e48e4244816284571314273841e839f0b6c234416382c639440b28cb082c7058c0b38cb68357023c787810121b20bb417484e7098a2074795809f019200340128fb91006438c094813502f606ac16d81ff1fd20e946328e851cb106ae09a8fb91ffa22e463184111bee41720bdc3e907ce0f4421e924515320742094c13f17e611ac0ff40c98192015c5ee80491e1d0326273909b03120154060c2e92531027e04784c5013e30bc86c817501822704130909a81830094047809f185e0b4c262817521b203f435080a7017f32c40a58db6814f058c0a68c86813f023c01282e91fb2221c04f8fd901920ba4443875f0f9604ac053842f01fd027e169809f01fe05bc055c0ab02c6056463b40ab9962055c6c3409f93820984787408f801a00940bd808f0182027c05580d1140e09f417f831704920b2427682bf05a60c1c14983090d6208ac31380d10156)) (q (ReplayFast.packedGroup 6 0xe220aec80b02ba466a1c4c2932316173a008c41f04ba07b4355802708960e241c585130e9600441eb8685088611140ba444b8d56009c20f81ed089600448cd90ba8897107c12e81ed0d56009c7af85131666388c75d4443892a107a21ac6011ccd107e20f858b086a10f604182c6883f10d4041841e886b10d4308822b01321e9c1498df6886b05fc1f387a70131107e30882c688370a4c26943e78c22162a1cec4070a2102661ce80988753107c20d41f383160fa41f38611095207ca096c12d075233541ca8ce0876b40243b280fc840b060c0c8820487530e841d68ec084131fd4470404584c212b425182090b2a11d402281f2873b0ed41ce83a91d8510be71981db197510a6214842da13a4bb2202c405080e2382211c18b1e29107e1ce83a91cbd106e73783951cc1026604c8ec1073e3b2204cc39507563b5a048c09101311046225809887fb3cec04c439187220262142c28501310806100809887ab114404c43b79e360262017c02f01310e6e287809886ab0d5404c436186c20262099c1330131030e061809884a7094c04c4393885e02620a3c14701310e368a4809886430c8404c43839316026200bc01701310df68b08098832f065c04c43718af202621b7d0a101310db63b5809886d7152404c43678a3202621a8c8dd01310d3e4028098869320ec04c43478fd6026219ed0f701310cce6168098865f307404c432b90060262191c7f9013106a60d48098815302a404c431d97e6026218dc9c701310c562538098862720e404c4309904e0262183c81301310a061408098860343f404c42ffa732026217cc4f101310b7e8c1809885a7480c04c42c99b3e0262162cb3701310b0e3ca80988583415404c42bfa1ba026215ad0f301310ac68a18098855b3f8404c42a1a20a0262149d11701310a4684d809885073d6404c427f9e1e026213ecff5013109e6809809884d33fa404c42679efe0262130c4e30131097627a809884af122404c4255891e0262124c48d013108e625f809884571b3404c42298d8e0262110c4e50131087e273809884371b4c04c42198da20262101c6cb013107fe280809883f713fc04c41f989f602620f9c4f9013107b627b809883b3131404c419b898602620c5c4c10131061e1608b7507f62c120c2c099222e23f20bfcb33224a1d2a0b4ceb712be00e4895824b0029055645c80fc828b0e9416d8254825313bc04c411587e2155c0bd410b9e7a0262082ce890c02170a080ccb5195203ce029855d0341035604c84c10abe40a477785f281a70264260855f03d902ce04c80ff07864282051cbcd0c962ba2034d18d0131019e04c86a1020212940a3406389661114082400f8132131418d81750132019c031831b03e2003c19f87070d5d003e04c911700c60c6c94c800f072e408a033c099222e04a416d87fb00d2018c7e8831b2532003c17c866d05ea4c7406982b5014602cc811807d233e065460140638132445c0cd8d6f0252003c0e487db05a6018c033806906361fec06a848f03fd035624d8185030e14ea034c099063613140ba8099001e01a4003806700c635bc26a848918a501a604c80690d5d034e0f882fd000a3da2034c099001e04a488b831b0016004c98584350206045408080d320460cfc9cb82a900d2123407940d38132138c2b7857108f901a60f89023067e311c11c81f9066616e4630400f8132003c09482d501a6062c06a831b00d21aac085814502d20264414897726b21d6c05d410b813201a435580d3001e1fec2628c4b027901a604c800f02520b54069818b0ff601a464181551e9e04f48798d6e80d30264007812905aa1f6c069818b06361fec08581711ff605fc53880990ff6003c09e8ffb105a062c7868f4f0202444c26a869f00d1042e04c800f02520b543ed80d30316035418d87fb0dae13943f88171021604f415691e51ea105a638d83470fe243548694155a50237540b48155193506c689d8098830f43543f8406981321fec2628069048604f47bc84e30965034e04c831b098a05d404c9117001e04a416a87db031603543fd80d3091a123c24d8d6f030e31947db8872830f190409e8e8502ef2b046e840d38132445c007812905aa1f6c0c580d5098a034c779809922c2026422a880506de104c1f140d38132445c007812905aa1f6c0c5831b03e21fec2628177014611a4841824304823c341a3818709121d94069418b8132445c18d84c50316020c247898302e9062e04c831b0316003c094911703e21fec16992990a4e016c1a381b08387016c69641b18fb606120c5c099001e062c26284e3033600dc26a847508ee2fcc1c6419b81320c6c89d418b81320c6c3fd84c512624a4206ac00f01aa02643fd818b01320a4488b8083251601ec246805b1c3e314a0c5c099222e04a416a87db0ff6059e24d813d02cb47b46db40d58132445c007812905aa1f6c18d825d0ff6059424d813d0cc2062c33080d482cb02640b38165222e04a424681fe82cf02640b29117001e04a416a87db063609743fd8167030b126c09e86610a75059e04c9119098a061418e928708f2206483a41658132059488b831b0ff613140b385630ad205dc97c8242831722443518dd282cf02640b38165001e04a416a87db130a19b43fd84c50316138c1c1819b1e16388c173419b8132138c33684c507fa) (ReplayFast.packedGroup 6 0x744904825505b60e940354225833e095412b8035044a0ed4031422584aa095c112419f84aa03fc0cf87fc8463110c1ca83ab1ce1060e30d87010c3103be077839507563aa20b7c2390dba0f4c1ba4153869a0b6c3ae806b1e5a39341ca8e4e822300d41c9406b86f2158c2c4853f00d503be750839f1d3d02ae0cd822b17cd01ae01380fd210a009c031c063072a0eb465a406399660e8472f4037892a009e23f8255049200dc01383c300c601ac16282db074a0cc2035c64100d61814745406b85ca1754035811f04620b340558025067a385c07786ab022216842d1862f16ca40844ff4111979a2edc5d6917f0246044437a879881df181c14c40ab85b60cc2031c0270786092412a80630c3a1aac115821b0c820b6c1d280ab04623962055c20101562c3c0c8800d129d02ae3e08b29032200344b04063956e018c16689aa80c709541248031058a1964320803700c60b5c19b8f4108fe1aac101826e80c7038c75180a707b638445ba9021108900c60068152804f00c401b824904aa03fc07e8063015600ec0b7802303b2080414980af001a1a1c013802101de1a340c181db024636c459e85fd1b8503be1628beb05b60e948d486051ee6394a013c255001a009c9b786590306048c6e240ab8156018c07f80fd0112092401280ed027a04648f5406380c60c0416d83a51961018e07e80ff006200dc1248255007605bc01181d904020a4c057800d00c6009c9b786590306048c64b40638c0e17f45e78cc300c632f2076c14b02ae35c2031c25d1dea018a053c3db085100c61248255006235bc91c820101fe03f401d816f0806008c11e822b043619040768c87197e029c0918cb11c2e0ccc16a40ed806209546b7923901fa03fc0b78403047a086c2fd803701c60b6c1d284731c9900c62fd803701c600c463b84731b1100c62fd803702ae038c65983db0a6a00c4077403784aa00dc07680fe847b0a4c140861906560384860823d0e0d03b665d814b01da0a5c6e04037806e0b1416d83a51ca900de12a832507860efc124825501c63a1c7398d4b038a17ec304829904ba00da192c0f507d219047488e651a160f74118868b16c900de01b8e910c82086416d83a522bd00de3158411064a00dc1008beb1c2e048c6e04325a31619647328e871ce617646a58bed15910a5e01d8fca84df2ecc5d58bc7179210ac3e08297156e4394573415d82ba09ba132c8e7031e258a0aec32502ba0992192c2650ac642441448325069e420c14880fd075a324c4328cfa869f0eb46374325a5ba0c1613082eb83b207ea15ac6190b150a3e07e88c684cb0a3c768909104c90a3e1dc8cd884cb37640a58cd8845309740af42058132020a0e7c2db0b8a0b620c6c21b03fd05ce58a8c41176d02660c6858b0132076410240cd82e641bc066861a831b073c0ec8205031a04b20e7c099039e08160fc82610aed073e0ff82c70132016c0c5801102e5063679683a8830f0a4c10241758812064439e415f856a080415a81ff04aa05d40c68949031a0ad40ff818704aa0d3c0918ba10452198456d864b056a07fc12a8175030e057c2bb8de103fe09541ca82b503fe09540ba818702be376a0c6c2b503fe09540c3834f031a0fec12d81cf04530cdc7a041cfa2d6296c5be83e515a906360ff8255031a0ad40ba818702be096c1a7857724123d0419b89631212061448a91ed123e2ff422e4187856a07fc12a81cf02ea061c1fd823906d61b7457c41cf82ea08e41b5819112920fec36e893c830f1454583415f84b618ec0af80fc82eb087c0ff81fb047212520aec3ab086504261d281ce804f112485f8641247219b40cd916704ba46dc1eb806280231aac013841f03da097400880cd02ea061c0bf83e726f207440ae84b308c604240a341878022107c9d1817500223e4c066836482eb0c940668011083e4e8c1b240cd8022107c0f686ab004e1844066817508c607440ae8f930012466a0bac0cd04561844008841f04ba07b40ba8229030d051e0a3884f116108a69048494830f07440c380379a5e47cc01b812a830f074402b849505261344720863f04c904ae1a0812b181d05d60088611019a3dec0e840cd80224e8c20f40118022183411582290c22086c20f825d03da1aac0c38175019a2be40c38011043608ac355841f03da097430882290c1a05d406683fb160d033617581d104ae03341c7821d803202741c940cd8322074412b805500b20334121894f088608744998431051e250418289008887398c1cf8e5e871f0744013815d2592006c192c037006a09fa175c02702ba42ea147c325127d05d60c380110c2205d4112c57703a105d63558027083e0974008849503da086c114822b030e05d407a805504fe18dc4194175892a009c07d82931c8237dc32e838f10161114333817506a20bac3ed82db051d061e0088611083e086c306808303a2061c24a87792412206c112841b029a073a20dcc8b07563242112c243029601c4112888e830f0044308841f0d56009c0f6825d0106074412b818721750e2e67a83ab19b5061e2c8919b1016388c00485f68023162c0c38011010607420c3c011083e09740f686ab004e05fc1f381d102ba0e2c9648389006e018c42c829308360f542e780f500b201a410c8f5b0486061c0c8873d06b63a221c5c41f02ba097435580270f7a)))) (q (q (q (ReplayFast.packedGroup 6 0x86c01f40ab811e01fc0dc8277060101fe047904b000a01d47ab807f013204440b5826108be108c9ac810905b204d40c0407f811e01d47ab807f26b2023c03f8075015605ac16340ab84c2023c00282d905b602ac237842323423bfa055c08f00fe01d416382d900fe3d5c7f881cf04720d0406e89b323e1023e03a8f570156097c7f893a3011e078c0418c5105b2073c11c83410479078e22f93a31fe209847ab878905b20b6c0e7813505ea108c0c0c0ef01430a2403080a0811f45ac12f93a305fe3fc4189807501563d5c0c58083011e42ec0c081e313660ce412b870303460ae212fc07504a5095e7ab8703048608fc79082fa84a7026421e423d81ba095a11cc33f039d02ae7ab90992216435c0b58099093608f4651837108ae0ebc1dd8cdc80eb158c2c4854307963d942b1828921223cb496e8f5700ea47bc00b907f1ffe3fc42c5850b176a0bcc055840707ea3a1412980bb05b2073c1a180cb0bf201cc65e41e78602148c16d4183830600840f281e71971060e01082e3196104b611c8da7228e0582093c3c70259026e1ba80250136049c0d483750d56060c463818d026603f41248f4104c60cdc31d866104be0cd46e34127824e231c1ba80c305a6060e0c7893c824f0dd404d81a90d56063409983c305821874149845a81870dd406180f5057d03363308d8b0665030e02a904706020dd204dc0c303520dd435580cd0106026c14b92dc81370a5c04d40cd831a057c09384950f4e0e1c06640c383520dd435580c3031a04cc0af849506fa098425081271ee20b0408892b2824f049c23882930305049e09981ad024e157c42940c38352030a1bac3e30d560bba07cc37501f23a321bac6030c123a221b8cca3088e115c67b8e4903b638921b2c97f0d6a26c2097c9b3025d0d8e7a1835990f607560ea889e869f21bc20a86ad04110d364d98d4c866b2b543258b7c86570fe46c042f3866a2c1c179829706560c4419e8b8d12920d745d08123066e2b6c330813d0c96371a19ac2f303220cac4a442f384362c1c0c8800d129109961308196845b09940c78a0e84030bcc1ac40a7878602a201bc22d0562160c0f083c306ee004c2af822d056206a432e803708e2183c1e185830c7a028c3e2801f0b2e08045a68ef7014d08066be8d791aea0f6c1f140a7800e17ec01b84710e7e038c0218db9014e3702051c1a9027a08048f6829d0a0e028a158c495013108b6307815e806f08b4307815f05624494827822d0c1e157c2d4803708d90ac60cd822d0c1e0df2116c55f224a413c1588f7304590ac6892904f0b16009c1588fa2862b1aac0ff4213857e0b6a0e3c6090a5a141493440e984360db407441c18492009c1b18213038106563208977023e3af2078cf2b067603c40068285074a03ec07f807905b606a40bb8255032a071c566905d0a7609ee011827e832b095418a41778c82194472c40f1801a03c47dd827a81e30034078825506ce3e1419a40f1801a09fc795833b09360b6c32081951ade34447e880f102ed0cee0ec831c866b24ac0c781990f350cce6fb8e410cb90c9e1fa8d54864b47b462242ef84420baa166cdbb1b7e071468f42c5864e3faa11ecca3047a0eec22342c18436186a15cc21b0c39095e4d981e28137026c30d40c384ae0e7406188cf03b20c742098b58852f076410d837c81870a0414b80250622086c1ae83371292030c0c788a4852f2c1c0cc88ce85030a5c15c828117350ae61408419119d0a5e4638b75081a2d62140c3ff08022382137c14d08d1041e0838adf02422542131c2010935095e1ce8b5d0826234a0c4c6090c0e3a1a095c34102560622123c33b027904fe09f90ba847b323c64583af192108e66d3874b23520be20cec53f033908de64a81571af508960a18c80835b086c30c419d82fe161a06cd2ed0e0a2cc202fc05f01b105ae00b8494822308f400b8110827f19b409f411183ae044415c408f811e2f5c1d58bd0811f0ee41d68c3880e3106c1dc845280d702ec043401784aa01ac041816b03a201c412b8255011e080c00b408f84aa01ac0b58083011d05ae038825504720b042c5408fa4120422038c25704aa01c4047818f24120c440ce8283043635da047c08f00e301c412a806b0106095c0d6816b24120b6c1d28ccf048e332c7f8823682d7089400681ad04ae01ac46c84d900e211fc43d886b02460cd490480c306020c4444f88ab021e0b3419b816b0de61e4c60d8692835b01ac12a81ac847b4e8c0e8423786fe3312112c06b11cd01c612a806b04ae01c411b88d9112221ec4739209001a095c03588d908fe21ac44f819102460b3445a830106220cdc087844902d60be437988e50f260894035800d10d623843569153119d08de0358257093608f412b82550c9600340c78199125208dc48f423d80d600341324237866e0c440ce822584360d720d6c07310f501c6039807110f5067e10f81fa818b037c062865682a7351c1fa82ee80d705bc03540ef81fa03ec02d903a80d7095412b857704aa057c035821b0b1607440cf80f500221194162825704724824149868704c61a3400181ad046e00ac506406b833e09540af82570472089403581d701ea0ae4040837100b203bc2c590830582090c123920905b6054c58382b707f6145a077c08100b6482416d83a501dd01ae12a82570aee) (ReplayFast.packedGroup 6 0x600a801f000a006c00083c4809302bc10e8682806b355c75781c51d4d00262418baa80030204003818b000207ec110801500363d547c5836b0216085401a895500120d7c10783090f120dac0858049031607ec7c58221261622c400b826306020c44779901713060e340b090e5101a02e2004c0571d6e30a43c492b9069d000600b801501024c2c21c801b000e00040049063011e1dbc98588b104f206cc4c183008013000400a8081002e4c2c21c800700360024047820306be024402c8c5a81230b940038f55000a15cc2d98e0f020a000a047c2e504ba4c2c00b818b07260f8424284b280130054040930b1162006c003818b20823e8406f82c30d3a00243c48ef3212d000600a808104ba005c98584391162001c7aa801b000a062c1ec88e10412340401a8955011e410480791b901be12cc161840f10160002047c3d91a9202366a68d45042e351a040c017000e058a03ace891cea07146a64065804e0b94872805f8a96041c02ac13d1b8d012e0a28030808b0dec085401f82d6081200dc58b07860dbc00d83c3000e005400289c1207e02bc00f403da3a60a8c8038160803f4c2c24d88b1025d006e1e1801a803b16042c1801e802b005400380170492058c041401584c202a2004d063039d001e003800913820afa004c04b000e002410d85e68013001c19c8005008a012c1e28249002a00242c9930b05a622c400e91fb048609147a49341208e012401e92e126b634041b18884807b099c10c82f901ae03e41008f670396152c0838dc6803b001c19c82df000a001c19c804500960f1412480150012164c19e8f210f45002698582d311620ce40c583e9093600d4024895523f60ec4103832f067a0c041ab80c5026247b421f8002800f00540258005008a0f14124818b07b2001c7c583e9006a2704024895504860194000865720c607ea000c2d9055e394c7268e4f1a860cc41f98000800f00540258005008a0f1412482230012015c12c805f1382015404880072682411c1a2851f0f120b64145803d05da0c6413a8241003a18342f3401d87b23ca42948f21003a01d434892ed0e6a1cec79b85f50eee1dd43b4808103ba38b471b8d850aa611040e38eb71c26193471c4081810239c201ec005008a012c1e28009002a017c02a93410f120b6414589c1021612c40488057000e147c823801704460f6414387730a8a18c431e90c10a9a1a0401e801d01f24bb439a87390bea1d44210807b03ba06840298e7080f738b41f88e3480bf0014022804b078a002402b80150492005c1ec82070486017c16c833f049608fc0f88e0f0006023403d804913e2151431e81e1095e1a040b4807518520c3c97680e50e6a341c2bd8d08811b012c0028045078a0924004805f05b2090c02b818b00ca032c831848703f5017e0048243040e00540258005008a0f1412487891c1e08549a0814f10820abc1a2816680af0b6c05640098096001402283c5002a005c02c80490012015c16d83a50182017c176824507460b842e08e59013e3a1202fc01500b24a6202bd1a112a9002600a89550012003402f4015800a01140258015015e1f543f7916b231e4e4c14980fb20ee03c421281612459005602580950ba201e419f825100ae00549c940578232001402280570f121fbc16d408181e638c202bc0af0396046404a804b000a01140c583e90216068c06b84a90c62015c04081290dae07ea040c23b01f5015e08c807700f2148c17580311f6a0512025c00504620116022803900ae090c0258565067e241a02bc18b13820fa408584a9014e0f9c0fd4045831614fc7c583e91382020402c8243008a420c0fd404580ae14fc71e8f8b0786160c1648077008a384c046849a810300d405380808073078425780d280570884947400781223bf2002c007005600e4047800501560dbc1df913481570d84832403d9cc600f400e408f8ac6369c1f440398056001c01c83bd03e500e60038039005600140c5810b07d20f4c0d19361070a023c64e817905b5023e08583bf06cd01fe21480759cc600f60ee8e2a805700ac002800700ea00f4003802b058e01d61df8035015e0fda01ec24920ca44d201cc1a90582086c2b485e71ee1007e0c5801e8057001c2b1818b0056007e00f8eef0b56161a015c3bd003714fc7c580a8800b001c03a802b000a14241c08385169a00f410a810b095a0f4c00d82c7007201ec84b85d1045e0d24126810d10960a8c09e401b8a120e041c2803d042a042c1e98b4d0ae215a40c583bf003605e49a4401b842a042c1e984ad00fe0b6c16c81b510960a8c854801a80ff451c3ee80db23e20b4c4d9403d969a0fa471e8bf1007a0f4c0df81bd003609ac3f9810d00e70a8c12382d8800b001c0398075005600140c5801f0a8e0fa47c5821103f2092482e807f20ca023c14a83b10ee5023e2a383e90422023a03fc007031601d40158073003e151c1f48f8b03f2092482e83bf042241cc03f808fa69209dc0d8407f8a8e0fa403980b1036e0b6c0c082d323e217cc172820880e7062c03940758316158c2a1801f00e70f447778215021500ae003802b077e0924832935880570d9c1cd40079eae01d4047904b26b201fc047904b00ea02ac01e80ff000e41bc160802b268a0bfc9d1825280573d5c169861323e20824039802b197102ae77980aa8303)) (q (ReplayFast.packedGroup 6 0xfe021843b19d20a240218cf90b1601043058cff007e31ca020c043008210ec6748cdf02ba0f6c02290d1168a0a3a022c043056a33e2020c43707de062c0204043875a39b2020c41703f500fe1fa82f2807b01341f9817a80171aac0af86ab007a00fc00582bd010a06a401782ae801700fc01e82b103520af4355808502e625dc15783a5059e092c5878b2916561fbc04d80410b02010c49480d10036211c0e9800b00f202ec312813901fd010e26c84bb085602140b6865f13b20c5c179890d0c560f3a020c0850fde092c30e865f2016444201fc2bd007e1aac04282ef0e3500fe89282bd0d56021415783a502a20ff418c808b064618e431a836500021734492858f01f100f635583048073188413c4033831e0292015c23b23ad00961ca83f107e6357200ec15f0561005618a809903b20a4c236831d12c2254c00a894f0f8224543f787b100ee0f1c08b80fc802b11b44b081850352063449482c5002a05bc49e84bd0b4e2b4200ac18d12520b3c47a40059c9e06ac05d4001800200540028126802b0014000801503a1006e10f812a802b005400e8001000a018a00ac58b004a005416d87ef003500a61108df28037162c012801505b2006c000803d00563e8c014803900660aa41cb8da70a6500ce000800507b201042ce80328057162c012801505b20b6c1a1802b0a7e38f41e9803f00b10106021842f0bfa011201fc343044219bc15486a901aa08cc0e48854807b162c012801505b60b64324803d04420d0c35480d500820724226403d805200e4012806f061e233c7d1858b004a005416d801b0002001402181db00f60e5c8e78da7099a1b5c74c85fd1d2900a67d1858b004a005416d8001005213348e78041029232f2014c6d70e36330a012c58b0492006c000800507b200943f2827906263e8c01e8029072e13ac81293111b4e07dc169849b23da00fc07b806f190d00fe2998039193100a601f802900de330201fc54b01ee01bc65e85fd006500f62c58249004a1f9413c83130036000400283d901c603f498880290a9602040194029808638e466086431cd500962c580170002225c17c8025025a009a012c017112e0be477992d900360be400b8001031600941808d6f07da039c0ea8884803700f40148215007e217401e801b000203fa01fc03d0002062c00e815d02d618441be403d8b3a0fa4917820b241d00a6000815d003a0fa442e922f0162006e029803900a6000400283d90bf6023401e801b1ce638cc0ae8e87008e150c7cb83e91cca3a3c8308029022a3a4429c841c807b000400283d9007e4d642c5806f00da01fc0ef8e2d022a38d200dc2150a8e00042908005169a006c0dd91bd04d607442c58da70216058417c808b00820b64918803d01d9006e10a8001041a171c00d8e1d02160f4c0478057228e1f74037835502820b4c1a64057841a023c2a38b4d05b20b6c38d86d700ae212a047c2670bc9023600080050aea0742029c001197608540028001196a0744029801d00c5014e654805307b2162c0468cbd18c60452019c5fb024e0744046858b008601140d3853d25da00cc39a8741085e369c2a6808f196a32a420e80bc811f076c716807b2355023670e8f97197638cc2a181db018d0206002800103a2007409385fd0102010406a8044810300040c582c31f46011202cc18b1dde3e2c1f480050002074402080d5024e148400a82db04b20b641ec80590086069c06c81fd07d6020404692c10dad02361a186a904da0aac076832c810320241fe871b256101668308543245e2d3478985410fe61c6c36b805785461f82020c01505b61fbc000801505b60b6419f852104963c1400281d100820fa49178223024e0a2c1ec8043034e4bb439a87390bea1d44080803903b638b4719848b0bfa47bc71a823504da055c6c2404584e2010a020c001000a005416c82db04960cfc0e8853f207e0aec70e81f7089900560228015000200141ec804100b2023402b81d110ba00840f2806d01010236000800507b2074401f8b3d10ba008465581e51c9e3934216848a80b3000402c803f167a21cc0f281eb004221741e6405981c600e4000800500ae072c0e8885d1b4e1ee401081e525e9015e19f93590176240c12085430ac20bea020c04500de010402c8045000a0f6403f805703be01ea03fce4f008e0202020c059002a00141ec801b239e46fc955804100fe0e9443980819c9e045472b407f84960c5c9af4059800200148208f9703a1011600a8001000a01141d281e900ae016401f856b00fe410406f902b1f2e044c97d829880ff00040028015008a0e9402b8059007e2cf4807824b067e08cc18b82fc80b332f41f88cb480af0b3c5834045800232c201fd359218a02ea01cc06f11c1006e000800503a10056157801b000200141ec8cb11c9e011c01c80151cad00e60028e4f000232c41ec83c7049200fc01c8e4d0a52150c910802906e602ec72d87350356156c3a091aa807f32c4023818326b2394c1b481ab0662208a00dc2af000200146588e4f0036395c820913d1f2e4d6200dc04707b200561f8855700de05ea000c00d0002001c00a89c10089005647680018002001c00a801f003a3d5400d849b261622c42fd800507b226cc6a38d1f08b235246a890630119006e2fd83d90c36223401f8fa1212e000c03f80eb1851) (ReplayFast.packedGroup 6 0x475c0088009010a080c10d903705264a1c917833b00d60a72004c021000603f407f8089001a00148f58917001205d41a1801a8013000c07e80ff0112003400291eb23ae245c01082f105d200249af80e100c200440d482f306960fc415b82dd049242ac149923a8043000c07e80ff0112003400291eb23ae433400492a500370abc0164009800603f407f8089001a00148f580e100220e941d3802104aa35ba002c04500360cfc01f8011049200e400180fd019e003409d8251056601041ea801b067e00e400880450492000c07e80cf001a04ec12881c100120e940138255007e0ef429f803d0176001417991ce807b007c61581a90c22065201cc011008a092401f801b067e002400180fd019e17bc01c8917048201040e5803d05e60fc402383a51b96052c6634047800603f406783d4807b00446d3803c808b000c07e80cf07aa00fc0048003074a008201fc009000603f4067803e8083000c0e84039867e3d147a381ef05ee2f6a00dc009000603f40678039003600b201cc3d50fb500b6001800d00220084124813d017d0086010817080370f5416a400984b6086410d800301fa033c00881d9063a00b48d340038006006c15f80f50012046414640098022000c1e18197095600340ec831d00360c046978077057e100c18887b1052600240058203237e064c081835305ae350441a82ba80370024001801b003f00440ce80af0165006e004801100060f0c03c80770016065c11086d7003e2fba004c01100060f04005807704360f5400d4003802201dc005800900723d14001822b0436076414987b1081602bc07840038012004403b80391e8a000c020918f02fd01060018009002201dc01c8f4500f2007a001c003001200441df81d90559000e0018039802200241df82648013004400482490789002601c80038022002c10c82c100ee00340ec829320060afc3d88263118245ac180802d0c8203d42e78d2f00060b9414d80090cb2226201cc01100ee07643d880390037006c008403983b2004403b87b10095006e07883a505b603d400d402d80220a4c3d8916b005900c60e18154805f0cfc69b402d8b9e009a012c01100f20692010c0fd073203fa00fc19b0f623cac18f8beb013a467a008c0110b16007c010802d01ea0064179860f004a054a016c0990042075c00b83928043018c00fc3cb0023004400f80fd03a2434413380208023004400fc23101de016c07a905704fd004604c811100e200440a58cb90132044401082ff003e0d1c038814304de052c0e880fd21a2005c1ad8121075610d463d8ae7222a0b4432c838a80430264088807104de05ac0e880ff01fa022408482d9026a0282008c1d101fa434407f809902d60b2c30b82c103da004410a83e103c604fa00fc09904c208a4158401d8436057a00dc2f303ea0c9c755401980160c1400f400b83fe00641e1800b003600744a589ab0312010407c401d805a0064304800b03fe00740188267054201041868026803b006c005804501ea07fc1df802d04920f0c00c871b010a096c16980df003a0854013806521ca198200ec0df01c6007403a84eb054e0ca4010401b801607fc01682490032066c034819f0c1200c416f82f9066e00e402f400b8036381c03b83d5008e006c22781ff078618742da8bf50c3606a412a82490032002c16d9199005e41d426b8087064a374a023c01b03fe011407a83c30c3a085430d85fb005a0efc03b80190016038c00e87830ad6096c2d482db0d85006e0ff804501ea0f0c30e82150c3600b41df825500f201dc00c800b008e007496987830036096c1ea82db02ed011e023802d03fe092402280f50786187410a80030a62186c0d485fb003225dc042825b08b63dc40fe931f0a9a0cdc26482d70ed209640d74047815e0116022801906d603ec0858f2b0185011600c800b0d6e084c03b83d48043038c166401d81c6008461481dd003a38b201ec3d5004d00b601e8077007e00b415f404380d23d6a016c03d03fe0f0c03b8019005a17ec0c480f9007e01062c7825b0612410418383470b9100b60ff83c301ea352407a81ff007a09241e180e30082096c1698043009a0fcc179802d1716251c2a6855d0ab6048c9c38e49206636ca021c1ff077e0f0c7384041807a01dc01fc3d505b500f60ff83c30032002c729401d8c12071200cc1ff1cda010c00e83c3007e010407a8067008a154c0718019007a354a00cc01d00f20954021803f008203d40338249028e006403b83d907b6011c68d8d6d02b208546ad918b0526402c0f3404787e60bcc1c48e94808b038c6b58d9d009a0fcc0ac82f31d72011401e802d07b20e2414c40458a9a15747bb8e4a8083007401f824900f209ec07d403f808600741e18dc9008a03d46878e8d06d6042c01f8e6d0aa601440718461009e010485185fb0e6a2cf4092817f205617d471d8223034100fe071861d05322dd402383dd007e3b4a023cd1507b63462022cdc90086007412483c3052201140238d5307e6125c74e4047808e354c1f982f306560a940be88ef128e05a414c4045803a09240218dc90522011c3948044808f011c1f9817d1291011e0a68d5a808b372413184591d39010e00e83bf1cf5010607c8460807f0fa45ba846107bd007601f8305003900fe041803f07720eac66f403f808633e401f8563086d))) (q (q (ReplayFast.packedGroup 5 0x3c0400a401b8012000412e8e7e801f063c004821f12b6001e20689488003000c0028301057e00ec000830904423c8400c8015000e06fc007888500060d62000c003031e0884791821f11ea000414040198006098424d40158006098410f82211122002a009c003119d001e8728005800a000c10f80071251004625d88d080170c9433080548013002c197800d0011002e00681a90006002410d808501ba0a5c188826306ba0cdc039866123da26cc692822d1121002600289290006001e0cc886a800b00cc001c0030022076418e8005000e002c00483d5076e482418b801300ee073407e80cf209a0c2406f843905d6093c337869d0125002e00380050526000c2e7817f0085002600180050022009c0cb822103b20c740188fa30789001e00280030022076418e8293001a00948b580af0766463c3f780ff01f60e44011811d00162cf402480091f6a3434322802f000e0b64157811f1cb100260088027063500160088005001202bc3f780f08013001400885fb03b20c7400180310526003407180090c1a08ac307801900ee1ec407882db074a009c04e80f502ee005401a807d0322056c2138d948033000c00881d9063a00c40e84009800600440ec831d006200640e88003003203f400680ff011200ac0ff8005002206a40ec831d0062098c305802707aa0d44067805d021e119c8868009056e00dc01084590539002616c82af02c9001600881a903b20c74001800d02660a0c10d801d0602119c00c80e91e82381c88a910d20520cdc0514003800603f407f8089001a0014070806103a2000c07e800d000a03fc04491eb23ae038400880090036099c01683c9003e092412a90b704c635bc872866123da00a2016c02d0036099c0028148805b006c006829304ce004400180fd01fe022400280e100c247ac8eb82f3043606b41b6813910863d047038263019a0cdc8f6802907e236ea014cdad192a36d46f581db010d007e11b814b0449006e008801b000603fc004829305b20b6c2c082f3035203f4044800d000a038403091eb23ae076418e8285003e0a94014802d1b86052c22c8cfc805b00846ef4029800603f407f8089001a0014070806123d60fc46dd8021829632d200fc7c70cba171200dc2930042002400180fd01fe0224006800523d60c0c008802d03b20c7400d81750cde08840348343005209a40fc81870b9e0a7c3118137004e09cc049401b800603f407f8089001a0014016800923d60c0c00883c900360954173801f258100b600180af01fd008616c80088037000c07e80ff0112003400291eb030e173c67d814b1bd1002600180fd01fe0224006800523d6) (ReplayFast.packedGroup 3 0x239a005c0010151001600580050006062c16188e680230024001801311c1002e004800311c2002c00283830022004e35688e48023000c45580010006062c008831d04d2236496388d68023004c00480030809002e0078ef30015003e004800300021a4447086ad061e0d1c472400b800621ac000800300160d1c45a400b8012000c442869111c2002c13e88e508f6235c18580108017000c07b800a800b000c45a4001800600240008019000a087c110800f11c2005419b88e710d611ec18082bf0246025c00e86ab0432006c113917f11ca120c06489b30f2e046c904868f0e1a21ec05b8884803b003c00c80050622)) (q (ReplayFast.packedGroup 2 0x240068fcf000200340c780068003000c46780090006000405a88c6800300340008003124d00060018005116a0c8400188cf00060004435838311ca239c008813511b2002c00b88d70f82439444f40018012000400188e111ce175c005800f068e3bcc47288850b460c2c40b84bb002e235a007c003001e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26530 : (runProg 6 (evenMask 217) (s26530,get4 s26530 0) p26530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h40 h60 h76 h78 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4502 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1117 u24 24),Z5494,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z2034 40),Z6272,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u40 Z2846 40),(R (R Z7506 u24 24) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4808,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1355,(R (R Z5584 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2243,Z6760,Z2243,Z2243⟩,⟨Z3195,(R (R Z7670 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z434 65),Z5226,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),(R Z5726 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6889 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3467⟩,⟨⟨Z767,(R Z5371 u84 84),Z767,Z767⟩,⟨Z1799,(R Z5818 u103 103),Z1799,Z1799⟩,⟨Z2660,Z7204,Z2660,Z2660⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4584,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R (R Z5518 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2051 40),(R (R Z6460 u24 24) u88 88),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u113 Z2921 113),Z7549,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z277,Z4838,Z277,Z277⟩,⟨Z1391,(R Z5627 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z6795,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3258,(R Z7691 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z518 12),Z5259,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1553,Z5746,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z7059,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5403 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1825 40),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2748,(R (R Z7308 u24 24) u88 88),Z2748,Z2748⟩,Z3982⟩⟩,⟨⟨⟨Z88,(R (R Z4684 u60 60) u124 124),Z88,Z88⟩,⟨(R Z1196 u88 88),(R (R Z5539 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z6576,Z2156,Z2156⟩,⟨(R Z2995 u124 124),Z7612,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z310,Z4869,Z310,Z310⟩,⟨(R u12 Z1416 12),(R Z5655 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2357 109),(R (R Z6827 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3292,(R Z7734 u98 98),Z3292,Z3292⟩⟩,⟨⟨(R Z563 u76 76),Z5284,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1591 93),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z7103,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3642⟩,⟨⟨Z934,Z5434,Z934,Z934⟩,⟨Z1854,(R (R Z5866 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2777,(R (R Z7338 u24 24) u88 88),Z2777,Z2777⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R Z5560 u103 103),Z1323,Z1323⟩,⟨Z2218,Z6712,Z2218,Z2218⟩,⟨(R Z3048 u124 124),(R (R (R Z7645 u24 24) u88 88) u98 98),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4898 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1473 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),Z6849,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,Z7832,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5310 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5797,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),Z7139,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩,⟨⟨Z998,Z5467,Z998,Z998⟩,⟨Z1960,Z6084,Z1960,Z1960⟩,⟨Z2815,Z7368,Z2815,Z2815⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4520,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),Z5501,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u40 Z2038 40),(R (R Z6356 u24 24) u88 88),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2857 40),(R (R Z7510 u24 24) u88 88),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4818 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1359,(R (R Z5595 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2269,Z6768,Z2269,Z2269⟩,⟨Z3206,(R (R Z7674 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5232 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),(R Z5730 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5376 u84 84),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1812 u103 103),(R Z5823 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z7228 u24 24) u88 88) u98 98),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4610 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),Z5523,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z2056 40),(R (R Z6480 u24 24) u88 88),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2942,(R (R Z7567 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z285,Z4845,Z285,Z285⟩,⟨Z1395,Z5633,Z1395,Z1395⟩,⟨(R u109 Z2319 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z7699,Z3263,Z3263⟩⟩,⟨⟨Z538,(R (R Z5265 u60 60) u124 124),Z538,Z538⟩,⟨(R u29 Z1557 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z7082,Z2522,Z2522⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5411 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1829 40),Z5846,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2762,Z7314,Z2762,Z2762⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4700 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),Z5544,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z6600,Z2178,Z2178⟩,⟨Z2999,Z7621,Z2999,Z2999⟩⟩,⟨⟨Z328,Z4874,Z328,Z328⟩,⟨Z1424,(R Z5664 u103 103),Z1424,Z1424⟩,⟨(R u109 Z2361 109),Z6832,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3299,(R Z7748 u98 98),Z3299,Z3299⟩⟩,⟨⟨(R u12 Z569 12),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1595 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩,⟨⟨Z979,(R (R Z5440 u60 60) u124 124),Z979,Z979⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5870 u60 60) u124 124),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2781,(R (R Z7342 u24 24) u88 88),Z2781,Z2781⟩,(R Z4222 u103 103)⟩⟩,⟨⟨⟨Z139,Z4780,Z139,Z139⟩,⟨Z1333,(R Z5564 u103 103),Z1333,Z1333⟩,⟨Z2223,Z6735,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7649 u24 24) u88 88) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u40 Z360 40),(R Z5196 u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1484 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z6855,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,Z7851,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z585 12),(R Z5323 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5804 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z7156,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩,⟨⟨Z1005,Z5472,Z1005,Z1005⟩,⟨(R (R Z1973 u98 98) u104 104),Z6156,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2822,Z7388,Z2822,Z2822⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4542 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R (R Z5506 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u40 Z2042 40),(R (R Z6404 u24 24) u88 88),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2877,Z7519,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z233 65),Z4824,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R Z5609 u103 103),Z1370,Z1370⟩,⟨(R Z2289 u124 124),Z6773,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3211,(R (R Z7679 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z475 12),Z5238,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5737,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2510 113),Z6989,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z5385 u84 84),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R Z1817 u103 103),(R Z5827 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z7237 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4636 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,(R (R Z5529 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z6508,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2970 u60 60),(R (R Z7572 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z289,Z4852,Z289,Z289⟩,⟨Z1407,(R (R Z5644 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2325 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3268,Z7714,Z3268,Z3268⟩⟩,⟨⟨Z555,Z5275,Z555,Z555⟩,⟨(R u29 Z1567 29),Z5754,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),Z7088,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩,⟨⟨Z907,(R (R (R Z5416 u60 60) u84 84) u124 124),Z907,Z907⟩,⟨Z1833,(R (R Z5854 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2769,(R (R Z7320 u24 24) u88 88),Z2769,Z2769⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4714,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z5550,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,⟨Z3037,(R (R Z7636 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨Z334,(R Z4881 u103 103),Z334,Z334⟩,⟨Z1440,Z5675,Z1440,Z1440⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6838,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3306,(R Z7754 u98 98),Z3306,Z3306⟩⟩,⟨⟨(R u12 Z573 12),Z5299,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1628 u24 24),(R (R Z5787 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2577 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3691⟩,⟨⟨(R Z984 u84 84),Z5455,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1905 109),(R Z5992 u98 98),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,Z7350,Z2785,Z2785⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4787 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1344,Z5573,Z1344,Z1344⟩,⟨Z2235,Z6746,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7654 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z5203 u84 84),(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨(R u93 Z1489 93),(R Z5717 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6868,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,Z3427⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z5347 u84 84),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1733,Z5809,Z1733,Z1733⟩,⟨(R u113 Z2617 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3823⟩,⟨⟨(R u93 Z1070 93),Z5477,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1983 40),Z6192,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2835,(R (R Z7489 u24 24) u88 88),Z2835,Z2835⟩,(R Z4390 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4552,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),Z5511,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2046 40),Z6440,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7535,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z263,(R Z4830 u103 103),Z263,Z263⟩,⟨Z1385,Z5621,Z1385,Z1385⟩,⟨(R (R Z2294 u76 76) u124 124),Z6777,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3242,(R (R Z7684 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z503 78),(R Z5250 u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1533 93),Z5742,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z7030,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3563⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1821,(R Z5831 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2726 113),Z7275,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4648 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1192,Z5535,Z1192,Z1192⟩,⟨Z2133,(R Z6548 u98 98),Z2133,Z2133⟩,⟨Z2990,(R (R Z7576 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z296,Z4858,Z296,Z296⟩,⟨Z1411,Z5648,Z1411,Z1411⟩,⟨(R u45 Z2332 45),(R (R Z6823 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3278,Z7722,Z3278,Z3278⟩⟩,⟨⟨(R Z559 u76 76),Z5280,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1581 93),Z5760,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z7092,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3635⟩,⟨⟨(R Z930 u84 84),Z5425,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u40 Z1837 40),(R (R Z5861 u60 60) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2773,(R (R (R Z7333 u24 24) u88 88) u98 98),Z2773,Z2773⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4726 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z5555,Z1307,Z1307⟩,⟨Z2209,Z6680,Z2209,Z2209⟩,⟨Z3044,(R (R Z7640 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4891 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5682 u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2394 45),(R Z6843 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3313 u124 124),Z7780,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5305,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R Z1654 u88 88),(R (R (R Z5793 u60 60) u103 103) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2588 49),Z7124,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3735⟩,⟨⟨Z991,(R (R Z5461 u60 60) u124 124),Z991,Z991⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨Z2796,(R Z7357 u98 98),Z2796,Z2796⟩,Z4252⟩⟩,⟨⟨⟨Z180,(R Z4795 u84 84),Z180,Z180⟩,⟨Z1348,(R (R Z5578 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2239,Z6753,Z2239,Z2239⟩,⟨Z3180,(R (R Z7658 u24 24) u88 88),Z3180,Z3180⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5217,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1495 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),Z6873,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3462⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5358 u84 84),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1770,Z5813,Z1770,Z1770⟩,⟨(R Z2649 u60 60),Z7183,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3854⟩,⟨⟨(R u93 Z1083 93),(R Z5483 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1996,(R (R Z6248 u24 24) u88 88),Z1996,Z1996⟩,⟨(R Z2839 u103 103),(R (R Z7501 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4412 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4504 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1118 u24 24),(R (R Z5496 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u40 Z2035 40),Z6284,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2848 40),(R (R Z7507 u24 24) u88 88),(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4809,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1356,(R (R Z5585 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u12 Z2246 12),Z6763,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3198,(R (R Z7671 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z440 65),(R Z5227 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R Z5727 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6947 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3489⟩,⟨⟨Z768,(R Z5372 u84 84),Z768,Z768⟩,⟨Z1800,(R Z5819 u103 103),Z1800,Z1800⟩,⟨Z2666,Z7208,Z2666,Z2666⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4592 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5520,Z1148,Z1148⟩,⟨(R u40 Z2052 40),(R (R Z6468 u24 24) u88 88),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u113 Z2933 113),Z7551,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4840,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1392,(R Z5628 u103 103),Z1392,Z1392⟩,⟨(R u109 Z2315 109),Z6799,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3259,(R Z7694 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u12 Z519 12),(R Z5260 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1554 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z7061,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,(R (R Z5840 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2749,Z7309,Z2749,Z2749⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4694,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),Z5541,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2159,Z6584,Z2159,Z2159⟩,⟨(R Z2996 u124 124),Z7615,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z320,Z4871,Z320,Z320⟩,⟨Z1418,Z5658,Z1418,Z1418⟩,⟨(R u109 Z2358 109),(R (R Z6828 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3293,(R Z7735 u98 98),Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z5286 u103 103),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1592 93),(R Z5767 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩,⟨⟨Z941,Z5437,Z941,Z941⟩,⟨Z1864,(R (R Z5867 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2778,(R (R Z7339 u24 24) u88 88),Z2778,Z2778⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4775,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R Z5561 u103 103),Z1327,Z1327⟩,⟨Z2219,(R (R Z6719 u24 24) u88 88),Z2219,Z2219⟩,⟨(R Z3049 u124 124),(R (R (R Z7646 u24 24) u88 88) u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z353,Z4899,Z353,Z353⟩,⟨(R u29 Z1474 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),Z6850,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,Z7838,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z5311 u60 60) u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1659,Z5798,Z1659,Z1659⟩,⟨(R u113 Z2604 113),Z7143,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3767⟩,⟨⟨Z999,Z5469,Z999,Z999⟩,⟨Z1970,(R (R Z6124 u24 24) u88 88),Z1970,Z1970⟩,⟨Z2817,Z7379,Z2817,Z2817⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4524 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,Z5502,Z1127,Z1127⟩,⟨(R u40 Z2039 40),Z6360,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2867,(R (R Z7511 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z226 65),Z4821,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,Z5599,Z1360,Z1360⟩,⟨Z2270,(R Z6769 u98 98),Z2270,Z2270⟩,⟨Z3207,(R (R Z7675 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z452 65),Z5233,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1509 29),(R Z5731 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z5379 u60 60) u84 84) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1813 u103 103),(R Z5824 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7231 u24 24) u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4612 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1171 u24 24),(R Z5524 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R (R (R Z7568 u24 24) u88 88) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z286,(R (R Z4846 u60 60) u124 124),Z286,Z286⟩,⟨Z1396,(R (R Z5635 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2320 109),Z6807,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3264,Z7701,Z3264,Z3264⟩⟩,⟨⟨Z550,Z5266,Z550,Z550⟩,⟨(R u29 Z1564 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩,⟨⟨Z883,(R (R (R Z5412 u60 60) u84 84) u124 124),Z883,Z883⟩,⟨(R u40 Z1830 40),(R (R Z5847 u60 60) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2763,Z7315,Z2763,Z2763⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4706,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),Z5547,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u98 98),Z6632,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3018,Z7622,Z3018,Z3018⟩⟩,⟨⟨Z329,(R Z4878 u103 103),Z329,Z329⟩,⟨(R u12 Z1425 12),(R (R Z5669 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6833,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3300,(R Z7751 u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z5290 u103 103),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1604,(R (R Z5783 u60 60) u124 124),Z1604,Z1604⟩,⟨(R Z2574 u98 98),(R (R Z7113 u24 24) u88 88),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3651⟩,⟨⟨Z980,Z5441,Z980,Z980⟩,⟨(R Z1869 u104 104),Z5871,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2782,Z7344,Z2782,Z2782⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z4781 u60 60) u124 124),Z141,Z141⟩,⟨Z1335,(R Z5565 u103 103),Z1335,Z1335⟩,⟨Z2224,(R (R Z6736 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7650 u24 24) u88 88) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R Z5198 u84 84),(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨(R u93 Z1485 93),(R Z5709 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z6863,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3359⟩,⟨⟨(R u12 Z589 12),(R Z5325 u84 84),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5805,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z7162,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3795⟩,⟨⟨Z1009,(R Z5473 u103 103),Z1009,Z1009⟩,⟨(R Z1974 u104 104),Z6180,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2828,Z7393,Z2828,Z2828⟩,(R (R Z4358 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4544 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R (R Z5507 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u40 Z2043 40),(R Z6412 u98 98),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2887 u104 104),Z7520,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4825,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1380,(R (R Z5614 u60 60) u124 124),Z1380,Z1380⟩,⟨(R (R Z2291 u76 76) u124 124),Z6774,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3234,(R (R Z7680 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u78 Z491 78),Z5242,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1530 93),Z5738,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),Z6991,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3536⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1818,(R Z5828 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2714 113),Z7241,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1187,Z5531,Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z6524,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,(R (R Z7573 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z290 78),Z4854,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1408,Z5645,Z1408,Z1408⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R (R Z6819 u24 24) u88 88) u98 98),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3272,Z7715,Z3272,Z3272⟩⟩,⟨⟨Z556,(R Z5277 u103 103),Z556,Z556⟩,⟨(R u29 Z1568 29),Z5757,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z7089,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩,⟨⟨Z908,(R Z5417 u84 84),Z908,Z908⟩,⟨Z1834,(R (R Z5857 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2770,Z7326,Z2770,Z2770⟩,(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),(R Z5551 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z6660,Z2197,Z2197⟩,⟨Z3038,(R (R Z7637 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z340,(R Z4882 u103 103),Z340,Z340⟩,⟨(R (R Z1460 u76 76) u84 84),Z5676,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2382,(R Z6839 u98 98),Z2382,Z2382⟩,⟨Z3310,(R Z7758 u98 98),Z3310,Z3310⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5300 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1639,(R Z5790 u103 103),Z1639,Z1639⟩,⟨(R u49 Z2578 49),(R (R Z7117 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3710⟩,⟨⟨(R Z985 u84 84),Z5457,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1906 109),Z5996,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,Z7351,Z2786,Z2786⟩,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4791 u84 84) u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1345,(R (R Z5574 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2236,Z6747,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7655 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R Z5204 u84 84),(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨(R u93 Z1490 93),Z5719,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6869,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,Z3432⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R (R Z5349 u60 60) u84 84) u124 124),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1735,Z5810,Z1735,Z1735⟩,⟨Z2626,Z7177,Z2626,Z2626⟩,Z3830⟩,⟨⟨(R u93 Z1076 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1984 40),Z6200,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2836 u103 103),Z7490,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4392 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4556,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),(R Z5513 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2047 40),Z6448,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7536,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z269 u14 14),Z4833,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1388,(R (R Z5622 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u45 Z2301 45),Z6778,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3245,(R (R Z7686 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z504 78),Z5253,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5743,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2515 113),Z7052,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z5397 u84 84),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1822,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1822,Z1822⟩,⟨Z2731,Z7277,Z2731,Z2731⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4662 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,Z5536,Z1193,Z1193⟩,⟨Z2136,(R Z6552 u98 98),Z2136,Z2136⟩,⟨Z2991,(R (R Z7577 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z300,Z4863,Z300,Z300⟩,⟨Z1412,(R (R Z5650 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2335 45),(R (R Z6824 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3279,Z7728,Z3279,Z3279⟩⟩,⟨⟨(R Z560 u76 76),Z5281,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1582 93),(R Z5762 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),Z7093,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3637⟩,⟨⟨(R Z931 u84 84),Z5426,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1838,(R (R Z5863 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2774,(R (R Z7334 u24 24) u88 88),Z2774,Z2774⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4728 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R (R Z5556 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2211,Z6688,Z2211,Z2211⟩,⟨Z3045,(R (R Z7641 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z349 u103 103),Z4894,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z5684 u60 60) u103 103) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2395 45),(R Z6845 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3314,Z7782,Z3314,Z3314⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z5307 u60 60) u124 124),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R Z1655 u80 80),(R Z5794 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),Z7127,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3739⟩,⟨⟨Z992,Z5464,Z992,Z992⟩,⟨(R u40 Z1936 40),(R (R Z6056 u24 24) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2797,(R Z7360 u98 98),Z2797,Z2797⟩,(R (R (R Z4302 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4796 u60 60) u84 84) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1349,Z5579,Z1349,Z1349⟩,⟨Z2240,(R Z6754 u98 98),Z2240,Z2240⟩,⟨Z3181,(R (R Z7659 u24 24) u88 88),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5218,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1497 93),Z5723,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6874,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3463⟩,⟨⟨Z724,(R (R (R Z5360 u60 60) u84 84) u124 124),Z724,Z724⟩,⟨Z1786,(R (R Z5814 u60 60) u124 124),Z1786,Z1786⟩,⟨(R Z2650 u60 60),Z7184,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3855⟩,⟨⟨Z1091,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1091,Z1091⟩,⟨(R u40 Z2031 40),Z6252,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2840,(R (R (R Z7502 u24 24) u88 88) u98 98),Z2840,Z2840⟩,Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4516,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1119 u24 24),Z5499,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 Z2036 40),Z6292,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2852 40),(R (R Z7508 u24 24) u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4810 u60 60) u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1357,Z5586,Z1357,Z1357⟩,⟨(R u12 Z2249 12),Z6766,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3199,(R (R Z7672 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z441 65),Z5230,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),(R Z5728 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2496 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3495⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5373 u84 84),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1801,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1801,Z1801⟩,⟨(R Z2675 u124 124),(R (R Z7215 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4606,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z5521,Z1167,Z1167⟩,⟨(R u40 Z2053 40),(R (R Z6472 u24 24) u88 88),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u113 Z2934 113),Z7555,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4841 u103 103),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1393,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1393,Z1393⟩,⟨(R u109 Z2316 109),Z6800,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3260,(R Z7696 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u12 Z522 12),Z5261,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1555 29),Z5748,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2520 113),Z7066,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,Z5843,Z1827,Z1827⟩,⟨Z2750,Z7311,Z2750,Z2750⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),Z5542,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2166,Z6588,Z2166,Z2166⟩,⟨Z2997,Z7616,Z2997,Z2997⟩⟩,⟨⟨Z322,Z4872,Z322,Z322⟩,⟨(R u12 Z1419 12),(R (R Z5660 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6829 u98 98),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3294,(R Z7736 u98 98),Z3294,Z3294⟩⟩,⟨⟨(R u12 Z567 12),(R Z5287 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1593 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7108 u24 24) u88 88) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3645⟩,⟨⟨Z959,Z5438,Z959,Z959⟩,⟨(R (R Z1865 u98 98) u104 104),Z5868,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2779,(R (R Z7340 u24 24) u88 88),Z2779,Z2779⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4776 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,(R Z5562 u103 103),Z1328,Z1328⟩,⟨Z2220,Z6720,Z2220,Z2220⟩,⟨(R Z3050 u124 124),(R (R (R Z7647 u24 24) u88 88) u98 98),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4901 u60 60) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1477 29),Z5701,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),Z6851,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3339,Z7842,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R Z5318 u84 84),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5799 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),Z7152,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3773⟩,⟨⟨Z1003,(R (R Z5470 u60 60) u124 124),Z1003,Z1003⟩,⟨(R (R Z1971 u98 98) u104 104),Z6136,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2818,Z7380,Z2818,Z2818⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4532,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R (R Z5503 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u40 Z2040 40),Z6392,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2868,Z7515,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z227 65),Z4822,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,Z5603,Z1368,Z1368⟩,⟨Z2273,Z6770,Z2273,Z2273⟩,⟨Z3208,(R (R Z7677 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z455 u77 77),Z5234,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1527 93),Z5733,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3528⟩,⟨⟨(R Z776 u77 77),(R Z5380 u84 84),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1814 u103 103),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7232 u24 24) u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),Z5526,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2952,(R (R Z7569 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z287 78),Z4848,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1402,Z5638,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z6811,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3266,Z7703,Z3266,Z3266⟩⟩,⟨⟨Z551,(R Z5269 u103 103),Z551,Z551⟩,⟨(R u29 Z1565 29),Z5752,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),(R Z7085 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨Z894,(R Z5413 u84 84),Z894,Z894⟩,⟨(R u40 Z1831 40),(R (R Z5850 u60 60) u124 124),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2764,Z7316,Z2764,Z2764⟩,(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4710 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u98 98),Z6636,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3021 u60 60),(R (R (R Z7633 u24 24) u88 88) u98 98),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z331,(R Z4879 u103 103),Z331,Z331⟩,⟨(R u12 Z1427 12),(R Z5672 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2363 109),Z6835,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3304,(R Z7752 u98 98),Z3304,Z3304⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z5291 u103 103),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1606,Z5785,Z1606,Z1606⟩,⟨Z2575,(R (R Z7114 u24 24) u88 88),Z2575,Z2575⟩,Z3689⟩,⟨⟨Z981,Z5444,Z981,Z981⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5872 u60 60) u124 124),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2783,Z7346,Z2783,Z2783⟩,Z4232⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4782,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1336,Z5567,Z1336,Z1336⟩,⟨Z2225,Z6742,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7651 u24 24) u88 88) u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z364 16),(R Z5199 u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1486 93),Z5712,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),Z6865,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3373⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5335 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5807,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),Z7166,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3799⟩,⟨⟨Z1042,Z5475,Z1042,Z1042⟩,⟨(R Z1975 u98 98),Z6184,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2831,Z7394,Z2831,Z2831⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,Z5508,Z1140,Z1140⟩,⟨(R u40 Z2044 40),Z6424,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2888 u88 88),Z7532,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z244 u77 77),Z4827,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1383,Z5616,Z1383,Z1383⟩,⟨(R (R Z2292 u76 76) u124 124),Z6775,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3235,(R (R Z7681 u24 24) u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z5244 u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1531 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R Z7000 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3538⟩,⟨⟨(R u16 Z785 16),(R Z5388 u84 84),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u40 Z1819 40),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2719 113),Z7243,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1190,Z5533,Z1190,Z1190⟩,⟨(R u109 Z2122 109),Z6532,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,(R (R Z7574 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4856 u60 60) u124 124),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1409,Z5646,Z1409,Z1409⟩,⟨Z2329,(R (R Z6820 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3273,Z7716,Z3273,Z3273⟩⟩,⟨⟨Z557,Z5278,Z557,Z557⟩,⟨(R u29 Z1569 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),Z7090,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩,⟨⟨Z926,Z5418,Z926,Z926⟩,⟨(R u40 Z1835 40),Z5859,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2771,Z7328,Z2771,Z2771⟩,(R (R Z4040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4722 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),Z5552,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,Z6664,Z2198,Z2198⟩,⟨Z3042,(R (R Z7638 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z343,Z4884,Z343,Z343⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5677 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2383 45),(R Z6841 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3311 u124 124),(R Z7762 u98 98),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),Z5303,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1645,(R Z5791 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2579 49),Z7119,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3719⟩,⟨⟨(R Z986 u84 84),Z5459,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1917 109),Z6004,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z7352,Z2787,Z2787⟩,Z4248⟩⟩,⟨⟨⟨Z164,(R Z4792 u84 84),Z164,Z164⟩,⟨Z1346,Z5576,Z1346,Z1346⟩,⟨Z2237,Z6748,Z2237,Z2237⟩,⟨Z3158,(R (R Z7656 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z380,(R (R (R Z5205 u60 60) u84 84) u124 124),Z380,Z380⟩,⟨(R u93 Z1492 93),Z5720,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2467,Z6871,Z2467,Z2467⟩,Z3434⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z5352 u84 84),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1736,(R (R Z5811 u60 60) u124 124),Z1736,Z1736⟩,⟨Z2628,(R Z7178 u98 98),Z2628,Z2628⟩,Z3847⟩,⟨⟨(R u93 Z1077 93),Z5480,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1987 40),Z6224,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R Z2837 u103 103),Z7494,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4560 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),Z5515,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2049 40),(R (R Z6452 u24 24) u88 88),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7538,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z275 78),Z4834,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1389,Z5623,Z1389,Z1389⟩,⟨(R u45 Z2312 45),Z6793,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3246,(R (R Z7687 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨(R Z509 u76 76),Z5254,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z7054,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z5398 u84 84),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u40 Z1823 40),(R Z5833 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2734,Z7282,Z2734,Z2734⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4664 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1194,Z5537,Z1194,Z1194⟩,⟨Z2150,(R Z6564 u98 98),Z2150,Z2150⟩,⟨(R Z2993 u124 124),Z7582,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z308,(R (R Z4865 u60 60) u124 124),Z308,Z308⟩,⟨Z1413,(R (R Z5651 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2337 45),(R (R Z6825 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3280,Z7731,Z3280,Z3280⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5282 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5763 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),(R (R Z7095 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩,⟨⟨(R Z932 u84 84),Z5429,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1852,Z5864,Z1852,Z1852⟩,⟨Z2775,(R (R Z7336 u24 24) u88 88),Z2775,Z2775⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4732,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,Z5557,Z1321,Z1321⟩,⟨Z2212,Z6700,Z2212,Z2212⟩,⟨(R Z3046 u124 124),(R (R Z7642 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4895 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1469 29),Z5688,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2396 45),(R Z6846 u98 98),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3315 u124 124),Z7796,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),Z5308,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5795 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R Z7133 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3741⟩,⟨⟨Z993,(R Z5465 u103 103),Z993,Z993⟩,⟨(R u40 Z1937 40),Z6076,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2803,Z7363,Z2803,Z2803⟩,(R (R (R Z4304 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4798 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1353,Z5580,Z1353,Z1353⟩,⟨Z2241,Z6757,Z2241,Z2241⟩,⟨Z3182,(R (R Z7667 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5219 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5724,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2484 u80 80),Z6879,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3464⟩,⟨⟨(R u16 Z729 16),(R Z5368 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1788,(R (R Z5815 u60 60) u124 124),Z1788,Z1788⟩,⟨Z2651,Z7187,Z2651,Z2651⟩,Z3856⟩,⟨⟨Z1095,Z5489,Z1095,Z1095⟩,⟨(R u40 Z2032 40),Z6257,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2843 40),(R (R Z7503 u24 24) u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩,(R (R Z4458 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4518,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1120,(R (R Z5500 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u40 Z2037 40),(R (R Z6353 u24 24) u88 88),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2854 40),(R (R Z7509 u24 24) u88 88),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z194,Z4811,Z194,Z194⟩,⟨Z1358,Z5593,Z1358,Z1358⟩,⟨(R u12 Z2255 12),(R (R Z6767 u24 24) u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3205,(R (R Z7673 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z446 65),Z5231,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z6973 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3496⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5375 u84 84),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1811,(R Z5822 u103 103),Z1811,Z1811⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7227 u24 24) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),Z5522,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 Z2055 40),(R (R Z6476 u24 24) u88 88),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u113 Z2939 113),Z7561,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4844,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1394,(R Z5631 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z6803,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,Z7698,Z3261,Z3261⟩⟩,⟨⟨Z531,Z5262,Z531,Z531⟩,⟨(R u29 Z1556 29),Z5749,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),Z7067,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5410 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R (R Z5844 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2754,Z7313,Z2754,Z2754⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4698 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),(R Z5543 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2175,Z6596,Z2175,Z2175⟩,⟨(R Z2998 u124 124),Z7617,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z325,(R (R Z4873 u60 60) u124 124),Z325,Z325⟩,⟨(R u12 Z1421 12),Z5662,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2360 109),Z6830,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3298,(R Z7740 u98 98),Z3298,Z3298⟩⟩,⟨⟨(R u12 Z568 12),(R Z5288 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1594 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3647⟩,⟨⟨Z962,Z5439,Z962,Z962⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5869 u60 60) u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2780,(R (R Z7341 u24 24) u88 88),Z2780,Z2780⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4779,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1330,Z1330⟩,⟨Z2222,Z6734,Z2222,Z2222⟩,⟨Z3051,(R (R (R Z7648 u24 24) u88 88) u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4902 u60 60) u124 124),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u29 Z1483 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2412 109),Z6854,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,Z7845,Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z5322 u84 84),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5803,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),Z7155,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3793⟩,⟨⟨Z1004,Z5471,Z1004,Z1004⟩,⟨(R (R Z1972 u98 98) u104 104),Z6152,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2820,Z7382,Z2820,Z2820⟩,(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4534,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,Z5505,Z1131,Z1131⟩,⟨(R u40 Z2041 40),Z6400,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2871,Z7516,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4823 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R (R Z5605 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2279,Z6772,Z2279,Z2279⟩,⟨Z3209,(R (R Z7678 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z459,Z5236,Z459,Z459⟩,⟨(R u93 Z1528 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R (R Z6981 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3530⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z5383 u84 84),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1815,(R Z5826 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1173 u24 24),Z5527,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z6492 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R (R Z7571 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u78 Z288 78),Z4850,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1406,(R (R Z5640 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6812,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3267,Z7712,Z3267,Z3267⟩⟩,⟨⟨Z554,(R (R Z5274 u60 60) u124 124),Z554,Z554⟩,⟨(R u29 Z1566 29),(R Z5753 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),Z7086,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3617⟩,⟨⟨Z905,(R (R (R Z5415 u60 60) u84 84) u124 124),Z905,Z905⟩,⟨Z1832,Z5853,Z1832,Z1832⟩,⟨Z2768,Z7317,Z2768,Z2768⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4712 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),Z5549,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2187 u98 98),Z6652,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3023 u60 60),(R (R Z7634 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z332,(R (R (R Z4880 u60 60) u103 103) u124 124),Z332,Z332⟩,⟨(R u12 Z1430 12),Z5674,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6837,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3305,(R Z7753 u98 98),Z3305,Z3305⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z5295 u60 60) u124 124),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u16 Z1625 16),(R (R Z5786 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2576 49),(R (R Z7115 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3690⟩,⟨⟨(R Z983 u84 84),Z5449,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u45 Z1873 45),(R (R Z5984 u24 24) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2784,Z7349,Z2784,Z2784⟩,Z4234⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4783,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1337,(R (R Z5569 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2230,Z6743,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7653 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z5200 u84 84) u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1488 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,Z6866,Z2435,Z2435⟩,Z3385⟩,⟨⟨(R u78 Z714 78),(R Z5342 u84 84),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1723,(R (R Z5808 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z7169,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3800⟩,⟨⟨(R u29 Z1044 29),Z5476,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z6188 u24 24) u88 88),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R Z2834 u103 103),Z7397,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,Z5509,Z1141,Z1141⟩,⟨(R u40 Z2045 40),Z6432,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7534,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z247,Z4829,Z247,Z247⟩,⟨Z1384,Z5620,Z1384,Z1384⟩,⟨(R (R Z2293 u76 76) u124 124),Z6776,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3237,(R (R Z7683 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z502 78),Z5249,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5741,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2513 113),Z7019,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩,⟨⟨(R u16 Z787 16),(R (R Z5392 u84 84) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1820,(R Z5830 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2720 113),Z7247,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4644 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1191,(R Z5534 u103 103),Z1191,Z1191⟩,⟨(R u109 Z2128 109),(R Z6536 u98 98),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,(R (R Z7575 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u78 Z293 78),Z4857,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1410,(R (R Z5647 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2331 45),(R (R Z6822 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3274,Z7717,Z3274,Z3274⟩⟩,⟨⟨Z558,Z5279,Z558,Z558⟩,⟨(R u93 Z1580 93),Z5759,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z7091,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3633⟩,⟨⟨Z927,Z5419,Z927,Z927⟩,⟨(R u40 Z1836 40),(R (R Z5860 u60 60) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2772,(R (R Z7332 u24 24) u88 88),Z2772,Z2772⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4724 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,Z5554,Z1304,Z1304⟩,⟨Z2199,Z6676,Z2199,Z2199⟩,⟨Z3043,(R (R Z7639 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z347,(R (R Z4886 u60 60) u124 124),Z347,Z347⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5681 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2385 45),(R Z6842 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3312 u124 124),Z7776,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z5304 u60 60) u124 124),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5792 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z7121,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3722⟩,⟨⟨Z988,Z5460,Z988,Z988⟩,⟨(R Z1920 u103 103),Z6008,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2795,(R Z7356 u98 98),Z2795,Z2795⟩,Z4250⟩⟩,⟨⟨⟨Z174,(R Z4794 u84 84),Z174,Z174⟩,⟨Z1347,Z5577,Z1347,Z1347⟩,⟨Z2238,(R (R Z6752 u24 24) u88 88),Z2238,Z2238⟩,⟨Z3169,(R (R Z7657 u24 24) u88 88),Z3169,Z3169⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5213,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1493 93),Z5721,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2473,Z6872,Z2473,Z2473⟩,Z3460⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z5353 u84 84),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1765,Z5812,Z1765,Z1765⟩,⟨Z2647,Z7181,Z2647,Z2647⟩,Z3850⟩,⟨⟨(R u93 Z1082 93),(R Z5482 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1990,Z6232,Z1990,Z1990⟩,⟨(R Z2838 u103 103),Z7495,(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4410 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4580 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u88 88),Z5516,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2050 40),(R (R (R Z6456 u24 24) u88 88) u98 98),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2895 49),Z7546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z276,(R (R Z4835 u60 60) u124 124),Z276,Z276⟩,⟨Z1390,(R Z5626 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2313 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3254,(R Z7688 u98 98),Z3254,Z3254⟩⟩,⟨⟨Z512,(R (R Z5255 u60 60) u124 124),Z512,Z512⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5745,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2517 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3568⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u40 Z1824 40),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2743,Z7307,Z2743,Z2743⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4682 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),Z5538,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,(R Z6568 u98 98),Z2151,Z2151⟩,⟨(R Z2994 u124 124),Z7585,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z309,Z4866,Z309,Z309⟩,⟨Z1414,Z5654,Z1414,Z1414⟩,⟨(R u109 Z2356 109),(R (R Z6826 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3284,Z7732,Z3284,Z3284⟩⟩,⟨⟨(R Z562 u76 76),Z5283,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),(R Z5764 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z7101,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩,⟨⟨(R Z933 u84 84),Z5433,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1853,Z5865,Z1853,Z1853⟩,⟨Z2776,(R (R Z7337 u24 24) u88 88),Z2776,Z2776⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4772,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,Z5558,Z1322,Z1322⟩,⟨Z2217,Z6708,Z2217,Z2217⟩,⟨(R Z3047 u124 124),(R (R (R Z7643 u24 24) u88 88) u98 98),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4897,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1470 29),Z5694,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2397 45),(R Z6847 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3316 u124 124),Z7828,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),Z5309,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5796,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z7138,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3756⟩,⟨⟨Z997,Z5466,Z997,Z997⟩,⟨(R u40 Z1940 40),Z6080,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2807,Z7366,Z2807,Z2807⟩,Z4326⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4804,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1354,(R (R Z5581 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2242,Z6759,Z2242,Z2242⟩,⟨Z3183,(R (R Z7669 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5220,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1500,(R Z5725 u103 103),Z1500,Z1500⟩,⟨(R (R Z2485 u80 80) u104 104),Z6880,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3465⟩,⟨⟨Z750,(R (R (R Z5370 u60 60) u84 84) u124 124),Z750,Z750⟩,⟨Z1789,Z5816,Z1789,Z1789⟩,⟨(R Z2652 u60 60),(R (R Z7203 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3861⟩,⟨⟨Z1114,(R (R Z5491 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u40 Z2033 40),Z6268,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2845,(R (R Z7505 u24 24) u88 88),Z2845,Z2845⟩,(R (R Z4460 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26530 ok26530)
