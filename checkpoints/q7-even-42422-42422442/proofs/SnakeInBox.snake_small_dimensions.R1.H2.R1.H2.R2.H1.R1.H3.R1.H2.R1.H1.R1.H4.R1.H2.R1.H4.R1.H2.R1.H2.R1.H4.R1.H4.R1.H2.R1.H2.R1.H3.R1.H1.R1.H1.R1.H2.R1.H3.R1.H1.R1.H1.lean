import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25846 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 61026049777679) (lf 8855446067257749012544) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 118757322850326) (lf 62128917192781) (lf 62128917192781)) (lf 132507192074449)) (node (node (lf 1155085) (lf 131953073193006) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 1130531059214909452) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 7969876246530466807864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204444672183)) (node (node (lf 99516339626117) (lf 123159664394326) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559213) (lf 13959913552) (lf 12953559213) (lf 12953559213)) (lf 15101321431) (lf 1148555360443678942)) (node (node (lf 125356406571173) (lf 9372026940224896368670) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729259987013) (lf 9127690248) (lf 57729259987013) (lf 57729259987013)) (lf 16577781927) (lf 3178821))) (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (node (lf 532525) (lf 8855392030659290234956) (lf 532525) (lf 532525)) (node (lf 5839167571) (lf 9002839860469435924516) (lf 5839167571) (lf 5839167571)) (lf 68727597867123)) (node (node (lf 13758734477) (lf 109963377180726) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 16845537300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987481672) (lf 108864805060676) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 2039929)) (node (node (lf 10256777044238822162438) (lf 86871887822876) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228243487) (lf 138005084799084) (lf 4228243487) (lf 4228243487)) (lf 876645) (lf 3547567)) (node (node (lf 319525) (lf 136350985551916) (lf 319525) (lf 319525)) (node (lf 57729796874249) (lf 108861046964236) (lf 57729796874249) (lf 57729796874249)) (lf 1117024664621465828) (lf 3162451))) (node (node (node (lf 1105927) (lf 109961766567966) (lf 1105927) (lf 1105927)) (node (lf 31339638579221) (lf 9150593983432754987092) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530437) (lf 114360215797796) (lf 119311307530437) (lf 119311307530437)) (lf 139104933028069)) (node (node (lf 11745222791) (lf 131954281152576) (lf 11745222791) (lf 11745222791)) (node (lf 105565532897460) (lf 1130537658029604902) (lf 105565532897460) (lf 105565532897460)) (node (lf 778323) (lf 118760544075846) (lf 778323) (lf 778323)) (lf 136905775456473)) (node (node (lf 1302683) (lf 7896071240443822080028) (lf 1302683) (lf 1302683)) (node (lf 11953940565911115726917) (lf 738665112927502344) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 7852630117) (lf 3277079)) (node (node (lf 860217) (lf 8855446057362144362542) (lf 860217) (lf 860217)) (node (lf 128106595131529) (lf 91268994875406) (lf 128106595131529) (lf 128106595131529)) (lf 68726792429645) (lf 3539297))) (node (node (node (lf 13355835527) (lf 116559775957036) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025317) (lf 972862740790706184) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 8560118003799113007142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023543)) (node (node (lf 5570207763) (lf 131955086458956) (lf 5570207763) (lf 5570207763)) (node (lf 1400987) (lf 138001863508036) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 127557845188696) (lf 15101305037) (lf 15101305037)) (lf 2089211)) (node (node (lf 8191210140077751713934) (lf 6641611579735509680158) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404100) (lf 882780301003620360) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7047274535) (lf 3178801)) (node (node (lf 59926403964941) (lf 8855337975369133785142) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 7674674278363839266836) (lf 59928820162629) (lf 59928820162629)) (lf 140203773452463) (lf 3244399)))) (node (node (node (node (lf 1161938600137375748) (lf 3539325) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 855780147877691534) (lf 116561655005256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890756680) (lf 7231871364596804927524) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 132507124957392)) (node (node (lf 42333143932933) (lf 100067638165556) (lf 42333143932933) (lf 42333143932933)) (node (lf 101717107957927) (lf 1130494775464869902) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 936849884811231288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204310421719)) (node (node (lf 810733704834072708) (lf 139652339056726) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091061) (lf 138003205685336) (lf 16980091061) (lf 16980091061)) (lf 14967038111) (lf 9408965512754617893054)) (node (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 6051207673089068548108) (lf 44535120453641) (lf 44535120453641)) (lf 66528037642313) (lf 3342661))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (node (lf 1369155863667130412) (lf 9298239989218691383372) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14295916691) (lf 8560172045895129923620) (lf 14295916691) (lf 14295916691)) (lf 68727597867061)) (node (node (lf 7527046286980775231620) (lf 117659958689846) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524279136309) (lf 16845553686) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509769) (lf 114362363281476) (lf 123709622509769) (lf 123709622509769)) (lf 66528440295513)) (node (node (lf 100615985488007) (lf 7084324429206577840156) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 1130538762373087342) (lf 12953575599) (lf 12953575599)) (lf 1594336947366314084) (lf 3326217)) (node (node (lf 466983) (lf 8855446056262632734764) (lf 466983) (lf 466983)) (node (lf 128106595147973) (lf 6051198666989325418510) (lf 128106595147973) (lf 128106595147973)) (lf 1117024664621449416) (lf 3490135))) (node (node (node (lf 1543626759) (lf 117658348077086) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 9298240000213807661152) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 9076770951952484466724) (lf 134705007239381) (lf 134705007239381)) (lf 136905641205941)) (node (node (lf 783713206178758790) (lf 112163608428616) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516147) (lf 1130517868027969592) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 134153707094086) (lf 1810635) (lf 1810635)) (lf 136905641238713)) (node (node (lf 1279038238836817932) (lf 109961632350236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953940565911115702276) (lf 8560036922513145774088) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 6778560549) (lf 3490077)) (node (node (lf 3154485291) (lf 8855337974269622157364) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 118756785979406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 110016382146554406048989228) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 136350985551916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322458773) (lf 137997836976136) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 936839989206581286) (lf 48934106488855) (lf 48934106488855)) (lf 69827109511223)) (node (node (lf 12013723795) (lf 1736788) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 16845930564) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 15570141288) (lf 14832803997) (lf 14832803997)) (lf 1711436586065756220)) (node (node (lf 1581213) (lf 9297942726354516951070) (lf 1581213) (lf 1581213)) (node (lf 1468229558448218118) (lf 8560181037701221892104) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7986798663) (lf 3424567)) (node (node (lf 846771849111306380) (lf 9150593966940080570422) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 101165002326036) (lf 114912724082885) (lf 114912724082885)) (lf 1144046262788341934) (lf 3342709)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 7896161336625625464904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432137) (lf 747687705345048612) (lf 14027432137) (lf 14027432137)) (lf 7852679251)) (node (node (lf 11610988683) (lf 1474612) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 1130522263255973902) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 127555697705016) (lf 66526426882133) (lf 66526426882133)) (lf 140204310192311)) (node (node (lf 7822230220957683957892) (lf 139653010145376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 14496784472) (lf 1564735) (lf 1564735)) (lf 1585320401457315920) (lf 3227907)) (node (node (lf 100617059360903) (lf 105564659515436) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852101) (lf 7305649320498383061004) (lf 48933703852101) (lf 48933703852101)) (lf 136905372803303) (lf 3260743))) (node (node (node (lf 13221568645) (lf 136349911810076) (lf 13221568645) (lf 13221568645)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (node (lf 1089988771796639890) (lf 9076680879959936892964) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 112434676557187077582389332)) (node (node (lf 9961448981879698046982) (lf 138550679928886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362543157) (lf 1130504672680280102) (lf 4362543157) (lf 4362543157)) (node (lf 136904298930389) (lf 118760409858116) (lf 136904298930389) (lf 136904298930389)) (lf 66528306077753)) (node (node (lf 819742003734659206) (lf 9297933718055750565916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 16846340214) (lf 17114325175) (lf 17114325175)) (lf 1925351) (lf 3162383)) (node (node (lf 7046750217) (lf 100067235512366) (lf 7046750217) (lf 7046750217)) (node (lf 114912455614601) (lf 7231862345302922264590) (lf 114912455614601) (lf 114912455614601)) (lf 1126030764498567338) (lf 3391835))) (node (node (node (lf 4764917767) (lf 139648580960286) (lf 4764917767) (lf 4764917767)) (node (lf 101716973740197) (lf 1130481580922486792) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 9076843009546522525732) (lf 134705007206597) (lf 134705007206597)) (lf 139104664330421)) (node (node (lf 1712271) (lf 123158724870216) (lf 1712271) (lf 1712271)) (node (lf 1548459) (lf 1130534360702631992) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 127557308317776) (lf 1827019) (lf 1827019)) (lf 1121531563521933496)) (node (node (lf 12684861589) (lf 131951865233436) (lf 12684861589) (lf 12684861589)) (node (lf 125908377215173) (lf 7674674271766769500168) (lf 125908377215173) (lf 125908377215173)) (lf 16443547845) (lf 3440927)) (node (node (lf 11745452171) (lf 8855392017465150701620) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443753096) (lf 6789140490831622602772) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826438291503) (lf 3260777))) (node (node (node (lf 13490004101) (lf 100067235512366) (lf 13490004101) (lf 13490004101)) (node (lf 9002839869819446395028) (lf 16845438984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 118758396592166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113039213253971786519461942)) (node (node (lf 29139004465171) (lf 2031736) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389140541) (lf 138001997725766) (lf 8389140541) (lf 8389140541)) (lf 9298167940976408625308) (lf 1139548161054572732)) (node (node (lf 1351717) (lf 8855256897381701435422) (lf 1351717) (lf 1351717)) (node (lf 126458200129735) (lf 114358336749576) (lf 126458200129735) (lf 126458200129735)) (lf 16040927463) (lf 3522875)) (node (node (lf 846771849111306380) (lf 8855355995265201438784) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769924) (lf 7305649325995941199894) (lf 990906280989769924) (lf 990906280989769924)) (lf 62129856946257) (lf 3277175)))) (node (node (node (node (lf 1089541) (lf 94568469331996) (lf 1089541) (lf 1089541)) (node (lf 7583686701) (lf 9298276015816687157320) (lf 7583686701) (lf 7583686701)) (node (lf 132506252353737) (lf 7305739405685070168100) (lf 132506252353737) (lf 132506252353737)) (lf 16577880275)) (node (node (lf 11610988677) (lf 136351522422836) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 1130537656418992142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 135252279214136) (lf 53332287332425) (lf 53332287332425)) (lf 9372063017957968232630)) (node (node (lf 47830836371475) (lf 138555109113976) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523358271) (lf 1130537662458789992) (lf 8523358271) (lf 8523358271)) (lf 193520556769360) (lf 3350935)) (node (node (lf 126456052433063) (lf 8855337969871575646252) (lf 126456052433063) (lf 126456052433063)) (node (lf 48933166948361) (lf 9076536751577721241612) (lf 48933166948361) (lf 48933166948361)) (lf 132506789388489) (lf 3178833))) (node (node (node (lf 11074183301) (lf 95668115193886) (lf 11074183301) (lf 11074183301)) (node (lf 16308953267) (lf 139654083887216) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 891802893421166628) (lf 48933972254741) (lf 48933972254741)) (lf 136905641320629)) (node (node (lf 1215997190170861574) (lf 1572928) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106115288719541) (lf 1130522264866586662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117015867454570708) (lf 7969930297422576746566) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 13872496543863466033208)) (node (node (lf 963870386419851398) (lf 9297942725255005323292) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581121) (lf 639585921125171208) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3277077)) (node (node (lf 3825508361) (lf 8855355985369596788782) (lf 3825508361) (lf 3825508361)) (node (lf 119311039013061) (lf 9002749776382260445198) (lf 119311039013061) (lf 119311039013061)) (lf 68727060930661) (lf 3408225))) (node (node (node (lf 11208302727) (lf 105564659515436) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 1130511267736879112) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 130852890460196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298276040563618382004)) (node (node (lf 1712265) (lf 139651399532616) (lf 1712265) (lf 1712265)) (node (lf 1564843) (lf 1130512371275055172) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 130855843250256) (lf 2056395) (lf 2056395)) (lf 1121530463204868280)) (node (node (lf 10551960965571011592206) (lf 9371954881531346681884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840311429) (lf 7305793433487435923464) (lf 125907840311429) (lf 125907840311429)) (lf 1892455) (lf 3162407)) (node (node (lf 3020251173) (lf 8855446060660679245876) (lf 3020251173) (lf 3020251173)) (node (lf 128656552321162) (lf 9076536755975767752724) (lf 128656552321162) (lf 128656552321162)) (lf 140203907735783) (lf 3260781))) (node (node (node (lf 2885804043) (lf 1425454) (lf 2885804043) (lf 2885804043)) (node (lf 31339772796951) (lf 1130494775330652172) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 130853024677926) (lf 135804116164807) (lf 135804116164807)) (lf 136905775538391)) (node (node (lf 10182981059645083369476) (lf 131955623329876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094009373) (lf 972891879123910736) (lf 4094009373) (lf 4094009373)) (lf 6510338079) (lf 14093884496544902529118)) (node (node (lf 125906229502117) (lf 136350046027806) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121478) (lf 1044909887589253128) (lf 126458200121478) (lf 126458200121478)) (lf 16577847527) (lf 3440961)) (node (node (lf 7449468967) (lf 131954281152576) (lf 7449468967) (lf 7449468967)) (node (lf 990904631520952460) (lf 91269531746326) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129722695761) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 131403384971431) (lf 112163608428616) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192777) (lf 127553416003606) (lf 62128917192777) (lf 62128917192777)) (lf 16175186152)) (node (node (lf 24740957888523) (lf 136351119769646) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424633159703) (lf 137998105411596) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 107764488110136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905775440087)) (node (node (lf 117108525670533) (lf 131955757547606) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980123837) (lf 16846028880) (lf 16980123837) (lf 16980123837)) (lf 17114603743) (lf 1148555360443678910)) (node (node (lf 125355869642884) (lf 9372062969021915398174) (lf 125355869642884) (lf 125355869642884)) (node (lf 40136939708425) (lf 130851011411976) (lf 40136939708425) (lf 40136939708425)) (lf 15503777959) (lf 3195205))) (node (node (node (lf 2483134469) (lf 109961632350236) (lf 2483134469) (lf 2483134469)) (node (lf 925741) (lf 9150539935839179931724) (lf 925741) (lf 925741)) (node (lf 12470512451469814947858) (lf 101166076067876) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 68727329415253)) (node (node (lf 112710479093893) (lf 112162400469046) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515577) (lf 1130511268676403222) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 7969930296323065118788) (lf 123709622509781) (lf 123709622509781)) (lf 66528440393833)) (node (node (lf 100615985488019) (lf 8855148809891132719132) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 1269868) (lf 8523341871) (lf 8523341871)) (lf 942181) (lf 3178761)) (node (node (lf 3825524773) (lf 138550008840236) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745161) (lf 7969930265536739541004) (lf 57730333745161) (lf 57730333745161)) (lf 1080992019110461640) (lf 3539285))) (node (node (node (lf 1006706695) (lf 112160789856286) (lf 1006706695) (lf 1006706695)) (node (lf 31339638464533) (lf 9298167936022699835476) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 8560262117887677497380) (lf 134704738771155) (lf 134704738771155)) (lf 139104933028053)) (node (node (lf 11745353871) (lf 136352327729216) (lf 11745353871) (lf 11745353871)) (node (lf 136351858475188) (lf 1130538757541249062) (lf 136351858475188) (lf 136351858475188)) (node (lf 12765696389844098957338) (lf 127556637229126) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 136905775456441)) (node (node (lf 1269907) (lf 8265006121918684200988) (lf 1269907) (lf 1269907)) (node (lf 11953868503918762827780) (lf 90169080578056) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 7315693637) (lf 3375389)) (node (node (lf 860169) (lf 7822239241346715402292) (lf 860169) (lf 860169)) (node (lf 128107668971721) (lf 101164599672846) (lf 128107668971721) (lf 128107668971721)) (lf 68726792429613) (lf 3195235))) (node (node (node (lf 11208417415) (lf 117659287601196) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025301) (lf 1130522262853320712) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 101166210285606) (lf 1761367) (lf 1761367)) (lf 69827109511283)) (node (node (lf 10134659219) (lf 136353133035596) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 1130534361507938372) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 14496399448) (lf 16980386013) (lf 16980386013)) (lf 2056435)) (node (node (lf 1302685) (lf 7379481342685233922078) (lf 1302685) (lf 1302685)) (node (lf 1026937276964839556) (lf 107761266884616) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7986864231) (lf 3309875)) (node (node (lf 3020201997) (lf 131953610063926) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 7969822183543728963604) (lf 44535388872717) (lf 44535388872717)) (lf 1144046262788374758) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260774) (lf 117661166649416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078755400) (lf 7305658340891777351716) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16175136976)) (node (node (lf 42334217805837) (lf 105565196386356) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 1130504671069667342) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 114361557975096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310421687)) (node (node (lf 954848892909928580) (lf 131956428636256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 1130534362850115672) (lf 12684992669) (lf 12684992669)) (lf 17114587295) (lf 3162371)) (node (node (lf 3691372583) (lf 98967589650476) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745223) (lf 6125057699778824273932) (lf 57730333745223) (lf 57730333745223)) (lf 8121098345) (lf 3162439))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 882795694166409252) (lf 16309215443) (lf 16309215443)) (lf 66528305913909)) (node (node (lf 1171471) (lf 123157516910646) (lf 1171471) (lf 1171471)) (node (lf 4362543159) (lf 882795697320525860) (lf 4362543159) (lf 4362543159)) (node (lf 136904298930391) (lf 8560262135479863541828) (lf 136904298930391) (lf 136904298930391)) (lf 66528440295481)) (node (node (lf 118208171532423) (lf 7379472334386467536924) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114341567) (lf 16846274670) (lf 17114341567) (lf 17114341567)) (lf 1892581) (lf 3178765)) (node (node (lf 319497) (lf 9298167914032467279916) (lf 319497) (lf 319497)) (node (lf 110514274869385) (lf 6051207674188580175886) (lf 110514274869385) (lf 110514274869385)) (lf 7449976939) (lf 3178841))) (node (node (node (lf 2617368583) (lf 131951999451166) (lf 2617368583) (lf 2617368583)) (node (lf 93089501971846011145191444) (lf 9298276029010826690656) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 118758262374436) (lf 134704738771141) (lf 134704738771141)) (lf 136905641074869)) (node (node (lf 9597722761) (lf 1638472) (lf 9597722761) (lf 9597722761)) (node (lf 94905178124558540946620442) (lf 1130522266074546232) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 8560262142076933308496) (lf 2056413) (lf 2056413)) (lf 136905641107641)) (node (node (lf 1279055281468424212) (lf 8855337961075482624028) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 117111747322053) (lf 747672312182259720) (lf 117111747322053) (lf 117111747322053)) (lf 16443580645) (lf 3522845)) (node (node (lf 10994736874783114616842) (lf 8855355988668131672116) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7969930299079227113608) (lf 127552879132686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1957999) (lf 3178857))) (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (node (lf 6936804533563976614036) (lf 1130534357481406472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 114360350015526) (lf 65426915254295) (lf 65426915254295)) (lf 66528440148023)) (node (node (lf 14161207443) (lf 1753174) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 1130517868967493702) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 130857453863016) (lf 16980353229) (lf 16980353229)) (lf 1711436586065690684)) (node (node (lf 1843357) (lf 98966650126366) (lf 1843357) (lf 1843357)) (node (lf 12027736550504451858438) (lf 108860778528776) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7986798631) (lf 3359035)) (node (node (lf 103365704237220) (lf 9371954895824997842998) (lf 103365704237220) (lf 103365704237220)) (node (lf 112713566560397) (lf 118757188632596) (lf 112713566560397) (lf 112713566560397)) (lf 1144045712696983726) (lf 3162487)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 8855392028460266979400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 9002758795676143108132) (lf 132506252353741) (lf 132506252353741)) (lf 7986896979)) (node (node (lf 13758472331) (lf 117659824472116) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418967) (lf 1130531059349127182) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 12348915768) (lf 53332287348809) (lf 53332287348809)) (lf 135805189939383)) (node (node (lf 954862087519248516) (lf 136355548954736) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592311) (lf 16846094424) (lf 4362592311) (lf 4362592311)) (lf 1585320401457315920) (lf 3260675)) (node (node (lf 127005875364007) (lf 7822284272944942678060) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 7969732107153134878732) (lf 57729796874309) (lf 57729796874309)) (lf 132506789404873) (lf 3293511))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 107763145932836) (lf 1744981) (lf 1744981)) (lf 112434528969722038816768052)) (node (node (lf 1215988393071165446) (lf 139650191573046) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 66524816023605) (lf 1130511269750145062) (lf 66524816023605) (lf 66524816023605)) (node (lf 136903762026697) (lf 1044942872938086468) (lf 136903762026697) (lf 136903762026697)) (lf 66528305946681)) (node (node (lf 963857191810515078) (lf 9371720694350722990108) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 76974940848136) (lf 12819226783) (lf 12819226783)) (lf 1990887) (lf 3211535)) (node (node (lf 466981) (lf 7896026214343152943150) (lf 466981) (lf 466981)) (node (lf 128107668906183) (lf 7305649321597894688782) (lf 128107668906183) (lf 128107668906183)) (lf 68727060930667) (lf 3490139))) (node (node (node (lf 4765048839) (lf 95669054717996) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740181) (lf 1130485978969063432) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 127554355527716) (lf 121510330671253) (lf 121510330671253)) (lf 134705544077493)) (node (node (lf 1155209) (lf 131954818023496) (lf 1155209) (lf 1155209)) (node (lf 1548443) (lf 1130538758749208632) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1071971067906326608) (lf 2056415) (lf 2056415)) (lf 1121531563521802424)) (node (node (lf 103914386137229) (lf 136349911810076) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853765) (lf 7969822176946659196936) (lf 117111478853765) (lf 117111478853765)) (lf 16443547813) (lf 3490079)) (node (node (lf 15772016811) (lf 9150539922645040398388) (lf 15772016811) (lf 15772016811)) (node (lf 1486246156249423882) (lf 7231862348601457147924) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 13503521126143666995246) (lf 3309929))) (node (node (node (lf 109960357789828) (lf 105564793733166) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 1130484879725854732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1044926380263669798) (lf 135804250415303) (lf 135804250415303)) (lf 113038991888536552793096246)) (node (node (lf 46731190509587) (lf 2064508) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 1130534361642156102) (lf 4094074925) (lf 4094074925)) (lf 1826911) (lf 139104999932092)) (node (node (lf 3557138469) (lf 7822284265248361283614) (lf 3557138469) (lf 3557138469)) (node (lf 117661167575174) (lf 8560262102494514708488) (lf 117661167575174) (lf 117661167575174)) (lf 16577798375) (lf 3350935)) (node (node (lf 103365704188044) (lf 116561118134336) (lf 103365704188044) (lf 103365704188044)) (node (lf 8117504253868195217548) (lf 7969732112650693017622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211053) (lf 3408249)))) (node (node (node (node (lf 872488965) (lf 95667980976156) (lf 872488965) (lf 872488965)) (node (lf 532527) (lf 9372062992111659581512) (lf 532527) (lf 532527)) (node (lf 16174948553) (lf 7969822192339821985828) (lf 16174948553) (lf 16174948553)) (lf 16577880243)) (node (node (lf 13758472325) (lf 138550545711156) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 1130494775867523092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 7674737355146901635140) (lf 66526963769429) (lf 66526963769429)) (lf 9150697582724241866934)) (node (node (lf 47832446984211) (lf 139654620758136) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228309039) (lf 1130538761970434152) (lf 4228309039) (lf 4228309039)) (lf 15101272273) (lf 3416479)) (node (node (lf 126455515504774) (lf 8265060173910305767468) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729259970569) (lf 90169349013516) (lf 57729259970569) (lf 57729259970569)) (lf 136904835899593) (lf 3211601))) (node (node (node (lf 13221666949) (lf 98966650126366) (lf 13221666949) (lf 13221666949)) (node (lf 16308920467) (lf 138555109113976) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610133) (lf 9002902910864219226148) (lf 64327403610133) (lf 64327403610133)) (lf 139104664576213)) (node (node (lf 10671480971) (lf 116561118134336) (lf 10671480971) (lf 10671480971)) (node (lf 136901614297269) (lf 1130531060959739942) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117012018962530504) (lf 8560226107782356140102) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 13872496543862660726840)) (node (node (lf 237595) (lf 100066027552796) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 6789068426640514777096) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315726437) (lf 3293461)) (node (node (lf 7046897701) (lf 117659421818926) (lf 7046897701) (lf 7046897701)) (node (lf 128107132035269) (lf 9076536752677232869390) (lf 128107132035269) (lf 128107132035269)) (lf 68727060930637) (lf 3440993))) (node (node (node (lf 13355786375) (lf 109962706092076) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 1130512367248523272) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 134151425392676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9150688575524852891828)) (node (node (lf 114358739894408) (lf 1671244) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056383) (lf 1130517868833275972) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 134154378182736) (lf 1663131) (lf 1663131)) (lf 1024123)) (node (node (lf 10551960982613777399830) (lf 7084324430306089467934) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276964864197) (lf 7674728314962298044424) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7449944167) (lf 3227943)) (node (node (lf 3020251149) (lf 9150593965840568942644) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 90169885884436) (lf 1679437) (lf 1679437)) (lf 132507192058031) (lf 3309933))) (node (node (node (lf 5033287691) (lf 116559910174766) (lf 5033287691) (lf 5033287691)) (node (lf 31339772698647) (lf 1130511268005314572) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 134151559610406) (lf 135804116164759) (lf 135804116164759)) (lf 136905775538359)) (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107757) (lf 1130522267685158992) (lf 8389107757) (lf 8389107757)) (lf 8523604055) (lf 14093884496544902398014)) (node (node (lf 125905692565637) (lf 138549069316126) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 127552476479496) (lf 1646665) (lf 1646665)) (lf 16040911047) (lf 3506497)) (node (node (lf 4228243471) (lf 136352327729216) (lf 4228243471) (lf 4228243471)) (node (lf 990906280989720716) (lf 101165136543766) (lf 990906280989720716) (lf 990906280989720716)) (lf 7584194665) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 131404458746023) (lf 7822338331533634011208) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513271052884082760) (lf 135249997512726) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 132507124957392)) (node (node (lf 42333143932939) (lf 138550143057966) (lf 42333143932939) (lf 42333143932939)) (node (lf 93694038668630720082395158) (lf 1130537656284774412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 7674737348549831868472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775440055)) (node (node (lf 117110136348821) (lf 136353804124246) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 1044953871208480856) (lf 12685058221) (lf 12685058221)) (lf 15101321375) (lf 1148555360443547838)) (node (node (lf 125356406513796) (lf 9372080983420424912926) (lf 125356406513796) (lf 125356406513796)) (node (lf 48933703852103) (lf 134149546344456) (lf 48933703852103) (lf 48933703852103)) (lf 9076870068535266164902) (lf 3227973))) (node (node (node (lf 4630618117) (lf 112160655638556) (lf 4630618117) (lf 4630618117)) (node (lf 7583834157) (lf 8855446073854818779212) (lf 7583834157) (lf 7583834157)) (node (lf 14430150867) (lf 7305793448880598712356) (lf 14430150867) (lf 14430150867)) (lf 68727329415221)) (node (node (lf 112711552835717) (lf 1490998) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953558581) (lf 1130512368188047382) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 8560226106682844512324) (lf 119311441764553) (lf 119311441764553)) (lf 66528440393817)) (node (node (lf 118208171532435) (lf 9297870667660967264284) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 2056300) (lf 8523341855) (lf 8523341855)) (lf 942183) (lf 3211529)) (node (node (lf 2617548809) (lf 8855392013067104190508) (lf 2617548809) (lf 2617548809)) (node (lf 114912455614661) (lf 118756651761676) (lf 114912455614661) (lf 114912455614661)) (lf 1117020816129425608) (lf 3359063))) (node (node (node (lf 1543577607) (lf 1294366) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864357) (lf 9150593984532266614870) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 972867686713983012) (lf 134704470319301) (lf 134704470319301)) (lf 139104933028021)) (node (node (lf 96217938911371) (lf 138551351017536) (lf 96217938911371) (lf 96217938911371)) (node (lf 136352328261814) (lf 16845684774) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827037) (lf 13288439878) (lf 1827037) (lf 1827037)) (lf 136905775325369)) (node (node (lf 1269899) (lf 8855301932278463594524) (lf 1269899) (lf 1269899)) (node (lf 11953940561512800755716) (lf 6789149491433807593480) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7852564549) (lf 3391773)) (node (node (lf 7046897673) (lf 8855301945472603127860) (lf 7046897673) (lf 7046897673)) (node (lf 128107132035209) (lf 936826795067047950) (lf 128107132035209) (lf 128107132035209)) (lf 68726792233005) (lf 3228003))) (node (node (node (lf 13355901063) (lf 123156845821996) (lf 13355901063) (lf 13355901063)) (node (lf 103915996881045) (lf 1044920334828765192) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587159) (lf 108862791794726) (lf 48934106587159) (lf 48934106587159)) (lf 69827109511271)) (node (node (lf 12013707411) (lf 138552156323916) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 1130537660042870852) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 134154915053656) (lf 14832804045) (lf 14832804045)) (lf 2056427)) (node (node (lf 1581215) (lf 95668115193886) (lf 1581215) (lf 1581215)) (node (lf 1630279) (lf 7674737322161552801800) (lf 1630279) (lf 1630279)) (lf 7449927751) (lf 3391797)) (node (node (lf 7315234829) (lf 8265105215404137693238) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 8560117993903508357140) (lf 59928820162573) (lf 59928820162573)) (lf 1080995317913796782) (lf 3195253)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 1071952929991475342) (lf 131954818023496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085556937) (lf 7969741127546529169444) (lf 123709085556937) (lf 123709085556937)) (lf 1990771)) (node (node (lf 9887797121270128132100) (lf 109963242962996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 1130512367651176462) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 8560262128882793775160) (lf 1777753) (lf 1777753)) (lf 140204310323415)) (node (node (lf 954862087519248530) (lf 136354475212896) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091053) (lf 1130537661385048152) (lf 16980091053) (lf 16980091053)) (lf 1843297) (lf 3195139)) (node (node (lf 6912598055) (lf 9371765739143089799212) (lf 6912598055) (lf 6912598055)) (node (lf 48933166964745) (lf 6789140486433576091660) (lf 48933166964745) (lf 48933166964745)) (lf 7584161865) (lf 3211591))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 131955623329876) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8781532974780047196196) (lf 14430134419) (lf 14430134419)) (lf 68727329300533)) (node (node (lf 25840603750411) (lf 131953610063926) (lf 25840603750411) (lf 25840603750411)) (node (lf 66524816023607) (lf 1130511269615927332) (lf 66524816023607) (lf 66524816023607)) (node (lf 136903762043081) (lf 972885278900027460) (lf 136903762043081) (lf 136903762043081)) (lf 66528440164409)) (node (node (lf 118209782210711) (lf 94568469331996) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 16846323828) (lf 12819292335) (lf 12819292335)) (lf 1925349) (lf 3195149)) (node (node (lf 860199) (lf 9372062976718496792620) (lf 860199) (lf 860199)) (node (lf 119311039013063) (lf 6125057700878335901710) (lf 119311039013063) (lf 119311039013063)) (lf 16040943819) (lf 3211609))) (node (node (node (lf 4764852231) (lf 136350046027806) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 9372063005305799114848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 1044925280752042020) (lf 119311307415701) (lf 119311307415701)) (lf 139104664461525)) (node (node (lf 1171597) (lf 116561655005256) (lf 1171597) (lf 1171597)) (node (lf 1564861) (lf 1130531062167699512) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 972891875969794128) (lf 1810587) (lf 1810587)) (lf 136904835801273)) (node (node (lf 1279055281468424204) (lf 9150485866255372320796) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 125907840344261) (lf 91268592222216) (lf 125907840344261) (lf 125907840344261)) (lf 15638241477) (lf 3359007)) (node (node (lf 11745468587) (lf 139650057355316) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 130851414065166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69826572574767) (lf 3211625))) (node (node (node (lf 1188989884648439812) (lf 139649520484396) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857885867424759972) (lf 1130537656016338952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 8560262118987189125158) (lf 65426781003799) (lf 65426781003799)) (lf 69826975260759)) (node (node (lf 7748434236364146507923) (lf 1835104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 1130522267014070342) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 15972810860) (lf 14832738461) (lf 14832738461)) (lf 139105000128732)) (node (node (lf 1843393) (lf 9371756724247253647390) (lf 1843393) (lf 1843393)) (node (lf 1468229559387742214) (lf 7969930263337716285448) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 6912794663) (lf 3391803)) (node (node (lf 95119165653132) (lf 109964048269376) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724033677) (lf 127553281785876) (lf 114912724033677) (lf 114912724033677)) (lf 1974385) (lf 3211639)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 385069) (lf 8855401035659521736776) (lf 385069) (lf 385069)) (node (lf 15101206733) (lf 91270471270436) (lf 15101206733) (lf 15101206733)) (lf 16577896691)) (node (node (lf 112710479093899) (lf 123157382692916) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 137998239629326) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 130854232637496) (lf 66526963769431) (lf 66526963769431)) (lf 9372063017957968363734)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 138004279427176) (lf 4362592303) (lf 4362592303)) (lf 193520556818520) (lf 3318163)) (node (node (lf 127005338427527) (lf 8265006130714777223212) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120437257) (lf 8560027917512914272268) (lf 44535120437257) (lf 44535120437257)) (lf 136904835915977) (lf 3342663))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (node (lf 16308936883) (lf 136354475212896) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158293) (lf 7969885242734605287460) (lf 64327135158293) (lf 64327135158293)) (lf 139104933028083)) (node (node (lf 1215997189164187654) (lf 109964048269376) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8120639541) (lf 1130512369261789222) (lf 8120639541) (lf 8120639541)) (node (lf 136904298930377) (lf 127556503011396) (lf 136904298930377) (lf 136904298930377)) (lf 66527500640313)) (node (node (lf 963870386419851410) (lf 6641611578635998052380) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 6124958618387998687240) (lf 17114325167) (lf 17114325167)) (lf 1990891) (lf 3244303)) (node (node (lf 303113) (lf 8265006131814288850990) (lf 303113) (lf 303113)) (node (lf 119310502125705) (lf 7969732108252646506510) (lf 119310502125705) (lf 119310502125705)) (lf 68726792478797) (lf 3318163))) (node (node (node (lf 9597689991) (lf 98967589650476) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025331) (lf 1130494775062216712) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 11006738468) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513108)) (node (node (lf 14026907785) (lf 136352864600136) (lf 14026907785) (lf 14026907785)) (node (lf 2056381) (lf 12349300792) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1098992666073202768) (lf 1728715) (lf 1728715)) (lf 9187586568371679461560)) (node (node (lf 8117414155484147122316) (lf 138548935098396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377247941) (lf 8560117987306438590472) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845) (lf 3309861)) (node (node (lf 1053937981860438154) (lf 9298113875234985246772) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772262603) (lf 7305649324896429572116) (lf 15772262603) (lf 15772262603)) (lf 140203907735787) (lf 3195245))) (node (node (node (lf 1138699) (lf 109962840309806) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424645268) (lf 738667307118845964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 127554489745446) (lf 119311441649815) (lf 119311441649815)) (lf 113039213253971785714155574)) (node (node (lf 29139004465157) (lf 2080894) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094074909) (lf 1130538759688732742) (lf 4094074909) (lf 4094074909)) (lf 6510338135) (lf 1139548161054572732)) (node (node (lf 10773348927599370608644) (lf 109961766567966) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 126457260597382) (lf 972852293551194120) (lf 126457260597382) (lf 126457260597382)) (lf 15638257863) (lf 3375425)) (node (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 8560027923010472411158) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129856913489) (lf 3424633)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (node (lf 925743) (lf 131955086458956) (lf 925743) (lf 925743)) (node (lf 16175079633) (lf 8560118002699601379364) (lf 16175079633) (lf 16175079633)) (lf 9224480056519836713138)) (node (node (lf 11611119757) (lf 139650057355316) (lf 11611119757) (lf 11611119757)) (node (lf 9076626847213796245654) (lf 1130531059751780372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 7969885260326791331908) (lf 66526963769417) (lf 66526963769417)) (lf 9372063017957162926262)) (node (node (lf 47830836371463) (lf 139654889193596) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228309023) (lf 16846225512) (lf 4228309023) (lf 4228309023)) (lf 1013431976714764496) (lf 3449251)) (node (node (lf 126456052375686) (lf 8855355984270085161004) (lf 126456052375686) (lf 126456052375686)) (node (lf 57730333810761) (lf 91268860657676) (lf 57730333810761) (lf 57730333810761)) (lf 136905372803273) (lf 3244369))) (node (node (node (lf 13221798021) (lf 100066161770526) (lf 13221798021) (lf 13221798021)) (node (lf 1089971177462849682) (lf 139654620758136) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327135043605) (lf 9076689887159191650340) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576181)) (node (node (lf 11745222795) (lf 117660629778496) (lf 11745222795) (lf 11745222795)) (node (lf 136902151184567) (lf 137999850242086) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454570696) (lf 114362497499206) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 13872496542763149099064)) (node (node (lf 253979) (lf 9371765730346996776988) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 81372987424776) (lf 106115624304824) (lf 106115624304824)) (lf 7852597349) (lf 3162391)) (node (node (lf 7046733833) (lf 123156980039726) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906181) (lf 90169483231246) (lf 128107668906181) (lf 128107668906181)) (lf 68727060930605) (lf 3490145))) (node (node (node (lf 10134610055) (lf 112161729380396) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 936833943771676680) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 135250937036836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298262528114529304756)) (node (node (lf 1543675923) (lf 116561923440716) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 1130522266879852612) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 135253889826896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1040507)) (node (node (lf 10551960982613777399822) (lf 94568603549726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 954875284611965060) (lf 7969876220142187741192) (lf 954875284611965060) (lf 954875284611965060)) (lf 7986815079) (lf 3326247)) (node (node (lf 7315234859) (lf 9298167918430513791028) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162635) (lf 91269397528596) (lf 59928820162635) (lf 59928820162635)) (lf 140203907735727) (lf 3162479))) (node (node (node (lf 9597722763) (lf 117659421818926) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 972862741059141644) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 7305793459875714990136) (lf 135804653068487) (lf 135804653068487)) (lf 140204444672231)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107741) (lf 1044949473161969744) (lf 8389107741) (lf 8389107741)) (lf 6376054815) (lf 14093884496544365527102)) (node (node (lf 125906229436549) (lf 9371909846634584522782) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1071931485487726600) (lf 44535120453701) (lf 44535120453701)) (lf 16040911015) (lf 3522881)) (node (node (lf 7449468943) (lf 138551351017536) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 936831193113559062) (lf 1712209) (lf 1712209)) (lf 7584194641) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 131403384938639) (lf 8855355999663247949896) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756684) (lf 6789149506826970382372) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 16175186128)) (node (node (lf 24740957888517) (lf 139649654702126) (lf 24740957888517) (lf 24740957888517)) (node (lf 93696104730989123407855638) (lf 1130538755796418572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 108863999754296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775308983)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058205) (lf 1130531064315183192) (lf 12685058205) (lf 12685058205)) (lf 17114587351) (lf 1148555359906676926)) (node (node (lf 1026919682631049348) (lf 8264925065921484406828) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874311) (lf 6051198665889813790732) (lf 57729796874311) (lf 57729796874311)) (lf 1908841) (lf 3293509))) (node (node (node (lf 4630683653) (lf 1277980) (lf 4630683653) (lf 4630683653)) (node (lf 925761) (lf 9298167931624653324364) (lf 925761) (lf 925761)) (node (lf 16309199059) (lf 7969876235535350530084) (lf 16309199059) (lf 16309199059)) (lf 68727597867093)) (node (node (lf 112711552966797) (lf 116560447045686) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655861) (lf 1130531059885998102) (lf 3825655861) (lf 3825655861)) (node (lf 136903762043093) (lf 936856481880997956) (lf 136903762043093) (lf 136903762043093)) (lf 66528440393785)) (node (node (lf 118209782145171) (lf 9371657643955939688476) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 1130537662861443182) (lf 12953575607) (lf 12953575607)) (lf 942187) (lf 3227913)) (node (node (lf 7046750245) (lf 9371900847131911159852) (lf 7046750245) (lf 7046750245)) (node (lf 119310502125765) (lf 127552744914956) (lf 119310502125765) (lf 119310502125765)) (lf 1117024664621465800) (lf 3424599))) (node (node (node (lf 4764803079) (lf 116558836432926) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 9371954913417183887446) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 8781623046772594769956) (lf 117112149942421) (lf 117112149942421)) (lf 136905641205973)) (node (node (lf 96217938911367) (lf 139650862661696) (lf 96217938911367) (lf 96217938911367)) (node (lf 136352328261812) (lf 1130511270958104632) (lf 136352328261812) (lf 136352328261812)) (node (lf 1810643) (lf 130855172161606) (lf 1810643) (lf 1810643)) (lf 136905641238745)) (node (node (lf 1286173) (lf 9298023790048298139676) (lf 1286173) (lf 1286173)) (node (lf 11953940565910847266820) (lf 7231871349203642138632) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7852564517) (lf 3440925)) (node (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 114358739402766) (lf 128107668906121) (lf 128107668906121)) (lf 110016824881924623630630988) (lf 3342691))) (node (node (node (lf 13356032135) (lf 131952938975276) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460773) (lf 1130531058946473992) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 8560226090190170095654) (lf 65426915254343) (lf 65426915254343)) (lf 69827109511255)) (node (node (lf 14161191059) (lf 139651667968076) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 1130538759554515012) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 135254426697816) (lf 16980353237) (lf 16980353237)) (lf 2072701)) (node (node (lf 1843359) (lf 9150368773764572102686) (lf 1843359) (lf 1843359)) (node (lf 1468220762355195910) (lf 7969885227341442498568) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 7449927719) (lf 3424565)) (node (node (lf 95119232770189) (lf 9371909859828724056118) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 828743702544842772) (lf 59928551661581) (lf 59928551661581)) (lf 1144046262788374702) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 136352864600136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178579145) (lf 8560036937906308562980) (lf 132505178579145) (lf 132505178579145)) (lf 7986913395)) (node (node (lf 10537246859) (lf 112162266251316) (lf 10537246859) (lf 10537246859)) (node (lf 135802102669463) (lf 1130517865209397262) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 118759604551736) (lf 53332287348821) (lf 53332287348821)) (lf 140204310323383)) (node (node (lf 954862087049461892) (lf 138553498501216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091037) (lf 1130538760896692312) (lf 16980091037) (lf 16980091037)) (lf 53332690018385) (lf 3219847)) (node (node (lf 10847144912193109417990) (lf 7527136367765052981292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 7231862344203410636812) (lf 57729259986953) (lf 57729259986953)) (lf 108807751488355205487820872) (lf 3227975))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (node (lf 11289920813158069854226) (lf 139652204838996) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16309182611) (lf 9002893903664964468772) (lf 16309182611) (lf 16309182611)) (lf 68727329169461)) (node (node (lf 25840603750407) (lf 136351656640566) (lf 25840603750407) (lf 25840603750407)) (node (lf 8120639543) (lf 16845668388) (lf 8120639543) (lf 8120639543)) (node (lf 123709622493385) (lf 9002983993249698086980) (lf 123709622493385) (lf 123709622493385)) (lf 66528306077785)) (node (node (lf 118209782145159) (lf 9150359765465805717532) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 16510050422) (lf 12819292319) (lf 12819292319)) (lf 1990885) (lf 3244301)) (node (node (lf 3825524745) (lf 9372080991117006307372) (lf 3825524745) (lf 3825524745)) (node (lf 128107132035271) (lf 6789140487533087719438) (lf 128107132035271) (lf 128107132035271)) (lf 16040943787) (lf 3277145))) (node (node (node (lf 2617434119) (lf 138549069316126) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593337364) (lf 1130480481410842632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 8781695104366632828964) (lf 134704738771093) (lf 134704738771093)) (lf 139104664461493)) (node (node (lf 1171593) (lf 117661166649416) (lf 1171593) (lf 1171593)) (node (lf 1548467) (lf 138001058201656) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 118761215164496) (lf 1827027) (lf 1827027)) (lf 1121531563521933528)) (node (node (lf 10537312397) (lf 116558702215196) (lf 10537312397) (lf 10537312397)) (node (lf 112713432342661) (lf 7231952413996934955016) (lf 112713432342661) (lf 112713432342661)) (lf 15638241445) (lf 3408159)) (node (node (lf 15772000427) (lf 8265096207105371308084) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769480) (lf 6125057704176870785044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 69826438324271) (lf 3228009))) (node (node (node (lf 13490004103) (lf 98967723868206) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759956) (lf 1130538755527983112) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 972868786225610790) (lf 65426780905495) (lf 65426780905495)) (lf 69826975031351)) (node (node (lf 1220629) (lf 1966192) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 1130531063107223622) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 16509747308) (lf 16980353181) (lf 16980353181)) (lf 139105000128700)) (node (node (lf 123158188507292) (lf 100066161770526) (lf 123158188507292) (lf 123158188507292)) (node (lf 127008023060679) (lf 8560226073697495678984) (lf 127008023060679) (lf 127008023060679)) (lf 108203214782563847118569510) (lf 3506491)) (node (node (lf 103365704237196) (lf 8855337980866691924032) (lf 103365704237196) (lf 103365704237196)) (node (lf 121509793800333) (lf 7231862349700968775702) (lf 121509793800333) (lf 121509793800333)) (lf 62129856946281) (lf 3252619)))) (node (node (node (node (lf 80273610948740) (lf 86871887822876) (lf 80273610948740) (lf 80273610948740)) (node (lf 4362461229) (lf 9150593976835685220424) (lf 4362461229) (lf 4362461229)) (node (lf 16174948557) (lf 7231952429390097743908) (lf 16174948557) (lf 16174948557)) (lf 16443662547)) (node (node (lf 10537246853) (lf 131953475846196) (lf 10537246853) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 1130534357884059662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 134152767569976) (lf 66526426882121) (lf 66526426882121)) (lf 9372063017957968363702)) (node (node (lf 30238650327059) (lf 139654083887216) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592287) (lf 1130534363923857512) (lf 4362592287) (lf 4362592287)) (lf 193520556818512) (lf 3326211)) (node (node (lf 100067236438150) (lf 8855301941074556616748) (lf 100067236438150) (lf 100067236438150)) (node (lf 57730333745221) (lf 8781388846397831544844) (lf 57730333745221) (lf 57730333745221)) (lf 136905372803301) (lf 3244363))) (node (node (node (lf 13221601413) (lf 94568603549726) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 138554572243056) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 8560181053094384680996) (lf 64327403610181) (lf 64327403610181)) (lf 136905641320661)) (node (node (lf 1215997190170861578) (lf 112163071557696) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8120705081) (lf 1130517866820010022) (lf 8120705081) (lf 8120705081)) (node (lf 1008925627905638600) (lf 13154222148) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 13872496543863466164280)) (node (node (lf 963870385950048390) (lf 9150368772665060474908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325151) (lf 8559928836122088685576) (lf 17114325151) (lf 17114325151)) (lf 133056612319460) (lf 3326223)) (node (node (lf 860197) (lf 109962840309806) (lf 860197) (lf 860197)) (node (lf 128106595147913) (lf 8560027918612425900046) (lf 128106595147913) (lf 128106595147913)) (lf 68726792478765) (lf 3375457))) (node (node (node (lf 10134560903) (lf 100067101294636) (lf 10134560903) (lf 10134560903)) (node (lf 99517816152213) (lf 1130504670667014152) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 9076870031144286797860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298276040563618513076)) (node (node (lf 1712269) (lf 138551887888456) (lf 1712269) (lf 1712269)) (node (lf 1564851) (lf 16845832248) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 13959528528) (lf 2056403) (lf 2056403)) (lf 1121531562716496056)) (node (node (lf 1302559) (lf 139648446742556) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 101164197019656) (lf 117111747289221) (lf 117111747289221)) (lf 1099005867796758692) (lf 3326245)) (node (node (lf 1417261) (lf 9371900851529957670964) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8560027921910960783380) (lf 13758980235) (lf 13758980235)) (lf 132507192090799) (lf 3244397))) (node (node (node (lf 1006739467) (lf 112161863598126) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 738667312957390860) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 11140956198) (lf 135804250415255) (lf 135804250415255)) (lf 140204444672243)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 16845946950) (lf 8389107765) (lf 8389107765)) (lf 8523620447) (lf 2089087)) (node (node (lf 99517413499013) (lf 117658348077086) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789254) (lf 118756383326216) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15638257831) (lf 3408193)) (node (node (lf 3154436111) (lf 123158187999296) (lf 3154436111) (lf 3154436111)) (node (lf 990906280989769868) (lf 90170020102166) (lf 990906280989769868) (lf 990906280989769868)) (lf 7584211025) (lf 3449251)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 7583834159) (lf 136353133035596) (lf 7583834159) (lf 7583834159)) (node (lf 1080987069898653896) (lf 8781478931584518651940) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2007157)) (node (node (lf 13758603405) (lf 105565330604086) (lf 13758603405) (lf 13758603405)) (node (lf 9076653869361651826838) (lf 137998642282516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495457864) (lf 8560181070686570725444) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 9372058511608756486326)) (node (node (lf 47832447049751) (lf 6346391615862070296604) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 138004682096748) (lf 8523341879) (lf 8523341879)) (lf 843877) (lf 3514795)) (node (node (lf 1035927981531652230) (lf 117659287601196) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852041) (lf 101164465455116) (lf 48933703852041) (lf 48933703852041)) (lf 9150666052579048063176) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 105563719991326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 108862657576996) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 134706483601589)) (node (node (lf 10671480967) (lf 123158187999296) (lf 10671480967) (lf 10671480967)) (node (lf 136902151184565) (lf 1130534359494672422) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454554312) (lf 8560262136579375169606) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905775554793)) (node (node (lf 1286299) (lf 7822284264148849655836) (lf 1286299) (lf 1286299)) (node (lf 46734412161093) (lf 675614718144200712) (lf 46734412161093) (lf 46734412161093)) (lf 7047258181) (lf 3211543)) (node (node (lf 466953) (lf 131953073193006) (lf 466953) (lf 466953)) (node (lf 119310502109321) (lf 8560036925811680657422) (lf 119310502109321) (lf 119310502109321)) (lf 62129722466349) (lf 3514795))) (node (node (node (lf 11208351879) (lf 1409068) (lf 11208351879) (lf 11208351879)) (node (lf 101716973625493) (lf 1130517864806744072) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 7231952430489609371686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298276040562678857908)) (node (node (lf 3422724115) (lf 117661435084876) (lf 3422724115) (lf 3422724115)) (node (lf 2056371) (lf 1130531062973005892) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1044953868054364248) (lf 15101305045) (lf 15101305045)) (lf 2072827)) (node (node (lf 14966579351) (lf 9371720695450234617886) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649892996) (lf 8560172030501967134728) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7047274567) (lf 3244331)) (node (node (lf 24741897609229) (lf 109963377180726) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 7231952420594004721684) (lf 59928551710733) (lf 59928551710733)) (lf 140203773485231) (lf 3211631))) (node (node (node (lf 7453250302387237781643) (lf 123156980039726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 1130522263121756172) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 7674728341350577111096) (lf 135804116066455) (lf 135804116066455)) (lf 140204444672215)) (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559221) (lf 1130531063778312272) (lf 12953559221) (lf 12953559221)) (lf 8523603999) (lf 115457101795695841518534718)) (node (node (lf 98967590576260) (lf 9150666011339979096094) (lf 98967590576260) (lf 98967590576260)) (node (lf 48933166964805) (lf 1098953083654602760) (lf 48933166964805) (lf 48933166964805)) (lf 16577781959) (lf 3547567)) (node (node (lf 61026049810447) (lf 8855392024062220468288) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395977) (lf 114359276273686) (lf 53331750395977) (lf 53331750395977)) (lf 7584161873) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p25846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bba376c6df0dd905860a081608deb1b7c37a4e3585fa347a6aec0631ab9385e2bf8e169bc7018c6f14d8d866236326c8c6e11b21353e0338d4e9a4313ac6904e3387da0d7a718c2dd05b20a62717c5ed0bc538b6706878083e7055c05c41ed83da0b440f94e2b8d0e1b52714c5ef0b1d389e2bf83749c4b016c1ba4e2380ee02d2687c57b06e91ed63da836885130cb4687420580b236a42be8203040a0a22710c0591b451d763b9875c8513067414482e69c3f141c6bc4d5d852a357212ec28d02a316040cc411384ba05440894dc58afe371230bc61708a713740758430888f114c2234e1d889a12ea70dc28b1a7d379603083789b4716046f247319b461cc270cc0671aa111e623e84789b9701946e54e1780ca11fc1bb4e1589ca116a6bfc4f71afd384e24c88fa9c23158c3f6c5ab0ce61f0c3f647d58ffa1f52707c03100e538363fd87308fc31fbc3f04e0b83ca150c1f38df09bc300b4039480d8a9a11346f0476b901a1dac1654e098aca0da26e6c3b706e911866e680b4853b1a1c14e445d88ba131c2304e0786d2381605a8e038e6a1e3a700c5730b4137fe26a84d1090137f616e82089bf714dc0e985d7041d37e616882089bd30f046f44df7804e10e406e834702421e0439ec7fb0e7937d614782c49be7097412982e69be316ac2e44def81ba04826e5c5750766372a1f7c3ef07d6137223cc47909b919de33b85369bdb011c6ef47c38ffa1f0c29447eb8ff61faa6f5c575075237a62a685a48ce319c40364de7802a02a26f2c28d0339369e00f83468f071d143a7467583a60b9a338cda70f0504460a981108a4b19d429286709bb7007c6ed4de1807637826f1c5770e7537861de83609bbf15a4233836a8f6b35043c647938f261ed42c74ddd89a20fc23e9c5350bd51ed63da87d29bb7151421b834689130eac6ce4487890e133c2444d5f80ce357a6ecc4250909375e2a8844b1b3d37562b4846f06d50a7e02b8072853b0a7416b829e9ba7152c36385a49ba3152c36485a49b9f02c46e6c75b0e6b1fbc39a4dcb88ea0dda6e4c00f001604c23a0c7e30e8109d6030837484e309d416782709b8f04f436e84f7064a1bec67e815a9a7f019c69f4dc588e60dc209cc4cb098a0cc438241358272004c09a4dc38d021c526e0c2b10cbd36fe01a817e8cbf226415b888a8cb3197c2978658830f15540c34447888e13726dec32d052d36ee07181329b730414137469d8c2a196a34cc6990a661a726dbc3291aad1dc6165877f0ee10a1e14388110ed31fdc3b44db58cd6199c4594db3884e18723f2c7fd0fc936c62b683689b5f014c1b547e78fc61f9a6d6c23105cd36ae2be85369b5315f402c819a9b4f1ff43924da59b321e623c5c78b1b471fec3914da187420e1c52d4d9f877e367601883608c3314dc371861909b9167e1de859e9a6b15c42d048019a6a05d238dc8010e361ee428a4d9b85de0cea3fac8050d721c7638e87f49b331fec3c54d97891612ea30bc6e30c2d365629f83930689185e30b84dc8de319443784d9381c6042a6c8c50b066e1c1a6c7c4e506960fca6c6c6e10a0e1a443824d8b8b3a103c305463b8c9a18ec29b4d898dba199c37c4d8785f617143754d858f7a1efc3bd4d838dbe139c32186f48f4f1b8419587068ea311c43d38750829704ec28a843b02951bce27586f2821b043400781128e1f00bc2a9826103091c36004870f0e1935ee0328d7a9b031b8433b8705099e18726bfc5170dfa35f640587b69af711fc2bf83789af30cd43844d778a9a0d6a6bac54f0b451cee145819c8e2b0cc438144518e2a1cea222c44508a213726b9c577033935c627283f69adf192c36a4d6d84620a626b5c0e3026d1c2637087089ad3109426e4d6787521d5a3eec7fb0fb935962aa803d06bd1e1e3da87869ac711d41d683729a730ebc3abc57506e9039607282e68e331c643ab407f828a01fa3d7c7e30f5d1d3669c874c9ab335643a64d618b96083a0cfc6e1033e15f42c087089abf160c1ba4d5d8b0206726adc0e30261356640687b68207040c07e80169aaf07341074d5589ca11626a9cd3b0a2d35462c183789a9f160c0cf4d4d89c210341f94d4b884a117a6a4c7850e5f1fbc39747398fc61ce23ebc7ef0fad351e30a86549a8b0c246a1c6df0de535063fe87829a7f160c0ce4d3d8e8a1ee269dcd030f711e963d28d39901a1ffa3d4c7bf0f511e9e38e87a69a6f0c0c19e4d358f0e1ed43aa4d338602348a698c7670fee1d1a381c6e10e051ba631482f70dd116a60e6820a8b4f169c29585a89a5f14cc29a85e29a5b14ac29685e29a571c7c4034d298102348a688c2f91a21349e40587fe9a3b0bd468e4d2585420b741094d23839a07ba3acc7590ff61e02690c6df061a1bd268fc6db0dd1347636d86290dd1341e1898d069a37342419d4d198eee1d1640187448ecb200c3b24d17884211c268ac0ef0c3e116a689c57b00ca0dd2688c5bd0dd5343e1188d0d839a0c141734d0b8276052a684cd030eed341e11682868efb15441b045e98ff61d622f3c5e70a6217a2390c7210ef93416212845a9a07200c4004d018eea33fe406874c99fb204c3a9c7bf0ea5202e406880a99f702040f74cf9859e0a6267bc30503d533d6405880d0ee91d2627c89788e3f1c7c3a44cf382760bbc0a54cf187aa0fc250fc401143d) (q (ReplayFast.packedGroup 6 0x14842c747c78f8e2ef25c8c913092a240a3f8c5790fe12e2e32584568f8f30545c5804d00560dec6d887950eba15b40fb818f0f1e1cd43e380b917ee047c47547c78f8e02e25c5c02b06f631045c88c0b076e0eac60780d3181217fc71c8b8b080a1f2408d4bab8a8601dc01281e5011a35241a24b91988200ac61f837b076e0eac0698b90975306b46214b91835a07dc0258c29172a01dc01283e3016a1ccc706872d0f32023411184048ffb055c3fbc50d02dd1fbe6968d348f8f055c3e3818e8f5b3834058470d9a8201345e98b8f01ba01dc3f7870c8f570f846ca44a1804e10e425087ad0f5635046cc8c35068d1fbe08d802117a51f16697869e8f7f14ec2fc858e8f7b15ec1bc4737829e0432230c2dd1b790d0e05a8e2d0685101e5f88bef1712013403b83e306db391c05a413381fe03b208dc0250ff900ae4658c410056046c5d6805906ee383c5d8411b826600ac5d587bd1882013c08d8e4517662ec42b6854d0e5e0f6c23086cd1cbe12f42d38bbb0a1a17b4237836d1b4a101a230c02b18821ef408d8e45176220345d48dd717722ebc13882471121046e5db8e5b1a0d00ae3de81331882046c02c837708c215dc0398de11ba6066c00c8031005607d472a80490f7e1b3425e85a70a1a17b461f837d171e30ac03b83e50e6d1efe60c8e4300922e445ea8c3b184a01dc06e8247087a1ce2230c11b00b20ddc6208c3f070e314a08dc7bd02663104725811b01a62fdc0248c3f06fa1efc36684bd02da0b1c16282770f8a2e3c03b8c090ada07dc23047c58462375c2a6880d1cbe09cc16682a08f7f31043de8e4b023604cc0698bf7187e0df402487bf180e30245c58dd70a9a203403b8c131b3e2f3c21980dd0042091c39cc73901f11efe62087bd1c96046c09980d317ee1efc0d48c188f7f203402481f703522e345e8807701ba00843adce5301691cde39b80b48e5f00c4388c54d06bd046e72587bd026631043fb872f00922ed45eb87ef1a22034c3df8e3b00ee07dc0d680b50e6a1e3c3ad836d031e11bc08d8c510e221b140108e1d0f892f5e2b0856d186d2ed66058387181d1efe5ca838717211ef662087bd0f7e2f5c5da8e45070a2eca3dec7bd00622fce02c80728f7f31043de81331b82392c3df8bf30a9a01240698e4100ee397c61e8385181a31242b681f708de02d4701836c987b153472f8049181607dc72e8c3d0506118272fc5730d86169272ec5590ad616943618c3c8e6f101c39b879e9b8331046e087bd1cb700c472cc05b00e5306660c837d182d26ee4dd811f1361395e11b80ec983b1fbc60e81ad180d281621e8a049cab2fc41be8bee9ca71cd43884e5188b2362626a83f28f6b2e245fa8bf117de157c02680250f6a1ff23e4c76d0f091ef63e4805b0f7a362461383931885393e5c484691725393603b870c8efb11543be4e4b80b60dca722c05b0f7939065c88385172537066e08e41070a06a46064e3d8a1605826e0cc19070a306a5f9cbf3070a2fc2692c3d700fd1cbe5fa838717e1147e1968d248267310402b829f001e0064018802b1b82391409981570e5e2ef4059c04d1c7a02cc6ae8577033607d405c87330e6a35043c783690a3e15a46188b991c930f8c1a240b3809a2e2c6048e3900ee02cc723c7330e6a35043c78c39868a30d628f83688e5f0a7c0078057026639146e087bd005a00ac018801918822ecc5c88c2517aa01dc1f18167186a0d0c3c2872f011a079461c4c35886610e425b8c349c8b015c6e087bd053e00c46208c3f1c870df46194e41981606a460c4e3f8d8e117a5d8cbb306fa2ec26e0c29f188200c46e088ca9c7b01346d8878f0e6a07dc05c4e3b986e06b46054dc180ae370271ccb8b07c63022705cc1707c62e326e0c3730fef1fdc61b8393184936261ce83911851361e24a88ce9a2330741c38c18976f2edc1c38bb29a0f2edc1c98bb099f3157c2ff83691b4a10225ebcbb5073a2eda401ccf906791ff61f18d948ff71b6430a86d68fef0e1c1be8c28811f023c00b47f19a5e1a523dfc7bf186a0e1c62147ef838206a460747e38afa066a3e4c7c9186a0df461347c987220e14612446188c2063a3e3c27702691f165eb838717a91ce639c80088f7f0e741c28c3686ef160c1bb47bd8aea0dda2b2c5650ba51ece2f98e0a8f630ce46e047a18db6361a378c6df0de11e7627d8d888b3f15342cf415d827a05720a6c13b0299052609d81488f2f0a94683415b827a056a0acc13d02b11bfe36e86fe8df71b7437d46f98dba1be23bfc6db1a211ba636d86e88dd71b6c37546fd8dba1bf23a5c77f0e95130e3df84c28ee71efc3de47178ee61c5a39bc7730e6d1ca63b987288adf1fdc2b747678fee1d9a3afc8030ebd1c4e40187128edf1f8c3f843d38fde0f4a0e5c7ef03951db63f7879c8e5b1ff439644238ff6108a385c7fb0e1515be3e4856e8a531f1c29447638f8a14a2261c7b309851d7e3d884c288471e8421143d38f2e0f4a165c76f05951c4e3b682ca845f1d8c11741cb8ebe072a004c71300111c4638880088e171c2c00447178e2e002271bc57b06e138260268e089bdb0e346f64db38dc636ca6d8c0531b611bce36f86f29ac701946b14d758aee35d2076c14301d91876371861c8e031b8438047058dc21c12383c6e10e0d055609f81548b631b942d846ef8dbe) (ReplayFast.packedGroup 6 0x7441074e638c7a193c29b4e6189ee302c6be85149cbb14cc295865a9cb70f441e5857506f1302e18f8c0a9cab34f428a4e538b260dbc1e440a381460552727c4d509a21212724c15d1c8f356428a4e45994a2dbc1c18cba9baf127424b8900989b0c3c37a4c1189de375a5a0cb41189a06c46084e43866a390633f82118a0e1c12106c21105b2083271dc5dd1c6538e62818e33866a1c1a716c5530305388e1818d429c3b131c2424e0b8b9a382619284ff0df9381628387a6988703bc6214d6181563582701c6810e09302e27b8c0a9baf0c3c6a14dd38922189c35c4471884212442384dc18c8a1bd26dec1911b79313e27d8c4e9b770c6437d4da985ee18bc68f47f98a221dcc3fc4da5861a350a603c4fd064a199c6038c249a0f0c346834091813202426cac5cd0df9024604880169acf08c41374d5189a20fda6a4c4ff181d344626a83f69a0f138c6a14c5d8aa20d7a0ccc57d0331315e2ee83350416017c107478d8f861e32628c80b0df91e8e3a587a2989f199c37d4c49884a120a623c49b0c561ae2621c61f04dd30f602f8016987702840f747c58af21f124b1c323064a258a61cc4950a3130de19286fb19fa057261ac57f06e130c64078c2f9a061ba2616c42508ad30ae16c81ea9853189c68f4c258c4e38d260fcd271a3d3066194820e8887110c26e4c138cde1bea607c31f181719a437d4c09845a1daa603cd270df52fd6061820e97e334b42b885a297df15dc0cc4bd98e3a20123d4c7a910252f5e2bf8e248303154c0c04bd5807205fa5e9c1150cc20a6a5e7c54f03012eee03283729773153c5dbc02f03050ede1db8e449763039c0844bad866e142c3824b998a061c125cbc0611a1d29d630085a2877315541dc8a748167017c0594b95806a060a555c55515552e4e01a80da822300cc088436d8aaa00f41b6473b80c61cea5c7c0390aa609a40c24b89806e0d725c3c555007a0d8a556c5350a5a196a555c03d06c10e961d28a748efb0ee43be43bb8a9a0eec53a4a7780761df253ac0371c651c362a6870c8fc7048423183788fc3097c0c247dd80ce359a3e3c0650ead0ebe2ba83ae8f6b152472447af87aa16c23c9c23105351e2e36683c30b4d0ebe1d782748edf1b342d0470d87520d7a385c583033515963c5806c8a471c2c395808c8a43154c0c2450f84620cb414d44a1898a121224fc52b06e9113e017807288130c1469144078142044a1fac02f00b20fd21fdc54f03050d1e21c834687eb15dc2a7836d833a066c0c282890305081e2aa8184840b15540c141f380b61d5a089c3f509920fea059c2070fc5001e0038bbc80571edc28a40078f8e044c02c80d30aee066c0fa802b07820edc1e3837b1882081402680b303e6001c5c9807707c600941b6400780b215dc0cd81f501a607cc026819d04ee101c7278b8906ce1e3c3c887350e8202d40038120880f013403b8025016a101c39a84690f1e0d9a0f9c04d03e61f747018366816708140268c410f8e044c02c80d30aee067413b819b03ea00ac1e083c706f6378c6ae80b31726312403b85691c0d02ce0268409089e36ec0ab800501661cd4012878f1bbe2e62227c04d089e29d453b8b8d170e2e643c9850f0941113e0268077004a02d41a1873508721e3c6ef8bd8881301345c78c3100ee38146ef4205822600ac1db8c3e83e7309c2348bee82271f1c015837b175a01345d88e2101a6044c6288b950ad201dc1b4878f0e6a02d40fa8da903fa313a089cc41175a0134015837b0abe0da46cc87cb0f1e1f843b687350f1a35045d887c700b2034c1b281f3093e0efc3da85ff08121434089858f0d4212e421982051b5207d43ee80b500020d1a102c04d0abe0da43c68d41040a2e3c5cb834700022eca102c04d0abe0da43c68d4100ee046c5d98c2c8227157c06985210a7a14fc2b28c2f155a2aac3868c2d040a00b42278112893f3104026837b0abe0da43c7876d0e6a034c7108365079217fc20283db093e1dbc03b8bb3016a148c0fa8da88edf2e4c3548b988a47315c3548c46893f00c4026855f06d236643e587910ede1e3c3f087351c4201642c785210a4614e42b283630866127c2be8da9033a07d413b80b500ee2e647278672893f01341b487910f5e315c6238467093d0d0e03b83e306852ed6193833c8f3300941f187988f3714543af87b88f3310143cd87991a82366461c4bb1988200ac1bd8bad17620efc629804d0abe0da43c7876d0bfe10140e080d31c152ec65d6804d0f8e0164015837b1762310c0698b9500ee2ecc627857d033606740fa80b50e6a1e3c1b38ddf08d2314414a8bf49767013470481fd1c092ec65d6802b009a1f1c02c837b0abe0da43c7873518962ec42be80d3033607d405a807703822e325d8cc41009a00ac1bd855f06d21e3c3b685ff08122ec424a88ea976301342af83691b321f2c3c787e10b1e14840e08565183d2eb65d68c3e8fa3163c339876f0fa12ebe11c8db28fbb2fbc5c780491c4502e60e98536816f1f7420240058172001405b41f38516065c09a81f503e51e4e3568c5c8c271e4c1b4456583fa174a292c45506c5143e287804d0ad2377c233878d0f1e1e446a087350fc21dbc05c80b50ce61494000807b0a4e148c3098325068a1d7c200880f0aca1bf25d6c7c700b235423eec55b0f321db43ee87cf0ba6))) (q (q (ReplayFast.packedGroup 6 0x2f4a701c3311c053ede135855304dd3ed603281369d9708c47654fb385f630a27d8c4eb0de93ebe4058ea89f5b01740984fab894e34127d4c50902c13e9e6848e349f4b0bfc7c24fa385fe0cf27d0c4e507e13e7e284812d02c13e7638f88129f3717643814f998baa1eba7cbc4d7099611627cacd1906753e4e3358751884213f43a84f918b2618123e7c7d70f9d3e3e02a805904113e3616e825903d5243648688be985730ac19e4f8b8dbe0c1412881eb099a098437a4f8986c62e1c01b81e89f0f0ca419e4f8586560cf27c1c3051f03193c3774f7f837e070c0d58c60968f06a45a34f7d8b9638227bdc2fd1a1510ae21586790c723c4279fc32509fe3cfc70449e996f606dc5a149e593d2199c4f24f7987022d9267ec32519f93dde5a681ad16f53dd611882968d1f0bf43474f6781023d9a7b9c7ff1016304a7a8cf51169906ee56b8b1d03762aba7b8cad7163a07145384d358b4234d42b987029edf15cc34b4f6d89fa0c94609811f1e7d3dae1918c4e84af095c1734f6998c62d340dc8c149ecf1c7c7594f6580ae04da67ec1cd041216a405585cb19fa3a227b1c19902a21c0a7b0c20f041215f47afc059033933f667e8e089e0b0cd47824f5d8d022eb27adc43719053d6627d8d949eaf0ccc6864f558d0e04b414d4edf89d23b7a7a9c3e50dd5065e0a88d4f032e018c2434f519686069c5bd4f4984623ccc14486e31e911a3e6858e3501de1a3a7a7c2ab11553d361788d1e921b0adc4864f4b8c8a31327a4c23105120cb437282989e8f08141384f458af21a7a782c5e10bbe3c126f3cd910baa379a7a1ced510293d0669f84869e7f33f40ad4bd39d522f4c0ad4f3d898e13541fc4f2d86323cb26b0ce091ac23a2279dc3e718fd3ce62628d509e6f0b5c1354f358dca073c1734f33860a05e4324826c9e63172c3024f2f85ae0b341374f2d8ffe2024795cea31da93c0e0538f02845708ac3b54f29828608cc6864f2785fa3c9c68540c78b36192436a40c5818e0312051c10101453c9e6958e349e4b103c3024f2388b6187c68f4f21869a044a78fc063033503ee07d8101002d3c7648682ad11553c6e2728ee49e330d2c0894f178c3e36e61838db89e2b0d347744f1385ba0b4413640c5818a005a788c2350c393c3e136826f1e1b00e40c1499b8b7a266a785c2350c72360270fc67f1c3d3c2611980169e0f19243684f059a1a08d429b4ec789ca0d2c76384569e0713b40aa468f8c3e09ca345c68f0d153c06774800b00620de41e741d587aa0f5c0ea4eff81720b9a77ec03507f53bee02f819c9df316743044ef7846a0b9a77ac3510ca6155a779c52f0a561a6a0f8c1f104e53bc61738eef839e14da128c30504a13bb60bc81ec9dd7005409b4ee987a20f2402d83789dcf01640cb4ee586960fc2771cbad1d1e3642128c1eb04a20b9a770c50b066e1c2276fc10502a93b7618284ed014e055412f81ec9db7178429b468b8d1614da76cc1cf0f5d3b062598ec09daf0c4c68d4ed58e420cea769c4fd02b93b4618b815c9d9f0c2c05381ee9d9b177c3d74ecb865e0b9a764c11f09fa056a763c4d507e13b162dd86ea9d8708140c1802f07a13b061a5845c853314dc75d8193053107c616e81f09d7f095c0f84ebd8c461f0a75dc67b0d0a14da75cc30502f23ade0e681ea9d6b175c2ed85368f330df43cc4d7f8dba35fa3bcc2f10ef139fe3258e7e9b2b0c8c6ca4e9f89d23a7a68bc4f51a2d38a62ad8e289cf7153473d4c3789fe30da3dac0230f690d1e01383469b0f12746c34e6f85f239ba754c4ff1d51304e18f8c12987b0c2461e4eb385fa05326edc3991bb51df601d877c8a4b15442924205807a0812626c4ef18991cbe1e0872e86ef019c1bb4187807a061a758c4010a2d3abe19d8d191cdd39fe11881051cfd3ab627f87ff19fe202c0ae8eab83fa3822754c3250df5310e17e87451a06342c6218e34982713ec6094ea78a060cc43824ea589c2104c28e4ea389fe33fc405815b04fe1bea750c4f70a293a7e082864b08b53a76182813f013a0a2426581549d3713d428a4e998bba364253eca7f14fa13723a8c75102b51ce603b80210e7136de27c86dd0a2e35fc3db85cb19fe36dc055815c9d2f145474acd7d0df5345e2478d16987b1914377407d8416083c03e8c3c9d270bc46144e3d866a177438146778cfa19da6f3c3370a16364438285d90ced054e19b8e3c822300cc0a98de70221149601d85249c5314ec71441f3878207ca748c4170b4535ae2b986c10b492efe02b8d6a966f01642c0836c966b2cd40e181ab177d2cd659a81ad166d354e00583748edf15dc3b749bb9aa61baa4b2c20113762592700c6c31c013a3e2bc85e48ce30dec3384e8d81ae0fe2745c37b00d93a2627f815c9d0f1f241a24e8585fa1baa680cd0106751c2e033870a9d07368c2424cf9870e33e2740c1e318811f8e2fb84048e7b011406e806d0e461cf43f14e7f857609ba703c5710bc537560268e068acb15946ea4e7d82ee07a273dc3bd0d9a16925d5c3e7175539e63ed8787068939de27c8e489ceb15dc0cd4e7388e60a6a738c31706751bc627383090de139be045814c8ef3346c375428586260a1419d87698ed21de2736c6e50b5a1372735c1070c961172734c1250256005a733c40f09d61094252834b1ca6115c678863a9ccb) (ReplayFast.packedGroup 6 0x39fa11dc23b085d0b4e17082d303dd1cf600e873c9b6f0c946db50ab916a126445d4c5f85de317a633c1b70342319a756c3151d59314627b8c510a2942a646c84931211429e5ae839316e5384e24e8e12a14b0bec68f50a385f20532850cf2d0f413e56008800b0151317e7ca814c968f2d1c62f81ab169d2d1e0df8b4692fb13dc27c84f512f9427e2268fa0a13b15441b14d2b9a561e8284dc7451d66020418281ef05ba310a67dcc431d660b7467d4d9b862e366a292c5251e2535666ac8516a133160c29b50979236127446c509589320ffc46e50939aba120283ec64920f907c60f8835ca0fb05e42ab507ba0f62d7483e8b72a0df41bc22f509189aa132422d508f85f2342a74ace950a2d314662887b6a11b13dc6dd508b85ae0b3413640e781ce042a844c4b3079d421e1e6834d0a6d421618c8d7ea107003c11980ff1f993b7e1838ede826710a40995065846a4192840c39b19453b2e0a08eca9d5f0be4757507f85de053283dd07b19560e0c65f507d87022d9a83dc38f0736327283ccaab022541de01b83f6991b04542434b5396a606fc0e08b7296a72d4c0e18c8ca0eb152c2a7826ca0e715341b0492f85de0bb449750719176123c45e4f8d91fa123c48341f1807a07c27bfc3051f193a5e1848e630de92d5627b8e96968b3dfc5aa81ad03822d125aacf7f169206a45aa506b84be41aa837cd6504e141b604d8016a0d735948334133846604ca834c2dd05a23f72833c26108bd415612f9054a0cb18fc6d95063840a11641348456889318fc78744438892110a830c27104de0c140c14ef1860a3bc279dc2cd0e11322679d8c88a0bf1d14737505d9972332c1c78b6ca0b700b4139493185de0bb417889309ab335640ad4e4789f2391c0ad5059a0b2125424d88f683e30c1401b803b03e14166482848f11f5415e16e82d104e5017602e805f1ee941566b2826108b9414e78482e6a0a3213424d8846a09f3a4c1788d1aa09b13e418b904b8a2e35640ae504990d212544314e4989f20c5c7244eeb9b0e241424988d48ef317143bc4d4980223baa522c80b19fe07341968d488f073fdc3c18d308c6f18dc5224f9f89ce3e7a149c14105260582821c063090536fe1028dbf0225349e273863b0de9290e3a28eb3010207b2127c62b049d277669386ea8caf154c32b49cf939e290c4ee49cf8c52273a149c2e70526410a11ec185002614bc11e50478a9e34d2822c5070e0d1a7634e87048c8319043774e338a0e38ca821c0e90c3608f2143c11f050d3c0e1858f02a0830c044d546ff863e1bfa5eac5091bb126a61969002830f05cc4d44181830236fc0c38bd51fc1273e31389cea07f06043775027860626aa80cc3031b05292601c81e8944f0bc43754a2587c2281a30cc57f0c311f4e29987d293570c9c813499b815640622dfc99b144e26ac2df8a48933728942dd899a944b28944d4503d861a1bca81dc30d05cd3fe67fc8d0a849f0bd41278ff6a04b19fc812503989ca13741f5845e948718ac5214c098636302281bc9eb0ddd40061948301200140d6116824c9e870c647a1442f885e1872142c22d050940ce40a86fc850b0a94142503199fe202c6a4502f85d6408a37fc4fb0dfd40b63218d20a023342c71a80ef202140ae3a28ff6a0533fdc6958da8902b0bf440788151dab291c76a5027857a0cf2127c0f7049d40962538dd8a0470c64810c2b30675407e3ba880b189d40760f0876aa03713ac80b5019822a19842e5851ea02f190437650158aea14da809c2cf05353e7e32186ec865f0cbc7cf50118c3e3eaa401c3270d02200a523c2fd148d0a1e18f866f050e304a38bc0f101ea1c5a807c19104110a461488208846f08dc173500d83d6402e01a90098a9e0612803c239200b18dc6d9500399fe202c5e982dd1a9140060e68d29101e1d3c6a44fff8a9e07b27fec5f10dd5191e32386371db53fee2bb8efa9ff3092471a4ff785ea03dc6854ec98eee3586189833a9a531d146944d49864a3582698c31d1d9134a66948eb2986330c46a44a4d8e8a342a3a3c03d040d092e3a387670495291e3a28d031a16091e1238e34849f34c41274a458c8e14da4f5c1ef03d6148601a8520806700d4019826a93cb29144f289ea948b2914526866b148d2916334866f14893ebe7d787749db7177c76d4ff58252054a7f9c00b02153fc618486f49fdf364c7e64fed8612398c7f5c26f007209b27f4c69919313f9e7be87429d470c7c75187429fcb13fc192815a9d130c947444fe386ae041c6aa4fe189ca0fe426a845e9fbf00c40894fdd9f9a00bc1354f1d9e3a22fa7a7cf4f117d3f6e2678160944b1714512436f86de0f3a04ac1d1012a34927ecc5cb015608327ebc4a5084a3f561a58d549b7b04a46de410182023f4e0be82709e873d0c37e4fd18a0e1c227e7c3071dbe04147dc4fcd84d63edc0c14fcb9a5a060a37fc66f0dfd3f2611886490c720a6233ac6e50ce93e8e1948fa29f8f10942528fc589ca0d2c22b4f7d90163df436e831d027a33fc4058e89050202ac3b581c7041d3f0e0948123002d3f067de806304110a0618f84ff1d520a040ad4ef78dc63bda7dfc033006a09c27dec20f04123eee2be819c9b830c246e04d6989ca35a2051c4ed060e028a216c42d09b93d561978f549f733edc5ca826a97a713fc1928cff1016)) (q (ReplayFast.packedGroup 6 0x15cc748400182121b0c2b986c1191e05d4000837b0b46000c1af805f16ae07cc6438385082e322a02fc38d190e1f740c34003991e002c0188b57073e0e346458d39190d00060ba86c300022d5c0018bfb00ae0f0470740038d8605d40008b5703e6321c08486c1191e0f0439783db006215cc23485a30bda01cc02c8c6304f61e3c3b68417080a322a000c6c10d86323c1228bfb067e321c234804500be2f0c1b3878f0f221e5439a87410e5201b40008003016a04840d581f504ee0544631405f8d8605d456a8ad70ae606ac631805f06da0d0e0da8c22867f1b0c0ba86bf048a2fec1d4833f0e1a0f6c02281090686322c1d283af173e324c5e1801b00ee01b4392872d078b079404643438ae61afc361810902ea0ea419f870d07fa0d0c1b08ad515ae0f141f5847d088d0f160ba810907521afc361833f06c21c3427283c488fb11f41b843c5821215cc1fb8c3507aa0d2633c853686870cfc1b084e51f560dc219fcc97007600f41388be91846092444642458d8635740c3c1ab18c505d63618c830d82323c35f8c97030e2d5c6ed87890e52007c0ba81ab18c601b40228d5d17f5061e0ba86c30d7e325c64185450d82323c4cc8573030e322c0698b9f07c60d043c087851b321db4122833f190e016c6e6433f804a0f8c3f18c9504f6318c6ae8059033602cc5fd81f5178601441a1427b8ada36ba122c463076e321c2348bfb1aba36c4631418782ea1b0c35f8c97190615140848573078a168c3008c93192a061c0dcc3e7004a39e43d9418781aa2e7a0bac6c319061b04647857306f6061a088cca906fe32f2084c9c50a9a153c2cd86c30ae61b040ba8109037243141cc837f21a22d0c34381a31ed22dac033819c82131b0408485bf02e904260ba854d0a9e04240d98c328213042408882450b7a16ec0ba89c50a9a153c2cd85390d861afc2b986c107220dfc66d88010d0e3d7c85d8755182a385c02d80d5075e343c19f8b9b177a2fdc0278c59004a09ec100856706921d640c7480186fe14e41db899710023322122c9c50a9a153c3618573196e31541bf8059033a331434383b682eb252c4e241099392091408488c4805300a40ba433f9866316c21b8c4a848b271408881090a9a153c36186bf0d8230f47cf864120361bb42718227044626244c98995131e126419f8caf1902091461349c9844e04424e2c59b0212044411389ec934b123c74d41118b2e166c08888d28b7f153c2df41118b2e042408888c1055622b436081110d0e06cc4cb411192961afc361854d0d82166c2cb8109191e27bc0888a1313333d6c64b494b8d86166c2a686c113490446360854d138a39ac35f86c30a9e09c4082859b0b2e04240888a25191e15cc64182f104e203bc4e4894b1332358468c8f7a933326644f08687142927261bf8399190e39645ab49999332245c34088ac9333118c29786f70d3e08c4799826d1856321c110837f133127162cb88970b36165c46985970212230436086c30b36153415889a5991e15cc0c38c82932f15342a78c4b186642e41cc83b71685061e1bf839916ae38946434111982230f47cf86410dde406c37684e3022228044f889c5132e27bc4ff833f02e612646134111830e252c4e48a131332281c15880f702e6022c5e881111719061e0c382b113b2274463b90bc830f306c4d28c2d030e12644e849a59842305c21b82211349306e6408c1b18ee05cc4d2833f133931de4e8833f1395061e0c389d8985b05cc0c38499134930ae16682cf1c2e0ddc14b4a258b2e2452084c6bf0d86153c2cb8109185642dc512822310d5289685b89148213165c2a7859b0d861b046168109086605b486590c28b7f06cc625410998ee30b42a685970a9e166c36186bf0d82042447c8c2b216e3a34512816d0b7d3a3686684e51d1a3e82512c45d01de433486290d3037243541fe8fa1072228920dcc1b916c5435628b87b90e8a3dec0b4882ea1a713e40b2884aa1a343445a181a316ad43467b48b6306ee0dfc5b54109985a15342cb854f0b361b0c35f86c111f211740168073002600b40b4908b0211433626a84c908ad422e17f908b0679432e47c890b0932234a616c54d0a9e1b0c8668c2d21962e0406c8c7b81a6044a3aac0290346434463d8755086e431e3c38348985b1b0486686bf0b36153c2a68c2d218d43460ba81a3048a31ea85dd0b918ca068c6434e9589ee3a52616c5bd217e42ec42d8865092612644318c2d10c1433e2728456900300a421b8245100106e661981b9190543362a786c318ee16f42dd8c2b10b9336e6208ca919b643340148437100320041a450cd9882336c1228c8a98ef153c36190cc98ab324c62a81a318ed433664981b318a9432e62a81b9192543261bb86871a7d431e2a786c30d82430a862cc8f189606e45bb50c3989643060d98c8e9fe7004c7f950bb882a42ea615c301185542fe05081eca17b126465845139a7a144a85dc4e11bba1472616c4e5185942e661f837f186542de18186ee9a0b137c2518d04a16b144469d8e34855f162c15786bc8d4f0bc47508b550f721f0468187211e9a1a9c19d47f58fea3d32859c3030de542c619a8702a15f15d41b84c4f864a313a810c2eb204142b627a84950a293b3617a8d0a9ceb017c73a4e7f86462d5267cc04d19f119061868640885f074c76642e1860e) (ReplayFast.packedGroup 6 0x16d453443f983822b2a1f8ca9515c2013429f861287db06c456243bb80721f821dcc6a10d462c3414bc6e30dbe2e3c7cb865480ab015414b857703562b1214bc54f03531b94371853680ab0364538404186f601540208d65052d015e2b88a7480830154020837b00ae2aac39740d589b2132c1f8405780aa010439780d500ae00e42a7818300aa010417182d5101a06a41f681ee83530fe452d8aeb073e2bb206ac0570a9e0dec0d485a70b4a15c406a83b90776181a1fcc3f914be0e1453143f987120e3457d43b980aa0a5e020872e81ab136426580d5040a0fe20d4c05700aa010426584d703521d1c71f872483530b5426582df09ae192c22d86cd04dd035617182d503dd015e02b8055008216fc5338aef071a0e243aa83b915fd015e020805500ae035452d838b0702298c1dc8a5881ab010402a805707360e3c1d18ad907722bb202bcda114be0e3c575405580820b8c16a802f00aa40240bf874700ae2bbc35380d503dd015e02a8747005e4024020805701aa1d7202bc6a70fb1015622780550082036402b805906f60b8c16d82df041226cc24f86a703522a3455a8aa515de07dc2a78d6b05422bd414189b08353113c02080d913661a9c24f805700b201541bd86e50dc6134c26584d70fb22ee42a785371296265c14b906b03510a5e2958d6b0b22365a0d4c52b0d4e127c16d82e30412134c0b0837b05be135c14b87b306fa2b7c5518d6b0ae2122c0d449b386f626661028d65132f0b8c16a8c3a92970b6c17182090dc2179c4a58ab715122afc2fb81fd137d252e37085e712962a3c54b89658bee07e44df494b83ee21e21dcc3b9040906a64a58a8903522a2a4a5c94b15622b0c55f846f04fe07f44d9494b92ca06a456847d995be0df457f444f86f6113a3d9cac903522ada24fc49f0f662bb41be8afa8f670e441bf8aea893f2b6456d838515b901061bd8041132e127a3aec2e305aa07bc0bf40418082263c0e18adf0eb3263c2aa880113251aae35086ab0d462b1c3ec8ae48b9316ac2f785c8893f010452c8555100229544c781ad14cd010637282e309b21b8c17284d305b6132c16f894b0736010440086190a6e15ec24f806500c2016c52982a10426294452a8a6f14d60a0c10089b0893f252c1cd804110020dec2278275835a2952020c94b072e0e6c1bd85530a5614fc16d82df04ea127c020806500ce016c5298a5514c629a45368a510ac21ecc53585ab04021d7453787e7052e1d623aec60f050614a43ae818e9297263c4a58a6706f6265e02d844e931f153c3c4494b87320e541bd8aff160e252c6b1898f1a7e264e0d58aba931f1f9c16d82df1313357c150494b86f6358c56682db05be252c0d78aba8eb31b8c370857f0eb1252e69f8e7306ed171646b88c90b8a216a400c6e50dc642622e3c7d51d7a171a2dac5b50f851f9e37186e10d8a1f9a3ecc6e30dbe1f623f3c57f08e61a523f1cae50d5e2b723eec53f0736369a1dcc2e305aa0ee232bc6e30dbe098436586568fb3098432b47b38dca0b8c16d86e10af62e5c10485ea87730ee40f7479591420ab445a47898dca1b8c80a47858dca136417284d309962b9c30c8ad88eb311cc34f4755960e0e3c531472f95ee2ba41c18a708e4b1c945318aed07062b72392c72514b20e3456c472586fe0e6452d470d88ea2eea35ac6a90d6a2b4a353c6a7070e0e4c56c46a795d60e0456d4679819e2a2a319c6e50dc6155429b460d8a8210dc1f083408b7f2bbc56f838314cd166e1f085431d0e102a2b6c3030de9159e15f8f868a8b10042dd89ba8a4310dc2a2863288fb13946c4845e85230b74148440586321a9a1fac5cd1afd0ebe17d85bd13750ea63708f04874b13e482543678b4e27142b985a2867f1d146818773029638d20f9c2ad1ac102d61308520804b00941b38b6a80070dec08486bf0ae61b042d18003001602d401d803103e643240cd819d03463aec30081d30f5e16c48488d7683e7000400180b500621b0c01e81748347068c0f98cc10712333a0f9c38d073e32f20d1cb7716e20e145b541759ed206bc0d18b428223044465e8ca10722330205ac00302ea0dec01786c1001600040f981b3016907ce2b9837482eb15cc1bd800300161b04012833f06ea0d9a001c1090ae60dec360800303e61a8435f800102ea1b0c19f836721922d1c1cc836d835631c21b3cca10732330219fc00116d6357c122c1a9169907ce08486a10d8215cc35f8001000605d40f981bf000107ce5b587dd169a06a40004187882e181a0bac37b0b4617b4012836106be10cc1ed8175070a0e345c28b71077618045998b81170607942a085ab0b921f643f381b3168640240c1823f060a18cc0f7860d1ddd05d65bb8389082e333a012c02516ee0e0c658402586fe0e345b140038d82000c01280d902230444658837d199d04461b28385022102d685c8c4a80bf027c089402581a6000c084857306f6168c35f86c100be32846608cc9174215141c88437004a04443008cc5198e1ecc1f390c70fb5017e2b9837b1c49000e084857306f6168c1b0835f0006034c05a841709ca04242b983f70c0e07b41ea805e816b00045dc81b303e630fa001c6c10002000c5888b13035206cc63883f51895017e33b9009081217aa001c37b070a000c5808b03000206cc6208b37035231aa001c10906be)))) (q (q (ReplayFast.packedGroup 6 0x2af46778d9900a6377a06ac0cb00ce015406a83c1162903564cc8054819729c402a80cb0c6615dc24f40cb8196019c2ff85f7163e015407686328197010402a86330b6a035406540ed8ae22c5206ac06703562af2065c2e305b629545338571041629ac0fc89b70b2626fa033c06714e2015410282e305aa034c0f740b5887628b2035c0cb0409019e03380b507fa0154319806b131e15ec302406b80aa081417182d503de18cc0358593019501ae02a820505c60b540f7806b07fa0f3c065c0a11ac902d6033806b07fa015431981c30eb217f406583cf0169032e2b985770356134c26b8481156a2ae43098a30816b01542aa84d90996135c6b28aab07ee3dc405a83bb1c2902ce1dd845a80cf01540598067040a0b8c16a81ef019a1f72033c05500ce0ef41fe860a8167015403383a7077a01ac3198559040a010417182d503de070c0d58abb0b023dc405a8aef16322c5c58d80470a8216ac307878d06d1019e02a84d907fa359410284cb01420fda02ac365016634fc13b80670b06263c02a806b075a0ff402082db05be032c6af837907a211d423984a5154e0a6c39e8a9d0072097c39b875c8197070c02a40b380aa0d944c781c31325015602a80b3131e2bda059c0cb00aa2bbc0768055075a2b6457883fd01aa02cc57986050fc102ce1d683fd0166182c3ee40ed835a2ad2065c0cb01da29a4397829715c2066c58486e30dca2c7c2bd85370aa62c8421b8275037214fc1d683fd01aa1b841f1811b1a821f3471786e30dca15ec29b85531642016c020858f0ac20d0455e429795c201042ad83ad0bea14fc0cd82750b1e1f346a0811b0e5d09d6350829716121abc59041b98996135c7cb8b8f08ad066e02d802f033503b658a80cb8082032c07681b915be033c54980d317562a020dcc05b005e06e4571819b0b921b8c372857b0a6e154c3f18add15ca0eb42fc853b00b6010469f827704ea386c6d18aa315ce1574307846b0fa109d60e08ac6837300bc0dc82751002154c02083b1164e02cc54c8bab01a62a121d8c2751002154c26b84cb08ae0eb41f085f907fa03541d8860507da2c2a1d8c05b0082136426984cb09ae02cc1a0843715222eac0698a7c868320042a98d3f0b060de41a083f90d5e38ac511434189a6135c70d8e8284eb0eb41f085f907fa035402086e50dc6132c26b82750af614dc2a981ad15820d0455c8457086e182c51043419582016c26584d7076a378454d845f140909d60d68abe8373016c0cdc3b500e503b606583ad00821b943718a6714d6296429d85f90af60f8429b855314da03b40cd87bf0f9a1f2c6a087eb0c1a0d0453185c70a4e09d42bd8d3f00ce09dc1bc846308e619cc537419b94ce15842ae8a5514de019c6d18f7081db1a8c35786b114de298c3f38a5681970eb40658a5907c2299c2ad853b0be2172c1fe80d500820b8c16d86df05be135c1f881b90c0a26e45278a290c32082c01a8f7100c2386c6d1807d033603b45378a6d04be113c31789ca81970eb42f885cb07fa035402083b10a7618142d483e10372281c1da861901960ee453f85530abe2a1230cc5cb05c60b6c107870b137207f435345a98be2172c17182db0b52032c107870b0b9306b455945a985c60b540f78a7b07ca07944ce455f8cae18321dcc02f0306075c29d83ad00aa01041dc878514f61aac1f28e290f9e17221dcc02f0306075c26984cb0dca136417286190ab614ec02d83ad00820f842e487db0faa1e1c3e6811b0f561efc54380270d520ee453983b51bc10ec61d685f115be0f8456f85cb075a0ff406a80410996135c3028a07076a2c1c1d885531632115c1f6c43714410ec602083ad07fa035450385cb05b620047618abb0b5207e44dc43ad86ca0eb44c78b1c875b2c0c1d6805515ee0ec453843ad86ca2c0c2af83ad07d9157e035855e83371b8c36f8553171e066a32bcd410d5e1f3471443b1805e016c1d88072875b134c26b85831a7e019c70d828d06ea0de41d684848abf161c7b843f183ea07e43858a5486cb015457b419b8cae1c9202ac7550dca1b8c0cd80550a9e15c429b405595d201541f08b1503362ba402a83e30fb2157c1f083650bda010434b81c1035a2b3c55e83f11c421c3c67786a316410d9658a87d90fb9015658e805501aa1ecc0cd836500820b8c16a86e10fba1f6404081ef0fca00bc7e547e58d2e0f342fc8a068fbb1b9417182db0dc2178c2f3857d04111f6605987d9035a070c0658a548fb306b453c4799809a1e62353ca93035a2a220cdcb2b00aa2ba406a87d90fca1f8458a85f5143a015406a8ae906ca1f643f280410fc22c542fa8a0d079a0f8c54186a70a560b8c16d87dd00b2066c065820e8d4f2ba41f18a830996135c0e08acf077602d422f86a7164210f451647e580aa035457486050fb31b94371854f0a6e15dc3ec87e10fbb0b8c16d820b0fb91f861f085f114391f764b28abc8fb315dc2a780410dca0b8c37182db0bda164c3ec83e1157a082c0fc89b68fb3287450185930a6d1ece02a860a8eab0154581472f81a62a0a353c3e1153d015602a86a716390a5e2a982968e4b09847cb865c8d4f03640e18a708d2f070c5344631835a0704558461388ce2b0a2dfc6e30dc2160414686968b6b0fb4538449f83862c72227c53f0c1e1a8c2c787cd1a821f943ee83410c62) (q (ReplayFast.packedGroup 6 0x132438384c509a2350c16885b089930b3416c8d43099216c237cc68b0e291b962ee87088dc723bc20088da8d2b0314107461b89223e4a2dfcd0102b515960e987ae8a93172c6bf45478a96351a299c68d0d1214da290c4f70e3636a224fc2ef093e1d4226bc7451a064042265c5070e01119e3a28d031ef6345468f443f81ee10fa22ccde31c360f2221ec28b1dcd10e62b9861b0a6d0dae70086c31de50d1e29882bb046214cc295829885bf081408942db840a3f8216ac6811d4d09f6030837284f73dec39c8eb28493323c673827d18e1061617f8564828b0dd429883d8808b007c1c1804481ab141c33f870080bb00bc0c2405b89ee1be2029c03106b901461528d60809f15dc7af402980822abc3e6802915ee013c58e805d154201445748549028a2c4c1bf83470f02366402d8ac500a609ec6ef846301aa0924598405b8f9a00a457b804f163a0514589805d15420104557805115d215241bf83470f02366416a8a710872135c26584591bc6016c7108aa90f0e284216ac2a300822abc0d28ded158a2cc400085be828b013c58e87cd0d9a014402e802900822abc26584d703422b142bb805b1ba2117c25d4051809e2c743e68041155e014473d857705a901460148af7009e2c743e6854d1cbe2cc42b4805d1542010455786e50dc62c4c233814500a21e4429b87410aee2b140d2805314e200c414f8aa9050637ba0a2cb1300522bdc0208aaf028a0b560d08ac484931b8c37085730d29035636186cd1662119c589405b89a6135c6f1848b09061b142df405184f60dac56280511bc62aa2027c041036e2aba014c041155e00a458e81a70f9d00a602e8aa1009e2cc43e68041155e0b5416d84cb0dbe1b8416f84d70aea374459682730492016c574845f087a275c4ea8789164a00a45898dcb0d9a274c3348989138500a630785470d4a14844e987e90b2e1c644e885bd0051016e37286e301a9013e02d8e1715521f3415187d1163a00042df8ac5009e1b84371857f0d2a118c3e582770fce2c4c02e8deb0b4a2a8457485391bed016e3e687d1163a1f9c589857f1c4e1b94371805b0a6e29c42a6839915d11f462bf87d11c4a29c23e8c041037a2aba3e7cd5f15891f3656b804103662aba3e5c6e30dc23dba0a2c6e50dc60e2c1bf8b1d15d215dc06ac54d0a6d01760208aaf036a068453880d5158900ce19681cd04620a24794814505a600cc00b805d201d1efe1958fd0840f0b74168826a807b00f41028409040d025e049906c811f025c04747b3a0e222fa033c3db07fe019c50647ab85de07ca3d1c7751ce11e4e7508d850ea11e3606183331aad1e1e2378b308f0b0aec5e9475d86662fd23acce4903fa31423aac5030e011d46177820a8e7b0cc43834725864e1c9239bc4f71b290fd619183f483d30cac69b409d813a07a2397c41b1df11ac67a886b10386314a1f1c3e318151c9615c87928e1f30740d981b70342318237cc71b0dd51ad61c383a116b11ac60da81a1036e2d22357c04103d11aae0db8c908d53030c197453b85fe14ea353cc53035a305234bc4f70df119e618f8d7e8cbb2d8c32e8b6a8ce72774704465d87022dea0aac09d02a9195e128833c83cb0be40f2814c8cab010417182d503d518ce1788ec487db0bfc1f645138a263fda121c243189518c618e8619823e1d422b0c30b0ac1184e1c78b5a8c1b05cc003455b866a156a2e4cd850675171e82f87b88b6b0cdc72045a985fe0afc7c2458f86620af434090131355159e15c8fa48acb3cdc19e4561813a348a21fcff70f4610fa2afc09f1dbd15762738e228ab71774107453f9a1239c229ec4ed013e055226cc31909b114ee15c8bb48a4f060c138448985fe1222288c4eb1b811366175901f2045127e68c8d0a891308c415c826e889f1674305443b861a1bba0acc0ab02b110de1918c5087f30c645aa43f18f72340c6d443ed857e0cf21f1cd7d0a210eee281851c8773197436c43b1836e068463643ad8d862eb21d5c50709b90e9e27c831d1ab10d961cd8f78868334ac737429785fe159a13ac4110225082e18c833a83730bf43a28d031ea63aca0cdc61f01de3c9a08dc4d51f4103b606c80d31d022e8a06ac0591bc10116022856481970bec2de86ea8167116462e845a80cf1004501404180821d5202ac94d142e286c50c84f72169010602a820505c60b540658041077e30ec6b2404181aa015431980b300821604318404180ce010402a874701aa161c0598d6f0c66134c26b83f90d6a18c42c18481120902de17e8d1b1d09019e5898463016e019a059c041019601542aa84cb09ae1c3c05940b7819601541d58e4a80cf019c578846719dd02d615d8d6e8083134c02a8555019612246cf84d70c6602d42c08481155603542c38b870dca1b8c6d58f250bfe28c40208af31652119c585404181aa01542aa80cb0912367c5c38633016a160437286e31b56134c26b84810bfe2aac2c38f25146207043708a39145a0f6c3a3804101da07d40c989e30cde2c3c24880b681db3b9c4df821b03fa27e415c8678816b015455580d50b0e2e1c0768f250bfe15540658d9f035a18c455c870f07762b0405a8a9a81db01542aa80cb1b3e019c58480550aaa032c2448d9f0c6615e406a858700ce156402086e30dbe03b438786d70ca903b6590853d0d5e17fc2c787cb15e2) (ReplayFast.packedGroup 6 0xc408845ef8f721f043908a0c8aaf33442f78cd6885b050c216417b82f6155a564c3cf079615341b14a599efe3cd21d4c3a900f9276e52c89db113d29664ed88af0566222251cc3190f6e3cac3e041cb8576296203cc1ff00f2072a250c4c70941276e51c89da958f0b7475f4ac584620a82561cc7114ab06b467042578082095a309ce4506ca184c64d40c5866603120a2c14509b9197652a865c958339b476c4abf86aa433a028c2eb00a10666478849b11d105460cc81510f7d2af62ee8e1e8c5f18a431788fa9433286460a410f8026002c0874abb981622a255cd05912012ade75a8606940f281c3054717920a0acc44945298e2e14a2529c0e904111d061868a53087513262ee84c91c76131480b81208c83190433b41218cee42c2004c1210e82002255acfaf0f5528361788a471ce11a562a0869492cb1ee43e08a4712c9053617a814c86cf1b4c50683670db12ace1a781128d2b1a546f8497789f225da558c5171a761e824f3c74519f5072e0e587628faf0c6418989e68d2b1f5c3b145898b121aea052c33302820c140e68eb908123bdc32a80a51d6a3ca434a4aaf89c2103425a83ba95530f242bf8ee894830d2c2598a40954f233c552c49911ed12262448f7a95470d2c25e90909543292c7754a9f85ee151254ec4b3149529265248d1e953736dc4314a998462310a157cbd9055d2a5e2778e228ae715cc30447558cfa1d52074c0e915252a566148d3b0fc92a4e0318136952340ac3dc4a8f9d6a083a527ca4f0be717cc8424a8d815a148e3a28d030a4516ee3ba87b70ffe0cec2dd85148a470bf47bd814d1d8a0374010852285030c9436e813d19fe202c140876a95170bc46078cf503e52a2632a8288950f1d0c3ff81e51d09171e2e38eb08e7f0c9462f8ea320fd1c7e31480491a3a3c9c40380dd01ea1c7c0908eb31c9a1cfa542c74f101e3aa47f28661022a1c92541c4e5012e0d5c7284a758afe29d2252c53309492a063a187b70ffe3acc7a9851694ff0c3481e835b0aa21bba53ec3031a4d29ee2cc860a94f3139c31d86ec94eb0de46bd806102a51a0e31b86d10b2e401c29b43498d060d22539c2b91f45093e11682a9049d122e2ea84c8890b3b84212850b02a6122c24246a58d4a347a0aac30b02a929c62848e6902c129be1a58411219a0fca536c30f0de512962838425066e39a4770816117aa122e24584a5172d29ae2ec80d494cf2eb423b847f198102ee05f80bb002d203640686e8891303bc2444a638ca2348252fc6070c6a3ad252dc46b1d5118ae1b883730a56002c1af443f8c5610fa52cc2311ea9292e1a58a4914951f7618c82f1093e1f743f54a498c3e3b1a39cccf10a6d1ace1788e708b771acc7a643b18b763a120a7c14f1492043a135c3b10e710316062816083cf3b7c08283071f9e079c1354a5784622e541394a5594aa32d41c18cc294ab0e6c1c78ca0936f33fc40589b694a707344f54a51819a07ba527c2fd1375292e2728f271c6a03bc4038f671ca129062ce840f07a128e615682a91115276e44c82a51185273e4e789db148218bc52546ad86320bc4202833b0d5a1acc60f908c9463281414f4a2998e20a0c6004a2583a201fa511c2ab11692886061820c911b223441180f71199187630e8db3098e13541fb8b86943b227c42b821710e1286e3c384d51fa928660da8b4c834f06ac5a141a59682069c63981a516f1069e0de81a71695285e66181a718c905d60ba8c63184606945ab4a158a0212ac752441989be1062509cc1f189d284619989be89d318dc2744039840a00e422e44e989d2040c7d547b59a7e424a380c19902a21c023adc37d0f690a6e02480770eb508e633d82390535283636980030db1281e2a586ec883312bc20c4a05801e002c09b4a03805e2fca4ffc14301220b4a4fcc31909ee40ca4f8c61f1fc127be0f68747022508de19681cd0412064436f830d13da02440a1823693db0c3469149e3856617224f0c41700bd275e15d89d68f0f13943c3461b863a186a3f0c1411ead0d961c9836485230b5c14841bb808206ea38ac4df0fc11b9627387148a9f0cd4372405d8a9e01724eec2fd20210a66196829893b30bd47fc49d7865a3f22142c2eb0509275615d8f4890070af440149d38a0e35e42b285329397141c4e549d1847218724e5c5330e09029e69080a71e062e3c0f649c9987235f462749c5865639024e1c1cd1d9d17262e485148f971f2c5e681f718f126fe36f903a93731f2c6bf409d861602724dbceab1d110a1e1168286936706840db8c7493630c3475b499d81ee0acc24f4999891e391a4cbc4931d35264e405908c8fbb187c3ee498f9c3a14724c4c2730d9609aa0efc13b0eea1ddc3b5874503be428a4b2c7210ea125362818ea492970a943fac2f11dae347a248c62709221fd229fc2f1056614fc374480d9a7642b2400c4951c8d1fae7d3833a8c37047c30d47e99d123f6470447e789d61bb23f2c49b0a291f8e1fe80da8fc31404251851c8fbb03bc68247db8d8a2eb23ecce4f07ed104e209860a8fab3ebc3a847d189f20bec2a247cf85f616f420189ba8f9707f40fc8bc08f23172c3034787881e3b923c0c0c304111ce65d48c0c8e37290c764471989be12c428e441988321472271c4e31d4a104c6a847158c863eaa383c507204916c62818e3a8993))) (q (q (ReplayFast.packedGroup 6 0xce4231853b02d2120c43a8935027a13e473788851d0a3dec7598e350db60f7c070875e8907059429d85190f72340c2418d8d124f23d45da8518911b059428948758a321ee4681816512711f4e4c189850dd225b21f1c16512de0f8c4bc4761864a2d32380c5190ddf1edc308c80b12d1144e426849d1081120e4b5897b0dd225e221aca3d139a1ba451f442382ca2112114c7a114761ba44c540e1845210d430880e108461d82033cb2b0a1a059443a8067091a08440fe86ef0622065c21285070f4e04543e9848280cf144c595850710ea1c04286805d02d2019c20f8b83019e0a7243acd8d04b11f4e5cb841f1705144e595805d02d2059428985190f6e019c4db88f48a2714643dc8d0315d6249c4c283b113010c46188849d10820e9c4504311909a0e9c45741fb8ca6041c7e9418590320ec4435414390ce1e8448a40678a321ee46818b4080bb2cac181831103f64064289848d00ce0ffc4d58197187a05a4446810d17ba06840d681ab17b62fb402e8b3c80cf06141888b2b03f64064289893d15da0c8c6bf85cb1d2a198424680671c46180c26384c502861282289cb2b00ce0c440c2851307fa0ffc46c816512c6271a289c1fb1656019c188818502d2144c47a81690a321ee43a2832318a2172c4a4843b0c061b1c3e94513910e406427b8c3d10ea21ec437851310352586599851884b70ffc46541fb862207ec595855d042107f643a849d110507ee5958311030a07ec1ff887511b2059427b85150f6e26dc4ba41fb84b62cac18881850a1a07ec2ae84be83f7333c0688bc903f607f462888f484b72cac0b48b2b0622061444381650aba14643dc87450f6e202c28684bf199e034406b80d917922e9403b825b06da357c6608bb3166229fc012493d91b2126447f48d58a1a432a377cb2910ea12744b045af927a39bc4c640678622061403382588a930c8c2a486ee862316bc5d18b2b02d22cac18188d5165606142d783fd0dc623d418884f7033214543dc874516620c8c4e3c79118a125264138e6f10bd1f4e0fe81f9179239d4638431186061574711843b03321334303860b0b961f4c2c9859918a217ac32d831114b116be0c285af16320962377c6ef19b116be0c28b2b04b216bc181819911ab139c6a145af9656106c0b281850a3216bc3db46ef83f207f43048c6b1cea2f1a2d7c80b11ea1e4412dcc511c120c8c41c4259965221e2108ce1311aa126c4664185830a2cac71184ef0a0e0cac38287a70af215746c689c504220ffc0338a0f141225244ef86ef049e271a108cb2b1b1a0cac71184c7138a141c2ae850d030a12fc0cf87a70a1a12fc0cc8ccf18e2107c3008a54830b2cac108850706561c143448e23099a1e9c2ae89c506061b7c20d81848423141c3d3821104ab29ec57a42118a0e0cac38286891c4613343d3855d138a0c0c36f8185842214b42d790b70cb60b9c12c825b04aa0612565cacb112129be0b28b2a84cb1394537425784ca095a563c305158d079e16e81e695cf0bac5734741987a1d022a3c6bf0a8d0d1e19683468e370bbc38d41df85f2077a26bc2fd09ad1fae17787ea8b7f0c5c2df4033860a00ca5dec31311592ed64db87b68ddf122c3774bab85e21722377c3091cc61bba5d4c4f71e621bf25d1cb190dc5132e26580d4974320d4737886c899729ac2ea84ca9737087c4774b95842e20da5c6c50d17192e3e18282c513cd2e36608816e970b22dc4628ab110b12e0e5e381f718d52d3644188710cd23a525a4c21710cd2d1e43b8b43843622e251dc9a114760d044a94b419036221459bc3b111012cce3dc87451663214c737881a965b085c4364b2b9172086c43c4b2991de0fd447a4b27843e245a592c8791643085c42f4b1f843e244a58ec21f105d2c6e1848f809633106c22743e389ee0f8a58bc8691816215a26dc42b0c9214da242c4db1f4108f611e8fbc825b04b4348848496230bf454a4b0f98e206846254245848a318c0d58b56848b06fc1224b0d8a0e36343804b0b877e044a584c2610ddd2c1e6338c409607173421b4aff8c6e1b5232ac1c3035631d2128c65504a12bee0e181b518a52bde5b881c319a12bd62ea8aee95e7175429b4af18bf6335a32bc6550602195a2f3c3010bce1b84195833d04220b0c0e7825095df0cac4e54969914a23c460588f48423179c747821092cf350c37784e71cb90eae37083aa92c3246c44183f5122524de2628ddc8a4b2e1c2924935926a24da49cc96912c21ba44b3493592721ba449a419f8a0e067c6a790428f8f40340f741438f8e1202072c14301c91b0e361860a87731fec1dc452190f621bc443852111090db61b68b7695db21ec24c887495d720e41fa884a853b31ac0d58b70825f0644097829c95d313dc4284ae785ee0bd44a345138932144a1cbc3a3072e2d6a265c63709950cfe17e833e95cb10041fa433f901e0cfc4094ae3879200c41e74adf8a0e38ea56ec2f1147107c60f8907c95b719242cb86d895b305e42cc8ef495af073c7cc4551856e17220f8c35b0aa207c256ac653157d2b4e212848100ca37623f2c5910c09132e253867f0d9e167426544c189821f92568c4eb1d2d2b3e4a7849b12a52b360778fd69597229412788e883373f1c0cd8fd68e0f141c70144cb894e1094283867f0e0e132c6898480942307345084a0d8346) (ReplayFast.packedGroup 6 0x30f444844cd90be0894477424f839a3ef20c2c225177905e6112883682b3088441b407d908a0564266807d0dc601740bc81850a92093c2778521209a02ac2c685df0bc23a5a2c6c4ef066a141c6bc820f0d1a074c74b454980fa1b8c27c85170f821c8402e8e430a420c5c2a4822510d2408442a45499226408444b452191820c061118858849f13e428b87b90e8a06e412785c7044e2162127c819044a20820c2c4f90a2e1ee46818b8502860894319886a82f301740ac84cd0a9201f64e2805d0dc60cd428384f900fa145c0bc87b90f7636343d38a970aba07a43a2871d0e0a177c25082a3037219845778b1b030a171c4148c471039061640c885710aa093c43041798a2e1ee4681818480fb017403e805d0dc605a40e683011c66177c577817919ed0c0627c85170f721d1418085211066226c0a680811a651486694882f153e2072266c05d15be0562250c8691cde20c20acc1590999120e42f822511710c464338221118106e64338e6f105d05660ac84f90622245c75887b90e8a06e402e84f90622245c75887b91a061d140b48835076224740e683010652348c040814d113a3e2c7d143118dc6179c3db880b1d52198402e83292062073416882dd0f72340c3a2850d0a42180480c831102d20fb419e8483094212b43668e6f083e208c417858d19a118061949031039a202c67f8e891fca05a40fa86011cde1846111882e8c033aa43308115162e20643928855029a3b3407a80f1053514861949031039a13e40c2c14302d214840c245e789f21b8c28b415982b2133647a8b8d11e6179c42f87a105f61ffc45c84cd1e5a22922f3c05d0a9315843fb44cd80ba0c944d482a3117223cc3bc885e83fb1bc4448415980ba056414b816903fa1d047cf8303204e40fc08684cd106a227443688ff02e603dc5ed44cd865205a414b84a11292209c452874305f23df2250c81910aa218442b82f51fce3fda0fec8f500ba05a425080e1065213e4435881905fa09647be81fd10ad056626688f506063e1c1d2832902d213e44a487430e8a33fc40590310f7225a416e81d30a2a05640cc44cd91ea13340b480e08a43145c55887b920be20ca266c4a108c621ac43484cd02d22062266c32909f20bf412c8f7d19fe215c7f28e8913521c7c15c8854894305a4413900111e5120e4058cff1fca1fa408a8f4088bb0cb46d64159865229f422e85db0d260a84106811502b111763788a7d03260b0a227c41b07ff176c7c84195832a0832187c13f061e0cb4118867509de064c74b43e38f223d0a1efc2ed135d027674e825701390ea615d850e80670aec019407d8dbe07341869037061a0cd40e68f2907521334169809919ee1bd403e81790c7a3b6a1d4c335039a102467b809902f20ea21d2c3031f0e0ca40e6843b1f1627aa1a8c237019a27b2188c2bd17a5096617e8a8084ab0d4422e41b990da39bc0b48834833f0bec54a405d80ba236a033c1691241017643c805d0dc6019a02ecb2b00ba019c0cf806707fe2c64465419f91e605a40cf825502ca05a41ff81b9033223d446585070f4e363457a8ad90fa506e642284f90a2a1ee40dc882684ab05a40b288f1108a209c19184f70dee118c0dc880f0e9e1bec6058fe51d1225a433081150e3e1c944484229843224520cfc85f01c3209c1a088f280cf019c2118b2a80cf2cac02e80670452019c59580e1138a09620cbc7a110bd0386033805d16562ca4070819f09f2145c3dc8d0311e61e8442f8b01032d067e0708b2909f2145c3dc8d0311e61e8442f80d705a6065e28385e70f4d03866c68b2880cf2cac02e806702ca211443c841b06420e94055819701c2113c2468199084a23d46c6832b033e2e0a0cbc41b032e12b466741978836065c28382550f4d065e070870109f2145c3dc853b1a0610d2070c41b0a91019e595805d00ce03840cb4229910a05a427c85170f72340c59b881a832f065c0b28838832f271444384f90a2e1ee43db8cff064a3a547f28661022a065c2468aed0942221426b8228832f13e428b87b703fa1ee44e28885032e129c29082ff057e0fb416b8c43045305a440d4197999e065c06c836c83fb0c9c15e89ab059e2f4a070cb2b00ce03844e28423091a0f7c47a40e19656108c5958067138a249a033cb2b01c22234595806701c207f41f18211084a123402e815709f20c841888517074a04543db87b90156340c308850706561e9c0cf870518922e0c5eb860104520bfc19e90550d6108a60b488f30fa608a21f1c48d1b1a059484b851307bf13dc1918e950a2e0e9433087b7015633fc4dc8fe5053b357c64640e19656019c02e80e107be05940b4883907c60bfc28c87b90e8a1d84443850706561e9c7c2870515ea09745988eed01a6035c14e43e389060f8c43a448382d21f4c4b043e38ec2221a1efc0e10a321ee468187451656019c02e83df07c6120c17f816510a2141c19587a702d23e143828af504ba24e477688370f4239bc4924939819a035c5c1448387be0f8c28c87b91a06120c3e98165126b213c3d088368fa70c041618f848ebf035c30544838a321ee468181650fa50f7e28c87b90e8a0c841d280ab07be0bfc380850706561e9c0b48f850e0a2bd412e8b8301ae3bb44a443df8a321ee4681833991e623c4374889081c314643dc8d030e8a2cac03385ed00ba)) (q (ReplayFast.packedGroup 6 0x7b40f7855305b21a72326c033207a193231ac4eb0dda18d437982cd2036122c33b8f9b0a6d15ce24586f314f20b342ec85730e051c6e05e8e648c9b193445f46ff89d6105c80d8a5f0dd91a4e04b84fa8cbf1fbc6f18a208c9b42cc01946218ca23f1a068c153019a03441fb4589891a1f6224bc4970b1114c618486f289f7044c1fb835707ae005a217c4eb1fe210bc568864f0bc2274a079c64d157d0026079800882430cd480d81210de60b3c27d8edb0aca14da27dc6351b01048629885e1024111c62628160854337f4150446781de127a0f3c48b03ce1f4c09c44518c3e3c4220ec74d1a610f9e27d866708e21e9461443e58c520bdc50943e3902e047c40f43b98cde22ba15bc2fd05f62062155c2f705fa2072143c8270116217a13fc5cd0ce507ae0f58b49118107ae10f8a3a82ef400440f4033806605b447640f990d2199c43140859232199c483403391da25845948085117216c401988e71a0e23940b3884309fe03e44718a8b07c6228a044c2b1103900ce0448167006607ac42280f982d6107427f80f902ee0a8c1178287060a279c407874f1b763f9413f88a4850f0aac1588888845f0aac40f40f985e2039c19680f90546181c2e58eb51e7e045411c41eb8b6223d2019c089083a039c0b581670b62341c48e884f006622c413781eb0c0e172c75a842b120e1bfc69841eb916220cc44d82c1050e241c255871511fa04341dc80f70b3a35dc5f18be111ae0e445ef40339a0e05ac41982ef02ce213c2d8891d006607ac07cca450f4502262d88d07083a059c0b580f9056e08bc4268089102d08be68385b102ce05ac07c82b705e2107427f83e3058a08bc04488af1eda3cb4155873f0e36241451383e707ca1f745c38c7e87c70cb45228cfd0eea064435989ff15121ec215bc91b10a220d418b8963113a0c146948777131a1aca07cc91d1232213c41980f906320bbc5228775056e0cea117c8311516207a07cc91d123220cc4ef88b0810b02145a340e78b2e182a042c0851171037e17e8466810b23b44b08b29010a039c06f841d1a0e13fc117821b110a21c415580f884df0aac458422f89fe05ac20e8d070436221440d80f9056221bc182871f101e1e420f5c2b1113505de27f80f985e20f8a073c08502d6107407c87550c0e182c2ea85970cee14dc5cc82d7059a0b6480281eb0f8e05dc31c8f1101ce131c13786cd077503e610d8886810b05ac20e8d0701f2021449389eb02d628cc044c2b706321d4405b8c5f0eee02041f28a4301120b1c3a38c88810b08bc47883190a7e209c042865f10de317c0408088845f221448c8833010b0adc04240f981f2037e10d893881130c144b1813b05e21b6c82787eb18be0cec31080890eee07bc3a28b8f038e33cc13b80de81f303e410d888281f3341c0b58a09062e2ccc07c8081056e317a07cc53f0436197c43786b301f22e3c3bb40f99dda0c141698277046203e44c68ea706621a4a07cc53f05e21b6c18b813d209e1fac62f86b30c4202243bb81ef0e8a071c67980df8e26037c117845101f12cce10d881a9413086c44240858632317c04480850ea2127c3ba8cff10163dac5044b318d163a9a3c8c7911c112ca658d88b8937326e41b84b1b8442217a58bd02f1099186630c88608eab17643aa4b01968621cc576c22110a526de4db874295d7231456cc86b042e221255ac837042e20e254cc8c310d2085c4414a9790c6085c43e4a939d720c1477b8eb50f192a0617690a0917f219411088be94ff07fc140487f842e21fa53ecd310b9a1bfa4dfca53137d29662e68878947b08844334a3b84322162519c167102d28267f28e891d5203740578669001127ae0b3884c93bf19a455a49cd994a332c1cc8b6e938f0b1c22e82c4937309f42bd8d5f0419263615b891a93170f442ba83ca8cbf21cc15b8882856b1ec432f82b51185261600580c892c323b40b68960930721b41a0883492f7062c42b4975844e24524b6c22510d525ae06e827a92c718a415987ea911b089c44649619172252611388ee9273059c41c492782ce213a446c21b110121d63ba82b10d65200e48386f9923a3db4458458f9b8617642ee858f1e3e200a0f3c48b1d2e14ac37c408f9dbe0334106819103ce023c14581328fa72c6c34546f98bb21be23bcc4f70e861d143a5880b0f7220247048ffd0a2d1d86750805b0f721d140f2474183a2005a38fc2bb15311c0671d84c51a851bfe3a988130dfd1bee7db868a8a9f142c2a785dd0186288414a81528d5f0cdc52981528d5b0cdc0a086e1039a3ca4061828902a62a4c10446a58bba1e32349cf350d15156e37083351e520734182855b18ae02f44ff80911cfa414a347c43b1c46122c73184c50bb21e9a343cd030e8a1a3a300c10701fe3f0c05d81528bcf0c140e686af0fc116ee03780da8b1b33fc12c454989ea28ca172c6671cfd04be54382f11e5a0a040ee8e84806727541728032824f0bc418c84f7080a1ab42dd87771016340c352908c82031a1c196813f060e0aec1a3823108560ea409786750a6e049c4eb8fb70202005c13681d104ad06160c2833a8a432c6446444ef80ba236a127cd1d0ffe33fc7f2871f1d11038661787b880fb11fc23a86ce80bb01f402e833301863ea4095816302ca0cbc45c88a5104e0c4c127885f01c23abc15682a511e2) (ReplayFast.packedGroup 6 0x23fc41a8c251235073e43c8269064613bc0b48229082e075485982d3039e07dc479882711e2066c24e88ca839f139421282bf0c96129c5c581cf040a422a0fbc4f90a2a1edc0fb87b885a713bc85984f905a606646c58607127a172c70488f3104e0cfc47442d3864213e473b85150f6e1ee447988f5104e194421b82fd14fe22920fbc80b11e619444b441d589de0bfc370832b138a141c3d38f850cee2c3457a8a7b0c1615340fb848503a907de190850d042212fc0fb422990f213bc0b4822905a624842468627124610942728953104d248e27c892305fe066415f89449247248c4134945929e28b451789e7101e382a313c48d09de251421284e50c4e254e31080df101d251627c862711d2248e19f86208ca30bfc193823105722f4c621895685a713bc0b482d30ca223cc2888a63033119460b482d3124640f427742d3924223cc24684ef0a220b4c0cc8827101e109432887451c2a03bc68582f910bd248e51b8b03147d248627c85150e6f1edc40586218fb223d2169c4ef0a22066431087d9212d08a62778169138a141c11480a105a61cdc491848d12420662491c8ef0a46209a490c42509ca2b04212850715aa14cc52f87be8e6f13bc384d0b311e508a642f822909de2714859870909f223bc31387cf0336232a114c4ef2166268c27790b304511c26479885f09f2066428a87b91a06032c47741f783ee39da34acb450e1e3c347ee4663923e248a191c26910f229bc191866309de14444e282bf05fe05a41f682d70e12362c4288695091a187456d864b1e1d1a5627b884f0a2a1ee4332cc431241198e4e284ef0a22213c0b482bf10a2212c39b880f1a06032c17f883713ce205a191c26910f229bc191448989de123482889450a250c8e426895112a605a427789512166213c19190510a26066c40b432389de42cc42785ed091225741918e7f086e199433185cf0d2a24824aec1cf12bd122657485150f72340c3a290a50c3e21447308921091225ba4a9c4ef082e0bfc19585071f0a19dc3d3870505462bd43308a7b0c16144c2c3854d022602044bc86bb0fe61d1403390a312b924b641b884f108e24b44284951843a212a134c26911d524ae17e84f91cee391c28a8d3d004109a613484ee83c313e417e851503c225443dc426990f2086c13489f48cef0c1461d80a11dda19da0a5c499029624aa134c8b912a621e413481cf164109a6537887912a622e459082690fed1ce64fd89fd13e6067c4c8470985b20b3461d461d9082126442344db885619fc53580d50baa136c29b85970d9d039e2ea80e70a6d17662078fc7069618fc729873884d3141c37083070a7a027c20b813f15ae30ec85f84071dda2b1c29982d904d2187477885d90e112496112885e923f247c065892492ab157c0b7427f8b7a0bec13f4523864213e47238e770a2a012405687b91a061dfc291495390f22e6c45c49518e8a00224a3c71f15091cfe2fb85fd0ce5188e18b82f109f2145402d83f918a21ee451c85c31a0638443118f4c83c313e402d85150f6e1ee4140874503c23aca045c5d509b5020e045873e804301244b58d0a80130be485180831a160084004494589ca0d2c2128fc71ca62b5431f873888fb187c23e492d85f62b42494c9291289189e40c8219105d0abe4a8894f125a255449d89530c4e0abc065494195461ee249fc21d118124a64a38929127e25040658d3b13492d062cc8f14954713943a28d031ef63acc71a80ef0102187c1fb84d589aa2a8a59ec0d91fbd2a8e2728aa308bd194e2468fc51dd507562728d69084a194c1aa81d51be6117a53dc40f14f506e60dc88e0966f231445d88591f66230a599c49511851f1e24a87c6832f065c46d4ad189ee2a5255fc48f10512a864578c25114d2a2e4308c2910d12a26609889e9507059445c4a0b9496282a34ac4f70a2a1ee46818c5105fa016c34a8d1e94f3123c47f4a07891a124c52588d88fcf12345504491855a1242252c35706aa12922b9cbad09d6105c31a87e70ae61854503865a94bf17942bd84809487028483c90be817f02fc7fa47d38e8a340c3e94a3b826603fc0758e1494673c8475d4a13892a20aa504ce6f10c5280610f890293ff1a8424684951b0e41644f7ca4b120d27ae15688f3209e23a20fbc1f718e1185e278861693a720bc4e7c2251031272e2088a4a938313d447549b5824604ca4c2c107150525860738de6817702ec06d8f6502c124e60b18826839f0c1420b8c3b039e061c2f585710c15249e27289dc917f13bc475486f896629223eec48d091e124c4148a4910451f6639b88ee8fa7079451344918cd612423e3c66716a91ec628686f10972416466747a99062049c419466f8cde304c3d48d1687bf0bc41ef47a585da21aa389c417014227ba0edc13d063a1b6c698874f0e8a1c4c0ed8eb2845708ac5e940b78db62a1c05b901d18bd1e8e20b8dbe8f23077438947558eaa0e5e3c8839713991e461c8839d073e2d7a1c5cb6f20ba0e2c5b24755a14e2db23a8c03b06bd06c65ba8cdf036231ba3a6cf0121391d1e00689848e0701c403780168de7273c64b40a7814e05ba34ecbf9035a300a33bc2d9039e272a2bcc5790a6d1906320822704362702320c9b5043a280220dcaad0bd610ec301860708363742149c30d0dbe0cdc2858bad0c82073c528829283df))))) (q (q (q (ReplayFast.packedGroup 6 0x41c036803904c202c406b8b068073041c01c82728163041c2228261007e0364583406d84ee055c0a084bd08860dec3818a571eee2cd4021806d0e4617a4706818f016201dc5ce45a982820ccc11886750f9a0b9c0e88fc31fd607ec31f8537032608343f88d6c87db05940128463047e017428684b920b2255c58987b90fc21d1468181b9044e2cda09bc02508c608fc02e8333058a0eac1f68137039a3f0209bc02508c628147e69083177e16a409b43ed86660eac0a0850d097241641f68b131a1915960128463047e017419983c50c7a0b4410480631f7a048c04b825d0ac918f611f805d004a118c0b2856b09ca0f1431e812902461a4a1e2c50d082212f41e2463d847e0174012846302ca15ac1ac82c5140a352484180171eca16a603182448ad70d6419981410a1a12e482c83ed16260f14094812308ba025c0e8856581b62cf47e1441f804a118c11f805d0a1a1bc425c9059179214c420f43ed858a0fb220fc6f120b2143425c815703ea11fc3718cc10f62013406b80d9083e2e945bb837b00ee006c0368731016114e616e82310d5d12967848fee87db28147f783ab85ba294a012c165004900b6212814109ca0eac1ea84a4804b22fc11f805d004a105c01688ea80ab105c1848fb10c9e18f475a8565041a18142bb8e62805b030c1998fa9065e04ac092809704ba036c538802f005a0b141038fbc804b058c1f6802500aa22f44828907024e242223fc0c3066638645108475841234bc696857b01710f16061815703ea10444dc83c486b30c140508d228493104449b4055847e0174061833302ae07d42778fa9065e04ac092809704ba29c402a818b06b20b1423a847f1a7e012c559821080972f245d28ce718e2092403b804b0ad6373c0c74475858a28345598211191e1e54507435987b6030c0ab81f501b210441088bc916ee010c1ac405589de025c286847500aa025c55984bf08f713943494055891a13bc28683fd01b2104428c84bf0f76139408383570e3a352c01f861f04c2169c32e80550f2a1af40e18b568647237c191882a804b08fc02e802511d50f161ed84111dd62f24660804d06b3035c06c8ba516ee01dc00d80b10e661cb41e28ce281db3c4c10440258186054c5d68d7b1b22177c19981f509de11dc23d8533025604941ed853915aa025c12e8a7100320d640be80250422104438183ca804b2eb40a9847702ae299c5e48ba51962312c026807701621ccc6a0872d068a1d6c04680ed00490fb611f805d01860fb429888df117a240c200822510c608dc3c686ad1152172c33c890887db14c4277425d83a234920c5c4251fc5017659582ff00ba13d4537818b057e16a412e8c3d0a7605a41f682d70e3e269428a868f091a124c32586d90b3a2004420471f8f6e1ee467f81f91a621be4621881e8ca314bc295869e84bb29bc43c805d1656062c2d482bf05fe13d461e825d064e08c40b4865108661e74190843711e6251c27a851707fa145417f8eb10cca2a1438f88268ccb239c50388348ca30bfc23186510cca25444a3c917128e20ba4a8c2ff12a22a14581871f157d254641a8a790a45199648a891d1f1a2c0a328c4f51096213c4288817108e0cfc7ac425d89ea05a4332879d0df20974328848d09260bf440089cb0c4e09642a28cff1a6222b2400c8d91eda22823cec84b109e214440b8ae507ea2c0c42183fd0806123452588408ccb1a3c4d2848f0f6e0974405884b1eb221420c5cb2b0a76062a21bc7b70f7233fc5e9874502b63b4c41a891d023a046413d426b8a2a42b45c88eb111c5050e0a188e083f31994427418b9656017443c8a6f031607e43ce832102d209ac21984371eda047c400891a8f3b213441e885106361f1a0fcc4630d3204d428686f1097241643478c0119ce269423787b71982202c6a78c71145207e4459879d115d1a3e2428846865722bc7b6891a84bb0c8427a85151c8e1edc08f880b115a3d64459418b94de01742318135165621e4195825d02d23d8c3478845064209ac2198437023e062c5fc468f8a1a1bc434784b920b231c410a897a84bb2cac02e846310f229bc12e895100ce0c844ae843302d210dc08f8e47074e125450f8b9092bb05a4135406789ea212c42788430a8a0bf403349519656017443c8a6f02d22544190826b086610dc6988cff0f6e1f9a21bc8af1162207c24a892a84d7118c82c89571c8e1ee41f1811f1a062a84458425d8656118c09a82ff0a1a1bc425c90591802097421b81e91f062c247b18d3504d5097623186f120b2143425c8e9b0f6e33fc4ae884b109a20f4421866b0802339c3d881e901b209741b6495da07a257469888a492bb212c10c88368fcf25741fe84f508c642b428a89190fce20c24aec4f50a2d255e27a846320b214524a9c48f11d1253e08f88a48c3730f430d4945913e3db4463461b9186186c37888ba8c37186c3e3889f03ce231a499c3070a79248e4aa8972924323e411288608cef14344608859118a0ebc20080cb116e201c2af87730f661452328c835105e29f440f462791463db44734485914e3db447f4437823e215c10c88ac8647218c1a0890680bb017447542d382d220aa157c99f0432240a0e7c50d091a2ae4775841113dd01760e783db00b908a64d78933045226b2134ce551cdd08a658889a683ef2b3c15741d5923a) (q (ReplayFast.packedGroup 6 0x1402582bf06b20a8c288861f0d96098c13086c9007e0d3c67081b718950d3e28687b31f1a09bc41587d70fd500fe06183331f5204ac0928249012e2cf401f834f0ad633840e18b7684df14343d9825d891e2482124c0c306663ea4095812514e2084e04b825c8097058c02542078ca23c3c16e82351e8a083a0d7c20d041215c405c404b847e01741ac8005047e017419980c3009606bc0b08fa9098a081c1e18213045f0b7416885a8840f08fc02e80c30666001402581af02c23ea428686d90da212dc32884a50b0209240ce82051fe609c20d7c1af040e28146c985e6840f030c199812b024a025c12e8a711f7a071616e82d11fd506be36c86d108ee19445028594809708fc02e80c3000a0594288833303ea143430f826f0d7e1b1c02581af1f521ecc7c68f4d100e1dcc4908227134a240a0d7c26f035e08fc02e8333018609bc1178a051b260fec0e282071ec108be11f805d01860ccc0958125012e09745388b3d0489012e0ab804b02c23ea4279822e8097012c0d7c0631ae5012e02580d3035d09be00286390c9208fc02e80c3066611bc7d4826f091a1b5c34f85810e1e2edc5a2426f847e0174061833308de05842798fa9000a187c0b28511045f14543dc87c11a061c841378929103e24c41178d60894b08fc02e820905ba0b4434a446f800a187c0b2851108de018c6ae86d7091a15645028d490bd212922acc0050a2211bc6ae86d7091a187c0b285590bd30ba42f487b91a0609bc68f88328ab3001411f805d08de018c09280970666030c12e8a71167a357436b84ad1a7e1562137ce3504dd17a628a84f711e909be462891d04de1e4a2acc48d047e0174061800502ca0ccc7e080db05ba17a432e85588bd308143be898888df08fc02e80c3066611bc11f8df900b911be11f805d0666030c0028649047e01747e082dd0d29084e109846f033a002c7f985e787f609c22d4d0751e1d0f0e2b88bf10f8a178c36983c3077a33c22cacd930a4d06be5bb8c8f035e31c22b5d0ab044e23522b2cfeb1fdd0a2628684b7051222d442d822511a5156641188b511b211d43c9447f880623ba23aca23114111be2ca8bf10aee084a01dc03b04e50ee65028d9306db060c139428d9212127c4154289a0f6124c5524287904622d43c988d88453215c609886c826f2a2446340ed891e124c46640259f7a0f1416e8fea803324dc0b04005847e017400c8e99004a118c0b18165000a03b43788137032e08a424a904911c60d0448c4229804a13d400c823f00ba001407686f10a2a1ee46818039032f0ccc0a081cd152504de41a87a9104103b611f805d0186009400c8e9902c6059400280ed09ea118c19981410a1a12e482c8b130a2a0a243dc8d03032e058409b84c50cc2351459b83f9037f0884436419782c6065c0698ba5050e236a0cbcb7706da06fc1458c8e81db13d42318699008603b4378819719ce1254599883111c6246c48c899304b1065e246844881db143425c905919cd010e6da83b9123500160b28163047e01740618019004a118c19980a50a62105c002804309ca1f9c3dc8d0301da065c0b084cf20c608a424a8b331dd624644978a48845308a462590c1051a2c3a076c23f00ba00140218019004a118c28680ec845330042318ce7158a11bc70c8cc0832f26d40618129012e09744c28fc281db12f4272834b088a109c31f845f20ca14bc4da8417014a059406183331e1a03b40b084d11b1e034c04b819100d20ecc35840ed9aba37d40764043803214c411f805d014a05940b18e99004a13d423190590a2a1edc3dc87bb1016340c38e8b3700861984846891b123a26346e988fe8087416428684b919ce088407c8228800b006420b823f00ba030c74c802508c6055c0fa850d0d3211d483284451dd612f44dc8ce71792065c50280050e6a1e3c14f804288eb118c27a8455a0b211263778514826f118c5628e19026d11162078a7b156d107e0178b9287db128447143c58e823ef21b4c1d3041d06562ed819484ef2d0475a41c5968a0fec0ba404397922ddc0218cc1034615a41b4419788c6143413b413788c6143425c9059032d00660b180188163386423a820c803308fc02e80c30032054c5d681651bea08fc02e8d910bbe009423185390bc21b843f083331aba082416881d101623fbc7f6856b07d902c605886010df502c677984490d35006611f805d0186059401284f5047e01741998141083e00640b084d301621b8c04881cd060a1e341448209138e15f43f78f5f1a46035c5b88c8b038a3342058c23f00ba0ccc00c816109a20094231847f083e05942868359078a02c409b82d1041e1fc478d82779dd612f40cbcc01198211bc67341378266118c1998359078a058426884c508fe04dc3498d710322034c034413789a2118c28682c5026e0b74104820f1f7a0164696800b03063c6c77584bd031f312c0da8b76826f04dc7878355126d04de26889371ae211547dc40b189ea118c28684b920b23a6c6008cc10f6e11bc39c880b211a23d200cc41f004a13d42b28019060a0246371851700db1ee46818039832e23ca00cc165047e017409b82310252048c00c80910bcd00662b2841f02ca057c09b823107da08fc02e8141066619d4091802508c607d428686e30b52197c145820d041234b42f182e303a215647e183d90032) (ReplayFast.packedGroup 6 0x714104820f052a081a048c195004a006400286f102c601cc27a823f00ba0a5c74c864b066603a4168822f0121081e8328eb4832b009411f805d00321394002864b0666050410382bb0186099c20b8289046604cc0b083c5099e134c0ca821308b62b541298df301721b0c802423382820ccc32582bb0186099c20b811b1f820b8c82b8bbf01b6057c109823b07d6111a109c6cd0c15081e012823f00ba00642728005052e3a6432583330282030c13382330426081c0b084cf04de2b54867906306963c4c1078f610b963ad411a90051dee0ba4146803b16a60afc24988ea857f11d445a8f4311b10a36000800308e909be11f805d004a001400c80c30666192c1038161082e134449b909f1e8d081e11f805d00320014199864b018608cc10982671f820b44117908304de0f12012c02502ca058c10384f50dc6145c3dc8745090606e2027ca4d0f7100960028025009e0eb411f805d000a006413380c3009e054c01282bb0c961f6c51d8f6506663f046c8820304c1013e0028025057608fc02e801904ce030c19980b1009e0a3423786cd0aee378c2d18161099e2b52146c23f00ba001400c802505760ccc13380c30162013c1468a3102c2034c06c8f38851b001400c80250c960a341fe834f0237139412f82050236117a146c28d01ae2bda146c02500320014325834f04be0b6a144c4e506ae041c5028fdb08bd013e259834b08220f241e5804f08dd00ee27b8548804b08fc02e80050032099c061864b066608cc109803b02a608fc02e8fc105a208bc841802504df3d940318b44847743347d0403b8c9608cc109826709ca00ea109c0c3046226d46de8213002d00ee01d875d05ba0b4411d403b878600ea133c4a70316092211dcf0f0b521944783423386ae041c7df8fe0840f13bc0e9c903117a01161128862803308fc02e8005008a30f400c84ef1382065c0b1807300da068e2778515134a3e3446e88290682218201fc5170f6e202c34b803f10d903a67de8f61005e3e543f140a58d863c4475a87e5017100be28b87b7101600bc114409189de2704002823f00ba0ccc10386d5091a01f6036851480e713bc1914045847e017400c800500e60ccc0a081cd060a3bdc061878d1a46275427786ad1e8a08242be86e31c32178c6968f351f123d7c07480d716e232a465e8bff008a3372039c01909de270411f805d00e61d740618333041215f4002807d0e7605840d1809080fb08fc02e8073003201f427789c1014a02420d9c86b04422312052c75d01860ccc0a086df06123b2c1738fbd046614e40058163021634b42934073847e01740e881d300320f6417182d105ba030c27780050282143403e807305760294285816302a60ee42978c3d09e2114a052c00500e6006403e84ef138208fc02e809102c60aec0618333014a14ac6968a210e7605840d1c4c51b81029616882dd01860ccc6e084c507720582039c01900fa08fc02e80c3066601cc16882dd189a3fc42b2847080fb0014322807389de2704048403f91ce2ac448e403b8f8a1b42017c4f50a2e1edc4058221026d00660b1803b082e08fc02e80c3014a0014199807d0032068c15d81b31ec20b74168802f00e63fcc01f8272834704240398ff320d23e3a084c09b1679006603e80050076058c20b823f00ba030c0528e9906661674038806f0492006415d8f61078a181411f805d0366042416882dd0546167414b850d0bb61ef41018b410306001c13980ef1b261a7456187b3142e11a414641098d8a08ec2224019847e0174002803b00fa16740b1841701860294199810900321d747b085d701a628cc368407d8076105c11f805d01860294002850d01b6026c1248b19096e26e413383fb034601f446742678076072e20b860a83770e2465f41b38c9218e43648eb50c11006616e82d11e2615941028018821318e4222407d81da063a025c4c71a2100ee01d8bad047e01740618153066600147858d911db63d742da8a0502c6364c1ac81650212192453a85391f820b441398205009628c4144403b800a143411f805d028200ec0b283470576072c4ea807d037606cc25b85a30c920d9a0d9c0c30576072c0a089d5082206cc13383c72182001a133c0c301b6063c04d80930d823f0c1d441bb8a1a1ecc1378227120506ce77e8bb901b501f6002823f00ba050401d89d503961434199834704620aec6de8379018606ec03e81b3096e0d9c3fd86491dfe099c1a780d3050f2cf403941b38822012c003834e80fb06cc355404b882208141e6803f81a60b7a01dc1630096001401d86cd007e08fc02e82bf06b20a8c03e828706da030c237804f0a1a036c040818f0f6609bc41587d718bd11be0618333144208242b881d30bc50db61028efd02250a1e061841117e21d7410682dd05a215dc6ba819d1fe609ca03ec0c306663ea47e08de303a6381c510403b807e08fc02e800500960d6401d86cf00fa19443e280c30eba083416e82d11b46002c7f9836c80fb1b3c06183331f5209247e08d5d05ba0b440178260807700fc11f805d0a1a012c1ac803b096e10441438d3f00fa0f34102834f95f627a2143c41104c201f60698b0a8077123411f805d06b2030c00282bf05460ccc7d4824900fa12b47e082dd05a200bc143820500750a1e32e8286805f00bc82d42618caa3dda01fc23f00ba))) (q (q (ReplayFast.packedGroup 6 0x16dc2a0860f0f861f7c2e9418b804a08fc02e8adf0315071651382790f21070627c81c5055a07cc35987a48317118c02a8005047e01740e184f90a2a1edc3dc8cff1016340c0cf8fe51d123aa408a80ab0cc2070459b80091266025407d818b03aa23ec48c862310d1075673081c4801313e428a87b719fe3f947448049064a1ee43a289310b9228e415189a9001107060b481c0833f246c48e886d033e23fa0e2c8b1114e067c42b41c3925a21320e0c23f00ba009456f8055000a070427c85150f72340c0ea8055000a08fc02e802515be070427c85150f6e202c67f8fe51d52045433087250ddd002640f88a70012215a0e0c84d109e205c423885105fa2b42037c005107e22f430d8325118d0156012823f00ba01bc02a893280df42cc03741ad852e01ba0cac54107f231442b1860f0fd9063e002816e83170cb40c88ac482fb17740c3414989ee14543dc8d03000a1434202895b05f630a4491405580fe015406080fa8287144c2078488804b00941888025090504ce347899901330c9404c4107865a08c43c24025847e017414b802481ff13bc31388de81af251445e406f800a1fda012c005004a13bc03780d709ea03343dc8d03020e03fc33b8143044a21ac319885c820f0014286816f01ff01bc012800501ae03343dc8d0301b21edc67f8d3101d208fc539805c81d3228c42b87a11161036649a884281af13bc42488df1206218c3e88906819b13d4277826a80df00140378b8c818b20fc05dc179109502c618b831d113d0116022890280df14ec002802509de04d428686f120b212e4600816901fe1ee43a281b9005e00fc08f822310ad01a6277897d0a2a1edc3dc8cff10161d14017803f0086189c6988ea90b5d00fe27788df141220aa017c843102e39bc41b4025805e139401f85a700d21234775818b084a418c1a78bf3004901a6286803f0b4e01a425e8ce103862ddc06780d301b20b7c0db800680d300fc2d3806901a6036416f802501a60164143406d95e23342034c23f00ba00fc017850d000a157c0b78a7306520bfc19e84e5084a169c130806900160d3c0c185550aa6097c6a540698b4e0674295834f040a3c34833403f847e01742868005005e157c0b78a7306520bfc19e807f06961044037813502661c0c01f848d13160f442d0854b1d8d00fe0178005047e0174286855f02de29cc19482ff067a01bc09a813300fe1c0c052809b082200fc036818e807f08fc02e802f0a1a00142af816f06520bfc19e806f00fe29cc09a81330e0610441a58069007e0f3470c826080d300bc002823f00ba14342af816f14e60ca417f833d00de04d409986f100fe1c0c0528097019a0204208834b016201a41e6876f0a963c6c26a80ef12fa031428a817d0f7202ec681891e818b39540a440a588223c62017c23f00ba01fc002850d005e29cc0b78307013e14f407d81910182143404984bf042231c42d38a54805f08fc02e807f0a1a0014017816f060e14f407d80c1013e02940498210814b08fc02e807f0a1a0014017816f060e14f407d80c1013e0b142868093097e169c64781c119c1024e20885ba805f08fc02e850d0652024c25c9059014a00bc2d38ce1035a0312017c23f00ba143482c84b9065210440628ef3069a00ba062cd35017a3382052c093000a25f422a4093833208fc02e8093014a143406284bf0b4e065467040c5847e017419480930a0e1c1433090450bbe2bbc0b4842f014a0bfc19e82a3000a10441a680d71a7e3bec7af80db079a02042c380e90e8a031427c85150f761c7435d81f72146268206bc093047e017419490450bbe2bbc1a684110a0e1c143308169085e0bfc19e82a3000a035c2c390470a8e03a40898745019a082482b80ef020e07da06bc093047e017419490450bbe2bbc1a684110a0e1c1434480a518f6035a049c199012506b62958195835a070c6388f5f16ed02f60db81c318962edc5bb4093800a024c27c844881272ba4224407f83a202f41eb809300fd05f628a87b70f7233fc3a28149127634c4415411b89ea25da083cf7b1a160be443540ff9d3625dc28a40c59a061d14062866281d31ee43f985150d761d2206bd08708e60f42062ceb3109d02ee4c089711cc225fa052c5e10d1a1efa04cc31d1165024667885e280df3f1c1318fd680db38b408d403f86d61e2c017c9370e0900964d986a6803308c422e804104d9005e1a386490c72275c05c8eb50f5d00160028017047e017400c802509de0ccc0a08305039a030c356878d1a460264128814113aa0ccc18281cd1dee3d143258fbd1f82004c0628cf7099e131412b86d3096641ba012c23f00ba0d6400bc005002e0aec00c80250de20654277823f00ba0a5c74c864b0666030c0b1807309ea03a401781d107fa00fc0998161099e029403680a9078a036c037825b11b501b6083817d20ad00fe0e8816301860aec3258333140a057c05480bb01b610a407f8a31014a12cc12a4017847e01740618019000a0094378819509de08fc02e8e990c960ccc0b1807309ea02441188347136a36f410383a9047205841bc866109a2071400b81d10e3601fc2e58eb501ae034c036803f0b2e422428a825b092623220e2c1fb038a2a3a103c091046208fc02e8dbd000a009400c89b5068e192c1998207002e074438d82090bae0a54341420783f6) (ReplayFast.packedGroup 6 0x1bc1968231057619d45e989d70f6e1ffc6b380190b52145c51385250daa0ff484a8aa90b8901be277809501fe030402fc863150222a202ac005001213bc00b802f012a08fc02e82970a1a1ecc4be8055065a08c415d8c3d17a601cc3db81a280ab13bc04a80ff018220ac4318083115100be11f805d052e0024277800512fa14543db87b91016340c0178f4b01b20c947238ea9022a19841d480d701d22b74401402f801213bc002897d0a2a1ee43a287b7101608fc02e803f005e3db41928e471d52045433083a9103e03fc7378228802f0024277800512fa00942f6823f00ba07d482c808500aa01bc28a87c10e42005c428886d05da26347384017804a002411f805d03ea00142f684ef20b2021402a806f002e25f418c805f00d20c3c6288b551cee266c723406989de14545aa87b70086202c55d890480bf13bc42687c71091015600484ef20b208fc02e81f5000a00942f6808502d2005e00484ef000a25f401280690a2a1ee43a2803f005e14ec037831707da1f1c5d088e68013009411f805d02fa0024012805507b6005c325855f00be040405189090cca124c20788d88147009402a8009002e192c002823f00ba0a5c2af805f0202046c2468105025e028c196823105762f4c3db851707fa08ec1aa80b90cf64012051c0d701f6124c051412f9092124c42041058c96103c7634101891a144411f805d000a213c483880309260aec1a3810511ad017e01280550a22001411f805d052e005c2af8009091a10ac2128ad5017223d442288f300be22e205cceb504620aec1a38299012702e43d7405f904e2294097885e802f002411f805d00be040400b809301da2a9a080ca791211005e012823f00ba015414b80090a1a017c3d98005012a14447c682f102361234080832d04620aec1a3801717a61d0c3db87ff1a3e0884430814b020b167420786d50cf609dc3024101812a028c060c48f0d1d028e4158863025e22a204ac847091e212202fc009047e01740828093127a0254012823f00ba015414b8009020a024c85581010146030402f849911d1017e17884f9114228e428b83fd00be062e1b081438a9a182a082c23f00ba06b402a40fb90b6228409788228183025402a8009004a08fc02e8297000a18744238851107e167420784f70632024c40b833f1751025602a8511001208fc02e8297000a143447e84990182235a004c0550a1a001411f805d052e2554012823f00ba05f411f805d000a015414b800902360f6c04a80fb020a041e0df88c6820b1b6c28a87b91a061edc67f823f00ba0c945aa8fe50cc204541d480d705e2289c7a68a390a8222a403dc13d0a2a1edc67f832518a22d547448fe50b56158c336846d0ec61e6c03d83d2812b0154288823f00ba001414b8009023614543db884f123a041c04a4009804a0154288823f00ba0a5c350800508c62af40048101012a1b6c07d813d09f202c428a8e470f72340c08288c710da22cc1ef81c51755041627c85150f72340c05887b708c604141788a271e9a28e40ca410590b2227c17d828103ba1baa07dc837044220fa04ac84f10d6231448e88b105da012651c8ea08013025415b80fb09f214543dc87451a061bac004883503ca21b2004c4f90a2a1edc67f80091fca3a2442c88bb104201240f040fb856e20dc4288761102d025642788c50012247202ac055091a00940c586f10abe0254775840f01f62464525883081f727fc5094095831601542468025047e0174212814315aa025484b85dd0a0e35e4344868d0a6602e47cc4095804a0154246818b02861bc404a88f1093a22d409388d6812b062c02a8025047e017404a85dd15be1e9c77584cf088a18fc329409591e2062c3788055092a02540e782d2812b00140128055092a03ec24e823f00ba0ca417f818b0de2139424684250286425c46b885b05f60254450823105722a148318fcf0d0e208a04ac433047e017404a8f7d10461ffc0828f228287109456a84e50bb103ee0a18848818305bc049c07f1266027c07d80c10125062e0cc8054812b0bf43348f7d1b8e30dc3a1802080ab143402a8005012a255207cc2b709f214543dc87451c8e39dc01088210442206204ac025047e017404a80f900a902562868055000a02544aa4117923a231c41a83171255025604a80550de2052404c86f1086608fc08b8919125605a44184149857208c411f805d05fe13e428a87b70f7226a4681891d10da4294621861f1b7220d208bc6f1086608fc0b484f90a2a1ee43a280991c8e39dc02481491cc2045c48e827b10690526458892b103d0256286802500aa1bc4002823f00ba213404a885112aa03e62ee82ff15be1e9c2b38f8509a238f430187871de6397a04ac005106e213c17d84f71cc2052428a883d05fe1ee411882b91a0607e478b8d1e80ab01540c589c10a2a1ee468180bd166e02541108868812b01540c58025047e01740fa80050bda02144e085150f72340c07c80bd166e392405583170f821c842ee81c1033e24cc04a80fb032208320cfc9310aa102f60028025047e01740fa85ed010a270428a87b91a0603e43db8cff0a1a12e417f85671f0a0a8c71e86611de602f44828d31115d02f628a87bb0e3a02f435d40f9909a213c41b8fb3108d02160e1897d0a2a067c3dc83251a0631445aa8563010a03e417d805b1a3e)) (q (ReplayFast.packedGroup 6 0x6660f588e6806b06640e28839107e00d42b08158838b066410d883e8333058c01a419584a2242201ac50d02de00142778141006a066419980c3032a222c40e8897111e224c1778401044a13d442a85450f1a226c2e58207210a054c44e419581860ccc2778949116e0714460882109ea2a7c75885c7118a1edc42c8237032a202c1d58153026d07ae48b8a9f1239066601a8203033207ac42c8873043223020f5c19909de08a411e819909ea07ac43b88810b8e214a0ccc2110332230410e8872833313bc4e081990a2e1ee43a2823d1fee096c12a825f940221f212dc25b04af095c43b425b8a2e0c5410f81f71229095e4408a9f11090956002829304aa0bac08b8b1e84ab21ec129c4e71b4908f658e881a8423084411e88b710e62b94460425189de21f44818ae5038108461088886849f209440d883515ca20ba11ec19911de087c4438a59210900d65958035047300144484035806a2ca211ac86310da13644344035800a1e3435285cb006a22e4413818f91ea27e447940358666030c4d88237032a27b401a818e8467231440688c283f721f4442880d110502f63dc87c10e4208cc05e88c7106a07ec48e40bd95ce209c45c80bd11e508ce3e087210f722b9c439881b110e02f4442422f90fa21cc44384d9110508a6157887c84232c9c4634207839a08dc4df420380ba29bc41d41fb862a07da0fcc58d1a6107de17a87b91daa1f0208bc315022d07be17a811683cf369427384c50876122c18681e7027207bc345854b0ebd078618a81dda042342437441d5a17e0d640cf41cf85e213e439f85f31375017e256805e838b13bc45e41c389ca13ea0e0c4ef11bd06ce20b8a42835b14c42b941a3891a0e5a0cfc7130f4506663718032832b0504508405d847e01720c8c3150eb1063e16e823c829f053c0864173880227220a4cacd1d9903e6618824e8197032c0a480f8816f127420184f50ff202da0a5c2f501ee013a0a4c0d90ffd013e27c804f0a29049e27c826882330c9473b846b186d040617981730201041627b8104822f13d424a89e2820f0fc44d2410586321722080c2a7206902d618980b481f71b74249807a81f313e428a8b03010f1edc67f8fe50f721d1484790a3010e0374017ccff005d03a63a180d999fe202c52d8fe4816b0bbc11680b480130a9400440d781020532063c6471b21030679e8d54817b291c10540b98afe379205bc2a90cd6125a05ac2a5016d028e7fb87450f72126c260843e813b304c67a8050812b124c45e408f823e19ba03dc05b0b8601ea042ccff0042057200bc495002d01ce19287c680d3177430340679d523f943f486610539017e215867f1c3e031c76d402f9fca0a6c7444017863a047c7234009823e16fa002c009047e0174002850d002e29cc0b7832d039a04fc04e4017801208fc02e85610a1a005c0c74025823e3db41d38401122d005e004823f00ba0c140e68005052e0ca40b48017005e30ec2ad84ef004a1a640218b2f0cad00be004823f00ba05a400b8305000a0d6427786e31382145c3db87b919fe340c01780671a62207c45688a3076222c2017c9071a5220aa012c4ef1092241c41590011211005e7d18329039a3e2a004c0250012001411f805d0a1a005c0178069091a017c14b8e3b099e3a7c0b740698012005c378805480bf22fc01fc49511e100be00b8009007e1bc402f82e1005e239c4c1891c805f00940048017007e1bc402f82e100e600bc249848d000a01a409e82bb046208fc02e832d09de25f421986dd064a2f4c21b87430ffe145c04182b70dd617142ce80b50cc2371c7548c37023a119408c881309860f7413d8824810723944358e6f106500be0028009002e00fc378805f05c201a411f805d052e10cc017811680d3210c42788370682205a02fc017007e1bc411f805d052e0024277800500be01a440180ff00fa21b4459841d0f4101f67b688a480d303644288f731079017e277884911be2424483805f117900fe00484ef000a005c11f805d007e4124034807d0106125442688e3123624641a087a1010a20c2041c07d00d2005c00484ef000a08fc02e884900e624240418085811e1ffa03ec03f000a01f424a832b109901f6004806909de00144248073120a24244838169024e035a01fc00909de00144be8017086608fc02e803f00d214543db87b910161d1468180d9029201f40418085011e239c3d0886c811f202c67f832d20621fa4101808e810b2464627891c8107237c48387a110c501f61f68073189e045a034c6f1002d00fe00484ef000a25f400b86f10a2a1edc3dc8cff1a06036407480991a6201a44844017804a002411f805d002e00fc264805512a622fa02ac4ef138201f201fc00909de009400b89c120b214543dc8d0300aa00fc0f38b3700de0bc41108a8a80df0884435403f80aa00fc00280250012005c11f805d108a13bc4e090590a2a1f0439087b91a061edc67f806f166e03a40e08d31120901be183870080ab00fc183800909de009411f805d002e416438080bc807f00140128009002e08fc42284ef1382416428a87b91a061d143db8cff07da00fc69880190ace079c59b893103660c5c54a80f88033228c40f8e6f10ad005e11f805d002e0a5c083823f00ba005c14b800909de00144be850d005e12343d9809500aa04fc1838f4b1f1a) (ReplayFast.packedGroup 6 0x4ba037c08f00aa001400c841709ea0f6c057806f118e20fc46282f7020e22ec389885901f601ec45a80d90ffe21ba037c0af011e015400c807300fa270c03781bf017a0884074407b8db613d403d40e9813a00644e182eb10ae07ac43a40bd8032270c0ac406f803201f44e1806e80fb001400c88f300fa221c3898b2c80fb041c05e88e905d6006420b807d15da3ab40c8821710de124c42d40bd907201f45ca40af80aa2e32047c055171a0092041c817106614fc41840738a1a05bc02ac0551d32006402a8163015e1bfc57388b900321bfc0ea841709ea01cc041891d10da041c47f8a070a2a1f4c3dc4083811e254c00c86ff011e124c246831903aa00142318083017a03364e588ca817b1bfc061841711ae29040cf860c811f0ac43c9408389ea006443581f70a2a265c24689cb10b501ce00c86ff000a105c27a88350632022419d85c9011e1dda01ac07308c60064041831909b224640fb87e7006902be45c804311e9020e41a84d91061015600c841700aa258400c8055035a118c0fd821b0465015602a8163000a13d400c807d010602bc41088c5020e22ec05e8515132e12344e588b4815f01f4592408f9a06016a041c019082e118c28684eb1f3e362c08686ed0c1612dc0768bcf0d922fac1218c8e80fb0014389801880b700643ee883280ab058c231822f00aa230c4638b3305c9015618a8043106a07bc48d404389b223c201cc23510b100d611f850d0cb2416425c862f19c9006645f88db0032001400b81c5006a13e401c889b112e15140b482aa8073006400b803509f223cc54f88ee8033001444888db003207140b48017006a13e4012858f11e6209c0fc88a4804b23c440688f28033005c0e2803509de0064484802510fa05a44838323200220aa012c1c5006a006400b84ef121205a427c84ef000a224c48382f7064a0704191882b01f209644828cff101641040ae8e0914fe22a200cc005038a00d427c803900320ca4021888f113a225c01283250f8e3ac444488990f6e0af480140438072005c01a84f90332071400c803902d2071400b80350086239447088250196400442e404389f2010c02a8a9f105e0d044334055906621ac2e3891480870ca427c81cd20621edc7588915200220ba00cc039000a0064447889d112e2b9443c40198072005c01a84f90332071401c8035002e006427c8257008605a41274043806a3db400b81c505ea010c47288e10b9a382c13f8f3f101e0474546811880871b7419084f9027a2b9448a88ad04b20c9c15e8cff101608ac0ae81ff1c1100660028019019a010c3db880b023e01cc44e4039800a005c0e2803500b6015444e83251eda1f1c444889920820af44d4803880ab07140b481c500b6005c01a88f5065201f4041803901b2015201cc7ff0071020e7b6904102ee1be203ec00509f203a400c8073039a0c943e3903112320964418405b800a071401a805b113a0c943e3889902d201f202dc1c502d2005c0e2803509f2016c03e88e7106a247412c834119fe21b46989041116501f60e28005002e00d427c807d01fe239482082ab10ba03ec290407d838a005c01a84f900fa0c9c82089ab057a0b3c5e987430ffe020c3d08259103101f603e803480b7001427c84ef03f6006419080730f8e246441882ab04b233fc40580d91d123824754805b009e02bc05685d10b9e19b42e0852880e72474406891a8033223c47388e507ca238a00bc1c5006a13e42778303002e05a400280191b0601cc0e08903112620ac47b8a911d6101ce0e283030032360c0b48035024e006481381c4803300140e28169002e00d427c84ef003207044818905112620ac05185c711ee094c431401980e600140e28169002e00d406687b70f7233fc3a28d310032222440f88af0146094c453407389de23ac0478017038a01cc0b480cd0f761c743dc874506a207a41f681b9054612542c586bd0d76187c33081390ad9023e00b88ef010f087443c4073802e071401a84f909de01cc0fa808f2032409c0b480ff02662424481882b1d6210040438a9a826700140ab8133090a00941f1848f02962222047c1c500e6005c01a84ef011e07044848903080236dc1118862811f005c01a808f013203fc0128206811f23d40398035038a005c06687b7148a05ca039c017038a00d40ca80732032079c07f8485011e009424788b3160622b20f3c1c5002e06548138072832b13bc0ca407383ce01cc01a41e7802e00d40218737019905ce0b480e8823f3dac5728912811f221c438808f10f5010e443888302e6220200bc1c50606010c38081c502d200d4277811f11d6005c7cf8127800a23a444888a50f06209a00bc8f1002e229208fc1c50086409c0f38879042a217a021c1c5006a13bc0218169074a23ac181815701d226ac80c80ff0266121408f83e3091e049c42b40e980e6080c48d883110d203a4250407391ce01cc4714203892a42b43db880b189e20d4093886c808713bc4758203038a00d40ab84ef008640644a781328087055c09a809900861a64602811f040f22cc3e388ae840700140e28035204e080c1038883042a21a2103d0ad0f6e202c6278887042a21b2101c303064e0cf4813855d0876259c20d41c59172071458d41eb81b226a41518104838b2cac2b081c481d303a409341c58ffa00d642281650069)))) (q (q (ReplayFast.packedGroup 6 0x33fc3b9815b1da2145428b8115015612341fe8e4f090e036c21687031c49002605b8019013e020c27a800900e6270c0528845062e030411280bd11a5030627a808310b602f624982b1175501ce4468082801302dc08384f5003213b4041823f0dc2002447c8331124201cc03ec30b00fa055205bc083017a02dc4b6891480130bac4238009114d02f600c8083207a245410f85611109028e33f8507027e1b842128d69094e12041ea83d715a613a4081857b1e7614f203ec1cd01ca053a01fc8f100fa02f405180830032058c0d6803f01821ddc3bd87450ee6038424680e91206034407340e98a16050437084251ad203cc1ea83d70a6600b47708dff219a15ec31d40e79382145a070c019035a146447780d182c600fc00c8403127223ac0a488ca8183058c01f82b305d600640d6805120420c540608225030a04b448140c1818204b442b803910e10306454886306a221f2051c0bd00fa08fc00b8019035a058c06880c101c2089440c80a310c103860d6830d014234846918aad1cba179477086150cb6154c0f640d1905e028c47c40c19176028c41040bd802e2e3403e40b794da006203ec8f111e6020c03e801901420bdc31486e903ba0acc40282c90ece09340b881ec8107005c45c407d91e223cc03e880d0c52020c29f894b02c621246c6883c810723cc37488050ece2024314880d00fa0bdc36d823f002e216445e81631b1a20fc4ed889f016204f4116903503b21dc203ec0170106208405e8831106601f4415862905662eb434887f5103d020e00b8ae70276023c5d68661010640a401a88b9016e21a406880b5115d02de31486e90566258c40282c90ece1c7412681b70d6d020e0418017011e2eb43308ae7118a246401a80c3120e054c197811511621e5c3b481f28107005c0418821103620c40f088328107023c00b8ae7006a02dc0608a990db604ec37487ff10121c84070808310b103863d58a1c818340a400b80c101a2258c18a81fb025a21ea068c8fb025a2412060c8bb025a22f205bc01715d5023e00b87f6810721cc047889e80fb020c41040178182006400b8025814234ca00bc017047200944e2801902d223ac05b807d07fa100c47988cb104e041c54e88e880fb009400c89c511d602dc0b48165108a046c00285170f6e1ee467f87451a0634c407082f7020e1bac2de881910ae218452389d9057a06046114025847200640b4807d01a2009447588f311de100c46588f1104e066c05188e881a3059403e884509f2145c3dc8d0301c20344374891281c301f44358223122903461d7851701c221a2060c879043a02da05fca0b105502de477807d816e2714002801900aa05f4389807c816f001405b4017a166005a05ec833101a20c205bc0b70bba061c00c40b78032105c02a88eb1b1a381457a81510586182c2a6811301a60912057c7450299023e0e48c08800f033c003407d90fa0854431407b84963b32037c0e70c0d01a633e8f9a806b08e45418035008601a4083880d0032015411388f9122628f406380c302a6045403f83370142355c0e6820903120a1445686811f862ebc1ab8edb1ffe05ea034c06f00d101ce10f887a80d30154477404382c62a0c01a86e709ea209c02188f5031e17dc5274043820e015427a8019122e23e418c81f70a2a265c24689cb11a500d60b18035007e010c0b288c4808700d401f805512e900fe285814100aa118c00c84eb007e04847cf8ee31b2214d41ea8e6d086203ac068403f807e0064859823f00aa118c2868043104223044618e9b01461ee43dd88bb0e8a1c740a68ecd010203bc034887300e6276c44f80b70cd622d435c8411069611f2039c0c302a601fc039406980aa0064859893e8087015400c80431d361ee43e087450eca1c840a68ecd1fee03bc113806880e702fc7e1812306ae070c0608411097901a6040805105d6015400c8913115a23e415981ef022e0b24440807f01860d440a988671f86078c1ab89f10499010e417821f044a206c40c8039814227b201ac16302ca00d4479823f003213ac01c88c7106a010c246849314f201a446c404380323a6c3dc87451fee23fc81681be80730064275823f08c600e42468493091e010c83888b500d3190c0344043813a015402180c300e6229411b892480e7030c45682371479010e02a8019008601be10f8878808723e4440902d169100e602a803911823a6c58187b710e6202c0618137046e0c0201cc09d06320bac36e80550072030c021813b1d361e4c62887b90ee6172c3a2875d1d9a071c12082ca808720bc40f8225046e206201cce9b0f6e21e440587d8806b01542318019006a40f401c8043118e089448b4035806a2312021c043117101a6132834b1d82026c5d8845680b7006485981ad1719015600288910032105c02d806900aa016c00c81692166001420b806f020e2034047871302ca163c039882710be229417b822d03b501ce08382f70db6118c00c8817108e20e441b883d0276072418d822d0ed61edc3ff807d1d35016e037807311ea0064002841700aa05a4859871305ee0f6c42f807b01b21d0c3ff86eb03ca016a039c0731089023e23180190a1a20c447d89410fcd01ce0b2805480df00643848055847222e400c8005011e01bc389817d00aa105c27a82eb00e6027c55a8009143a3ce4701407d90de) (q (ReplayFast.packedGroup 6 0x1432c86f2804b19ec4e8400993ca00160028008803314dc2cb8604802f042406d4009912200ac0178039001200fc0418019091a272c2728017004a109406f880f0e9e1ddc0338017108a1aa40b288a500a222e2012c05511d50026017803920520064016802b091a00fc27289cb0012109406f87b900fa020c27b847f0a2d002600c8017001200ec02180350926240c20187cf149e218c0128094806b010c00b88d3119e00d4097805d019622d4800885a80870024854403f805e00e481488e8807300b4479402f807e209a016c019216600ac00b80830086006401c88b900921bfc017802d008a013c37280ef093e0a9449288ac809f0c6417586dd124a219c45688f9045a014415280f703be01ea017c01700321bfc01c803f091e027440f88a70c8600ba024c08311720bac02189db04161dd4405800912d1010e00b8019007222e402186ff099900be01a80bb01b200bc02d4043808622e401680830032005c01c802b007e14342668055017a1234775871708ce286a021c8b9002e006401c802b007e143402186ff04ba02f40224043807e005c28680bd20b100be3a180d6805b00ac01f8017003200e405b802d0dfe274c410402d805a00fc4108017003200e401f8819105620c424e8823044a399c417402d802e006401c803f159e1bfc4178821007e273a015c017005600b404186dd09ee00bc09d82f50a2a1edc0248043009e0c7c1168c510ed6172c0e3875d1089010e27b85150f721d147fb8d030032002405280b50dd2291c0218793117622f449388c2809300648598048809f059441e4049805e020c27b85150f721d1476680ef1fee1f0439087b7101600ac0248e611826014446188bb0dca22f2024c017003200e444f88570f2608944ed86ff115900be0168089013d00b6015802d005e0124017832509f200fc00b881f106614546288e7705ee1edc51c85cb01560a0441081c7183100be27c801703ea0bd4027851501ea03c43db87b9005e02ba024c02d005600642758017007200fc40f808f007e005c00c803910320bcc024402d89f200ac00c803f0012028c039814b0a2a1ee448e88ff1a0602b4272802d09ae2422051c4f90032002428a87c111661c8402880a68057005c0fa808309ee00ac28a87b70f721d140a68ecd01ea03c401780a30846005c0fa87b70f721d140a68ecd01ea03c40178009016a010c35488bd12ca241a05ac83f12ca213a051c01703ea020c27b802b0a2a1edc3dc8745029a3b3407a80f1005e006401c80a30dfe409c00b8009018a010c35481d281470064859801703ea020c27b802b0a2a1edc3dc8745029a3b3407a80f1005e1f0439080090146010c35488bd0e2e1e4a051cb17107d00ae04f802b011300fc05a402b802e027c04184f70056020c04480a280570af44d4802a817b1aa40b7409f810600fc04f40b7807e005c00c80391032015430840898106006401f80892166208205ac165102d02b600b800900aa3a6c01a89170f7221443a28d030bde05343bf88c7010234cc43640a7a166231a052c8c511620a943c940a389ee028c28a87b91a061ba401f8830814700fc419409f81122082047c4f70a2a1ee43b2803f103e208440c83030dea187c080408985d600fc0448104807f005c00c803f13862c6a02ec8d7039e234a02dc05500321234249805b04ca234a02dc019091a124c132822510b500fe0b488b8802f29bc4228879007e020c02d805d0032224481488e909ca005c02a88eb01f2066c47884d7094e203c3a78ea91c123f9474486610b960454055809f090d005e00c8891205223a427282fd0dce0f6c004862111de203c1fa80170ef2340c1fe808f13ba0ce204fcd5f0f95023e0a380191206148c1fa848d080602fa02dc083007e1b9c02e8019104e22440b4809f09da0bdc45c8ead03222e6c68f8da90672123420b80550c3e23a44758fab13c235c479c80fd06aa0f5423d834915a500fe02d803f011e028c02a801911e623ac8598f9f1cce22e447888cb093a0642051c05b007e01744748891136e3fda047c08f0146017400c88eb11de1f6444883f50806203c46587450291028e47983210f8e2e6c47890191171023e02e87d9112223a47ce8ff6807f002448e801900121434859803f014e2cb2041c00911e9016e02d882680e7002441a405b982223ca01fc009118d00b60048434802f0bdc36e84f9027a36542e683f51606203c40888131e7e19cc235846908ca340c08c85b90b6617e42618d1f015a0f4c3128763031a15ba004c23900e6002401f823f002e00b42da8f5d0032015402d8713117a241c41588a910c604ec05a402d80e600fc0478083003200d403f80a32052142c0a086e111d623a40638d69094e00b486640a38012209a041c08f010600fc00c812112e9023e0398035010600fc2da825e8107005c039803f006a16d445e407d803203344744073811e002600c803f001208fc389817d00aa020c03980a3152d01ce04180190012058c0be823f0e262ad401f8083003200240b1805502fa18d411f871315b2105c276809f002e13e418b8a970cfe1c1c7208a1d059a0a9429e8bab021e356c2c4400982c6006401f800900e6028c4754073801202dc00c84ed013e020c01f823f0dc2223419a807f00fa211447584f9062e141c33f8e1f124217846d487ff100e) (ReplayFast.packedGroup 6 0x2416380cb19162f0c0118c91013e321c70c84610f01008e5e18c8b0046036c5ab900b0685008e0698de9076e2e7c6418799190d001e0b3816502c6030c00181530002028c00380810069001e0b380010186000c01c8009018a01cc0cb833302c2134426284cf03ea036c512802b1772001c011804507820fcc01940459196378425e8dd700b22c3a011ce570e06232c25e8dd718022e945e48beb01ba008c14d402b82ce0314305807280030ccc061800302c2000479c80328003030c001815302c605940b38081000200ac01ac04300f600d4033402b81ae010a000c0d30666030c001816109e6133c0a9816302ca059c0628073032e00ac2eb8045014a0002022c2bb1eea143c70c8ebb0b2e050c079400180e600ac000804c8057083c304872f05ba0b442c885971bf618e47888e5f0b51000602a80810bb6172c0158eb30e96182c4048597000238d42288dfa80370f3c00d402b809e3d0c024401b818e232a001c01b005601145dd805b02ce031403980eb0186037c7e1841f11960ccc02e8781141a018c14780030e1d018e1098e3080bb0a441458295200a1a0c2968dfa80b700ac0228bbb01be3f0c4658167097a2832022c02b0252059c06280730036030c199837b008a01d438d81d10bae176c3de820905160a5402d859d09662bfa02dc16502ce030c0fa80a301f1011601581230252059c06280730036057c061833302823f0c3818353083e036c72d809700b6113c1bc80f30b3237ec0d480e508860a545d7402b82ce0314039802b00c606747dd87e5001305940b380f5058a0022015ca050666059c062807301860eac6a4801b02be058c0a08a210f02175c2ed82e3039a00ac4658bbb00fa18dc14f80db015201142cb81af084e40141f786c10475011606380bd089a110481c402b82ce031403983330f020b4406183ab00360594056802b058a0b042ce806b01c62efc7da90888057059c062807306661e040e68a210bb617740b280090b3a12cc77482050e1d006e0b380c500e6006c25b8b190971006e0b380c500e6006c4658bbb022228340c5401b82ce0314039801b0d4216740158a0502c6364c0b28167015a030c19980a51f8203dc0e68089058205fc5e881b717c900ae0b380c500e6006c2ce802b03263c040b380c500e6006c2ce802b05160a5436a81931f8601fc076402b82ce0314039833314421e042ed81d11e023f0a00dc11502ce031403980c3066601f42a781230056006c3c081d11f861c0c20f80e48057059c05681650146058c0628073191e00ac55c8197008a017203ec16502ce02b40b1807c808b01ec15b803907ce0112004c0a700123fa207ccc991786321c2b48dd481ef0ccc06180c500e600e407c80f705a21d747e085d70576275c138841f01be3f0a07cc231075503de01c8333028219d403582bb13ae359a035c0c500e6065c5028fcd1632031403980c306663f0417182d1140a0eac6a48197177628c4035841700b603140398417119605040b1815f01ee09cc6b283fb0cb903de325861680d7232c06d806b131209cc36480c680d701ac77e80f281eb031474c807281e70f3405e88ca81e30f6c019408585e20c6419d877509fe16fc3bb8745209e258c04240ef8a02263a044c067011203dc02240ed8e9a3ba2075c5910d0a176c0c9858481d340f401940d18bfe33a200dc01b0e75016e1ec85ad06d1006e00d80e91bc60a2c031836f0b06160406380d10a12120426385090a3a016a068c13101d61204280805a803703a46f1828b00c610f47dd873b00361ed428085091b920a7c1ff80bb00e5006e14580631f76378c075813100360a2c03180eb026203a4212873b0a5610f470d8de315c61164734807f06c5006e0b2816700360342074cde30516018c09a8fbb02ce0314068c60500e5033620b80328197032c3058073191617fc64840cb8aee15c4106803e80ab0bc417d8054818f031c06680cb01a22d9a073c5dd030e00ca072ca190342069a070c16d0075037e03f803281b30cb415040bb8176155c2f885f519d103160b280c481af0ac404440d1819a0e1c5b940cd818e032c1ce838516d1032e1d0839f0375031e1c5905d07460e3465d40c5844e010a060c3b51c9502f605e861306ca1ad205fc70b1cea0f3a05ec613017a0e541be8b68817b2d7c1c48c9e817733b467585f919b102de27080ba811b091c6cd40778086087c01f404d815a017200dc5ed000a07d419980c3016e07341048d5f0066075c05e81570bda0f6c05090bf140635d405f8bcb19862e9c5bd804d00ee006c060808c816f02dc02140c18f5a1caa05fc5fb198a17ec1c78b80817b059c02d40bb882a147205bc2250139020e089803280fb00cc02e80670106010c03e803909220bc40f9804515461dda05ac3c11b3902ae1ca80aa800b001432040af800a21fa056c0050c9902ae002859a814f001478e40a5800a3d3a051c0051219027e0028cf8813b00144324095800a261a047c00508150226002889481070014480407d800a22aa03dc005122101ce002890a80cf0014416405d800a243a02dc00511a101560028994809f00144a14049800a2562022c0051455010e00289f6807f00144de403b800a23b201cc005146900d618c8c5e80670014019402f866a2e62016c755034600b44e68395195500b61d090808057))) (q (q (ReplayFast.packedGroup 6 0x2c8c8578757014e002c1b080a500ee0fa4036400980122d840038023014a2aac2c38d5f0349008e1bb8b4b0052028c2258b7f04fa2ce43868dc51c6e2cfc677803d16f9002601180350b0e010c00483770361002601a802d0086333459180a7001206f46224043805a009402180a5155606f46204043804a0ddc63480290146112c66a827d0e1a371471b8bc517fa33bc669803d84020a0c3518883011222ba014c37306e214ac0354023805a161c03f8025194d008601280170037182c0024011998600b45b540078066014c00380d31e7202da003c00700a600f406d8023006e00441f5804306c241cc295852d003600841ba8d5f06e201940148479000a014c07080bd015a02041628b4480230044388801a8087018402980430036013e71b804e8087018402990af0086333c5bb8049198101860298050807b014c01e80610eae2e5c027c605000900f6029803d0087010c027804d1979010e5b5804316e100f65bb803d000a01845cb875700a6181201eccc10092014c6674023812e01a45c44007800a00f40198007014e02a2003c05301a6001c8578022807b014c01e80328047014c01180d30105014e06680048023004404787568023014c3158029084a029c04b802109ba00441af87510016018a029cd7706b6014c1ae852b1aa6006a01ec06907e613440364007807a001c01e808d16ba00e45b3408d807a012402b8c9c80c7025c0318021001a051201dc08d007502de05b803a80f301e401d406380c600ea03bc077007502f650a803a816b03bc01d40b3883200ea057cb99007502b64a6803a8157138c01d40a99d4a00ea053c50100750296251803a814712c401d409f895e00ea04ec4ab00750266254803a812f137c01d4095896a00ea048c5030075021e282803a80db147401d406989c200ea002c8ef000300ec0008033082a01a403640018076001401980b7007605b404380010a06024403d40518e2a00ea002c03b010e0004002816d1c72014403d40918076014642288b9044a217c074805111e5001601d85ed0066021c00084150ae200142cf8113006602840708482800b00ec2b8803309c212d425880050122178c83985ad20ed024601d84e10ae20242049c1670075012e0b5803a804b146c01d4019819a006404b804b004900662cb85911d6a024c00c408f80161c42045cb8119ae01246624007809e010c0038b588103181406c85ea804302040108afd006a2972010c04f00422992040c08b14c101be040806e811b103427083c1078e147406984d11a99010602f87c900b900f601e8ca316b6013464d403d807a016c0208cb8807b2d9401e8b6c80fb015c5c040118a5601f4008837481172be40168b04811330d471b8bbb0a3d0206040803900922d8a040cb6b00ae328203fc07f195a00d4659407f80b2016c66f407d8a5a0d541ec407380ea182a037cca916e2010465e40698bfa0342017c07b00d200ec002c033000a2abc28184150e32290a002c033082a01bc0178661006616c428182d509c200141dd8719091a01f40b68073117a227c41f8631117501f6456884b120618c447c407382f202c411288630c32215a037c06f02da2c02037c5030066105438c8aaf148501a603d816700660cdc06280731bce01a420b852f00dd01ee019807f10da01ec2708415014201f448b818708260fdc2b883d503aa17aa03ec07d044e231a03fc07d0442231a03ec16d00f5000e001811280f32cc42ea873c80ef14046b44075881e00ca035c00b06c10146019832500ea08fc028806b02da22e440a8e090e2601dc52287430eea1ffc0468f7a80ef2964477407582d6209c03a889105fa0c9427f80771e861bf4151909b101d01de01980a10812172c52c818711dd01d60b688b880a31bdc04c88a505ee13fc0eb806b02da22e40288f2d054a252c3ba8e851e861f54312862d19fe0a042d5856300f20572035c16b104d019e30a857880c7137c059405f86f6023a02ec37b0689016e1cc88ca80b30e6c4654057872a232a02ac3931195013e1cf88ca809b0e3446540498712232a022c3871195010e1c288ca80830e0c465403f8702232a01ec37f119500e61be88ca806b0e8c465402d8742232a010c39d1195007e00f80aa802f153405a401585fa0082002c0150009001e1c888ca800b390c01f8007000a005c03987130065005e10f8016800f271401640058a0e27142158015000a001c5358e3b0996136c06a8e410d9a12b42ea82cd05b214dc01a802d805a010a01acc3b03e100b6057821b0129001e0028015005a001c0398225013a3b740194007938a0054003402d802a005e4e28042800f001c03940059c8600540028073138a01da002c00501aa39040168f2e800b005400b84ad09b6271402f800480571d1c009810a802f19fc06a8e4105ae0b34015801700ae035433f8e43002a2714368802d000900ae83a8f06802f390416682d701aa363446580150856271433f802b0da229dc0528016805b29ac045402b8ae241d429b85d50b4500560198507095602da009c01500260322011c02d07a2232a00bcc8b19060e4c64840098082359455583e91ad1001e062816e800700f40f640018666030c0b380c500e600047d4812b024a00cc20b8097002e0922000c167018a01cc066816502ce0314061833303ea000c00080a3000e) (ReplayFast.packedGroup 5 0x1084479843f0a622242003c04b0066038406680a9010e001c034801d00020024350800f01d214c4055860b007a034c15a82c706862d5a004c8f116320024003400f91d6211447988f5001a209a005cead054626a443c400181c2000403a800b00e2036c04d8032801701cc005803b0065002e039859900ea0004048807916320b140738bef01b600cc050818302e9000604880730b3201e458c82c50096164c05980e700ea002c0578bad05ae0b3416c802b0e8e004c7d68001001e02d46f24001800229447e6400b81ce002c0498746801701cc2c9800b0d1202e403a86070b3214d421c80670122012c05980e7001e000483080930055003e04880b300ea02b40678ac8801b13f4333832507ca301c6278c37101e204c3a28753002a056a005c0750c16181c2cc8af28013009400586cd012a02740518009001a003c6688b7100b200a4654400f802200a4007401180ae01545bd400f96c600b465a40098016025401286cd0022028c01080088017009400d80950066002c04e90af18f601ba006c09d0181002e019800d0016009400f80950146062c0188010801b002c051800d1b3e009401788ef0dee34b405d400d8016009400f80950021002e0498095014641cc01b800b001e003455580170d8e009406d80c9000a00647fd8174803f0274051809500510076053809900d90026004801f00720154661400999520024668401195ee004400e804916f500760228010800700cc001801c803f32a465080451969007600e803300a6044a00ec01d00a6027c05290af009d00760698053013e01bc0018032801300fc65e40038006072c002400386aa014c051809f0b4e16942b886068003000c00280090002025404f805301c2012c086860b058e0ad41de83b3003e2f8463f8c85003a150c02380f10ce2017200fc10d0bda007c5ef8c7d008e03c400e85ed00be1e7c3948e8a801317b40008095013e014c070804b021a182c16382b5077a2cec5a88b4f07c2150c01380408003027c000804b02190006001809500a600cc00280e103960ecc16382b500022f9a001c3bf01a609d4019400197023314004803300461c9c3b6800107b600d2000ccc50066002401187270eda0f6c01e80a1080e000c06d83bd017e000402f81ab18d100f677e820504e900d6000805f036a3102011c047003a3a2c004c009011600940048b81198a0134671400980122e0401a805b004500d603e8cd68047009467140098012008c6af8035035631ca01accb70066002401a8b23215e1d5c005907300ee0fa40284035962a2b842a68788804700245b08b790a9a15d40118d5306bd008e034854d14d2)) (q (ReplayFast.packedGroup 2 0x2435080030976363402580091596209a001c003000d002e0258009019a209c04988450016014407088eb1172003426c81fd11e5002e0198093108a01a4025882700120334474800f003a03840d988b910be277c4ce88a5112214c447980851d26002c543400f908a012c4138033000e123400488eb180e) (ReplayFast.packedGroup 1 0x280e1001601ec0198093000e00243508001000612ec6c6800d0a6222e442280b113d62292006c0070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25846 : (runProg 6 (evenMask 217) (s25846,get4 s25846 0) p25846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h46 h64 h72 h76 h80 h84 h88 h103 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have u20 := (R (R (R (R (R Z4944 u12 12) u39 39) u76 76) u84 84) u103 103)
  have good : Claims4 f s25846 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,Z5743,Z1167,Z1167⟩,⟨Z2044,(R (R Z7382 u64 64) u128 128),Z2044,Z2044⟩,Z2872⟩,⟨⟨Z247,(R (R Z4975 u12 12) u76 76),Z247,Z247⟩,⟨Z1376,Z6080,Z1376,Z1376⟩,⟨Z2236,Z7690,Z2236,Z2236⟩,Z3032⟩,⟨⟨Z502,(R (R Z5042 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1528 93),(R (R Z6626 u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2409 109),(R Z3258 u128 128)⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5309,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1821,(R (R (R Z6877 u64 64) u118 118) u128 128),Z1821,Z1821⟩,(R u113 Z2616 113),Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4910 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5798,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u45 Z2084 45),Z7519,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2947⟩,⟨⟨(R u72 Z289 72),(R (R Z4992 u12 12) u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1412,(R (R Z6232 u64 64) u128 128),Z1412,Z1412⟩,⟨(R Z2268 u12 12),(R (R Z7740 u64 64) u128 128),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3052⟩,⟨⟨(R Z536 u12 12),(R (R Z5065 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1567 29),(R Z6680 u118 118),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2491 49),Z3339⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R Z5485 u39 39) u103 103),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1837,(R (R Z7008 u64 64) u128 128),Z1837,Z1837⟩,(R Z2676 u84 84),Z3697⟩⟩,⟨⟨⟨Z88,(R (R Z4927 u12 12) u76 76),Z88,Z88⟩,⟨Z1310,Z5844,Z1310,Z1310⟩,⟨Z2164,(R (R Z7545 u64 64) u128 128),Z2164,Z2164⟩,Z2983⟩,⟨⟨(R u72 Z332 72),(R (R Z5008 u12 12) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6440,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2302 45),(R (R Z7781 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3086⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5142,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1733 u33 33),(R Z6801 u118 118),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u49 Z2527 49),Z3427⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z5577,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1860,(R (R Z7106 u64 64) u128 128),Z1860,Z1860⟩,Z2751,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4959 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1348,Z6002,Z1348,Z1348⟩,⟨Z2188,Z7582,Z2188,Z2188⟩,Z2999⟩,⟨⟨(R u1 Z415 1),(R (R Z5025 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1496 93),(R Z6552 u118 118),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z776,Z5222,Z776,Z776⟩,⟨(R Z1762 u97 97),(R Z6843 u118 118),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2579 49),Z3545⟩,⟨⟨Z1105,Z5668,Z1105,Z1105⟩,⟨Z1936,Z7240,Z1936,Z1936⟩,Z2831,Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3879,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1195 u88 88),(R (R Z5761 u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z7491,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z265,(R (R Z4979 u12 12) u76 76),Z265,Z265⟩,⟨Z1388,Z6120,Z1388,Z1388⟩,⟨Z2240,(R Z7707 u118 118),Z2240,Z2240⟩,Z3037⟩,⟨⟨(R Z506 u76 76),(R (R Z5046 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1533 93),(R Z6636 u118 118),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2421 109),Z3263⟩,⟨⟨Z936,Z5432,Z936,Z936⟩,⟨Z1825,Z6918,Z1825,Z1825⟩,Z2645,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4914 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5812,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u109 Z2116 109),Z7525,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2959⟩,⟨⟨Z298,(R (R Z4996 u12 12) u76 76),Z298,Z298⟩,⟨Z1417,(R (R Z6292 u64 64) u128 128),Z1417,Z1417⟩,⟨Z2273,(R (R Z7747 u64 64) u128 128),Z2273,Z2273⟩,Z3060⟩,⟨⟨Z555,Z5091,Z555,Z555⟩,⟨(R u93 Z1581 93),Z6696,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3359⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5499,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1847,Z7039,Z1847,Z1847⟩,(R Z2680 u84 84),Z3722⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4931 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,Z5864,Z1327,Z1327⟩,⟨Z2174,Z7550,Z2174,Z2174⟩,Z2987⟩,⟨⟨(R Z352 u103 103),(R (R Z5012 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1473 29),Z6504,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z7795 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3093⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5149 u39 39) u103 103),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1737 u33 33),Z6812,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2532 49),Z3456⟩,⟨⟨(R u29 Z1044 29),Z5613,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1865,(R (R Z7157 u64 64) u128 128),Z1865,Z1865⟩,Z2757,Z3787⟩⟩,⟨⟨⟨Z139,(R (R Z4963 u12 12) u76 76),Z139,Z139⟩,⟨Z1353,(R Z6012 u118 118),Z1353,Z1353⟩,⟨Z2198,(R Z7607 u118 118),Z2198,Z2198⟩,Z3006⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R (R Z6568 u64 64) u128 128),Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R (R (R Z7836 u64 64) u118 118) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5233,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6850,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u49 Z2589 49),Z3575⟩,⟨⟨(R Z1142 u88 88),Z5699,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1951,(R (R Z7247 u64 64) u128 128),Z1951,Z1951⟩,(R Z2838 u103 103),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1199 u88 88),Z5768,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u72 Z2069 72),(R Z7496 u118 118),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u49 Z2901 49)⟩,⟨⟨(R u72 Z276 72),(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1400,Z6144,Z1400,Z1400⟩,⟨Z2245,(R (R Z7722 u64 64) u128 128),Z2245,Z2245⟩,Z3044⟩,⟨⟨Z510,(R (R Z5050 u12 12) u76 76),Z510,Z510⟩,⟨Z1553,(R (R Z6650 u64 64) u128 128),Z1553,Z1553⟩,(R (R Z2456 u46 46) u64 64),Z3321⟩,⟨⟨Z979,(R (R Z5456 u39 39) u103 103),Z979,Z979⟩,⟨Z1829,Z6950,Z1829,Z1829⟩,Z2659,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4918 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1281 93),(R (R Z5824 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u97 97),Z7529,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2967⟩,⟨⟨(R Z321 u8 8),(R (R Z5000 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u20 Z1424 20),Z6408,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2280,(R (R Z7753 u64 64) u128 128),Z2280,Z2280⟩,Z3067⟩,⟨⟨(R Z559 u76 76),Z5100,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1592 93),(R (R Z6712 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2511 113),Z3382⟩,⟨⟨(R u20 Z999 20),(R (R Z5524 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1851,Z7085,Z1851,Z1851⟩,(R Z2731 u118 118),Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4936 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1335,Z5960,Z1335,Z1335⟩,⟨Z2179,Z7555,Z2179,Z2179⟩,Z2991⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5016 u12 12) u76 76),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1486 93),Z6520,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R (R Z7807 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u80 Z709 80),(R (R Z5168 u39 39) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1752,Z6831,Z1752,Z1752⟩,(R u113 Z2556 113),Z3463⟩,⟨⟨(R u93 Z1082 93),Z5634,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1870,Z7204,Z1870,Z1870⟩,Z2805,Z3797⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4967 u12 12) u76 76),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1357,(R (R Z6028 u64 64) u128 128),Z1357,Z1357⟩,⟨Z2212,(R (R Z7617 u64 64) u128 128),Z2212,Z2212⟩,Z3022⟩,⟨⟨Z465,(R (R (R (R Z5033 u12 12) u39 39) u76 76) u103 103),Z465,Z465⟩,⟨(R u29 Z1504 29),(R Z6584 u118 118),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2381,(R Z3207 u128 128)⟩,⟨⟨Z883,Z5254,Z883,Z883⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6862 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2602 113),Z3596⟩,⟨⟨(R Z1146 u118 118),Z5721,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z1971 u118 118),Z7311,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2843,Z3855⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4906 u12 12) u76 76),Z35,Z35⟩,⟨(R u24 Z1205 24),Z5786,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2073,Z7513,Z2073,Z2073⟩,(R u113 Z2933 113)⟩,⟨⟨(R u72 Z285 72),(R (R Z4988 u12 12) u76 76),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1408,Z6160,Z1408,Z1408⟩,⟨Z2253,(R (R Z7732 u64 64) u128 128),Z2253,Z2253⟩,Z3048⟩,⟨⟨Z525,(R (R Z5054 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 Z1557 29),Z6664,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3328⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5469,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1833,Z6957,Z1833,Z1833⟩,Z2666,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4923 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1293 93),(R (R Z5834 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,(R Z7534 u118 118),Z2151,Z2151⟩,Z2976⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1440,Z6424,Z1440,Z1440⟩,⟨(R Z2291 u76 76),Z7769,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z563 u76 76),Z5113,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1606,(R Z6743 u118 118),Z1606,Z1606⟩,Z2522,Z3417⟩,⟨⟨(R u20 Z1003 20),Z5555,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1855,Z7092,Z1855,Z1855⟩,Z2745,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4955 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,Z5992,Z1342,Z1342⟩,⟨Z2184,(R (R Z7563 u64 64) u128 128),Z2184,Z2184⟩,Z2995⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5020 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1490 93),Z6536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),(R (R Z7814 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z746 u16 16),Z5186,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1757,Z6839,Z1757,Z1757⟩,Z2575,Z3498⟩,⟨⟨(R u24 Z1096 24),Z5643,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7213,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2818,Z3814⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1363,Z6052,Z1363,Z1363⟩,⟨Z2229,(R (R Z7629 u64 64) u128 128),Z2229,Z2229⟩,Z3028⟩,⟨⟨(R Z483 u12 12),(R (R Z5038 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1508 29),Z6602,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2386 45),(R Z3232 u64 64)⟩,⟨⟨Z927,(R (R Z5289 u39 39) u103 103),Z927,Z927⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6869 u118 118),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2612 113),Z3616⟩,⟨⟨(R u24 Z1155 24),(R (R Z5728 u39 39) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1975 u118 118),(R (R Z7331 u64 64) u128 128),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2852,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1187,(R (R Z5753 u39 39) u103 103),Z1187,Z1187⟩,⟨Z2047,(R (R Z7387 u64 64) u128 128),Z2047,Z2047⟩,(R (R (R Z2888 u88 88) u118 118) u128 128)⟩,⟨⟨Z255,(R (R Z4976 u12 12) u76 76),Z255,Z255⟩,⟨Z1380,(R Z6084 u118 118),Z1380,Z1380⟩,⟨Z2237,(R (R Z7696 u64 64) u128 128),Z2237,Z2237⟩,Z3033⟩,⟨⟨Z503,(R (R Z5043 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1530 93),(R (R Z6628 u64 64) u128 128),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2411 109),(R Z3259 u128 128)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5311,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1822,(R (R Z6880 u64 64) u128 128),Z1822,Z1822⟩,(R u113 Z2617 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4911 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5799,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R Z2107 u33 33),(R (R Z7521 u64 64) u128 128),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2952⟩,⟨⟨Z291,(R (R Z4993 u12 12) u76 76),Z291,Z291⟩,⟨Z1413,Z6256,Z1413,Z1413⟩,⟨Z2269,Z7741,Z2269,Z2269⟩,Z3054⟩,⟨⟨Z550,Z5069,Z550,Z550⟩,⟨(R u29 Z1568 29),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2492 49),Z3351⟩,⟨⟨(R u20 Z991 20),(R (R Z5486 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1838,Z7009,Z1838,Z1838⟩,(R Z2677 u84 84),Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4928 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1321,Z5845,Z1321,Z1321⟩,⟨Z2165,Z7546,Z2165,Z2165⟩,Z2984⟩,⟨⟨(R u72 Z334 72),(R (R Z5009 u12 12) u76 76),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6444,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7786 u64 64) u128 128),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3087⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5143,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1734 u33 33),(R (R Z6805 u64 64) u128 128),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u49 Z2528 49),Z3451⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z5591,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1861,(R (R Z7127 u64 64) u128 128),Z1861,Z1861⟩,Z2752,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4960 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1349,Z6004,Z1349,Z1349⟩,⟨Z2189,(R (R Z7587 u64 64) u128 128),Z2189,Z2189⟩,Z3000⟩,⟨⟨(R u65 Z434 65),(R (R Z5026 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),Z6556,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z7826 u64 64) u118 118) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5225,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1763 u97 97),(R (R Z6847 u64 64) u128 128),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2586 49),Z3560⟩,⟨⟨(R u24 Z1107 24),(R (R Z5683 u39 39) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1937,Z7241,Z1937,Z1937⟩,(R Z2834 u103 103),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),(R (R Z5762 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2056 u8 8),Z7492,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R (R (R Z2892 u88 88) u118 118) u128 128)⟩,⟨⟨Z267,(R (R Z4980 u12 12) u76 76),Z267,Z267⟩,⟨Z1394,Z6128,Z1394,Z1394⟩,⟨Z2241,(R (R Z7711 u64 64) u128 128),Z2241,Z2241⟩,Z3038⟩,⟨⟨(R Z507 u76 76),(R (R Z5047 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1534 93),Z6640,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2424 109),Z3317⟩,⟨⟨(R u20 Z941 20),(R (R Z5435 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1826,Z6946,Z1826,Z1826⟩,(R u20 Z2646 20),Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4915 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1254,(R (R Z5818 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R Z7526 u118 118),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2962⟩,⟨⟨Z300,(R (R Z4997 u12 12) u76 76),Z300,Z300⟩,⟨(R u20 Z1418 20),Z6362,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2274,Z7748,Z2274,Z2274⟩,Z3061⟩,⟨⟨Z556,Z5092,Z556,Z556⟩,⟨(R u93 Z1583 93),(R (R Z6700 u64 64) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2506 113),Z3372⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5501,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1848,Z7054,Z1848,Z1848⟩,(R u49 Z2682 49),Z3725⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4933 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1328,Z5866,Z1328,Z1328⟩,⟨Z2176,(R (R Z7551 u64 64) u128 128),Z2176,Z2176⟩,Z2988⟩,⟨⟨(R u72 Z380 72),(R (R (R (R Z5013 u12 12) u39 39) u76 76) u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1483 29),Z6508,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z7797,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3094⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5153,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1749,(R Z6813 u118 118),Z1749,Z1749⟩,(R u113 Z2550 113),Z3458⟩,⟨⟨(R Z1065 u17 17),Z5621,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1866,(R (R Z7162 u64 64) u128 128),Z1866,Z1866⟩,Z2787,Z3793⟩⟩,⟨⟨⟨Z141,(R (R Z4964 u12 12) u76 76),Z141,Z141⟩,⟨Z1354,Z6016,Z1354,Z1354⟩,⟨Z2199,(R (R Z7611 u64 64) u128 128),Z2199,Z2199⟩,Z3009⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5030 u12 12) u39 39) u76 76) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),Z6572,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R (R Z7839 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5239 u39 39) u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1789 u33 33),(R (R Z6855 u64 64) u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2590 49),Z3589⟩,⟨⟨(R (R Z1143 u88 88) u118 118),Z5701,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1957,(R (R Z7277 u64 64) u128 128),Z1957,Z1957⟩,(R Z2839 u103 103),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,Z5770,Z1200,Z1200⟩,⟨Z2070,Z7498,Z2070,Z2070⟩,(R u49 Z2907 49)⟩,⟨⟨(R u72 Z277 72),(R (R Z4985 u12 12) u76 76),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1402,Z6148,Z1402,Z1402⟩,⟨Z2247,(R (R (R Z7726 u64 64) u118 118) u128 128),Z2247,Z2247⟩,Z3045⟩,⟨⟨(R Z511 u76 76),(R (R Z5051 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z6652 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2457 u16 16) u46 46),Z3323⟩,⟨⟨Z980,Z5457,Z980,Z980⟩,⟨Z1830,Z6952,Z1830,Z1830⟩,Z2660,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4919 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),(R (R Z5827 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R (R Z7530 u64 64) u128 128),Z2136,Z2136⟩,Z2970⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5001 u12 12) u76 76),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1426,Z6412,Z1426,Z1426⟩,⟨Z2282,(R Z7754 u118 118),Z2282,Z2282⟩,Z3068⟩,⟨⟨(R Z560 u76 76),Z5101,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),(R (R Z6730 u64 64) u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2512 113),Z3384⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z5526,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1852,Z7086,Z1852,Z1852⟩,Z2736,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4952 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1336,Z5968,Z1336,Z1336⟩,⟨Z2180,(R (R Z7556 u64 64) u128 128),Z2180,Z2180⟩,Z2992⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5017 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1487 93),Z6528,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R Z7808 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z714,(R (R Z5169 u39 39) u103 103),Z714,Z714⟩,⟨Z1753,Z6832,Z1753,Z1753⟩,(R u113 Z2557 113),Z3465⟩,⟨⟨(R u93 Z1083 93),Z5635,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1894 u33 33) u39 39),Z7205,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R Z2810 u39 39),Z3799⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4968 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1358,Z6036,Z1358,Z1358⟩,⟨Z2223,(R Z7618 u118 118),Z2223,Z2223⟩,Z3023⟩,⟨⟨Z466,(R (R (R (R Z5034 u12 12) u39 39) u76 76) u103 103),Z466,Z466⟩,⟨(R u29 Z1505 29),Z6588,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2382,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u20 Z894 20),Z5261,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6863,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2603 113),Z3613⟩,⟨⟨(R (R Z1147 u88 88) u118 118),(R (R Z5725 u39 39) u103 103),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1972,Z7313,Z1972,Z1972⟩,(R u24 Z2844 24),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4907 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5787,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u72 Z2075 72),Z7515,(R u72 Z2075 72),(R u72 Z2075 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z286 72),(R (R Z4989 u12 12) u76 76),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1409,Z6184,Z1409,Z1409⟩,⟨Z2254,Z7733,Z2254,Z2254⟩,Z3049⟩,⟨⟨Z528,(R (R Z5055 u12 12) u76 76),Z528,Z528⟩,⟨(R u29 Z1564 29),Z6668,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u80 Z2479 80),Z3331⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5476,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1834,(R (R Z6958 u64 64) u128 128),Z1834,Z1834⟩,Z2668,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4924 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1299 93),(R (R Z5835 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2152,Z7536,Z2152,Z2152⟩,Z2978⟩,⟨⟨(R u72 Z328 72),(R (R Z5005 u12 12) u76 76),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1443,Z6428,Z1443,Z1443⟩,⟨(R Z2292 u76 76),Z7770,(R Z2292 u76 76),(R Z2292 u76 76)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5130 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6753,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2523 49),Z3418⟩,⟨⟨(R u20 Z1004 20),(R (R Z5560 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1856,Z7093,Z1856,Z1856⟩,Z2748,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4956 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,Z5996,Z1343,Z1343⟩,⟨Z2185,(R (R Z7565 u64 64) u128 128),Z2185,Z2185⟩,Z2996⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1492 93),Z6540,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R (R Z7816 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z747 u16 16),Z5211,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1759 u97 97),Z6840,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2576 49),Z3501⟩,⟨⟨(R u24 Z1098 24),Z5644,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1924,(R (R Z7214 u64 64) u128 128),Z1924,Z1924⟩,Z2820,Z3816⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4972 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1368,Z6064,Z1368,Z1368⟩,⟨Z2231,(R (R Z7631 u64 64) u128 128),Z2231,Z2231⟩,Z3029⟩,⟨⟨Z491,(R (R Z5039 u12 12) u76 76),Z491,Z491⟩,⟨(R u29 Z1509 29),Z6604,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 Z2394 45),(R Z3234 u64 64)⟩,⟨⟨Z928,(R (R Z5290 u39 39) u103 103),Z928,Z928⟩,⟨Z1818,(R (R Z6873 u64 64) u128 128),Z1818,Z1818⟩,(R u113 Z2613 113),Z3618⟩,⟨⟨(R u24 Z1156 24),(R (R Z5729 u39 39) u103 103),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z1976 u118 118),(R (R Z7352 u64 64) u128 128),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u24 Z2853 24),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1192,Z5754,Z1192,Z1192⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z7397 u64 64) u128 128),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R (R Z2889 u88 88) u118 118)⟩,⟨⟨Z256,(R (R Z4977 u12 12) u76 76),Z256,Z256⟩,⟨Z1381,Z6092,Z1381,Z1381⟩,⟨Z2238,Z7697,Z2238,Z2238⟩,Z3034⟩,⟨⟨Z504,(R (R Z5044 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1531 93),Z6630,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2412 109),(R Z3260 u128 128)⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5312,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1823,(R (R Z6882 u64 64) u128 128),Z1823,Z1823⟩,Z2626,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4912 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1216 24),Z5807,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2110 109),Z7522,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2953⟩,⟨⟨Z292,(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),Z292,Z292⟩,⟨Z1414,Z6260,Z1414,Z1414⟩,⟨Z2270,Z7742,Z2270,Z2270⟩,Z3055⟩,⟨⟨Z551,Z5071,Z551,Z551⟩,⟨(R u29 Z1569 29),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2496 49),Z3352⟩,⟨⟨(R u20 Z992 20),Z5490,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1845,(R (R Z7021 u64 64) u128 128),Z1845,Z1845⟩,(R Z2678 u84 84),Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1322,Z5854,Z1322,Z1322⟩,⟨Z2170,(R Z7547 u118 118),Z2170,Z2170⟩,Z2985⟩,⟨⟨Z340,(R (R Z5010 u12 12) u76 76),Z340,Z340⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z6448 u64 64) u128 128),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2313 109),(R (R (R Z7790 u64 64) u118 118) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3088⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5144,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1735 u33 33),Z6807,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2530 49),Z3452⟩,⟨⟨(R u20 Z1009 20),Z5604,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1863,(R Z7147 u118 118),Z1863,Z1863⟩,Z2754,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4961 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1350,Z6006,Z1350,Z1350⟩,⟨Z2193,(R (R Z7604 u64 64) u128 128),Z2193,Z2193⟩,Z3004⟩,⟨⟨(R u65 Z440 65),(R (R Z5027 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),Z6560,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),(R (R Z7831 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5227 u39 39) u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1765,Z6848,Z1765,Z1765⟩,(R u49 Z2587 49),Z3564⟩,⟨⟨(R u24 Z1111 24),Z5693,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1940,Z7242,Z1940,Z1940⟩,(R Z2836 u103 103),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),(R (R Z5764 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2067,Z7494,Z2067,Z2067⟩,Z2893⟩,⟨⟨(R Z270 u8 8),(R (R Z4981 u12 12) u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1395,Z6136,Z1395,Z1395⟩,⟨Z2242,Z7712,Z2242,Z2242⟩,Z3042⟩,⟨⟨(R Z508 u76 76),(R (R Z5048 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1535 93),Z6644,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2435,Z3319⟩,⟨⟨(R u20 Z943 20),Z5453,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1827,Z6948,Z1827,Z1827⟩,(R u20 Z2647 20),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4916 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),(R (R Z5819 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z7527,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2964⟩,⟨⟨Z314,(R (R Z4998 u12 12) u76 76),Z314,Z314⟩,⟨Z1420,Z6364,Z1420,Z1420⟩,⟨Z2276,(R Z7749 u118 118),Z2276,Z2276⟩,Z3062⟩,⟨⟨Z557,(R (R Z5094 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1590 93),(R (R Z6708 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2507 113),Z3373⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5507,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1849,Z7082,Z1849,Z1849⟩,(R u113 Z2719 113),Z3726⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4934 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1329,Z5867,Z1329,Z1329⟩,⟨Z2177,(R Z7552 u118 118),Z2177,Z2177⟩,Z2989⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5014 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1484 93),Z6512,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R Z7798 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3098⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5154,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1750,(R (R Z6817 u64 64) u128 128),Z1750,Z1750⟩,(R u113 Z2551 113),Z3460⟩,⟨⟨(R u93 Z1070 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,(R (R Z7169 u64 64) u128 128),Z1867,Z1867⟩,Z2796,Z3794⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4965 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1355,Z6020,Z1355,Z1355⟩,⟨Z2205,Z7612,Z2205,Z2205⟩,Z3011⟩,⟨⟨Z455,(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),Z455,Z455⟩,⟨(R u29 Z1502 29),Z6576,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z7845 u64 64) u118 118) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5246,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6856,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u49 Z2591 49),Z3591⟩,⟨⟨(R (R Z1144 u88 88) u118 118),(R (R Z5709 u39 39) u103 103),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1963,(R (R Z7282 u64 64) u128 128),Z1963,Z1963⟩,Z2840,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5775,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u72 Z2071 72),(R (R Z7500 u64 64) u128 128),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u113 Z2921 113)⟩,⟨⟨Z282,(R (R Z4986 u12 12) u76 76),Z282,Z282⟩,⟨Z1406,(R Z6152 u118 118),Z1406,Z1406⟩,⟨Z2248,(R (R Z7729 u64 64) u128 128),Z2248,Z2248⟩,Z3046⟩,⟨⟨Z512,(R (R Z5052 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1555 29),(R Z6656 u118 118),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3326⟩,⟨⟨Z981,Z5459,Z981,Z981⟩,⟨Z1831,Z6953,Z1831,Z1831⟩,Z2662,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4920 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),(R (R Z5829 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2146,Z7532,Z2146,Z2146⟩,Z2973⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5002 u12 12) u76 76),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u20 Z1428 20),Z6416,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2285,(R (R Z7758 u64 64) u128 128),Z2285,Z2285⟩,Z3072⟩,⟨⟨(R Z561 u76 76),Z5102,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1594 93),Z6735,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2515 113),Z3385⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z5537,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1853,Z7088,Z1853,Z1853⟩,Z2742,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4953 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1337,Z5980,Z1337,Z1337⟩,⟨Z2182,(R (R (R Z7560 u64 64) u118 118) u128 128),Z2182,Z2182⟩,Z2993⟩,⟨⟨(R u72 Z392 72),(R (R Z5018 u12 12) u76 76),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1488 93),(R (R Z6530 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R Z7809 u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3102⟩,⟨⟨Z722,(R (R Z5170 u39 39) u103 103),Z722,Z722⟩,⟨Z1755,Z6833,Z1755,Z1755⟩,(R u113 Z2558 113),Z3495⟩,⟨⟨(R Z1091 u81 81),Z5636,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1905 109),Z7206,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2815,Z3811⟩⟩,⟨⟨⟨Z194,(R (R Z4969 u12 12) u76 76),Z194,Z194⟩,⟨Z1359,Z6045,Z1359,Z1359⟩,⟨Z2224,(R (R Z7622 u64 64) u128 128),Z2224,Z2224⟩,Z3024⟩,⟨⟨Z476,(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),Z476,Z476⟩,⟨(R u29 Z1506 29),Z6596,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2383 45),(R Z3209 u118 118)⟩,⟨⟨(R Z908 u17 17),(R (R Z5269 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6864 u118 118),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2604 113),Z3614⟩,⟨⟨Z1148,(R (R Z5726 u39 39) u103 103),Z1148,Z1148⟩,⟨(R Z1973 u118 118),Z7314,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2846,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4908 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R Z5792 u39 39) u103 103),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u72 Z2076 72),Z7516,(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z2942⟩,⟨⟨(R u72 Z287 72),(R (R Z4990 u12 12) u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1410,Z6212,Z1410,Z1410⟩,⟨Z2259,Z7734,Z2259,Z2259⟩,Z3050⟩,⟨⟨Z530,(R (R Z5056 u12 12) u76 76),Z530,Z530⟩,⟨(R u29 Z1565 29),(R (R Z6672 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2482 u128 128),Z3333⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5477,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1835,(R (R Z6970 u64 64) u128 128),Z1835,Z1835⟩,Z2671,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4925 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1304 u81 81),(R (R Z5836 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2156,Z7537,Z2156,Z2156⟩,Z2979⟩,⟨⟨(R u72 Z329 72),(R (R Z5006 u12 12) u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1446,(R Z6432 u118 118),Z1446,Z1446⟩,⟨(R Z2293 u76 76),(R (R Z7775 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5137,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u49 Z2524 49),Z3422⟩,⟨⟨(R u20 Z1005 20),(R (R Z5561 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1858,(R (R Z7094 u64 64) u128 128),Z1858,Z1858⟩,Z2749,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4957 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,Z5998,Z1345,Z1345⟩,⟨Z2186,(R (R Z7566 u64 64) u128 128),Z2186,Z2186⟩,Z2997⟩,⟨⟨(R u1 Z408 1),(R (R Z5022 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z6544,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z748 u16 16),(R (R Z5214 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1760 u97 97),Z6841,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2577 49),Z3506⟩,⟨⟨(R u24 Z1099 24),Z5645,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1927,(R (R Z7226 u64 64) u128 128),Z1927,Z1927⟩,Z2822,Z3818⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4973 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,Z6074,Z1369,Z1369⟩,⟨Z2232,Z7688,Z2232,Z2232⟩,Z3030⟩,⟨⟨Z492,(R (R Z5040 u12 12) u76 76),Z492,Z492⟩,⟨(R u29 Z1510 29),Z6606,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2395 45),(R Z3235 u64 64)⟩,⟨⟨Z929,Z5302,Z929,Z929⟩,⟨Z1819,(R Z6874 u118 118),Z1819,Z1819⟩,(R u113 Z2614 113),Z3619⟩,⟨⟨(R u24 Z1158 24),(R (R Z5730 u39 39) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2030,(R Z7372 u118 118),Z2030,Z2030⟩,(R u24 Z2856 24),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1193,Z5757,Z1193,Z1193⟩,⟨(R (R Z2054 u8 8) u39 39),Z7490,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R (R (R Z2890 u88 88) u118 118) u128 128)⟩,⟨⟨Z264,(R (R Z4978 u12 12) u76 76),Z264,Z264⟩,⟨Z1383,Z6096,Z1383,Z1383⟩,⟨Z2239,(R (R Z7704 u64 64) u128 128),Z2239,Z2239⟩,Z3035⟩,⟨⟨Z505,(R (R Z5045 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1532 93),Z6632,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2420 109),(R Z3261 u128 128)⟩,⟨⟨(R Z934 u81 81),Z5426,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1824,Z6903,Z1824,Z1824⟩,Z2628,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5809,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u109 Z2115 109),Z7524,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2958⟩,⟨⟨Z293,(R (R Z4995 u12 12) u76 76),Z293,Z293⟩,⟨(R u20 Z1415 20),Z6272,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2271,(R Z7743 u118 118),Z2271,Z2271⟩,Z3056⟩,⟨⟨Z554,Z5072,Z554,Z554⟩,⟨(R u93 Z1580 93),Z6692,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2499 49),Z3353⟩,⟨⟨(R u20 Z993 20),Z5493,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1846,(R (R Z7026 u64 64) u128 128),Z1846,Z1846⟩,(R Z2679 u84 84),Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4930 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1323,Z5856,Z1323,Z1323⟩,⟨Z2171,Z7548,Z2171,Z2171⟩,Z2986⟩,⟨⟨Z343,(R (R Z5011 u12 12) u76 76),Z343,Z343⟩,⟨(R (R Z1465 u76 76) u84 84),Z6496,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2314 109),(R (R Z7793 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3092⟩,⟨⟨Z671,Z5146,Z671,Z671⟩,⟨(R Z1736 u33 33),Z6808,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2531 49),Z3454⟩,⟨⟨Z1042,(R (R Z5609 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1864,(R (R Z7151 u64 64) u128 128),Z1864,Z1864⟩,Z2755,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4962 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1351,Z6008,Z1351,Z1351⟩,⟨Z2197,Z7606,Z2197,Z2197⟩,Z3005⟩,⟨⟨(R u65 Z441 65),(R (R Z5028 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),Z6564,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R (R Z7832 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3158⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5232,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6849,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u49 Z2588 49),Z3566⟩,⟨⟨Z1127,Z5697,Z1127,Z1127⟩,⟨Z1943,(R Z7243 u118 118),Z1943,Z1943⟩,(R Z2837 u103 103),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),(R (R Z5765 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2068,Z7495,Z2068,Z2068⟩,(R u49 Z2895 49)⟩,⟨⟨(R u72 Z275 72),(R (R Z4982 u12 12) u76 76),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1396,Z6140,Z1396,Z1396⟩,⟨Z2243,(R (R Z7717 u64 64) u128 128),Z2243,Z2243⟩,Z3043⟩,⟨⟨(R Z509 u76 76),(R (R Z5049 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1536 93),Z6648,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2440,Z3320⟩,⟨⟨(R Z962 u17 17),Z5455,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1828,Z6949,Z1828,Z1828⟩,Z2649,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4917 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1278 u17 17),(R (R Z5822 u39 39) u103 103),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2128 109),Z7528,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2965⟩,⟨⟨Z317,(R (R Z4999 u12 12) u76 76),Z317,Z317⟩,⟨(R u20 Z1422 20),(R (R Z6400 u64 64) u128 128),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2279,Z7751,Z2279,Z2279⟩,Z3066⟩,⟨⟨Z558,Z5099,Z558,Z558⟩,⟨(R u93 Z1591 93),(R (R Z6710 u64 64) u128 128),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2508 113),Z3375⟩,⟨⟨(R u20 Z997 20),Z5508,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1850,Z7084,Z1850,Z1850⟩,(R u113 Z2720 113),Z3729⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4935 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1330,Z5956,Z1330,Z1330⟩,⟨Z2178,Z7553,Z2178,Z2178⟩,Z2990⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5015 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1485 93),(R Z6516 u118 118),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R (R Z7802 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u80 Z708 80),(R (R Z5165 u39 39) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1751,Z6829,Z1751,Z1751⟩,(R u113 Z2552 113),Z3462⟩,⟨⟨(R u93 Z1077 93),Z5633,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1869,Z7202,Z1869,Z1869⟩,Z2802,Z3795⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4966 u12 12) u76 76),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1356,Z6024,Z1356,Z1356⟩,⟨Z2209,(R Z7613 u118 118),Z2209,Z2209⟩,Z3018⟩,⟨⟨Z459,(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),Z459,Z459⟩,⟨(R u29 Z1503 29),Z6580,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),(R (R (R Z7848 u64 64) u118 118) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5250 u39 39) u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1799,Z6857,Z1799,Z1799⟩,Z2600,Z3595⟩,⟨⟨(R (R Z1145 u88 88) u118 118),Z5713,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1968,Z7310,Z1968,Z1968⟩,Z2841,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4904 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z1203 24),Z5780,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u72 Z2072 72),Z7512,(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u72 Z284 72),(R (R Z4987 u12 12) u76 76),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1407,Z6156,Z1407,Z1407⟩,⟨Z2250,(R (R Z7731 u64 64) u128 128),Z2250,Z2250⟩,Z3047⟩,⟨⟨Z524,(R (R Z5053 u12 12) u76 76),Z524,Z524⟩,⟨(R u29 Z1556 29),Z6660,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3327⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5460,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1832,Z6955,Z1832,Z1832⟩,Z2665,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4922 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1292 93),(R (R Z5833 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,Z7533,Z2150,Z2150⟩,Z2975⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z5003 u12 12) u76 76),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u20 Z1431 20),Z6420,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R Z2290 u76 76),(R (R (R Z7762 u64 64) u118 118) u128 128),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z562 u76 76),Z5112,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1595 93),Z6742,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3390⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R Z5543 u39 39) u103 103),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1854,Z7089,Z1854,Z1854⟩,Z2743,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4954 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,Z5988,Z1341,Z1341⟩,⟨Z2183,Z7562,Z2183,Z2183⟩,Z2994⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5019 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1489 93),(R (R Z6532 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z7811 u64 64) u118 118) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z724,(R (R Z5171 u39 39) u103 103),Z724,Z724⟩,⟨Z1756,(R (R Z6838 u64 64) u128 128),Z1756,Z1756⟩,(R Z2574 u118 118),Z3496⟩,⟨⟨Z1095,Z5637,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z7209,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2817,Z3813⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4970 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z6047,Z1360,Z1360⟩,⟨Z2225,(R (R (R Z7626 u64 64) u118 118) u128 128),Z2225,Z2225⟩,Z3026⟩,⟨⟨Z478,(R (R Z5036 u12 12) u76 76),Z478,Z478⟩,⟨(R u29 Z1507 29),(R (R Z6600 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2385 45),Z3211⟩,⟨⟨Z926,(R (R Z5286 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1815 u97 97),(R (R Z6868 u64 64) u128 128),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2605 113),Z3615⟩,⟨⟨(R u24 Z1154 24),(R (R Z5727 u39 39) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1974 u118 118),(R (R Z7319 u64 64) u128 128),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u24 Z2850 24),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4909 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1210 24),(R (R Z5793 u39 39) u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2077 u103 103),Z7518,(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2946⟩,⟨⟨(R u72 Z288 72),(R (R Z4991 u12 12) u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1411,(R Z6216 u118 118),Z1411,Z1411⟩,⟨(R Z2266 u12 12),Z7735,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3051⟩,⟨⟨Z531,Z5058,Z531,Z531⟩,⟨(R u29 Z1566 29),(R Z6676 u118 118),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2490 49),Z3337⟩,⟨⟨(R Z988 u81 81),(R (R Z5482 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1836,(R (R Z6991 u64 64) u128 128),Z1836,Z1836⟩,Z2675,Z3696⟩⟩,⟨⟨⟨Z87,(R (R Z4926 u12 12) u76 76),Z87,Z87⟩,⟨Z1307,(R (R Z5837 u39 39) u103 103),Z1307,Z1307⟩,⟨(R Z2159 u46 46),(R (R Z7538 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z2982⟩,⟨⟨(R u72 Z331 72),(R (R Z5007 u12 12) u76 76),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1452,Z6436,Z1452,Z1452⟩,⟨(R Z2294 u76 76),Z7776,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3080⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5141,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1723,(R Z6774 u118 118),Z1723,Z1723⟩,(R u49 Z2525 49),Z3424⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5562 u39 39) u103 103),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1859,Z7101,Z1859,Z1859⟩,Z2750,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1347,Z6000,Z1347,Z1347⟩,⟨Z2187,Z7578,Z2187,Z2187⟩,Z2998⟩,⟨⟨(R u1 Z414 1),(R (R Z5023 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1495 93),Z6548,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R Z7818 u118 118),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z757 80),Z5221,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1761 u97 97),Z6842,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2578 49),Z3521⟩,⟨⟨Z1101,(R (R Z5664 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1934,Z7238,Z1934,Z1934⟩,Z2828,Z3820⟩⟩,⟨⟨⟨Z244,(R (R Z4974 u12 12) u76 76),Z244,Z244⟩,⟨Z1370,Z6076,Z1370,Z1370⟩,⟨Z2235,Z7689,Z2235,Z2235⟩,Z3031⟩,⟨⟨Z495,(R (R Z5041 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1527 93),Z6608,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 Z2398 45),Z3237⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5307,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1820,(R Z6875 u118 118),Z1820,Z1820⟩,(R u113 Z2615 113),Z3620⟩,⟨⟨Z1164,Z5734,Z1164,Z1164⟩,⟨Z2041,(R (R Z7376 u64 64) u128 128),Z2041,Z2041⟩,(R u24 Z2859 24),Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25846 ok25846)
