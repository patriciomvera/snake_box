import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s23444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087211598) (lf 57349) (lf 57349)) (node (lf 15906218125) (lf 1008905280631341108) (lf 15906218125) (lf 15906218125)) (node (lf 8929188018558074372242) (lf 9002839847275296391180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 135805122822326)) (node (node (lf 1138699) (lf 12885426192) (lf 1138699) (lf 1138699)) (node (lf 135802102669463) (lf 116556286296142) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369933) (lf 1062963871335940118) (lf 8389369933) (lf 8389369933)) (lf 3375385)) (node (node (lf 5704425477) (lf 9298167905236374257692) (lf 5704425477) (lf 5704425477)) (node (lf 16980091053) (lf 1130531059751780372) (lf 16980091053) (lf 16980091053)) (lf 15369543845) (lf 3539277)) (node (node (lf 12953313437) (lf 7896125292435443646508) (lf 12953313437) (lf 12953313437)) (node (lf 14027399367) (lf 1108015261108060268) (lf 14027399367) (lf 14027399367)) (lf 9298226494919463764140) (lf 783715955829489692))) (node (node (node (lf 1089541) (lf 16107044931) (lf 1089541) (lf 1089541)) (node (lf 12953444525) (lf 8855446061760190873654) (lf 12953444525) (lf 12953444525)) (node (lf 134704470204565) (lf 936838891976294414) (lf 134704470204565) (lf 134704470204565)) (lf 2072827)) (node (node (lf 81000833945388945089052676) (lf 983056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639543) (lf 14228062292) (lf 8120639543) (lf 8120639543)) (node (lf 6375989279) (lf 1098992669294493732) (lf 6375989279) (lf 6375989279)) (lf 3522847)) (node (node (lf 5838921751) (lf 7822230222052832739358) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 114360216412196) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 3391835)) (node (node (lf 10773348923200854310916) (lf 1135001672419835948) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772262603) (lf 9076464691784659927048) (lf 15772262603) (lf 15772262603)) (lf 1657386792662171752) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 774706000279355408) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 936831195797438484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389533793)) (node (node (lf 43433863667727) (lf 95667980976156) (lf 43433863667727) (lf 43433863667727)) (node (lf 516139) (lf 1130481580922486792) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 1107999869891428408) (lf 1925349) (lf 1925349)) (lf 3457327)) (node (node (lf 153933104447496) (lf 86869472296990) (lf 153933104447496) (lf 153933104447496)) (node (lf 55531042086981) (lf 1130533261190987832) (lf 55531042086981) (lf 55531042086981)) (lf 15638241481) (lf 3342697)) (node (node (lf 1368229) (lf 112161863598126) (lf 1368229) (lf 1368229)) (node (lf 121510062301381) (lf 1044949471886901256) (lf 121510062301381) (lf 121510062301381)) (lf 16309182643) (lf 107214061633582))) (node (node (node (lf 10134560903) (lf 1135002771930857488) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 13422755912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 8707908119275567382548) (lf 2056413) (lf 2056413)) (lf 3383707)) (node (node (lf 149534722326536) (lf 109961632350236) (lf 149534722326536) (lf 149534722326536)) (node (lf 1548349) (lf 1130504670935449612) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1062977069367787624) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 10478164998020038606860) (lf 7527082324569524437036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1035945575462789314) (lf 1130537660177088582) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104396091627) (lf 3416479)) (node (node (lf 1044936279761125512) (lf 100067638165556) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12322920480632667160590) (lf 8559955859918876213260) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1103514964915290292) (lf 12885450816)))) (node (node (node (node (lf 1204357) (lf 1080980469741125716) (lf 1204357) (lf 1204357)) (node (lf 34637770711055) (lf 12080578612) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135043605) (lf 9076680866765797359628) (lf 64327135043605) (lf 64327135043605)) (lf 66528440393785)) (node (node (lf 11476770955) (lf 13690830864) (lf 11476770955) (lf 11476770955)) (node (lf 135801968320663) (lf 131949449314382) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 9003056025554968707094) (lf 15101305037) (lf 15101305037)) (lf 3522841)) (node (node (lf 99516339626117) (lf 131951865233436) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592311) (lf 1130538756333289492) (lf 4362592311) (lf 4362592311)) (lf 7047274567) (lf 3375445)) (node (node (lf 12886196380) (lf 11543363628) (lf 12886196380) (lf 12886196380)) (node (lf 13490512009) (lf 5460866824533992112136) (lf 13490512009) (lf 13490512009)) (lf 62129856700463) (lf 918823944650850332))) (node (node (node (lf 4630585349) (lf 1597560) (lf 4630585349) (lf 4630585349)) (node (lf 1581229) (lf 12214796342) (lf 1581229) (lf 1581229)) (node (lf 12618104422856248672278) (lf 9002839848374808018958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566573)) (node (node (lf 918820095354028164) (lf 7526983236581629083676) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8120705081) (lf 14362280022) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 936856485773213734) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 100615985488007) (lf 819742001653530654) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581241) (lf 1130511269750145062) (lf 1581241) (lf 1581241)) (lf 15503777959) (lf 3318163)) (node (node (lf 12148056197) (lf 98967723868206) (lf 12148056197) (lf 12148056197)) (node (lf 59928551661581) (lf 6125057697579801018376) (lf 59928551661581) (lf 59928551661581)) (lf 16175194345) (lf 878300894926897196))) (node (node (node (lf 7231862348606289805445) (lf 10603446288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987297813) (lf 1080969471739166784) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159665344712) (lf 7305739396888977145876) (lf 123159665344712) (lf 123159665344712)) (lf 8121098305)) (node (node (lf 96217938911367) (lf 810733702887145500) (lf 96217938911367) (lf 96217938911367)) (node (lf 1007659) (lf 1130504670667014152) (lf 1007659) (lf 1007659)) (node (lf 1925351) (lf 1044949475913433156) (lf 1925351) (lf 1925351)) (lf 3506485)) (node (node (lf 237595) (lf 9298113863140357341214) (lf 237595) (lf 237595)) (node (lf 125907840344261) (lf 1130512371275055172) (lf 125907840344261) (lf 125907840344261)) (lf 7449976939) (lf 3539313)) (node (node (lf 1908903) (lf 8265096203806836424750) (lf 1908903) (lf 1908903)) (node (lf 121509793800333) (lf 1107999866670202888) (lf 121509793800333) (lf 121509793800333)) (lf 68727597867061) (lf 1008905283517022260))) (node (node (node (lf 11208351879) (lf 954862082686615568) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424645268) (lf 8855392030659290234956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 9076861015148939018260) (lf 1728715) (lf 1728715)) (lf 3326217)) (node (node (lf 5570207763) (lf 918820093944234012) (lf 5570207763) (lf 5570207763)) (node (lf 8389140541) (lf 1130531059214909452) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 1108015264664830060) (lf 7852564549) (lf 7852564549)) (lf 3162439)) (node (node (lf 12684861581) (lf 7084369473998944649260) (lf 12684861581) (lf 12684861581)) (node (lf 1035945575395639430) (lf 129756331991148) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104396091621) (lf 85766403489808)) (node (node (lf 1417261) (lf 864790092555223092) (lf 1417261) (lf 1417261)) (node (lf 132505178579145) (lf 936831195260567564) (lf 132505178579145) (lf 132505178579145)) (lf 66528440148023) (lf 1135017065582231619)))) (node (node (node (node (lf 1204359) (lf 1080981565829988419) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 9298023804341949300790) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262509764628) (lf 1098992667683880972) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8121131113)) (node (node (lf 13624500363) (lf 116556286296080) (lf 13624500363) (lf 13624500363)) (node (lf 9076626847213796245654) (lf 16912449614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 9076897045045469675542) (lf 14832803997) (lf 14832803997)) (lf 3473693)) (node (node (lf 954862087519248530) (lf 7527046288075924013086) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228309023) (lf 1130512368188047382) (lf 4228309023) (lf 4228309023)) (lf 7986798663) (lf 3539285)) (node (node (lf 15033958556) (lf 8855401020266358947884) (lf 15033958556) (lf 15033958556)) (node (lf 13490495625) (lf 6789032397843495747592) (lf 13490495625) (lf 13490495625)) (lf 131957436268718) (lf 954848888547205148))) (node (node (node (lf 4630683653) (lf 711654505045000208) (lf 4630683653) (lf 4630683653)) (node (lf 131954281660588) (lf 918839885153534016) (lf 131954281660588) (lf 131954281660588)) (node (lf 16577650899) (lf 1062963870799069198) (lf 16577650899) (lf 16577650899)) (lf 1139548161054703836)) (node (node (lf 1171471) (lf 7084324429206577840156) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 138553498501216) (lf 12953526453) (lf 12953526453)) (node (lf 15101305041) (lf 1107999868683468838) (lf 15101305041) (lf 15101305041)) (lf 3260711)) (node (node (lf 963870386419851410) (lf 8855301933377975222302) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 680003) (lf 1130533259983028262) (lf 680003) (lf 680003)) (lf 13282196226605860044900) (lf 3514795)) (node (node (lf 10847144912193109418018) (lf 7822284274044454305838) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12249124504285601153036) (lf 936839991085285384) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16175145169) (lf 954870334929666092))) (node (node (node (lf 2617319431) (lf 94566053412880) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573461) (lf 12885884992) (lf 134702322573461) (lf 134702322573461)) (node (lf 761939) (lf 9076626827968315326484) (lf 761939) (lf 761939)) (lf 3195139)) (node (node (lf 95668115988618) (lf 100066027552796) (lf 95668115988618) (lf 95668115988618)) (node (lf 1548459) (lf 138002669043720) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 8707908145663846449220) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 1286299) (lf 1080950780041494558) (lf 1286299) (lf 1286299)) (node (lf 8412634141899923931268) (lf 1130533261996294212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943819) (lf 3252619)) (node (node (lf 1515685) (lf 9298167915131978907694) (lf 1515685) (lf 1515685)) (node (lf 8707800064226900869260) (lf 6789041407241773760524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664576213) (lf 1008906383028650038))) (node (node (node (lf 13356032135) (lf 864791188308672528) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508519) (lf 963882478497087564) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 7305658333195195957270) (lf 1810525) (lf 1810525)) (lf 3375377)) (node (node (lf 14161191059) (lf 10469621788) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 114359612325902) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 9003083092232709718120) (lf 16443580645) (lf 16443580645)) (lf 3408201)) (node (node (lf 10551960965571011592206) (lf 7822284272944942678060) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259986953) (lf 138005085552756) (lf 57729259986953) (lf 57729259986953)) (lf 132507057627309) (lf 123156241842192)) (node (node (lf 11068532857727317475340) (lf 7822338320538517733428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131955422757064) (lf 936838891842076684) (lf 131955422757064) (lf 131955422757064)) (lf 113038991888536552793096246) (lf 954875276826345539)))) (node (node (node (node (lf 1335435) (lf 15033172035) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 9298113876334496874550) (lf 16040452263) (lf 16040452263)) (node (lf 16443482325) (lf 9076861010750892507148) (lf 16443482325) (lf 16443482325)) (lf 13872496543863466164280)) (node (node (lf 24740957921293) (lf 123153356161040) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737953558581) (lf 123159530176596) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338127) (lf 936857585150640164) (lf 6510338127) (lf 6510338127)) (lf 3408159)) (node (node (lf 3691175955) (lf 7084333437505344225310) (lf 3691175955) (lf 3691175955)) (node (lf 12819292335) (lf 1130534358420930582) (lf 12819292335) (lf 12819292335)) (lf 16577798375) (lf 3473751)) (node (node (lf 1368227) (lf 123156845821996) (lf 1368227) (lf 1368227)) (node (lf 15638012041) (lf 8707493781512778776584) (lf 15638012041) (lf 15638012041)) (lf 62129856946281) (lf 85769960579100))) (node (node (node (lf 11074084997) (lf 954848888546885648) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 12885540928) (lf 12148170899) (lf 12148170899)) (node (lf 14430036119) (lf 8781695092272004923406) (lf 14430036119) (lf 14430036119)) (lf 9335178535360133824700)) (node (node (lf 25840603766799) (lf 774704905868115996) (lf 25840603766799) (lf 25840603766799)) (node (lf 499755) (lf 16912449656) (lf 499755) (lf 499755)) (node (lf 827459) (lf 936857586492817464) (lf 827459) (lf 827459)) (lf 3457325)) (node (node (lf 1543675913) (lf 109961766567966) (lf 1543675913) (lf 1543675913)) (node (lf 1728707) (lf 1130511270958104632) (lf 1728707) (lf 1728707)) (lf 13282196226605860028488) (lf 3342691)) (node (node (lf 12282290311) (lf 9298023799943902789678) (lf 12282290311) (lf 12282290311)) (node (lf 114912724082829) (lf 936856483759947784) (lf 114912724082829) (lf 114912724082829)) (lf 111830139851395719213236274) (lf 11543273516))) (node (node (node (lf 2617434119) (lf 918829986595848208) (lf 2617434119) (lf 2617434119)) (node (lf 103915996881045) (lf 116561655005256) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 1044949472692207636) (lf 680011) (lf 680011)) (lf 3449251)) (node (node (lf 1224988445433233416) (lf 8855301932278463594524) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466523) (lf 1130537656016338952) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 1062963874557165638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 1286173) (lf 10604183582) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 138002669551686) (lf 47834058006599) (lf 47834058006599)) (lf 68727060930637) (lf 3424633)) (node (node (lf 1515657) (lf 11677925422) (lf 1515657) (lf 1515657)) (node (lf 61028197556295) (lf 6124985642184786214924) (lf 61028197556295) (lf 61028197556295)) (lf 139104664330421) (lf 1008911880586788928))) (node (node (node (lf 9740205138888510980100) (lf 954868679756480528) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101717107957911) (lf 1135019264605880396) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 936856484699471894) (lf 6510321693) (lf 6510321693)) (lf 3490065)) (node (node (lf 3556941843) (lf 9298113862040845713436) (lf 3556941843) (lf 3556941843)) (node (lf 16980123837) (lf 1130494775867523092) (lf 16980123837) (lf 16980123837)) (lf 15906676933) (lf 3391821)) (node (node (lf 12819095703) (lf 9298023798844391161900) (lf 12819095703) (lf 12819095703)) (node (lf 114912455614661) (lf 1130537662458789992) (lf 114912455614661) (lf 114912455614661)) (lf 9298240007368016167116) (lf 1597456)) (node (node (lf 15906218155) (lf 954862085102796852) (lf 15906218155) (lf 15906218155)) (node (lf 5839167571) (lf 7305739392490930634764) (lf 5839167571) (lf 5839167571)) (lf 135805928259798) (lf 13690830915))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138546787237955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 123157382692916) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 9076626823570268815372) (lf 1744981) (lf 1744981)) (lf 1112522164304265398)) (node (node (lf 1006739467) (lf 13422362640) (lf 1006739467) (lf 1006739467)) (node (lf 100617327796375) (lf 14227767374) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 1098992668354969622) (lf 6241755165) (lf 6241755165)) (lf 3408153)) (node (node (lf 5704687637) (lf 123155772080156) (lf 5704687637) (lf 5704687637)) (node (lf 16980091037) (lf 1130533258775068692) (lf 16980091037) (lf 16980091037)) (lf 1892455) (lf 3359055)) (node (node (lf 15100797085) (lf 918828890037256236) (lf 15100797085) (lf 15100797085)) (node (lf 128107132035271) (lf 1108015258960576620) (lf 128107132035271) (lf 128107132035271)) (lf 9298240007367613317292) (lf 810737553593761820))) (node (node (node (lf 872488965) (lf 16107724912) (lf 872488965) (lf 872488965)) (node (lf 1581231) (lf 123157516910646) (lf 1581231) (lf 1581231)) (node (lf 1761367) (lf 936849887092736014) (lf 1761367) (lf 1761367)) (lf 2056435)) (node (node (lf 112710479093893) (lf 16912449552) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362543157) (lf 138552693194836) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 1107999868549251108) (lf 15101321431) (lf 15101321431)) (lf 3178789)) (node (node (lf 30238650327059) (lf 810734802398773278) (lf 30238650327059) (lf 30238650327059)) (node (lf 1441187619047702584) (lf 114360216150052) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911015) (lf 3440987)) (node (node (lf 10773348927598900822020) (lf 11543707692) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758980235) (lf 6124994647185017716744) (lf 13758980235) (lf 13758980235)) (lf 132507192107241) (lf 107212987891742))) (node (node (node (lf 11074183301) (lf 819741997224149008) (lf 11074183301) (lf 11074183301)) (node (lf 31339638464533) (lf 117660629778496) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255893) (lf 936838892378947604) (lf 15101255893) (lf 15101255893)) (lf 8389533761)) (node (node (lf 81605370723237347941498886) (lf 7084360458003596869660) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1007679) (lf 1130484879457419272) (lf 1007679) (lf 1007679)) (node (lf 1990885) (lf 8781695115361749106744) (lf 1990885) (lf 1990885)) (lf 3506479)) (node (node (lf 153935386165268) (lf 1134993975838097438) (lf 153935386165268) (lf 153935386165268)) (node (lf 97926681079912863791333380) (lf 1130534360702631992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175145161) (lf 3285391)) (node (node (lf 11208532105) (lf 95665565319214) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323589) (lf 1062963870396416008) (lf 130306155323589) (lf 130306155323589)) (lf 9224480056519836713138) (lf 11678277678))) (node (node (node (lf 11208302727) (lf 11677319184) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 138551887888456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 9003056024455457079316) (lf 1810587) (lf 1810587)) (lf 3178761)) (node (node (lf 1204243) (lf 7822338307344378200092) (lf 1204243) (lf 1204243)) (node (lf 4362575925) (lf 1130512367516958732) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 1099005866386817128) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 85837127663780156267462668) (lf 7822230229749414133804) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 963880284776317062) (lf 1130538759688732742) (lf 963880284776317062) (lf 963880284776317062)) (lf 132507057873101) (lf 3506557)) (node (node (lf 3154485291) (lf 864790089736650804) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879339945998) (lf 6051207673089068548108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9298262528114529304756) (lf 13087801408)))) (node (node (node (node (lf 1335429) (lf 1080980466318344259) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 138550545711156) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879364) (lf 936857583540027404) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8121147497)) (node (node (lf 13624254603) (lf 8053702672) (lf 13624254603) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 1135039055815114830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 9076843001849941131286) (lf 16980386013) (lf 16980386013)) (lf 3375389)) (node (node (lf 117110136348821) (lf 1134992876326813724) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592303) (lf 1130494776001740822) (lf 4362592303) (lf 4362592303)) (lf 7047274535) (lf 3391829)) (node (node (lf 15033680028) (lf 8855392013067104190508) (lf 15033680028) (lf 15033680028)) (node (lf 128106595147913) (lf 5534653800828964536328) (lf 128106595147913) (lf 128106595147913)) (lf 61030076637231) (lf 918820090991370268))) (node (node (node (lf 2483134469) (lf 16912769148) (lf 2483134469) (lf 2483134469)) (node (lf 1974445) (lf 138550679928886) (lf 1974445) (lf 1974445)) (node (lf 12618104419007622332438) (lf 936856484162600974) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389566557)) (node (node (lf 918828891447050372) (lf 8855148809891132719132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288719541) (lf 138552827412566) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556818524) (lf 936857585284857894) (lf 193520556818524) (lf 193520556818524)) (lf 3162407)) (node (node (lf 118209782210711) (lf 100066161770526) (lf 118209782210711) (lf 118209782210711)) (node (lf 565315) (lf 1130512369261789222) (lf 565315) (lf 565315)) (lf 9076870068535266164902) (lf 3375457)) (node (node (lf 15369412773) (lf 8264961095818015064110) (lf 15369412773) (lf 15369412773)) (node (lf 12249124504285601153092) (lf 7231862342004387381256) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16175194321) (lf 900814488306475052))) (node (node (node (lf 1105927) (lf 783720896249823248) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 9298239982621621616704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034138836) (lf 936849887495389204) (lf 15034138836) (lf 15034138836)) (lf 8120967233)) (node (node (lf 783713206178758790) (lf 9297969746852769595420) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 94905178124558540946620442) (lf 1130511267736879112) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990887) (lf 1062963874422947908) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 253979) (lf 116558836432926) (lf 253979) (lf 253979)) (node (lf 112713432342661) (lf 114362363895876) (lf 112713432342661) (lf 112713432342661)) (lf 16040960235) (lf 3424627)) (node (node (lf 12416508041) (lf 954858786567913518) (lf 12416508041) (lf 12416508041)) (node (lf 130305886822541) (lf 8707908112678497615880) (lf 130305886822541) (lf 130305886822541)) (lf 66528305913909) (lf 1080962874132160564))) (node (node (node (lf 13355835527) (lf 98964099989520) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 954875279242330188) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 9076870022348193775636) (lf 2056395) (lf 2056395)) (lf 3195149)) (node (node (lf 82814444134824463330082835) (lf 9298077833243826683932) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094074925) (lf 1130484879860072462) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 1108016364176457838) (lf 7852564517) (lf 7852564517)) (lf 3211591)) (node (node (lf 8117414155484147122316) (lf 819749698234925100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 138004548681836) (lf 1646665) (lf 1646665)) (lf 132507057823949) (lf 107213926793232)) (node (node (lf 24741897609229) (lf 9298023803242437673012) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 8559964867118130970636) (lf 132506252353741) (lf 132506252353741)) (lf 65428660084791) (lf 13422362691)))) (node (node (node (node (lf 1335431) (lf 117655797940291) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594819598) (lf 105565330604086) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916741) (lf 1107999866938638348) (lf 14295916741) (lf 14295916741)) (lf 8121131065)) (node (node (lf 7453250302387237781643) (lf 1135023662652096528) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 8855401042256591503444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 936839992964333604) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 954862087049461892) (lf 8855211861385427648542) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228243487) (lf 138002669158422) (lf 4228243487) (lf 4228243487)) (lf 7986798631) (lf 3359063)) (node (node (lf 303139) (lf 963864886311043116) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 7305541231908302716936) (lf 128106595131529) (lf 128106595131529)) (lf 131957436235950) (lf 963856087936163868))) (node (node (node (lf 4630814725) (lf 783712100156669968) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 1071971070053826574) (lf 14430134423) (lf 14430134423)) (lf 1139548161054703804)) (node (node (lf 25839664226315) (lf 7527046286976412385308) (lf 25839664226315) (lf 25839664226315)) (node (lf 105565532897460) (lf 1135039055815180400) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843409) (lf 8707908129171172032550) (lf 1843409) (lf 1843409)) (lf 3309863)) (node (node (lf 963870385950048390) (lf 864777997927317534) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1614019) (lf 1130534359494672422) (lf 1614019) (lf 1614019)) (lf 13282160193960349040712) (lf 3539297)) (node (node (lf 10847144907794593103878) (lf 7896071250339426730030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939107644646129676) (lf 936849886690082824) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1085498367919587536) (lf 1008900885470511148))) (node (node (node (lf 4764803079) (lf 1135001672419213328) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447573) (lf 138551351017536) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 936856484565254164) (lf 761931) (lf 761931)) (lf 3219847)) (node (node (lf 95668115988614) (lf 7527136358968959959068) (lf 95668115988614) (lf 95668115988614)) (node (lf 2056381) (lf 1130531058946473992) (lf 2056381) (lf 2056381)) (node (lf 1925315) (lf 9076843027138708570180) (lf 1925315) (lf 1925315)) (lf 3473723)) (node (node (lf 1302683) (lf 9298239963929923944478) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 1130534361507938372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15772246187) (lf 3277175)) (node (node (lf 1351817) (lf 123156980039726) (lf 1351817) (lf 1351817)) (node (lf 8707854109071898132620) (lf 9076437672385918910476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181) (lf 100066497855542))) (node (node (node (lf 1122313) (lf 100063611633680) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 117661435084876) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 8560036930209727168534) (lf 6510321749) (lf 6510321749)) (lf 3408145)) (node (node (lf 12013723795) (lf 8265096193911231774748) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 138002669092878) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 9076870068527682142312) (lf 15638241477) (lf 15638241477)) (lf 3457353)) (node (node (lf 10551960982613777399830) (lf 7896071249239915102252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 138005219770486) (lf 57729259970569) (lf 57729259970569)) (lf 139104127590605) (lf 131948912074768)) (node (node (lf 11068532865973856059404) (lf 918833288083767348) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131956429430988) (lf 6789149493632830849036) (lf 131956429430988) (lf 131956429430988)) (lf 13798705064517816729654) (lf 963882476215304259)))) (node (node (node (node (lf 1597579) (lf 15033983072) (lf 1597579) (lf 1597579)) (node (lf 16040452239) (lf 116560447045686) (lf 16040452239) (lf 16040452239)) (node (lf 16443416773) (lf 9076897039547911536652) (lf 16443416773) (lf 16443416773)) (lf 2056315)) (node (node (lf 42333143965709) (lf 15033171984) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655861) (lf 1080980466855444564) (lf 3825655861) (lf 3825655861)) (node (lf 6510338079) (lf 1044949473765949476) (lf 6510338079) (lf 6510338079)) (lf 3440927)) (node (node (lf 5838659603) (lf 783713204634501150) (lf 5838659603) (lf 5838659603)) (node (lf 12819292319) (lf 1130537656955863062) (lf 12819292319) (lf 12819292319)) (lf 15638257863) (lf 3490135)) (node (node (lf 1400995) (lf 1080958476622889004) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 9076428662987640897544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7584211053) (lf 1134992876326379548))) (node (node (node (lf 13221568645) (lf 85769960259600) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 8855392024062220468288) (lf 16308936883) (lf 16308936883)) (node (lf 16577650839) (lf 9003056021156922195982) (lf 16577650839) (lf 16577650839)) (lf 8389599345)) (node (node (lf 43432789811215) (lf 94568469331996) (lf 43432789811215) (lf 43432789811215)) (node (lf 499739) (lf 137997836312584) (lf 499739) (lf 499739)) (node (lf 942183) (lf 1044949475108126776) (lf 942183) (lf 942183)) (lf 3506477)) (node (node (lf 3825393685) (lf 8855355976573503766558) (lf 3825393685) (lf 3825393685)) (node (lf 1613893) (lf 1130512370469748792) (lf 1613893) (lf 1613893)) (lf 16175145191) (lf 3178857)) (node (node (lf 15503646887) (lf 105564793733166) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871749) (lf 8707745983091911983112) (lf 130305886871749) (lf 130305886871749)) (lf 16577896691) (lf 1008901980485435427))) (node (node (node (lf 4764917767) (lf 954858784151683088) (lf 4764917767) (lf 4764917767)) (node (lf 134702859460757) (lf 117661166649416) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608356753915930) (lf 1062963871201722388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3482023)) (node (node (lf 1224988445433233416) (lf 864776898415689756) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056371) (lf 1130538755527983112) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1098992671576195142) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 10478020865789331144716) (lf 138549069316126) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217785703672605851654) (lf 1130531063107223622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68727060930605) (lf 3449251)) (node (node (lf 1908921) (lf 138550143057966) (lf 1908921) (lf 1908921)) (node (lf 52232104501263) (lf 6789068428839538032652) (lf 52232104501263) (lf 52232104501263)) (lf 1135041812513980628) (lf 1135012667535679552))) (node (node (node (lf 13490004103) (lf 1008911876090232848) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669491) (lf 13691191372) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820749) (lf 8707745990788493377558) (lf 6241820749) (lf 6241820749)) (lf 3522833)) (node (node (lf 5704425491) (lf 116558702215196) (lf 5704425491) (lf 5704425491)) (node (lf 12685058221) (lf 1130504671472320532) (lf 12685058221) (lf 12685058221)) (lf 15906676901) (lf 3440973)) (node (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 1130538761970434152) (lf 13490512069) (lf 13490512069)) (lf 9298240007368016167084) (lf 734173611149213724)) (node (node (lf 11611185293) (lf 9298113875234985246772) (lf 11611185293) (lf 11611185293)) (node (lf 7718232147) (lf 936849886958518284) (lf 7718232147) (lf 7718232147)) (lf 135805928259766) (lf 13691805772))))) (node (node (node (node (node (lf 1106053) (lf 1597518) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 9298239976024551850036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 46734814781461) (lf 936856484028383244) (lf 46734814781461) (lf 46734814781461)) (lf 8121147509)) (node (node (lf 5033287691) (lf 112158239719440) (lf 5033287691) (lf 5033287691)) (node (lf 135801968418967) (lf 14362001486) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369885) (lf 1107999867609726998) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 46732801187861) (lf 1080949680529866780) (lf 46732801187861) (lf 46732801187861)) (node (lf 9298023808193998979228) (lf 1130534358286712852) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7449944167) (lf 3457359)) (node (node (lf 15101075615) (lf 9298077842039919706156) (lf 15101075615) (lf 15101075615)) (node (lf 114912455614601) (lf 1130538762238869612) (lf 114912455614601) (lf 114912455614601)) (lf 1957999) (lf 878300893853155356))) (node (node (node (lf 1409359877) (lf 1335416) (lf 1409359877) (lf 1409359877)) (node (lf 1974447) (lf 131953610063926) (lf 1974447) (lf 1974447)) (node (lf 65426780905495) (lf 8560117990604973473806) (lf 65426780905495) (lf 65426780905495)) (lf 2056427)) (node (node (lf 112711552966797) (lf 6346391615862070296604) (lf 112711552966797) (lf 112711552966797)) (node (lf 66524816023605) (lf 123159664394326) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101321375) (lf 8707908128071660404772) (lf 15101321375) (lf 15101321375)) (lf 3195173)) (node (node (lf 47832447049751) (lf 9297969747952281223198) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581247) (lf 138002669273124) (lf 1581247) (lf 1581247)) (lf 16577781959) (lf 3473755)) (node (node (lf 12148121765) (lf 138550008840236) (lf 12148121765) (lf 12148121765)) (node (lf 1053954476615417994) (lf 7305586267904576503816) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16175194349) (lf 10603749406))) (node (node (node (lf 13221666949) (lf 918821190502694928) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864357) (lf 1008911877701107776) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255881) (lf 936839991890591764) (lf 15101255881) (lf 15101255881)) (lf 8389402689)) (node (node (lf 81605370723245044522893318) (lf 7527082315773431414812) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 417835) (lf 1130485978969063432) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 9076861034940148318264) (lf 1876163) (lf 1876163)) (lf 3391797)) (node (node (lf 153935386165256) (lf 10603839518) (lf 153935386165256) (lf 153935386165256)) (node (lf 97926681115941660810297348) (lf 1130537659237564472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1080992019110461640) (lf 3457393)) (node (node (lf 1515687) (lf 1135002771931119662) (lf 1515687) (lf 1515687)) (node (lf 114912724033677) (lf 1071971069651173384) (lf 114912724033677) (lf 114912724033677)) (lf 2007157) (lf 819754099167117364))) (node (node (node (lf 13355786375) (lf 864790088797028368) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 13690847308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 9076843000750429503508) (lf 1827019) (lf 1827019)) (lf 3211529)) (node (node (lf 1543675923) (lf 7896125283639350624284) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 114359612309516) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 1108013065641574504) (lf 7852630117) (lf 7852630117)) (lf 3293509)) (node (node (lf 10537312397) (lf 810742498980167724) (lf 10537312397) (lf 10537312397)) (node (lf 1035937878814244998) (lf 127557308735592) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 139104127639757) (lf 3539325)) (node (node (lf 3020251147) (lf 7822284277342989189172) (lf 3020251147) (lf 3020251147)) (node (lf 12322920488879339913230) (lf 6789077436038792790028) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1135041811574325428) (lf 918844280247222339)))) (node (node (node (node (lf 1597573) (lf 1135023662652096579) (lf 1597573) (lf 1597573)) (node (lf 11142112669538808283150) (lf 7527136373262611120182) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544200348022960848916) (lf 1044949472155336716) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8121147449)) (node (node (lf 11476787339) (lf 138546787237904) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 16107044942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 9076861016248450646038) (lf 15101304989) (lf 15101304989)) (lf 3391773)) (node (node (lf 810733704834072708) (lf 10469965852) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592287) (lf 1130504671606538262) (lf 4362592287) (lf 4362592287)) (lf 7449927751) (lf 3424597)) (node (node (lf 123158188507292) (lf 954857687056285740) (lf 123158188507292) (lf 123158188507292)) (node (lf 14027399365) (lf 6051162634893771505672) (lf 14027399365) (lf 14027399365)) (lf 131957436268774) (lf 918841536836894748))) (node (node (node (lf 4630618117) (lf 16912449603) (lf 4630618117) (lf 4630618117)) (node (lf 16174817453) (lf 109964048269376) (lf 16174817453) (lf 16174817453)) (node (lf 12618104422856248573974) (lf 936857583674245134) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 114852565098911132447113276)) (node (node (lf 918828892453707914) (lf 9297870667660967264284) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416639157) (lf 131956428636256) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 1062963872409681958) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 819742003734659206) (lf 864777995108745246) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 581699) (lf 138002669289510) (lf 581699) (lf 581699)) (lf 1908841) (lf 3408225)) (node (node (lf 8412526040113556504708) (lf 100067235512366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249052438445024641036) (lf 936838891573641224) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175177961) (lf 918828892922937388))) (node (node (node (lf 1006706695) (lf 810742494416699408) (lf 1006706695) (lf 1006706695)) (node (lf 101716973740181) (lf 131954281152576) (lf 101716973740181) (lf 101716973740181)) (node (lf 14363033800) (lf 8560117993903508357140) (lf 14363033800) (lf 14363033800)) (lf 7584096321)) (node (node (lf 86871016292486) (lf 98966515908636) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564861) (lf 1130512367248523272) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 1098992671441977412) (lf 1892547) (lf 1892547)) (lf 3506487)) (node (node (lf 221203) (lf 117658348077086) (lf 221203) (lf 221203)) (node (lf 8412670172896167502018) (lf 138002669535300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906726091) (lf 3342709)) (node (node (lf 15637880999) (lf 117659421818926) (lf 15637880999) (lf 15637880999)) (node (lf 8707854109071898132676) (lf 9076861008551869251592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329169461) (lf 98966986227764))) (node (node (node (lf 11208417415) (lf 1135006070465789968) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 9298113888429124780108) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 9076897043945958047764) (lf 1663131) (lf 1663131)) (lf 3162383)) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 4094074909) (lf 1130504671069667342) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 1108019662711341172) (lf 6778560549) (lf 6778560549)) (lf 3293511)) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 130855843618926) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091597) (lf 112155286855696)) (node (node (lf 33538124849165) (lf 105565196386356) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353737) (lf 8707538819708075819020) (lf 132506252353737) (lf 132506252353737)) (lf 13798705064518622167094) (lf 112155421147203)))) (node (node (node (node (lf 1597575) (lf 1135024762163740739) (lf 1597575) (lf 1597575)) (node (lf 11745452175) (lf 112162400469046) (lf 11745452175) (lf 11745452175)) (node (lf 16443416787) (lf 8707908114877520871436) (lf 16443416787) (lf 16443416787)) (lf 66528306077753)) (node (node (lf 1155085) (lf 14227767312) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 963886876543598676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 936849888569131044) (lf 14832738461) (lf 14832738461)) (lf 3522845)) (node (node (lf 954862087519248516) (lf 9297933719155262193694) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953575607) (lf 1130531059885998102) (lf 12953575607) (lf 12953575607)) (lf 6912794663) (lf 3408215)) (node (node (lf 319523) (lf 117659287601196) (lf 319523) (lf 319523)) (node (lf 15638077641) (lf 936825697433911304) (lf 15638077641) (lf 15638077641)) (lf 131407344877742) (lf 1008895937198424092))) (node (node (node (lf 9463472261) (lf 810733698323546128) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 963875879145553984) (lf 3691421747) (lf 3691421747)) (node (lf 14967038151) (lf 1098992667818098702) (lf 14967038151) (lf 14967038151)) (lf 1139548161054572732)) (node (node (lf 43431850270731) (lf 7895981168451274506268) (lf 43431850270731) (lf 43431850270731)) (node (lf 516157) (lf 16107110512) (lf 516157) (lf 516157)) (node (lf 843877) (lf 9076861025044543668262) (lf 843877) (lf 843877)) (lf 3326247)) (node (node (lf 963870386419851398) (lf 9298023791147809767454) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1630403) (lf 1130537658029604902) (lf 1630403) (lf 1630403)) (lf 13282196222757368004680) (lf 3195235)) (node (node (lf 10847144912192639614982) (lf 8855301942174068244526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601103884) (lf 8781478916191355863048) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1990771) (lf 107213927415852))) (node (node (node (lf 2617368583) (lf 11543085072) (lf 2617368583) (lf 2617368583)) (node (lf 101716973625493) (lf 112163608428616) (lf 101716973625493) (lf 101716973625493)) (node (lf 778323) (lf 8707745989688981749780) (lf 778323) (lf 778323)) (lf 3293443)) (node (node (lf 783713206178758790) (lf 7822284264148849655836) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564851) (lf 1130533257969762312) (lf 1564851) (lf 1564851)) (node (lf 1925283) (lf 9076861041537218084932) (lf 1925283) (lf 1925283)) (lf 3350935)) (node (node (lf 1269907) (lf 131951999451166) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 1130538759554515012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941613) (lf 3309943)) (node (node (lf 1908901) (lf 1080959576134516782) (lf 1908901) (lf 1908901)) (node (lf 8707854107422429315212) (lf 5534689831825006821388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664461525) (lf 954868679756505152))) (node (node (node (lf 1140924421) (lf 12214255632) (lf 1140924421) (lf 1140924421)) (node (lf 65424633159703) (lf 123158993305676) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 936849887629606934) (lf 6510321741) (lf 6510321741)) (lf 3440913)) (node (node (lf 14161207443) (lf 8855392004271011168284) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 1130531059349127182) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 9076870070726705397868) (lf 15638241445) (lf 15638241445)) (lf 3539273)) (node (node (lf 10551960982613777399822) (lf 8855301941074556616748) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1477220814650114056) (lf 1130533264412213352) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 139104127590573) (lf 1335312)) (node (node (lf 11068532865973856010252) (lf 112162266251316) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 131956429430984) (lf 936839991353720844) (lf 131956429430984) (lf 131956429430984)) (lf 135805995245751) (lf 1008918477656555596)))) (node (node (node (node (lf 1335443) (lf 1135039055815114819) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 8855401025763917086774) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 936830095883141134) (lf 14295802005) (lf 14295802005)) (lf 1024123)) (node (node (lf 42334217707533) (lf 16107044880) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362543159) (lf 131955623329876) (lf 4362543159) (lf 4362543159)) (node (lf 6376054863) (lf 1062963872275464228) (lf 6376054863) (lf 6376054863)) (lf 3473695)) (node (node (lf 3691241495) (lf 9297942726354516951070) (lf 3691241495) (lf 3691241495)) (node (lf 12819226783) (lf 1130538756467507222) (lf 12819226783) (lf 12819226783)) (lf 15638257831) (lf 3539287)) (node (node (lf 1466531) (lf 9298239971626505338924) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 936826796945555464) (lf 1663051) (lf 1663051)) (lf 7584211049) (lf 10940022812))) (node (node (node (lf 10000375941) (lf 1134992876326060048) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 954868682172563520) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164759) (lf 9076861011850404134926) (lf 135804116164759) (lf 135804116164759)) (lf 8389599329)) (node (node (lf 43433863553039) (lf 8264925057125391384604) (lf 43433863553039) (lf 43433863553039)) (node (lf 1007677) (lf 137999849668635) (lf 1007677) (lf 1007677)) (node (lf 106994141370981130044981282) (lf 1062963873617641528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522861)) (node (node (lf 3825393673) (lf 9298077834343338311710) (lf 3825393673) (lf 3825393673)) (node (lf 46734412161093) (lf 138002669436984) (lf 46734412161093) (lf 46734412161093)) (lf 15638257865) (lf 3211625)) (node (node (lf 127005875364007) (lf 109962840309806) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 936857583271591944) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547) (lf 1008901984982138926))) (node (node (node (lf 4765048839) (lf 1008901980485435408) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 1098992668220751892) (lf 1810643) (lf 1810643)) (lf 3514795)) (node (node (lf 149534722342924) (lf 9298023790048298139676) (lf 149534722342924) (lf 149534722342924)) (node (lf 2056347) (lf 828739301008433164) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 1107999870830952518) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 10478164980977407000588) (lf 8264925065921484406828) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821732469624815622) (lf 1130533262130511942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129722466349) (lf 3187075)) (node (node (lf 1908873) (lf 7084369478396991160372) (lf 1908873) (lf 1908873)) (node (lf 61028197523471) (lf 7231790286609372577804) (lf 61028197523471) (lf 61028197523471)) (lf 1135041812513980596) (lf 1135014321366990912))) (node (node (node (lf 13490004101) (lf 105561169854480) (lf 13490004101) (lf 13490004101)) (node (lf 135802505339063) (lf 138552156323916) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369941) (lf 936857584211116054) (lf 8389369941) (lf 8389369941)) (lf 3358995)) (node (node (lf 3557007381) (lf 963856090218020892) (lf 3557007381) (lf 3557007381)) (node (lf 12685058205) (lf 1130512368053829652) (lf 12685058205) (lf 12685058205)) (lf 16443547845) (lf 3457357)) (node (node (lf 12819095695) (lf 109962706092076) (lf 12819095695) (lf 12819095695)) (node (lf 128106595147973) (lf 1130537662727225452) (lf 128106595147973) (lf 128106595147973)) (lf 8855504637150434525356) (lf 774708756574732316)) (node (node (lf 15906218149) (lf 116560312827956) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 8560117989505461846028) (lf 14430150867) (lf 14430150867)) (lf 135805928128694) (lf 117653516173379))))) (node (node (node (node (node (lf 1138821) (lf 963886874261880899) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 9002893890470824935436) (lf 51132995510293) (lf 51132995510293)) (lf 66528440393833)) (node (node (lf 9597722763) (lf 1135019264605519888) (lf 9597722763) (lf 9597722763)) (node (lf 105015642742935) (lf 15033172046) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 8707908120375079010326) (lf 15101305045) (lf 15101305045)) (lf 3490073)) (node (node (lf 99516339626131) (lf 9298239962830412316700) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 1130537656821645332) (lf 1564735) (lf 1564735)) (lf 7986815079) (lf 3539279)) (node (node (lf 15101075613) (lf 112161729380396) (lf 15101075613) (lf 15101075613)) (node (lf 15638012103) (lf 1130538762775740532) (lf 15638012103) (lf 15638012103)) (lf 62129856929839) (lf 900805692213452828))) (node (node (node (lf 2483101701) (lf 983107) (lf 2483101701) (lf 2483101701)) (node (lf 16174817455) (lf 1135007169977974838) (lf 16174817455) (lf 16174817455)) (node (lf 12617996332616565440534) (lf 8781478919489890746382) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2072701)) (node (node (lf 774704907278172292) (lf 6641539521041959993372) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8120639541) (lf 131955757547606) (lf 8120639541) (lf 8120639541)) (node (lf 14967038111) (lf 9076861023945032040484) (lf 14967038111) (lf 14967038111)) (lf 3309861)) (node (node (lf 100615985488019) (lf 98966650126366) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581245) (lf 1130504672680280102) (lf 1581245) (lf 1581245)) (lf 16577781927) (lf 3539291)) (node (node (lf 15369347237) (lf 810743598491795502) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 936831194992132104) (lf 1679437) (lf 1679437)) (lf 132507192074449) (lf 810742501865848876))) (node (node (node (lf 13221798021) (lf 86869471903760) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864341) (lf 123158187999296) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101239497) (lf 7231952420594004721684) (lf 15101239497) (lf 15101239497)) (lf 8121098337)) (node (node (lf 96217938911371) (lf 7822230220953321111580) (lf 96217938911371) (lf 96217938911371)) (node (lf 352283) (lf 1130494775062216712) (lf 352283) (lf 352283)) (node (lf 1876131) (lf 936857587298123844) (lf 1876131) (lf 1876131)) (lf 3424565)) (node (node (lf 153935386148872) (lf 954849990474891294) (lf 153935386148872) (lf 153935386148872)) (node (lf 97926681115943859833552900) (lf 1130538758749208632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925227) (lf 3482023)) (node (node (lf 1368201) (lf 11677581358) (lf 1368201) (lf 1368201)) (node (lf 130306960629957) (lf 1098992667415445512) (lf 130306960629957) (lf 130306960629957)) (lf 68727597867093) (lf 918841538447507508))) (node (node (node (lf 10134610055) (lf 918833285130780688) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 8265096220299510841420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 9003074038853966594068) (lf 2056415) (lf 2056415)) (lf 3293449)) (node (node (lf 3422724115) (lf 8855355975473992138780) (lf 3422724115) (lf 3422724115)) (node (lf 4362575901) (lf 138002669076492) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 1099008065410072684) (lf 7315693637) (lf 7315693637)) (lf 3342661)) (node (node (lf 12684861589) (lf 98967589650476) (lf 12684861589) (lf 12684861589)) (node (lf 8486466154191170060422) (lf 138004280246376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127639725) (lf 3383707)) (node (node (lf 8633859947400709554314) (lf 8265006135112823734324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085556937) (lf 7231799293808627335180) (lf 123709085556937) (lf 123709085556937)) (lf 2023543) (lf 954873077803057219)))) (node (node (node (node (lf 1138823) (lf 14227767363) (lf 1138823) (lf 1138823)) (node (lf 11142328842320922066958) (lf 864791192066850870) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12544308438262509879316) (lf 1062963870664851468) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 66528440295481)) (node (node (lf 13624270987) (lf 638992) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 983118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 9076870023447705403414) (lf 16980353237) (lf 16980353237)) (lf 3440925)) (node (node (lf 954848892909928580) (lf 138548935098396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309039) (lf 1130511268676403222) (lf 4228309039) (lf 4228309039)) (lf 7449927719) (lf 3473749)) (node (node (lf 15033958558) (lf 116559775957036) (lf 15033958558) (lf 15033958558)) (node (lf 15638012101) (lf 6124949611188743929864) (lf 15638012101) (lf 15638012101)) (lf 1080995317913796782) (lf 85767142006812))) (node (node (node (lf 2483200005) (lf 16913031292) (lf 2483200005) (lf 2483200005)) (node (lf 1974465) (lf 7896125303430559924288) (lf 1974465) (lf 1974465)) (node (lf 14430134471) (lf 1044949472289554446) (lf 14430134471) (lf 14430134471)) (lf 139104664527037)) (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953526455) (lf 15033368672) (lf 12953526455) (lf 12953526455)) (node (lf 1843421) (lf 1098992669428711462) (lf 1843421) (lf 1843421)) (lf 3227943)) (node (node (lf 963857191810515078) (lf 7822284265248361283614) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 614467) (lf 1130531060959739942) (lf 614467) (lf 614467)) (lf 66528037642313) (lf 3473761)) (node (node (lf 1368103) (lf 864786791201767470) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 7305658325498614562824) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16175177937) (lf 918841537910636588))) (node (node (node (lf 1543577607) (lf 864785690750451728) (lf 1543577607) (lf 1543577607)) (node (lf 99517816152213) (lf 1135012667536113728) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 9002839851673342902292) (lf 778333) (lf 778333)) (lf 3162371)) (node (node (lf 95667109314694) (lf 819740902141902876) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548467) (lf 114359612276744) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 1107999870696734788) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 221195) (lf 123155906297886) (lf 221195) (lf 221195)) (node (lf 7822338331541218279556) (lf 1130531062973005892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726059) (lf 3162487)) (node (node (lf 15637733513) (lf 8855446057362144362542) (lf 15637733513) (lf 15637733513)) (node (lf 8117504253868195217548) (lf 9076870015751124008968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 112434528969722038816768052) (lf 12080930868))) (node (node (node (lf 13355901063) (lf 12080021520) (lf 13355901063) (lf 13355901063)) (node (lf 31339772698647) (lf 116561923440716) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 936838892513165334) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244303)) (node (node (lf 12013707411) (lf 85769960669212) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 1130511268139532302) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 9076861061328427384936) (lf 15906709733) (lf 15906709733)) (lf 3342663)) (node (node (lf 10551816850382935736334) (lf 7527136367765052981292) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 40136939708425) (lf 138004682899566) (lf 40136939708425) (lf 40136939708425)) (lf 139104396091565) (lf 116553870237712)) (node (node (lf 11068316684945203691532) (lf 109963242962996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 123159329734856) (lf 6125057699778824273932) (lf 123159329734856) (lf 123159329734856)) (lf 13798705064518622036022) (lf 954875282128011340)))) (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 954863184614424630) (lf 11745419407) (lf 11745419407)) (node (lf 134704470319253) (lf 9003056020057410568204) (lf 134704470319253) (lf 134704470319253)) (lf 8121032761)) (node (node (lf 24740152582155) (lf 14362001424) (lf 24740152582155) (lf 24740152582155)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 936856485638996004) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 1237015) (lf 94568603549726) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 1130533258909286422) (lf 12953575583) (lf 12953575583)) (lf 16040927463) (lf 3424599)) (node (node (lf 1351843) (lf 9298167914032467279916) (lf 1351843) (lf 1351843)) (node (lf 14027399305) (lf 8559919828922833928200) (lf 14027399305) (lf 14027399305)) (lf 1974385) (lf 1080949679992627228))) (node (node (node (lf 10000343173) (lf 864776894657298448) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 105561169969216) (lf 12282405043) (lf 12282405043)) (node (lf 16577650887) (lf 1107999867072856078) (lf 16577650887) (lf 16577650887)) (lf 1139548160517701820)) (node (node (lf 43431850270727) (lf 8855211860285916020764) (lf 43431850270727) (lf 43431850270727)) (node (lf 499763) (lf 138554572243056) (lf 499763) (lf 499763)) (node (lf 942181) (lf 936856486981173304) (lf 942181) (lf 942181)) (lf 3391789)) (node (node (lf 7896026205551422750854) (lf 105563719991326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1663171) (lf 1130538757541249062) (lf 1663171) (lf 1663171)) (lf 13282196226605860044872) (lf 3309923)) (node (node (lf 12282355879) (lf 864786794020339758) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 9076626821371245559816) (lf 114912724082885) (lf 114912724082885)) (lf 7986913395) (lf 11544059948))) (node (node (node (lf 4764852231) (lf 864786790262095888) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025301) (lf 13422411848) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 936857584076898324) (lf 778315) (lf 778315)) (lf 3350935)) (node (node (lf 9346855575561) (lf 7896071240443822080028) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056383) (lf 1130534357481406472) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 1044949476047650886) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 1269899) (lf 1134993975838441502) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 114362498113606) (lf 1630279) (lf 1630279)) (lf 68726792478765) (lf 3342711)) (node (node (lf 15637717129) (lf 131953073193006) (lf 15637717129) (lf 15637717129)) (node (lf 8707854109071898083468) (lf 6051198665889813790732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664461493) (lf 963875879145463872))) (node (node (node (lf 4899086345) (lf 105558351282192) (lf 4899086345) (lf 4899086345)) (node (lf 93696104730989123407855638) (lf 131955086458956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 9076626829067826954262) (lf 8389402717) (lf 8389402717)) (lf 3457297)) (node (node (lf 1220629) (lf 954848890963263516) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 1130537656418992142) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 9076897092324469669996) (lf 16443613413) (lf 16443613413)) (lf 3375437)) (node (node (lf 10671546511) (lf 864785694508711980) (lf 10671546511) (lf 10671546511)) (node (lf 1477237857281671176) (lf 1130534363923857512) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 139104127393965) (lf 548880)) (node (node (lf 11611234445) (lf 12080234548) (lf 11611234445) (lf 11611234445)) (node (lf 1080987069898653896) (lf 7231952416195958210572) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 135805189939383) (lf 13691543628)))) (node (node (node (node (lf 7158066364012550996100) (lf 16107462768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433773) (lf 117659958689846) (lf 1433773) (lf 1433773)) (node (lf 16443416725) (lf 936831195394785294) (lf 16443416725) (lf 16443416725)) (lf 1007731)) (node (node (lf 42334217805837) (lf 138546787581968) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023607) (lf 1135023662652391508) (lf 66524816023607) (lf 66524816023607)) (node (lf 6376054815) (lf 1071971071530221604) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 5838725143) (lf 95668115193886) (lf 5838725143) (lf 5838725143)) (node (lf 864796144030826654) (lf 114360215437339) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577847527) (lf 3359067)) (node (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 936830095480487944) (lf 5302231115) (lf 5302231115)) (lf 7584194665) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 10469212176) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 9298113881832055013440) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 9076897040647423164430) (lf 135804116066455) (lf 135804116066455)) (lf 8389599297)) (node (node (lf 43433863536651) (lf 783712105122873372) (lf 43433863536651) (lf 43433863536651)) (node (lf 516147) (lf 1130480481410842632) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 1071971072872398904) (lf 1892581) (lf 1892581)) (lf 3359023)) (node (node (lf 3825377289) (lf 112160789856286) (lf 3825377289) (lf 3825377289)) (node (lf 55531042054213) (lf 1130531062167699512) (lf 55531042054213) (lf 55531042054213)) (lf 16175145189) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 8265060175009817395246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 8560181037701221892104) (lf 130305886871693) (lf 130305886871693)) (lf 16577880275) (lf 1008901980485607470))) (node (node (node (lf 9597689991) (lf 95665565057040) (lf 9597689991) (lf 9597689991)) (node (lf 6936804533563976614036) (lf 131954818023496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 1107999867475509268) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 149534722342920) (lf 105563585773596) (lf 149534722342920) (lf 149534722342920)) (node (lf 9224227824150015983770) (lf 828739305504964620) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 9076861042636729712710) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 10478164998020038606868) (lf 95669054717996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 127007083520135) (lf 1130534361642156102) (lf 127007083520135) (lf 127007083520135)) (lf 68726792233005) (lf 3219847)) (node (node (lf 15637880969) (lf 819754096281436212) (lf 15637880969) (lf 15637880969)) (node (lf 12322848423038629232654) (lf 936830095748923404) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1135041812513849524) (lf 12886237248))) (node (node (node (lf 109960357789828) (lf 1135012667535654928) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 1080980466318344270) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 1044949472826425366) (lf 6241820701) (lf 6241820701)) (lf 3522835)) (node (node (lf 5704491029) (lf 117658213859356) (lf 5704491029) (lf 5704491029)) (node (lf 16980091061) (lf 138002669142036) (lf 16980091061) (lf 16980091061)) (lf 16443547813) (lf 3490125)) (node (node (lf 8191210140077751713934) (lf 7822338316140471222316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 1108015258624950299) (lf 110514274869385) (lf 110514274869385)) (lf 9298240007368015970476) (lf 878296495806578716)) (node (node (lf 12684992653) (lf 117659824472116) (lf 12684992653) (lf 12684992653)) (node (lf 14430134419) (lf 8707691942095406694412) (lf 14430134419) (lf 14430134419)) (lf 1112522164304265398) (lf 131948912164931))))))
set_option maxRecDepth 524288 in
private def p23444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ac0994e278392326a709c3331c2518062dd86009c4b146470884d10b6a12f42c58c9f0b46163a711c6ab0eba198c70b80788be704fc6378c430876356a071cc9b1c3e038a2f7c6790d310df61be8364897717cc25d85ee9c43065428982750369387e28d8335070e0d92071cc9d1936038c64c4e13808a384a300c5e10806106c3004e1d832a14540da4e1b8bfe16ec3098ca09c33100c20e8601868a325a071c0e30392324a071c0531c2e01e407186009c2f008401480251c2d18066518515032a0cb433286690cce1d7c36a87290e6a1bbc359835d036a06cc2f58207097a151c2a48c9f0a2e1652071c515032a014c0718c6f1c32199c300872904d61acc0da4e1980f204e401080291c2f310c64b841d066613cc709c38f06a5180628c8515065a19a436a86ef06ba108c30040e38a2a0654029832d0876384c14081310266038c0768c43004a01e46cc86650cce1d7c39486510d66000c0d980bf1c2b05dc6104e138a2a06540298c951c2609ac0da86ab0eba198c03c813f004200a46e88c43192e059420e80ae9c27325421d813f026603b46214e11865a065428a81b506ba09ac21185fe9c1f1bb46f781b29c1b059401e80ae9b6336c46498c6f192a09bc7068dc29b5306546d44e0d8b3e375e6eb86b49c17001400a84fd1c13106c1a94e07883a043a702cdf31c07184465041ff83fe07dc16f4e01887617f26ffc51f0c2237f66a58ca09bf704841ae40b38166000a6fcc37300520cac6de873d027a04fc3af8c6f18861b8c0b28345080602ba6fbc13d18dd37d636a86ee9be700140088df1883e095c0894def8e521aca6f6c60b194537ae26e85349bd3147c3018de789a216526f2c5351b4e364439d4de389a2176a6f0cc2102ee04c26efc0711a6d37762dd84fd09b1376e27e841b1b2d34061998d009bb309d46e14dd78daa1d042984dd586d60dec29a84e1192d374e19481889ba3009c0118bf09b9f1444212835c9b9b05ec6da4dcb8e52199a149c52500ca0d9a148c29105aa0a4a6c4c1931b1137262ed823b0b05370e0ca8dc28ea3065413881b51b3614da337c7510cdd371e21c8366825b0024002812c9b8b00140974dc38a1601640da4269866a0d82132c269059e099209ac43706c104c609a801102611796076810c8bbf17342e488f68b07179426185de8aff160c260857e9b830f9c24483d68d731d1c35c4dbf8b92172c51f46bd8dbe1af26dec5090a6936a635586e9036602f46d44dbb83c608426dcc501035909f604380a684f709f413d82de9b6f0c641454db581da04ba6d9c251021936c6284850b195517f62fe84cb0c0136be29381be9b5b021c0664d9980a636626d5c271036936a628a8da7865a0d6a6d2c32d00ba0d726d1c23705bd3686022810e9b3f066429184d89b3b1644331486d9b3a21b42e388689b3b17242e588929b37164439d4d99865a0d6c03c86e90eba198a6b2c0111ac91c363ad870c9b2f0ccc1c8803b06a5365626c86230b7e11ba3acc38f0a89196632c87589b270cac1a14d918eba1ba20d0c1930341363e030807e9b1b145c2a24d8b8c4616f42374d898486138c01781a29b0f176431a40af81da043a056c0ad000e02ba6c2c14b062204740b945d582960c4c0608174876b17542e884d8875f0ebc22983b49b07127c0a5811f02e236062148d7f8e361a6a6becaad0c762aba6bdca47155a190c5584637892618da08ac6210c6a18dc2dd84f709b104460888009022935e6022834e8ca7000c32986509aef01bc6bb46858eb61a126bbc335087e14941b44d7589e60d326b9c4e30341351619a8d449ae316ac0694d6f886e0d9a6b6c5050b3a14da6b5c5f1096e14d26b4c1771acf04bc6b2c0170199358e0c7848d0311358611b828c9abf05dc0658017025d35763ae873a91732144474809d1171356e07681329a930cd46a44d59864e0b7a258c4b107820fba6abc4f9078e0d326aac6a50e79354e280804706a1354639486e49a9f05dc096801701951a963af86a49a9b05dc0684d4b8b7617fa6a4c43907020d8a1c1c3831a8f146c69f4d4588720e041b34d398086097408946a982ee34e232bc6570d51024e0ab80929a870e94237408f811e03326a0c33506c534fe19a83649a6f0cd469b4137802e04da698c9a30c7a269234bcd310d2d34f61ef8d3b8cb61a7269cc0cd002e04b269bc52906c934d60cc81be9a6703b40964d318ece1caa697c33506d134b619a852906d134ae0cc8529037d34a624483e7079d1c0e3b387029a4f16ec2ed4d258916348e17f8d218c4218da68fc75f0dc51c4e3b387128e0b19e4396465b8cb61c1235bc7610d6d1c6e32c87168d9b1c6c39886cc9a3b1b1c3ad868e9a371b8c3af873c9a3314642a24d17897e17ea68ac4bf09821632689c6930ec5344628f85fa8e8b196c3a24d0f8336067416f465f88a619ec1f1865f0e0d1a3636c86798ec21a3232ec65d0cf11b163b086c49a1b0cdc19c846e9a170bcc2428cfa9a130fe42144d0780de0d92682c55b03e5340e0a4848502bd198633087130851340627e83528b271a8c2c8c75d0d55034e2c884c90b250346068800f01a51b063a386c08d7f1d9c35f4cff8dae33f63b386968d3f1cc434f46938cba1a4a67dc1490132058467cc0dd110b1a343b0867290a322144c1809b10a1221604c809f1109) (q (ReplayFast.packedGroup 6 0x38c284832d0cd2199c36a87290dde1d04359835b0a6e06cc2cb82070b12034c64f4e5d993207140df4e5b86ca38fe7298ca28a23019c2884e3786ca328c64c81bf175a014c6f78e0f838a324a1b2cc99037e0d946ffc2810bf937e610c8dae9ba3065471e820b1c1d0d9664c81bf175a014c0718509065a14b463781c51926374409c8c4306ca0e6c7128ca109be36f439d875d0d561ba46fd8dc29ba332640df8c6f175a038c296813918860d9471f839a9adb37fc071437d9c1a2fc20dfcc95175a014c0718509065a14b40f081bf08460d7437686e90e521d7439f87550cc60df4637843b00da328c307813f1b7a310c25b84e70be238341358bf11c6d06fe071852d03c232545d680531c8601b40df86d50cd235b4651860f027e310c6da817718422fc401e8e0d083a139c6fc8c9697e32fc46e88e1b81ae01e26b6c0e30a4e0a246d78e1b0432396c64f86ed0e521cfc6b641bf80da066407185090dde1d043ab8e5b1b5e328c3078dbd0a6e12dc72e81bf0a46167464f4e5d84d617b26d7c06d03320a246d74e5b842e08646108e3d193d17ce19980e30a1236f46f584db0be632726b5c50b032a06d435a86d50e821d5c6b543698a4a0cd41b44e579bbe0a4272ac41d08990da603883688e2f1c5c3ad87229ca7182c0714e4f8c2e038a725c4df0c0e36f271fce031c4b16ec27e8e249a5b01c46964df781c6141c1bd8c9706560dac20f8e3f19421b9430387290e7e375264dc2b103212ace3148ab286cb038c1b8832d089a100c20e84e7083e325c650861100520d1468d8dbc81c7326c725851b066a038c1b58df706ca2eb26fbcc9b1c96146c19a80e306d6341c6fb8e4f04ea394c6514d6780de359a728c3351ca9341e6838c6e9bef393c0ca80511ca6328c28981b50d6a1b543ab80e306d6326c725851b1bee0cd4728806f18de04e46218df3194216dc3028e570be1396619a806f087e0d9a72bc42306c1394e64d8e4b0a360cd472980e29c9f326c725851b066a038c1b58e4f192537de7258c9b0a36038c1b583351bee0d9603283649cab0dac1b24df7992a2eb47258e5100de37da729c36b0269394672580e306d6351c64d4e4f80e20d92726c3210311392e7268e4a8cdb1d743364e4d83b6326a713ce271885392e64d8e4b03ba2eb2725cc99192a038c64d836f192e1d347224e13883611323a6c4f31c25173e35a85cf0daa1d32724c177025d387e02e8e1e9c8f00ec03f4e45827e310a709c41d1c251b3e3b386cf0595390e6378759992a0df609e8bac81c7326c071875903b601945d6806f06f939062738d97192d1d6664d80e303b61d6270bc5bb0bf11d660ee8c99175a3254025800506fa01b40338c931842145470b832d027e310c3ac80d71b522fc43ae8e0d0dc238fa3acc515032a385c19680790eb219943338ca30ebe1ca421d86e30d6638fc70e80af089609ac0c181309c7f139c70c4e3d8a1a0f746d34e3b85fe097a71cc26f1c39038e0718bad03ba326a71bce151a650e2e19a851b07160d92716c5f11c5a1ad271ac03700fd38ce35a86d50eae17b2718c33306a5387e70e85a304d638c465144e5806a01fa071cc9b01c6387c2724137826e032a6fac26f036917ce1e5835487930ccc02083c889cb326427285f3027a04fc6378c4301da139c7068bf101ae07246108c9302ee37d4097843b1945139e20e841f09ce325a129c43b050204c2126c253049a0b7a2d1c1950b4537d602882711bde387463786b51bea1442711c165015135be28981950366388c0da4d678a360cd41c38dc68be717cc70f8c988a2305dc28880531acd17ce03a85f31946014c0e48c931bde31bc0ca85111ade2fc406b8c2102ee359c37687290d6638740d98e2384d6081c6a74d67865a0d742118d669bdf0cb413a8dcf1c3a36b66f786ec9adf17cc651851100a635bc6108da90eba1b841968e2309c935be0ca85111ade1bb439486b31c3a06cc1358275040e353c6374d6f865a373c63781771b590f261e58350877b0f241de846e8be717cc6b78c989c6310ec09945f38392324c0ed8c95027a04fc6378c43087617cc6da8bf102ee035c61045f39c2e0cb40288e2f1c3a09ac13785f29c5f1ab43af86e31c4704f409f8c6f188603b401e81651c32043a708c207019d35be19a8519070e35ba1becdf71929038e64d837d01c5085610a81f9011a079a3acc05104e2388c0da44e789d232821bece1f1932014c1be851d0a32324c6518e1700f2199c39486b309cd0df664c837d1946014c70b80790cce1ca435981c91926139e70e827109cb076c64a44b9984204fc62181771b690df664c805306fa136c70b80790cd2199c36a87290dde1acc0e48c931c2216ec65084e9192e16b43ac437d993a139c64b83330972146c1be44b9993232742738c9709ca328425c84b500a6385c1c7841b00f219a436a86ef06ba108c2264e2d8daa1d5a39ac75f0e6a12f2713c13918dd1d3e3ae874e9c4b108412b85e09b57021c06741f7807a059404481f7014d038e64d8e1f01c517ae0ca80510b47144c6d54547865600a41a240e381c6326c7138c931932385c28a819500a60cb403c8d990cca19a4333875f0daa1ca439a86ef0d660d7470e81b3040e389465185eb097a151c2c58c9f0b46145c2c74e258a2a06540d98207065a3892715c4231c53) (ReplayFast.packedGroup 6 0x38c03181cb192a04ec6218e3518de012c1b583890d1a016c64c41cb8096072c071c5ff01c516d6032807e81c731bc64980590d1a0dac6498c95009601641a2806501c61aac64f40e384de038c0258059068a19a4651860f0a1619446e186b50daa1d042da46e380ca34fa358c165021a005c053468d8096076434646ab8a4234fa346c0e300960d143348ca30a0e0e243288065192a0d8469b8c928cd30e24333c335086e0a4a2ffc1d900950d161a28e4f0096076464a44e78a1217fc6ae8dbc868b012c0ec8344879313e41e44353832a14241968dbd0e761d7435586e91bf606d21a2c667035e326402580e3192a139c1b5836d192e00ec1a98c4302760d121a9c04b00760ccc32880e3083a0d4c27c8c9d0be636c2273c0e30cce32543288c990a12012c5918b1f09ce0d846de8c430e7604ec3ae8c6f06861aac0308e1f192e00241c8807e8ccf324c0e3804a8ca3012c07184df09c232846ed8c968c031b5435a45ff832a0cb435586e9036a38ac1ae45f3806e363a2c3c3a307a5139e273804b01c6142429a873b0eba1aac2888c6f00c203b470f44e78096038c26d84e11c81112e01d840780be01fa202c007019d0d6e6cd8532868b363c637434380620cb439e873b0ebe1d7437186e906860d141ae835b080e101424e839f08b61c5c21443618c1e168c08ccd9b0a6902ce0308d6880972eb407180b306d60dcc1b88c9719320ccc08c804b00a2013c6498c6f0a52371a08ccbad01c602cc1b98c9706660dc464c836b0896139c20e804506a612fc27e8ca106c2108c21b8439194631bc28381190c0e16dc2f887530e861ac46e18e0e89cf112c5d680e301660dcc64b833306e232641b584e7087201bc0e283671926140c29285211946327c2c386b50daa1d047098ca109be181c2dac59d0a61161e199806f06ce148464f81950a0606d40d9826b04163782273ce27175904d6292813488972eb407180b306e6325c199837119320dac225841d008a0d4c25f87591a0d12e60388d3e889732547228bac86d31d8438541bf8d1a0c8a07dcd8b08de03d420040b3975a038c0df80b3084610dc21c8ca318de013c09e8c9501f604646b58e0e823309d470740fb81c602cc0df84371bd902ce5d683690166014470740b386d206fc5d680e3023231bc22585870972328c28384e71886009403c806f1ad230840718ca30a0e139c62181c5192629840ca80e306f6375464b873d0e760cac270875f0eba1b8c32886ab068a06cc07d80b289cf01bc0718d5b04d609fc6498195036a1ad436a87410a6a3754273844c8b0f038c6f684b9823231bc6ff8368889706fc08c8c6f00de0cd45d680e30cca19a433384b90ebe1b543948c930dc61d0435981950a1606d41358d5b0266310c00480250896328c72985351baa136c26f84e11942382464b444b80de356c62180e30a4a39646a5837b1942325c26f840906cb0cac1a24119837e038c25c8c930a1604646518dd90d6a1b543a083650a6a375426f84e11942384c64b43659c7e046625c8c93175a0da40df813918860d9408c8c9706f6395208cc13918861494071850b032a0cd45928b210656138401485350e7a1cec3af875d0dc6194435583431c32370c1d3844b04d6046425784ad0bfe000c26885bf0102350a1b2c52501c6142c2f9837b192e0cac270802906ca14cc39d875d0d56370c308826b1bf90d96071850b032a0d9437287290e6e1acc0d98dc304d617fc6b685b5193e161c25e436581c61844650825706c917ce19a80e31c0a0d9a25cc1c506d10df62ce853286d32eb464a83690096013c02684b918dd0da60718c950be6328c3078507037e390c1b485290a42324c64f859d0ea10da60df806f0be6328c1b48335175a0d9c09f837b1886325c6da802902ee37dc1be8c208be72eb42f98051009e01346498c6f1842085c6d745f3837e14941b48bad01c604fc09e8c4318de01bc72c80ed1b6a0dec0998177192e09ac1448c21065613840148c9317e206542858e2f03690da60df8335175a038c33483690daa012c028804f009a1d046498c6f184214a410b83671b5e328c283860f1ba90da60df833501c619a433386d50e521d04359836900de17cc65185070c1e168c6ea8c930a520d9a2f9c0e30a4a39647278dd50a0a142c64f8df9192517b60ca81b486d3199c39486b30cd21b543a081bf066a038c6378e4f0a22324c038852906d20d9c65185071ba914460ca850b1be90da61b481be86cb038c30084f70b3e32720dfcbad01c63264196850900a606fc1b2842306ba1bb437487290eba1acc39f87550cc614446de84b709be13846508c97083617cc5f88c21065217b4621813918de10ec03381c5194635bc64945ed84ae38941598ca304d617c2288c0e306ca144421d8dec8a2331bc5d68c9900a606fc0718509065a0d94211835d0dda1ca435981c5192606540da826b0272310c19482b304ae380a10ac54f04290d9664c8bad00a60d946518e3718de396c72e8c930dde17b45d680530262144437687290e7e392c5f88e148a232eb402980e30a1214446108bf11c961cec3ae8da900f200a40128c97188610747064e4b81c6392c6de8ca109c2325c20d85f3808217ca2f6c0e30a1209ac70e86b50daa1d043ab8dbd096e17b272fc2ff05bd1bbe72e8c93032a396c64c8bad00a6))) (q (ReplayFast.packedGroup 6 0x33542808ce907170de4071434380562f340298cf5070a33bc2828b7f17060e2c020803d19aa31a427085110a6604e41a14511870a3454677438b80562f340298cf5070a33bc282838b187a14343748cb50dd61bb4352873f0a22070465384e3034614d415381c519891446674802b179a009c0148ca719aa14041c680e28717021c0158bcd0a2200a40128cd518d20e2c71145118a22335429ccce9071a12cc1e283ee8a2333d41c28cef0a0a13842888d1f0e7a0df2288c087070a33bc2708d93074e388c634838519de13840158bcd00a633d42828b7f170604e41a1837c89d701143b040e38082038a122c24509d50e161fb83848a1f01bc6a343f786d633a42d88d48870b33d40e48cb50a1e076c66281d5194e00ac5e683851832008c29c8ce90b62350c61e85110dc204fc634839509661d341fb8cd5074e13b46c945118b2206cc2888d4e9a87143c01180d71a85354609f8cc489d713ac0d14d4f840e35346464d4b846e0a3a29cc02b179a01440e48cb4870b33d40158bcd03b607246628cb500a204f409f8539191a31a461e8d67007a337c1c2850c9a9312cc1fa4539810e00ac5e6813d027e32346348177007a059429c4d43841601e46ce81b297e32fc46464d3782723232695c02b179a04f409c8cc504aa31a21c1c38319d10e160158bcd06d60dbc1c24d1b895206425f8c13918d11016202807e8e431a3466f46a79b26346c299451180b209bc2f6444b8dce195c0d143978e763644682842306b90e2e1e28ce8870b33a466a84f301c500ae0158d2a80af01941c5402f8346329a015c1d9198a00bc0158c6903ba074c6778ca70a1636242718d48805f0e1461e8055005631a467481d9198a00bc66a803103a6329c276824303461a8c2c881dd19de142c288836d0366323466f820b0c6a148467a402f805e074c653402f805631a41b581d9198a376c67b8247070a30f402a802f09d6068c351859100ae077467740579c8e14440308c8c805700ac66f8065071238d2015c385187a015c01b81c7196a0e5c71a81d900c207740e98cc5191a33bc653872109c61ab4352844b06da33a466a8761083a33dc1a78245078a068c0158c18889709bc5f8438580be07740ec8cef198a112c66a8d4b070a0db46748cdf1c6a31a4346813b19190e166a5844b19aa074c65381dd19de350c60c802b09c6076466281c71a6e0e1401b8ce90b2e31a46c486a71aa2364c1d383f09a9701f469b444b8722112a1cbc39719d134de674805f1a6d3526352873d0c2e14d21c2c02b09c632d42858cc50eaa33a439e873b1a3e1a941b28d890346100c6348241006e0e146a2c01702250e1601b805f19f6337c1c2807e9a8733a402f80351a6f0e5c03f4d2b838e32d268ac59d19e9341e1e283f687af086c6d543d187a2117c1eb4d058b2233ec37280171c5133ee28a805d0b2238440d94ca3843a148c69a4ca186360a3a64fc2410221325e2a78c96993b08dc12f442188420d5264cc50909c2379264bc08903cd325624585fe992701846da4c6f8a4234ba13cc2790265310e02c8510984312241e64bf18c2e04625d6c4df0c2a14d2592c61709692c8e2748364964317b46d6835c963f04841ae4767883a38c229cc1890452029a29bc03b0b69146628c8e16896b14e425a85368ec31084680475f80ca35023a0c60f0e811d763aa84e100621cf468f83648eb714246d347598a1606ca3aac4e10a650d9e29083668ea7181c29847519b5a1b923a5c4ef0a891d1e68a8d8c8e87146c1b340fb9a1a03ea3a0c50b0ea11ce61788cfa8d6300f435843618a160d82286c50d1ba11cde0338d4e8e63019c6af46a980ce1aa2394c2f31a09038e19980e28e4f0ccc6ee472580ba37ba391c32d1b9d1c8602e8e388e3f03bc6d94717832635ca36fc6211b0d057e0a4815e82df052c0b74175829605d2316c61d0c59068e0c981a282c305240b041638292058a0adc14902b505760a4815c868f0cac1a34173829605ca0b8c14b02e10d76196835c836706540d941b1832a06c2327c6df0c9d1a8636f86a08d2b1b7c34a46898dbe1a2233dc6df0cf51bfe39886fe8d0f1cc434346558e521952376c7290dd91bf63a386fc8de71d1c37946778e8e19da2dcc75b0b711b1e3ad86c68cff1d8433f467d8ec219f237cc7610df11b463b386d081d71d9c07546cb8ece1b2a335c75f0cd5000e3ae80028b731d2c2dc44bd8e7212f222dc72708b51c2e391845a8da71c9422d46d18e3e116a33fc72108b50b2e36982ca8cfb1b4416540eb8cfa03aa327c67f01d5000e32780028cab195400146ef8a4209a2374c0571c791b9602e8e1c85270cd414946d5832e36e231bc6210c6d175625085d48d6b0ccc6bc468d80de3522328c3331aad18e61998d748c6b01bc6a245c38c46170a0f3c19b03cd0e9619b83a482d705440b541ad832e06b21a7c333069d0d5619983548c67188431a46318c4218ca2ffc6210c610d9e19a836688030ce4200417f82a605fa1a8c6210c710d361998350868b0ccc1a6421583360852128c0711a5506d61998d5281c70f141a8404b836a32641a2805d1926015c610804b01c6018412886a906c704ac0db80d084a3012c0da8c99068a015c61080b301c506d60258389066a012c071806108720d8a08cc50b032a04640da41cb84a20b7a071c04b18de) (q (ReplayFast.packedGroup 6 0x13e4718438b88d20f4a1c2c48b0c650d4e245835287071a543884381834a09821b1c39f07c50d4e2b78d208687095c2c143279a760f8a165c51f0bf10a0e07e815e84ab115c1d8424f8abe241a118c41508dd087610483ac843704140b142098dfa1a420fbc3a508dd07b633c868283d701bc6a04137813a02e4073c175012f0374027c6770d3900ae015804f00ba016c5d1404f80562ebc02c8ba48057013c028805318e1009604b802b004a33a42d38d48814b17842ed82371cbd00ae012839519d1009601280e719bd00960158bcd19de0dc40528025194d046e20f8d38805f05dc0338136804b00940158bcd03a207046628cb5027a04fc6468c6900ce00ba052ccef004a00ac0cf84e301ce337c052806903c200940338c8d00d232d40158bcd06e2014c1a9813918d237cc3088cf6814b00ac5e68cef01ce337c1b8850900a6009408d8c1903d632d405286a30b223644372835d084604846828c8c83d700ac5e68025012e328c10e81c5198a04f464683630e61046e01283d7012d039e04b802501420e0467440a599de00ac5e680270e2e07ac0f681e909c6068c04b80250436067c058858516fe2e0c0d7850b03c202942c8873b0a66165c1948230814b142c02887590bda08d418782110d820b2a050c06b0d5501c62048b22805f03b428a802b179a014401281771c9234cc211826b1641009608d80a500562f3461e804d0142335401480e700f2198c2c88071196a07dc2f6826b041233bc270802506520aca012c11b014a00ac5e68c3d009a028466a802901ce01e433286a5004a090412a802e8413076c08d41f7823601c465a850b03b633ba08dc071196a046c0fb85150a16337c677806f070507fe0378439026507de052802b179a30f402680a119aa00a407380790cc616440388cb50366081c04b8d7119d1046e0ff8cc481d313442f040e7987a00ac5e680d7183200940fb8165007a33a405280a119aa00a45c28b810966062c0c88317064e0b7c077871f021e043467b84030482093c27483650896329a052c02b179a028466a837307ee33ba050c0a10a723062050c0a519de009402282830ec233dc26f8071196a142c0158bcd187a035c041804d012e1074718834f097e130428083a7194e028435681b3040e33a405fc5ab0b1d02860158bcd004619ac35280a10346056464f40a58e9a0096634802b179a354463481db19de00ac5e6802500e232d461e804d012e02fc06b8c1919d20ca425985ab0322039c66a83f309c20dcc1d380a51b2608c437082070b221d62073c38d1a0d02fe0ed8cef00e232d4285802b179a0a5c0128195187a01341a180790cc616443ac85ed041202fc66f838519d10396280811a817f009402680790cc63644332832d1b320d741ed80bf0ca6039407480e704ee1b342144385812e00ac1c28bcc868700ac5e68343012d0e1629086351a6d0d0e09c8371191a33a466f85210c690a1e1bd876685070e3467442598a02011c1aa421983ce0b7a038c071039233ba0ffcc8d005604f45e64071812e148c61e802b179a01c40ff836b06e212e466f41ff812e0864291802b179a2e145c0838b183233a42d58d2b191a01b40e28d35198a0a1c141813f03fe31a411881f71ab101c603881c1194d01c633286a5012e0864291802b179a009c27181a30482071466282451b1233dc634825919be01c472881c5198a372c39f83430b2e2c921a1c09704320d0a1bec0f108010d0e069809684b3372c39f809700562f341b885090a66165c2c7841f042f134426085e0812f0d0c04b8c8d00562f341e0802b179a096460c83b70e7e372c1c58c3d042e1cea1a1ccf5076e0e146778343194e138c282837c8717008c0268e1a868733d41c28cef0b3a0e2c6e5873f068633a21c5c097191a00ac5e6838b078301440298cb519be33a4294863487170edc0158bcd04b23064011838519de33d403c80d719d230f42ce82170e760d0a10bc097191a33d41c28cef0a0a16443548d4d04d6085c2f68cb4812f00ac5e68097194e04f43584343876e33d41c28cef0a0a14cc3aa84db09be335467b838d0836046e0238e30812f00ac5e683b704b2306467a838519de14142718ce90686337c1be832d0326013c011873d0e761cfc3528d911b961c5c1ae80790236025c3294343870a33bc27183b700562f3412c8c19004633d4282838106860e2c66a84b307ea0fbc2cb83a70d4d0d0e1c28cef09c600ac5e6804f076e096460c802319ea14141a18078876f0f041db8c8c87830e14677802b179a33a41b88720876f0dac1c28cef00562f34674837119be0dcc66a8b85170204e4634841d09661ad422483b707820f1621a842f08dd0e2e0158bcd170a2e0406b8c3d00d612cc6a084b107de10d421783b708dd09661c28cef00562f3412c836b06e20dcc6748cdf19aa01041e2838b069e12fc20e863517e10d0e6e5873f06f90966674838519de096465384e30a220d0c66f8cf50a0a34ac6468d15071633546a18c69070212cc21c8449080616743ae4d43807a059470685e50806090422583649a5700ac5e68139027a31a4662816509660ca40c84d15897e18d212cc02b179a0964634813f0d6307446624259970a2e040fd816503ee1ac412c824f1a560b7c646832502f20622374c20b0eb114461a18cdf00562f340138029194e) (ReplayFast.packedGroup 6 0x47415086770d0a050c07b816b012a0372091c22f1afa2ac2075ccf7144502164818db9010a07bc17f88bd0d8618c43198555092623cc4cc40859b72257404c82f10f7e1eec0f782ff117a090436186310c6627242aa8471092631c44df868b0d2219dc35c86fd0e720ec407083af03e607c41ed8459010a01340138341058a067c132826101ee08dc4d581a30d4619b400180c5024603aa479c2f10132078c47989979aba07ca0f7c1ef120524060958dec8e530a7419141ef8322274c17b88bd1b721ca411b826104c6067c07b81ef132e240417889ce83df0bd468186910d72266404c81e303dd1ca64e9822f05ee22f44e88ab103c6026417881490c3a335434586910d7207bc394819f144209841878d68939f078c4e7815a9c3f010413e4a999aea291a45ec191120622f42ec8db913a6387c4cc8a99013233e2208c47f01fe104270fc0bd150d38763478685028122f64818ab1117a08bc4e8809903c6335434886b90e522ab2253c4a7025605fa45ec5c51b7208bc45e4d6b861e288a21ac58908692a666388a9891e70bc463888f293a336e44cc49cf9aba07ba45ec9d1117a25744e78d6b090a0bd42ad87658d2a1d926e7c0991b9d386e189894e9c3313dc27885b29203265c04c89009c1f1a4435c81f09b73383c6dc8d759aea2aba70ac45506d2103a707c229148d36e66dc8d871c1d384605e80dc9c1f08a40c84e0987f231a624f8c689c0f221407041ed83da051a6ffc47f1bfd38161f781909c0711fc1738dff81fe057a6fec25702d537ee07f85389bf31334269858c9bef026c0ae4de19bc21a6a6fac2f51a0537ce05d80de9bdf0db45de4ded846e0a2a6f2c0770289378634281448ecb1d943164ddd890a329c07f8dc69bab001c0654dd1880211ba6e7c723110a03626e3c3830a7136e6114822b1af536de03081329b670da43414db186d614d2085c491021536be05d84a1187936b611c82609b530bfc6b94d9f837e056a6cec6710ce61c0c33c83e308a605826cccd2b0176025a6c6cc8d16432c842914d878ade0fba6c0c1f30aaa157431b8a749af3343408a4d758c922ab26b9c56d0c6d35be17386d29adb0c3469546bb875232da32ec65d0d7535ae4ae8cd5117935a611986ce81930c4c0ba40c78192031a683c0b90626341a6afc5231abb1ae43484d598bb6098a084c1070212007a6abc4a11b09345637e83da890312042af8d14818f031c00f4d538476170a36ec1430d0e1b726a8c3d5071a0f4a6a7c239003d10d62ea83130869353632e86dc9a930e841d181e696ff118c2368b7f07a5299e11d82de91e723cc3698a669a8733fc1914d3980820d5269bc017026534ce2df84d8811b02340f34d2b817612840ba410b821605aa68ac09d07b533162af8cc49a0f127c0ba4cf7817204740b74cf586360b7a677cab119d3291c31f8aae99bf127c0b943cd88d20f3266ac4850ca5331604e81f28dff1bfc35d421184221afc36b4ca1846e328209bc313026d2da62858b68993311cc2074baf86da3262051c4fd01451ba626f8bae8d9b127c366428385da0a0a1c0c2fb0701193e0338e4884f3014437440f381e609e230fc14d0c9d03ae0a680ea8b73187c2dc4bf185e21ad2391c2f517e101c60188070850f01141434135866a04d202dc05b0e45080e27d8202884313f421044b985f212e22c7c4970b1d1b5602386d48d6b120c35a4cb5890606fc35a4ca788fa03fc17a815e994706dc6db4c8d85ca0c8a051c345092a028a638c47f0ca51b4e24186d298d336040b94c3d82ea013c06f4c19893e047c0b9445b873e11ec22d4bf1890a058212ac48301360374338867319fa1be412a8174979b15dc31b4b1f8952063a369c09b02c1080e01f820303590f1e1dd83c708dd0af62508d3d02e10aee15e82bb0da51086022842082af05540ab8b1e975f141c3038534974b0744131435b86b606ca5d1c26f0231143602e850c834300cc27681a096af0f745ab4b85820603fc41a4b1f832e00fc00f43c38206068a1bcc5911b222c7c37241b586f20f0c0da47af808a1eba5c1c5ad09de15f2433c037021d2136426809f10cd2e062c981a096ff11b40a8846302ae02b4053804107992da626e8532964b220432588a096471b641914b218d721b6a428c8511075241e5788ae501ae2b3a3d7c15502a2381a3bfc1510ed7054c0c4418d82a2054c0c6476785620442288c0430a211d86290858c8ebb13442c0454b8a96367a3acc4f9071a0f0c1a6473389921602390cb6902a2054c259818a8e3f0ea41b98d9281ab055c0a980d48dbf1ebc3bf809b0ed51b3608f81708d87123c17f86de8d6b027c0b046b18c4a154423746a988f20a0a288c25d0a211a9e199833707991a7e23a83da8cd715a42b084d88baf174c2eb84d88ccb132c25f85e08cc711e432941f58cf61cca051c4fd09d638c4051816a83e307d415c81f08ca70bc404c81608c6b33245e0836f19ad169e2a683a48b1f0c0c319453987f2103a1f7c49707dd148e17283f68a2313fc0d644e98dfa1a7225cc48b1a4112c617c8d208897027c0f944498c663484074c4f701d215f221ac21107eb1a7c361416387ea344c0b144158d761a4c0b143f783c607ca1fac55f090218b21f7c3031a410f6e1cf83b086a70c041a943d7834a097a1e0c23704c50ede32d83e2872b)))) (q (q (ReplayFast.packedGroup 6 0x1442d185910e7604f458c8b171bd60dc43928b108d67189431086b28e4b18943b0458d83aa074c5698ac7158a183c2c68b0f0dda2b5c2908acd1d0e1c92587cdd90b221cec02c860f0a16074c3a0853106d6138426f8acb15b2106c07246ed8c4a18842cb859915aa1ace0fe87be8b1b37642c8873b0a16074c3128623032e39cc56584e11b7a14c45668597066a136427d8ad50b32163456b402b83aa0b6c16b828b03a6188c01586b315b6180e29286028d671bac37685250d651bb602883350c4a188c0cb8e7309b2136c27f86ed1602180c58e8b870c2a2e8a580c13d16291bb631186ed0c062dea376c62306e62d54301c4370c0500ae16d82d70516074c01586230dda17ec56d46ed827a188c2fd8b1c8057074c0158ac70dd704f4585402b83a600ac28f8adb0d6704f458e402b83a600ac0ea82db05ae0a2c29586b304de2b1458a85fd16220dc425f85030c461884211835d0dd61bb468f873f175a2c6c2ed841b08062c3c27085468d67140c0ea81d30bda1acc37685fd08463a0c0e9835d06d63a1c1b88b151cda04ec072841d16013a1e1b581d315a62b141b6813b15962b0c20e80e49d0b13742cc85309d072c4409e8acc9d0309c43068a289cff2c9c5868b3b0e4a2d1a73ec501050d39ee292843f0c051cde39b8aec9cf310e40f54e778a42165273ac4bf0bf139ce3128623032e0ccc28084d89ce314242858b2a9cdf185c6de4e6d96b62d3c1b78ad28b27164c0d04e6b801e0e926dec4e106da36f26d2c50b0a690d6e285835a841703fc1628dfe833f03040cf40c3823a361414d83408107020c10580c294d314546d2498b9316157c53449c980222722734c15d0e0a12aa733c2f90c613996246816a9cc70be46b94e618a3609a2193c0c1064d10d606084349bef120c6fb4e4185ce3902354c2ed0d51397e013804a89cf0174273444989161122682c0671a0932d61788cb49cbb0c2c18489ac9cb7005c0874e598a4a385a729c2f102c139061788e409c7b13cc71e4e5189fa0d52727c41b04c5392e24d88489c930c3460c406d80da36d2064c0b9019134e60078005014d0f2e1e58d389c8f0b5416682609c8b005c00480aa81e303c40874e43892e0d42720c2f512f1042e17e810a83df054c0f74e3f88f21ce271ec0411c61378e27b8de30b0138e62798e30835306a402282648477237c519809b110108e611c823a8ebb130c3ae45698ad215b41aa423b85b608ec6e84e37832e06640f048a581362292399c1a90091106625f87328463106411846bb8d7632f2717c4f9068934e627c8d389c570b5416682669153027404c88a89c5313f42ed4e2780ce01a46f648b1813622c26a7cd0f1a9e0b7a712c4cb097e176a6acc2630b7603ae0758d589c1f0a844384d37801e34da365c09f0aba383c5f843f7813e15741fb42b78626306213bc1430d021a0c365867904ee0adc6ff4e23823e0d0460c47638b961d8a70dc11f1bc1177627f85dc9bab017c6ea807e835b13ec0d64dfd85020aca501c0071405379e0038005019934ce6868d3308dd095618980b904a9086e176847f043536e604d8e070da535d605c8c3c824735d40914d9585c6092a6c6c9ab09c936062928d948cfb078c175867c9afb0bbc3164d6b883e05aa274c4cb1bcd048e09184e9031d2ab628881e089d308a4274494f8d0e092a274c22313322ab44e9894f03c602e4274465d8cba07ca6b4c6c50495357614d824a9a8b001c6a24123824606045234d1d89fa17823b1c2ed0ec6288a2f7c5ef1a0d032e00c80130195345600b8011019d340e2e5853899eb34741414ce9847e0a325e6c3011799048e09181908ec704143b141238452048a64dc56d0bfd325e68a86908247048c0c84ba589060f6a091c22302452ac617c8632955f146c26c4a03800a033a091c1230321129e18d84a68d6b02f439c43f787ee357435a412382462662481c5bb0cca17ea091c22f1206048c4e98099010a280c17c81e305e22ab407e815b0d221ae46c04a8781761b32162c2c50d1d048e09181908d93092c0a386878d0e1b22109c30d0645083e10982c1041d299e07e815a82df0c4c0b74a2385da11fc082815e8ec7347412546938ec61a4c1414765890a0bd43b287229443006400580a893a300fc01e825e939f2fec5d980d7184522f65d28266810b021445e822515312726002810e937f011412f49ab801e0014055495d8036003405348f386120c8a45ec22301091efe27d857a8f7713242bd46bf8252049c00f45238c46299a042c7bb031e1afc29181511b720bfc31080850f7e08dc18d82df092e0bfc1f7858f192e37f23dfc9d313a235ac3dd86bf0a46125c17f8085052e0fbc2c7855504ae05ac04a8d8d148d1eee15880848d7f2ac429186bf030233a235fc0850562063a291cc9b010913a621a8a8682df33f435f816f041a045c0d7828a86831a6c162c685028507c627483da81d7097c27f8262810b36e4075808505fa07c41f78555148e274c4cc8aaf06160aa464686d90d6e148c04e8a751ae635d20bdc17b01f507c60758cee83df08dc67a419f83c610d2075c0850302253c6dc89d3024602142c785d307de13dc24b86c30c420bf40c08151064a343c0758237014a325c2a781e702d6003c00d84d9037637b414685f71b6903ae70d8aaf017203ac511869d0d36) (q (ReplayFast.packedGroup 6 0x14c1b88119005213846de8baf0e7a1cec39f813f1a3e16446c88dcb0a8e364c1ae8079080611ec1fc839f093a0534385867f0e361cb421484ab0bd62be459684b3008603b40428112829b05340a78abd032a195208cc37100a6142459481a516aa06ac08c84b483570dc402985090e7616446c881b30bda0d74103826b084637a45a9850d005e2bba0d2c5eb1b36069202dc1b50056016c5a4868d169906962858741023337ac2cb86b316a1016e12380bf005613841b9827906b6016c68f873d0a6a36947388d77166d016e01580bf048e09e41ad837300b60e5c08c8b3500e22be208cc37309c2188c028811904d604fc73d8afc80b7138401483731b260e9c2a38403005602fc123827906b61894310804301da0b74028811904d6044c08781ab034a16040ff8b5d02ca016c57142dd81da010c312846b05ba119c230819716562cdc19a8d810356044a1adc37309c20b5c16d85e70a0e0a3429a873d0e76347c2c885eb16562cd4037807115f210e46ad427986e61384311862109fe0d6c28385350e7a1cec68f85910a8e17ac201827886b713fc1b984e10c4a11ac31182dd08ce1184310819706b60cd426c8d810a0614d439e8d1f0a8e0e5c201825d0bc50d6e1b984e10c4618845958da50e7a347c2a384030bb5091e30b80be836b091c05f81b506b509e62f1825d04f10d6e596838d01ca107413cc13f15f106d612382791ce6140405f802b0c4618840da851f087612dc739850309ba0d6c1b8850d09ce2eb439d8d05027e2baa273c13f160d13761b880ed083a03941c68b6f16e2143426f861515e6019c27341b584f2091c1b8805306ae39cc281852d017e14ac0da84dd170e2eb439d85910366081c6b88b7289bb140431186210836178c12e8397827e2c220dac37100a60d843a084dd09be165c35980d316fa087c28881b4848f09e40e980bf158e091c20d839701c9091e02e8e7303a60b4c16d8ad909be18541cb80e50806107456188bd048e1b5411581fd15aa13d456d85a30b6e173a27ac6210a3e2b5c376862914090e5e1c68ad084f3140419981d3017e189423582dd08ce0b5c23082db032e09e45638acd1b020a3456d860f04e228a213cc279072e2d7435985af16b10e5e13c80bf05a60b6c73e837b01ca106c45e86d503fa06d213cc02b04f201bc1cb427989ba02fc13c8e730a0600ac595805109ea2d8c2a4873b0b2217b41358e008a9339cc28184dd09ea2d8c28f8b5f16d23a141b5861501ca106c5b044f58c1e375c2f542799ce6165c359827916562d7402884dd0b322d7c28f8b6306c20dac072841d027e2bf213cce730a4209e473e835b827e2c1213cc5991cfa06d609f8b02817f00ac0e982d705b62b2459380bf167239cc1ad8b3b0b1a146c290828d168e2cfc5a185ab1ce614845a1851b167e140c028827903690e5e21c837b1a8106d673985211686146c59f8503072e0dac0728b3d036a106c5a0860716890d6e1ad81d5167d0d6e05f8b391ce6140c0e98ac9164e00ac27a835b16790e5e73985030c4214cc26f8b45083638921adc3710c4a18841ad8b69168207f42d787be86b70dc4028873b0b2236440d9835d040e108c6b88b430a1a341457640bf964e074c564802b017e2cec28a836f03aa2cfc1ad8b430a1a2bb42ee806706de1454028839686b713840e98ac906de014427a835b040e35c459e44f58b2e1acc2cf8b40817f18943118197066a02fc59f84f5155d02fe593802b03a62b242c68b470a260b6c16b828d066a0dcc05f8521168615242eec7550b57165c2cc86b31681152602882798e7616440d98279040e1cda05fc4e10a26074c564832b00a206543128623032e136427d84ff03562d045a286eb0b6e1cf439d87350b2215240d98b43167a081c05f458d8c4610fc1bcc5250bf100ae0e9862305ae0b6c14581d500562b245938b3f161a142c2d58b470dd2177459c858d06f2180c59d458d8c461d542cb86b31a2216345a043798a1601441bc45dd83a62b240ea8b3f0dd2142c028862508d60b742338461032e0ccc2808d81167617741bcc3790e751776739851f1686011c0e98ac903aa2cfc37486230c421c945a2871f034a1772392c50b09be14cc59e85990eb22d0238fc6d505a6188416d851108363562374c37306e22ce459d85251ce516ae0e9802b15922c9c58681d5167e0b4c16d8dd90b221cec2d586e906d60dcc1b88b39167639f436a8e4f01c91ba63748b450a2204e457d46eb8c4618841b986e90bba2d122d5c1d500562cfc5938b0d1bb2164439d86ad1a3e142c0e98ac9045607f40fd8b4115c2016c59c85ab06d60dc40728b3b08361c945a28b430c0f181c74245ab89ba2c9c5868dd90b221cec2f3850b1cfe14cc392858d8b322d0a02dc02309ba1c7a015c1d50056163402d8b00896f106c2ed405b8056163402d86eb096e1acc30785070b1a17ac2c8873b1d0a2b1225bc60f0a0e16342cb85ab096a14c41b98371096e13743b082711c6617aa3b0cb2d16522cac0da8b308b571cec2c885eb0dd5016e015858d00b604f458c85ab1625016e02d86b30ec21374562c13d162d1d8630785070a621cec2c887610bd62c3c59947618dd601441b0405b8c1e141c2cb86b30ec22cc45858b3309ba2c3c29a873b1b22016c5624b0f86e22b163928b2a8ec3165c359860f0a0e) (ReplayFast.packedGroup 6 0x122c19086af06a634843b58d0f060e35cc2cb85ad1c9a129418d86a70d6638dc15986c30f3a19b43db46b389aa002c009801d09ae006403f8445088e10040fb426389aa131c13184b8862f054c31083168d5f207c3248824812f152c05c80968d530b9c241815e8d4f0aa414e87d28d2f0c6c480429f854a0a7c3e2468d8132026c3d645ef8bde335233ec3f9040d175e15685d68cdf20ac31f88248cdb0b9c65a83230db219e470188091ae61fba335c49319351956326881e8c9f02640ad462785fa39920dac49703690c5e18b82f91a1d187e05d80dc8c37056430ac16d0311183e2e2824a8c0f2e7c62b836f18a5180e005801906a635cc05545fb8efa02743c445eb801600640538bcd1441178e0a886210606343a2eec4cf0332135c2fc82908baf06dc6b045cf813a026c45d45b98b722e9c63a813f188116e62dc8b9f027a312a2dcc13b02722eca054c00f000a02a22d5c2c51be9166630e847d0cfd069e0d386d28b1b13c4693458b80ee051a2c0c5cb081d155e6db80091b1d152e24d80c88a7302644cb86628a4f14e42938c188a9335340704547861a0d061a081728a6b0bfc3194327864e1752103c47f020a081a296c11f1c11149e386869a80a3009c0288b810bd9091612285b70d461d3c2f8450d82461dc2280c06b1a8113ee06c888502c113d602083cb06aa13f41a844e78a9a022c1d2400d801a353a084c00d0211137e00686be818f00340634157801a055a26cc00d0a95134e006866a899b00342eb43b5801a0ed208ac00d022912de00684d8803f003400f438d8a0e137c3a9436782ee375219bc03b069d0cd603f803702d50cce311862109fa12da13cc67d0db1019e284806684db03fc0ae416385ea027c0b141b3801237120a6ca330c9629ea00dc70d0df5003600d881b001a134a00dc01b029a003425681b30311046604e869e81c7107c2c7401b89ce0036006801a819b0c5408c408785563582006c22d01c61e84006881b01c6033400d8e6304f2021c3bc84ab0e5a19e432986df06ce06941c686c30f61021e043881a8037003400d881a829f0bc46ff41198556352a071c0cd001a088c13640cd801a046440d401b9052191c411400d895e003200acce50b3a33aa006c4b3001a061400a801b095a03340718d0d100a053c5b783dd15e5053e19a8b5881c7006c00a80cd100a003419a8af116ae2db2006c4cd103600340c380e30c4e139a071c4cd1036003407184ad0365038e0a787dc801b133440d8df9066e0ccc00683eb0912038c1e7857112b9139e0a787e2801b133440d800d003602a427387fb0f42026c3bc44e789662b9457384af095a343226ecd431c91133626684d38fc6192c41444cd89a613342ca82271bf1131624c84aa897b03fc6fb43f785e20fda233c47906cd1186173820a88b715542d0443f86e22ee2214cdff01fe07b21fdc4ab0dfa1cba1ecc6f90d3d0f5e1808d20872f0c8468d438d8f8e1ea45f8878486f3047c63e436789561c1435443618d2e12aa1adc12104150b7607e814284f311e423a878c84db08bc40d882304da191c3e0426d845e09b45e6881b104609e432387b484f308bc40d818110460b74117881b1046067c13c4339862635d217dccfd01910b7632387a284f3191c400426d845e0fbc26984c504c708a42be42478ada0fba10ec47f1a05081e5118383081d07fe724811f068107061ea85af079d06d6181816a83630bdc0d841b38c42054424b8d0c836308dc1558262835708dc15583150515069e1b187030d15069607f8e68832b045c09c817f0162036a0a7c8290c7e20ba0a6c48b0c420cdc19c8153094a11ba08cc8290c7a20ba071c4890d4d03161b98dee817f08dc17d83d68143026c10e408789322012041c66d01890206347870d081901e625f84c90af9019e271853280b700ec680405589162ac2029c6110b3e2aca01fca570b12297a014c1c1005100ae29385f8805307440ea8053005202fc01586250c46065c01f8e73169e0cac02a833509b2136c27d84ff034e2dd45bc805b087e17e202dcb2f032a0b5c31082db051a2dec28982710bd618242db8601144e25ac2ab84bc80ab0754014803f1ce62cbc0e98b5b1cda016c31185f90bf6108c1358054807f014c01481d5165e01440158503099a12fc02d85250a3e2d6c5bb843b0bfa09ac2f686af0cde00fc574806715ea05dc038cd650c9d019e02880d707ba020a01fcb7716b6074c01f8af50a1a0dac73680e316cd00fe01f819700ce021c00f86bf1ac9016e01481d5165e02fc16b82db051a3a045bd40558ea229a2029c02903a60754569402f8c4a188c19a8aae805302fc01581d305ae0b6c0da8029158e2b2c28584e100a62b3402d8055158235dc1468adb0c1e09c40178da50a620dac37680a115ad00be285873b0b2206c41038439005d016e0e98053159a142c311805b0e7616442d185ed15b609ac73d405b83a6014c566806f09c2142c21c805b15b6183c1b0853106d61bb41b38ad680b7188c1bc405383a639bc270836d00ba0d8456d832b0a16065455d81170c361cf439d873f1a3e16446c881b30bda0d743ad820704d609b4211849d1bd22b5c28683d90b162b0439a80671b5633ec1fd8abf010200b432a83651b2611ec22d870b0c3e01c42dc4029836a02fc01581170c36091c02d832d0a12))) (q (q (ReplayFast.packedGroup 6 0x134e0ca858b0b321c3c0c384df0f36134c3cc4599869a14361d581950886052c3f287e70b1614343f4458b88f606541958331065e12e402a85550b8a006a286c5dd030e1e1a273c1870f150eae221880f075617741d584df0e1e1bcc0a584e706ea1fa2273c7110d2a1c3c37983ab02962f340a783750f55137e23f850c87570eac050814b0f321e1c1ba86f106d2134c273879a89a70cac19884de8757061c0cac0a10fc105d605c80dc814302840a587ea814302843378773014206540ba8183104e0aa41ba86f50d12162c324863f0f2e207407e866c8143065405087f9096605d40c18827075618fc41643ab8886121c0a5832b065a0d4c2b685ff08360f446638d391a8106560ba8183094a209c050814b0bd6134c24483ab07d616646b9856d059a0bfc2ff8665065a0aa403b83750dea19ec3448de5028e065404a83d11c16376c69f8bbc8b3318fc2cc43ab82ea060c4138649075505d63d288270bf605d4303878f0c7e200c1f7856d0c921ffa0bac1750eed19be32488268c0f056430345fb81421fb40ba876c8bc31c6c21344d38fe217ec3c5434d8de60dd2161c2691a8212fc002834c82eb0c3405d817481430b0c40b80a109a61e92050c5e101421dda336c6c30f950dd6195832d00ee0dd2331c58f07de107c118818d03690b0e221814b06560cb419787eb104e203c3bb807708f617ec31f83750f3e20b437882c307dd0eae1d587968cab0d1471784fd0bfd17ae2f58768875717ec405401b8756006c20544d3893e134c6bf8e488c0f05b4726460385ce0a8c0df82828587155416145998f3617ec406414b888e16640a542078b96081a2ccc599101e17ee19583310bc517ae19583310ede178e23f80ff0102380a0a5c14b0f4a17860c1879e87671bf41d945dd890a0cac19880ff0b87020465345af870637fa286c32b066214322ccc7e1029606143d244d78e261c22050c32b065e35bc24180a082eb0cb419784a11a7a05d226ace631ae60c0c0c442c38df20eaa092c5e906220494634414b888e111426b836909aa127c269871d0d4239240a584e70585143607f840c89cf0cac3f080550b8a10440c3879e8587111c407414b888a111c26b836909aa127c269871d0d423924161814b101a1f5424284b7830e1e420a5c14b06620cbc2cc847f0fb6061c3cd42c3893e134c38e86a1029612dc1618c1889ab0cac19888071026135440a84df8b8e11f420544d589aa11ec23f87f30f260c0c0c387d71ae6192440844d7888a135c250849f0ff9135e38a84d3102d13561958331081610342e280ff0b1e1e4a269c331065a047c21344cf85ee368a263ccef098e1336322864b1571131e67784c714a5031e063817e898f18f452844b7865e0cc433f44818aca0a7a14dc29b053a27a2231ce471bd911260f184810dfe0062017c4f70a9a0a7a005c00b005d0f3e0058d328213002c08443b58016137a063c00b018d032e00580ca86a3002c269431780161332179c00b0e4d0b6600583b4822b002c08a429f801612da00fc00b003d0916304824484f3016471042738b5a0fba136c2ff0bc1098e04f8d5f17e1002e005882b04c6209431d822f103d098e005866f0fbd002e00587748473124c1a8406786e2019a10ec607173e314c3a1837318b108161818e42833b13c427785fe833700240028132833311fc13641638906058a0cbc1050439021e18a8086831b0efc27340cb8c4235e2055c2f90891007616c823880330bcc6624013847e170a005c0130c42002c18080191a1e08a40c64019864a002c18080130336065c065856f040a0fbc2f5400b8016006400e80a70bc60c940558169002635cc065c19d02450076065801d0026098c0cc850c84c7032c00e8013033a06661318d7282bb02f471f40cb80260c5c19285e30315007631084d5098e00740ae82f9062e0c946878463096215f42d782270196241a0aec15d0331098e18181908333004c0c7415d803a13540cc819704c6178c0da831b02ba07841e7858e84c7004c0c8419d8caa1f7a0aecb8307dd007600981990016007403981d9033a03dc3fb815d010a1ecc3e4810d013a178c18383250fb2063c151831b02f20c745f28bf315be2b7464687d10f7a09cc13c415d802611d413180e10ce619dc33c86db02ba133c0c8829f0ef9133e00985e3060e0c940c7831b0f6e1f7c3538c8c84c702743db419d83b201cc0ce81b509ae038426b80130ce619e426782630f921e9c3318782899f1fd43c487ad08f2394a131c6730cf2004c131877d03221e5414fc31704461dec3c08137893604da131c2ed0da506760ce81971c75004e310848b04c6054418184cf0c0635cc0b5858f07de0a7c2d685fb03b21acc00984a31b9a17722fdc199001600740cb8df103c10a7e13184cf03060a7c2f18321044a0c7a267c6af053d0f3e12b82b2853f098c0c387de84c70a7c3ef85fb06520f3c26784c70016004c13183e70a8a01fc71b43cf8336188417c819d0bd60c9416f846d00aa06142fd848b04c6088c1e780cb1bb6241a2fdc22f053e1f7a26bc68d0bf507be17f81ee853f0c8433682ff0d7e0a5c14f84d703110a7e14f87d305321f3235fc66d05fe0b843578353044a1afc19186d90cf21e743db87cf0132299a35fc30b0f85135e16684cf0332135c0ce828d051604ac2fc466d8c42) (ReplayFast.packedGroup 6 0x574532459986c222221d5c6e9023212a43b584fd0eda16643b787730e860eac0c089088ee7078c1fb85390ee3157c55b476f934a0eac4cf476d826e19023b5c22f02311da60c087528ec7047415083408ec32424323890c8eb728943238a288eb3281c3238a088e9f15543a7470997e2027c4cb46418c82267432389a08c83190431e899a8e071c243818ab48eab282431e8a0a8ea7243431e890e8e9f171473347438302243a3a0c09d1149154e2a983a48e7f15642ae891485bb0a9c16e47258b9e20fc04f88548aa7154c16f46a78d9e1c9211ac2ed0469133e18a84ce8a6f1a9c6bd43ab8b2e0eaa1bfc37f0a6d175e18c85d68a730bc429c46af86160c3448f464d85fe0c5c31944498c9619344ea43d98e7e26da08cc6b50232192c4ec814d0232192c68d86af07de1554547873511421d0404e83d90ce507d625581f50e81046651c8a330d5e046427a8a53137611244bd4741813a384208cca331472126423a84ab0e5a1be468d86af11020fbc2aa811912f51cfe32389b48e6f03fc4f2472f88ea19cc33b86f90e5e0ec422b84aa8e6b192c4d14727933e15644d245b5806a16d201bc109036900d601a803682c339040b0472590c62124060888e8e331c64431471f90be03044454719911e1754424470f913a191c4504205840a1512385c58915691c26323863d156d1c1603e834b07351c0e3208ab88d7f1afc4e180bb12351bfe4aa864712b11bee29f829e8de7026c60246f188ee11d453e46ed8b9625220d2c47903491bae2618d168d9f1bac05c86ce8dd7251405e891e8af315342bc40a981521392202c05f08090d8624d83608dd308a435746df82ca16e2367c0bb138d1abe34686af0d691afe05e80b9128104164d389cb020a22fa35ac4a9098d1ace4dc863d136d08d611a80fd1ab91abe6c38d1a8d4f1a9c3268645156d1a36346864b0c9a2ad2353ca4d0c82294a346ca4d0c8e2942337c68d0cde24b2346c0bb017a24621e6c45d079919fe18589c6875b03fc53740cb875a032a337c0b9135d19b6518809b11b510fe436843f112118d65c2883901fa21a2318c2a91c1d181e6098bc901ae30da2a3c11d0a8d17ee303829b0bf6283a2dfc5bf128d181e14d86068c3b271405d891c8c0f0aa415189de8bf70a9c4ee45eb8bd627a452785cd147917ae6df89eb0b8e27922eec499111d10fe44f85cd10d50a6e150829a87ff08dc14a431d88ee11cc44940c58c6a031421f8cc6818f0c740634037806e06d20fbc01707fe07da2e0c47308ea29ba2dfc5cd0b8e248a2ccc9550c82256a2c5c8a10c7a228a2bac9590c7a256a27ec8a30c82227227ac8810c8a228a10cc149045e0862205c011000a044a10cc149112e061c091840b155103be00b80ef0431102e3238aa68293006c27a84fd0292122c1f583530ada091c2ff8d7305fe0b8444b8a430816111c2cc440b889a107c20d83d11a72139447f89ff14b603f410e414989ea225c00d84fd06a605242ba889700360d4c1d9848b0816111c539858b0aaa348417082ff0b33265447f8aa913fe0a9454b458b91fe2a146b78483192d102e53983b311fe35bc3488677081515d6112857488133044602840917bd15d6517897311ae26cc51a84830d69052600d84f509fa0d4c44b8a4303060522205c40b14b513f627e8aa68adf0a8c07e8d9e854b0a9463887630cf20afc591450d8132366227eca430c922aa227acaa51486192c5544149932a29cc0a4894d150a02746cc44e7813a15740f944df8b7e03d420044d38aea159c14f447d85da05821fdc46f0b8210021d9c3b3013a026c45a43b39302026447243ab8c82048a116c0fd05da193a00dc01b15550526186894c8037052431f8aa88007006c001414987f6290c1d9822707560ecc0c2889711fe0bd40a4861d045a25344ca89cd19aa0c4c05c81e30d161b3c67e823308fa0c54157816e896f047450f447d943e27341888cf6834f128405d81a6884311f42e68d7c8033078c00c440b80ee03821fdc3ab030e290a1d9caa70c762aa2085c0950215084618581e3042232321d5caa5155618f4554436186c2152a1bac0cd00da021a197c4a1065d0cc62af8262865f162406085d51a760d8a195c301179a0d1471784fd0c61052e27e834480370dd41fd83ab1cc61fe400d8e6709621714247822d0661006e00d814b08f20cac19785550ade0eca1bac37502950cc600d814b08f20cac19887f9101e1ee4205838317e10eae1d5882c85b3123c16c85fe87f7052c3f0864b104d0ece3dc809f17e20ecc34843ad8a9a34820cac08b003d028e04a80f7036902861818195014602840da420589e213bc1024195808a13ac1ca820481430f2c102401b81422064413879f0756192c323801b105a1f84410858f0302398c3d287f90936107c0ca401b8c8e192c3cf83ab06560cc4197882d0fc2203c41083ef0b1e11cc73185550b8a006c3fc43ab829618f4413419588ea0cac197819503690dd64108647104d0d36181849709ea06d4022842106aa13e4102432d86f60e441c78bbe832b02541fd83ac82972064050c0a10fc206540a58331065a205c3f581850f4a1ddc24f811f084e0d3438c41638b8e058a0cac777032a110c1d5850d096e1fc41ba86f106d2137c27344b78a1a065422184d306ea1bc437c84b706560cbc04d84830759)) (q (ReplayFast.packedGroup 6 0x574254811907fd06be07e810311f50466111815d0e06046417c870f0756089c3b0849902ba1c0c17c870f0232089c3b08bcd03ea078c17586370aaa152c05c83130d1a1a6434e869b0d6e1b14360868503e6083404a81af036a03dc119815d0e1508ce24d815d0e060be408c84930c6617145e681f505d60a9c12580c3028608cc3ad8117062a0abc145422782ba18dc5e685550a710576113878302ba346a14cc8b112dd089e35a815d844e05743c5822f0d69060614c863c82bb08bc1cb822f0952131c3c18181045e1cd41d6815d08e112ae24a88fe88ef34e4272418183020462233c769114106060c084a9048e398c0c8418189ea11dc0c085dd08ce20fa23bc71919fa1cac2ee84ab08ee228a346c54b01720c4c1c141718176013e06e804f02e111f667c847c8c8b0184097463d85c623ca2c5c5370e6d15d652885e9142514de07e810311a9125648685e911a10c3e4dd830f1425123e4dd80c114711196247877c864f128419340cb88ca032a22fc47f1bf50ffe3468a98854b0c341ff41f785ce0a92065c45f019505560aa81f681df055407741b98372078223cc645123d11ce2e685cb14f111762ad8a7c87ff0c4c4dd43d9813225c21dccce119920ea4606424997be0924608438b917221421b0c72511110c7603c874a862f125c1f785610c990986393898684bb1d04454891084b7104c1e341cb84b6072a0dec1bd07fd070e17889971ca5062e01381a282f70ee41df85b2826f11741c5403f8232090401f8137095236a411184c682d7070c1304137848200fc11184a90f0214da085c53d0a820a7a04bc15302f500fe2ba83d9026e18f401f81370c7a0464731816b0b160464731836108f2025c085875282d70464731816b063a126c3b7416b8232398c1b0847708e62a8a01fc703023212a40c584950f0e1c3c258858f0aca0c5c0f180b90626126c064869d0d8208340d78dbb05ee025c61e809500e601dc158816b007e097429e81e08c8b25142c489548aeb0f6431e86ff0c7a04647318574889300ac6f64137826e26a21ecc63d163d04de1ec813707550f66322844907b1191608c8da90c8a1aca31ec7910c7a0eaa3c8c63d0f2204de08c8e63026d1e4631e8397872e26ea3c7c09b0132258231ec63d0eb218f41cb87550f1227b23c6c5c7118d1e2e5e681188f13398c08c47138e2637fa3b4c5e910e918f631e878905ee04643b48d7303021d823c4c6b50f030bfc3c081188f0b17a4515463d8c7a04643c2858b05fe35cc387478582ba1e143c3c2ff179a35cc0fa478582ba12a426382291a6118f608c863d05fe2f3431b8d730aaa1c3c29cc53903e918f6548863d151d191632289da8e171c2c547464b9522162455b44cd8c9628221cbc4cd06420e5c3468783848e04623c0cd730d1914e60f1853889bb0c3426e474f80de04ba384cd2d03c11a060768da08bcb066c2f2410d800a0432330c0ff08fe371a228c2f10e110fd607e81430cc21144340438387ea36ea0ffc2a903fd086e3a785d4832f086c1c18196840f0fe4103477d8792106c2ff477b9be22ab23bccde7080d1dde2e983508e5b120c2ae809f192e2fc2330c72d05050b16162828288a3114433047759c8a26ac09747738ee6231408188e28ee703f407f89f08edb02640f947138e261a2a162c0fd054e0b122a3c29d0a8d1d3e67f830b85ca0c2c191435b853a0d6a389c7131a111cb607e82c4821304240b546e981a2307a01bc401002e004472280368d3f0ab46f643c1855a0f02323c2ab1939190615a86d289fb048408f8842898b2194153887c88eb179c2eb43f38b4a0fba0c7c5e912550536090811f1255046608c818f029906963618a6a831f1cb4346872d031e1ba41f9818103ea1d843928bf10d221bf40d285550d3e2a343238a8e834b12c424781a487e7190427e809d030215fc25483f308ea02b4607824f0aba157c5f88a8b0cf21312396c74f0e5a1db4592809d08ea346c1f7855508e21a7c37c84c48edb1d3c37487348e5b1d3c35a41a588ea2fc40d286791506131639684c48ed715342be418f895204640c747358e6a25ea08cc22302311d3e11381188e87244c2af89528de320c404f88408b830a7449445998546248a238ca8f0c9628e21d6c8df0c96243208cc1190ed60eae4ec864713ad04de4ec863d13b5046609b8475023216641d6818107560be423886330b8224fc04b8095083e06d22ccc47511110eb623a847911d90eae3788136834b03fc0d2819908ae1154348868f0dfa1c341d5424f8aba093a1d5c3b10e9e103a09bc6e9026e261c44483ab0232078c1b0893f030223b432985390d1e19e42aa870d0e5a12c473384ab091e171422a8a6f075a103a24cc1810dfd07d64cf8647134504de08c83ab0b321db409b8499030207d44a2449982320eac3b687430b3223c40fac49903e91d0e2cc81e302ba14e42aa84b11cce123c2e28bf10cf21cb425584550d1e1c343a18a828edb04641d585990eda20fc08c81811c961dbe255872b19fa1c623b6c09f17e21a4434786790dfa1c3439684ab08ae11541d885550962399c24785c5112a1d0e07f8c988b331ba442a8361122e060445d87250b3238444c4472f894e02c406e45998ce61cbc33c8555033212c4247898e875704641d58599127e1d0c0c088ec8e870eac44486e9130e) (ReplayFast.packedGroup 6 0x1423cfc0770b5a1df23b8cd4507491dbe03c82048ec3163c1f78303095a188420f82310eb30634732471f8d7e1c7c4234737842e0e9231bc4471bb6107c064875f0c6d1a9e35388de8e3303fc51e470b8e162762363c76101911b163248759126d1a9e07f8a408c3b19244864593854a388a028c0510bda164c5dc421d843a0322307c48b010913561f784d4892312446b5435986b2032229cc0fd01fe258a22ac4551542173450444558b8e17244fe442d835e11c2215cd370336029a0f6c28301fa07b21cdc8a3114218fc440406f80de31ba062c39b018a032219ec33d019107c621684550855042617e8108819307c40648a2c879b104c1e644d59a4604420adc0fd0e8503260ad80c90c3a238426a888314b203fc0a78df712fa2f3452a40c98a721e8c29c84d500aa1714347870d0d1633f430e88e10c1e1b0c52c80ff08fe103c22a888301921a9a307c60f13dd056e0ad853889ab298411784d48c1f298429c81851272295c117861d11c20bb434786c70d1633f429c8a5f110618ec07e82a71a56298c15f860e82b7110c0ad463381362e9226ac4d514bd187631981f11459135631d8a6283e31dbc531815b0a72135452a844314b211ec30e816d0d8a0c844418189013a0fbc2aa81f114ad13563b78a630c3a05b439b84d514bd187630e853912721b14441848b0306238439b8a5f14c20aa438c89ef05fe34842aa876d1b5229523b6ccb50582114238cc15b0a7207dc2218a588d8b25f419087710f3e14e2354c6a90c0a184463246a998c6182c6364633830e14e22d5c0ff1c3a37fa0adc5ab145a187452d8a610f4223842d58a2d0d8a0b9c31986a902b629545e68883013225f2319c71913de1b1429c848b05ce0aa4348868f0cf21ae436386d911061e9416082bf1b2a17142ff86330aaa0c043b6897c8f4b14e4646864912fa0d4c52f47198d8a14e424582e705fe1b0c3198a590b8a11fc6e38dfe8d8b03f407f8a590d8627ba2d5c7a111c2296c53085390e3227bc07e82ed054e1e9449c811f1c460b742d582bf0d06298c362860f8c1e01523d2c1850a711c6629c87190f47061449c471991061e844708a5b0a72088c4de8d070d3219e43d18a6300aa1b0c2e2871914b11e8e66a822912f91e8629c87a1030e28b23d0c61d14c2296c29c818312720c341548e4919fa1b5c646897d0f3f0d4c39b8a5e8f3b20d42e788c48f1f1e3c42646f186a2325212ec25d0de221123cdc5cf11c602644bf467d90f219f4432479987de399c64a8190869f110c1a747979bae310a323c2f70c8d10865118d1308411e560358c6e8f27282455085cd15711e4663b8c5102722eda3c5c3a507891e2604882de810b021427a423599ea08d23c3c95b0c7625623c1c90b0b9623e222ec4c31ce90d860f4845d06c11e06310849a8efb1da445042998b9e0a6404c88d28a6f162c29b88c28e83281c07e87408ee70ac412f47718c3a28b23b7c63f14c11da644e86491101000628980008df714ec37d438d871a32ba3b0ccb719720dbc5d946318c6221f414e88728ae718d42e78772890315cc24040bf855a02fa3adc3890ebd1d6608f8a428727096413384f907250ba617484dc8eab26c4189892e8e9727042c48a64847303944df82388c871d2c4a8864312ad1d4e498863b12651d2e324863f12a508e61ca834f1a0208e23a1c2a71c45135e26b8d088adf0b9c2b74741940e040c47a428f855e0a3a29ac48b0a691cfe2ba8a428e6f192453047298c762a420b1c0ff02c507c60f88d6c86130c243944735862614b2395c99f0e4f268c31d89a4882b0bc420a81f28e1f0384442815a8247088c11781230d4f088c0c2891f0d4e088c38789da8e330da422f470f8446218c111870f0e32061c4604719897215541788099138e366430f865d85821972353c6a70e1f08a4111895e8d4f0614111818710c61a9c68588c08e0712fc3dd4383862602e41c18d068dff31fc65d813b18b112a62a584a888bb1c9404c88ec84c3098437f855d08b91bfe3b88a768ab722cc2ad88ea8ddb1cfc488855b127918063a1893a849f22dc12788e68be30b6c014825e8b470bac27a447d89ea08bc17543ff8136120c23e403f807e0aa415383fe807f1c0c15186ff010a1bb4154803e872701141aa42718726091601d8e30800309c42db82450be200043ab86010b4506f618c85f7037900fe01f887a8e0700fc52246ff807e2802376c03f11311ad601f8a468d6700fc53a468d807e274a327c2f10c9d18f60378061073518de6298c5906da315a312c62511bd126e24d8493892e124a312c90f0c4718fc486461d94c218fc53143f5854e0fd2293c52d0a4e182471145dd8906026c27d45bf8c46189414f41bf85ce06fc7014559807e26622a5c54b1242171c492454b8b921bb2185cb21061514e601f8a5c89eb00fc44d44cd8b2a3862254c5bf12ad11c62388a0a89372ae424cca510c862ad224bc63f0c762932249ca530c922ada1cbc49702a2163c1f78665031a0e5a238c63f1411021601f808487ff00fc43d808513cd0eb64c5855b0ab225fa1d5c63f15410e5e6c58350824700fc091885c85d700fc0914233813629ea113c6010bd907d645d819f11e105760cf888e8233187405e80b9128500fe01f811902ba13344f6415d807e057408c875882bb1e2401f87550233))))) (q (q (q (ReplayFast.packedGroup 6 0x4e46ef8c5b195a182c27582750b6e339a2c5cd4104d212fc2c5459f8966332a258c0630e9a167c258427384e628e22cfc4b300c6317c09f81db198112c62598bc880c71ef43e4803b0f960e546cb84b30f8e376c676802509b600ec6c7807f0c22167c0ec8c8500c633042588cb08f9712cc3e4803b083a317c0ec8cc10276363c64247c98f8e12cc3abc75719b91ef625987bc8f8f12cc67247c586e22e7a3e1c3ab15451f0624581148f7f122c690415b951e2a14478815b13ed135624584d48f731ee462c42eb85d6215a297cce30a5e336a3deccdd19ca0db466747bb99560db4654428d838e0a323dccc5706da314a3dbc0a7015a022c3d9475392ea026446c45338c661bdc3808cfd0d2a14ca321c6430ea624d2378c1e1044a094201fc6f1007d131e263803e8a83150401f47b59a4a00fa20bc417007d00de01b803e8f67308401f4385870a00fa0fcc1f9007d18de31b803e869f0d3c01f46278c4e00fa02ac055007d1ec6732803e897312e401f435386a600fa055c0ab007d1eb66e0803e8f5734a401f44a3894600fa222c445007d121e243803e894b129401f4183830600fa1f5c3eb007d0f9e1f3803e895f12bc01f448d891a00fa245c48b007d1226244803e895b12b401f425b84b60e523d4cccf17920dcc672475786e22f2204fc09f106d13f663c8c7d06da31fa233c46709fa31da259c4b3007d1d1e6cd8db0888f111c01f4443888600fa2a2c3f50a891cbe6d9814684630e9411846bf80ee2e5235ac07701c111f63c38954830f061c23e46b38c0a182c644469380ee30f2346c3f90bc50e1e1c38a328cdf184c3c9464b87ea3462316c6930c59174624f8d088b0f0fdc42a4559939238d227ac63b1139131e1a9838a896b221c41e809f10a5046608c86be882f01842c342eb8c7e2182116c4a1023a37846c2419780ba12d20c8c03f030606440cb8ab8832306144f58a4f12f2237407e80990c9e1a4433b872f01fa193c3478685007e02640c8801a832f00fc0c18471055200fc4d2890f045a07dc07e868f15461a14223841683230a9c07e8197028e28fc2238076830b061401fc47d09ea0bac01f86b50322156426385d10aaa15b4359809d0616089434645ff8462163a2e8ce05098d064627a82eb0322361c263402f8c42163c1f785d1005e08c219ac4e50669168e69780c4882f01dc0a3406b80d603121bec41706f907a63c481e88787347c35283c306c9161e03f844303351506244858689e3332c670836d19b113be03b8338887f10fc05c84a887eb14fc2d183f509de13c429f8541192a17fc3a3849b03ba048c03b8bc3178e2f14314864a8bff14fc44e85ff0c7622822ffc4ef09e2325445145138366363a08cc1190c7e19ba13ac5130bfd089e13a8226897712ec66543f589660fd229ac89d113e192443f44bb99b20dbc5e143f58a7e168a000c60900010b7665b8bb306e632ea113c4bb0a26089c3ab415b823e127c0ad80fd054e0b741fa82bf0d0618146b444dd855214d2171c2e309b91e9e6bb8d2d05191e963618aa08f472594361898c8f4325643cfc649126d1e762e280848f2f336c5e3836f19991e3e1b98bc28f071e0c46547898f1211ba3bbc4cb097e01e410247738096397c0198bb88d772e54605836f1809156e35d8bfa849f093c45d855d0ab51dc617382e511751dbe07f8103114d1d9647c80fd0ec327ec07f88ca8a7314e445d47198e32236a311c7650c46237a3accc9d059a073c6b0475180ee0512376ccbb196e0db465c43ed8b7634721f4c3ed045e06441f683e9045608bc26384f50d6a00fc1f78555044a1a342ac830b013a1aca338cccf19ba0dbc5e4464d8eee0212320c75106b9183e2c886018e760daa2ffc27904ea38b22f8c1651391162e0028e308acf1924519416390c2216c419885f10b2058c425422d921e08b44d242fb85e2036605c80d909f619c422782fa8aa729ec55c855f1345112e178844a8a7b106c062453585ca137225ac751096906760ce8d1881b7026c05d80db0ce219cc67e86790a671904695452f86da33321b5c36b0a650d961b5836489bf0dac6c9435d86d60d7225ac36b1b4d0dde1b584b481930ddc064437386e6032219fc33f01910dc61b880c886df0dbc064436d86da0322262c52f019105c6250817083931c940e444b18a161e5a11cc2ff047112660ac858a892f0bdc3b94457892e1262065c46d01950c3e72e830e887b183c32643e5887a137a1f0c2d30be109c62798270810b14d404243cf8b7e0f3a1c3ca7b0c7e29f210dc27304360d864ec863f13b509ce547863f1521086e139821b058b256431f895a84e7268c31f89a4821b0044086426d87ca115c1f040c381fa0474162844f01850816690826d0bfd08060a484b1003507e6062844508860d120f4c55308dd01de03b80c883ab1bb430041c986c2261a074c78f0f3900de245819d095a0c0c3b08037070e146c2a28317072e0e1c28d8e65081634fa028c4c505460aa443540378ec2163c1f7848b033a12b43108051088a150c29e81c90afa03a4268854d006e11ba0e4c48b0b1e0fbc2698d8b06061d6424583ef0ace19343b8405183ba12cc0648761069a163c1f781830606061c310879f04e607240ea82050ede140c33281e9040207e410f8e6503960c7c5d88bbd00962ee4135805d09da) (q (ReplayFast.packedGroup 6 0x2d4361849a805b0314226851309fa00b4372841f01f31ee409d80e383b21bb2016c0c50a2613f4001811f08fa031428984fd095a113401680b70312015431b813b0dda0abc0a640b781c606d2016cbcd0c42139413a8477077e05442ff4003800600b40c180b3845611da016c22f0312091c0c1800309ca017c11784b30d4600b2001c22f09661a8c1e8856d0006060c3bc80b2816b17ec15986ec816712cc016c39b185a08943674003842612cc1e8856d0ae21a8c60583a7045e113420183b303120e6c6638cd709c200b41a386e10dce164432b87610f76363c2f980b300721ee40258c2d0326068c05b80b501f2000a3ddc31b04d612cc27e85f11b8610140db87ba8ec3155c2fe84fd00c60484305876087671a8c25982190036225c3e680a906a60ecc60547d18c163032248c3530b1e0c0c6c6849086db30341b68c048dcb052402a801a8d4708bc0a4835904250e3625985970d461a942c8873d0dca0e322e0c2a90b811f360a48e6300351f2e25982dc8f0701dc63f851317810ede24f80bb150e360c34e8459076d12a60c284a88a7b14f43324387870e1e0c53b4387845e0e1a28dc2b10a351e366178c2b06da30b23c1ca7b0c7629f20c5c4e303150b8e15182e28e4312242df8d2f053e00441d08dd087db1e643da83ec8cff026c7038df685cb330c172860d19e519564d180991219177e31d88a28a931e0c2ef878d11910b960c2871f187109ce0a182bf129d084e1178a390426223c172818311e209cc1a98da9131227dc04c856f044a19fa172c1890e42084e447865504e6060c54783530426111451c8989128a137410c421386a6060c03b8a8f147229944c48945055202741728549042519565478655088e01dc13986c30f9a23c453289f7090607b232ac273151e0d4c32a8445147229944788989150a0aa43e5876d0f9f15543da465586a602b424586550966299447886f315051f3615482a713c51f2e4788a83040e27da390c24704e51a260c2813086df2e74615836f185912d625a86890b9e02644754689896a173c4c245e38c1609e2219c9570e4224ca097c433025d0cde221833688e30a8c23844df947225ec46f8a4d0e5a28ca24ac4b319090fa62b4819b19090ea61fc847f01fe178c040840d0e221a2434a81431bea053c090896910e2284404d8bcd14190e662ba868d09290a6e1e5844707910686444824707350456222814900a20a6c6b1818907120e441cc844707d2165c08a81a1180a302c270850906d61cec2c886e5038e2fd208ac3e919ae04542c1866f19c504561f483ef0b1e0c0c2b081b50cca324c08a8c7f084a33920d0c07d07d2165c3e58cc70c2e138401683770e7a347c35284df013a0ea40d08cd9009606b41a985830cde336a3e5c3e90b2e1f2c30b83770e76164437281c719511f2e28483e90b2e1384016836b0e7a347c35284df013a06840e9804a8bf310643ae85f88f930f7461147c781a2046461147c59c8210a23dec3c706a90cc647b8a3d153e263453583311395058e43c888910aa058c449833110711e5e44882a910f11e3e15382a314611e166128c290c221e4a108c211107622fc05e88ee842322ec46d8211117d1d9604c898c8ec3233c4b5809910e518b615482a311910a66242862c849b0934088409f8532222404f884e87a712241e946f3867a1bca3abc7971c721d366718cdb06e22f1a390c63f12b11ab60d18d5506d5193637686130a5d18d608c8c348beb031436386130c1a0fd43cb8d270ce114c632687b484f3141c2988d9b04f117c6252817e81030fe407f819908fe02022dbc4ad08dd16c66248c4d06da311a2c5c19b0262060c057451b830e0442279c1111b420bdc6d644eb8ec20904081876489b70d6425dc07709662ef224bc6050f25102e6358c8f02722f3a1f8c07707350fae62c87c518ad0eee3ab8ce4874b0eec717434f974e31fc1b98c788403086447f40258f0a2ae2011c2b30bea1bea005c023001612cc25d80251c72010402284eb181e316c10080d71862379c0bb813919010806259800b0976008c0128e39008a316c71c8045074a18d43da83eb069d0096275807707e2121c25984eb088608041ac800b0976106c67380230e9a316c3cc813f197a04e4640888b111a181431f802510ee061412943f1801612cc66c43eb85620e6a1d2c18707de0e6a1a7c0e509e61ed41328dc9092e0e6a011c4b300162f0c670837119b1002e259802300161e3c6704023804612cc03b8bc2804712bc1a782870966351c0078e610e422dac22183c5074a1344260820500450d3e1438d4700160cec1f583d104ea008a143c51b0a8909d6002800f07de2f340534023845e0e6a005c3f104ea002c2db834f0b62377c65987211cf204d4643802504f21ab4352858b094610bc2218139077a03946308c15194a0a1c01184db097e068c69f82410815162e73c8c870b16107409c8c608b63167c1a7c2750b6e33442878c7b069e09d4668851b07e216c41f585448b6309d46688d471cc20fc41e884430be10fc613a82c319a2332c2d883f0869f04e462a42c385860d3c0028d3f097e110c1a2400b96ea2d44279800a8b6f09d45dd8bcb0b3f13cc7308d47000a110c718427584ea13ae2598bc284eb167c13a84b30b16107462d81391cf2320213ac423086e10e401284b31902) (ReplayFast.packedGroup 6 0x30405d82ea832b11ac2368469077a3914020819480b30164113435d80fa01ec00f4347893e047c07f847f0a4e0ad40e7820b0c121c4a195c3f908190c2e28a864085f713b41e142019b22164428a8200856f0ab408842a1885a14da13ac8bb06162302137c21319721f2465f423989c61ab2100c5ed02420d720f8c50b04de1d1c6e1403d807a396c053406b80be01aa0d4ca9d149a380c484416f9c361b32029ca8d0c9228e2001c44303e2124c245878103ba08040d48669070a1e6402980030602104c0b74201888608043ad80628403110c305860519c6106c3af80e283e31df403b802b176607c40fa81db178107d6221860b0c222f240d48bc683e31df403b802b1766124c2458781089a07d40ed8bc103e2182c0508bc9031210c40b783ec83eb124c3be8077089a00ac5d9832b03b607c65e080c50c1610dc3d4416f89f212940a9846f078e1daa0aec3f908fe1a3407f85c3149d036630e81cf154102fe015829d145100ae05f802b01b20a8451240d9805618ec00a82a1054e28ac43a89e1030a12e40c386c3044624ac2aa88d1143626b407f847f017225b45e68255142902e60f18099082900ae0b78015030a0a9c0c3802b0f0e22bc4938849097208a43618555122e048c0f8894a805700540b7802b045221540ae8122805700540b78187005608a40fa8122805700ac00a816f052e0c54153863b0172282c114823701b21caa05cc201088a01dc05c8daf0626048a05cc12301722f3403b8339089e1ce44c44201830e111403b82010452048c0e482fb130d080625c855504aa048a0ebc19f130d05be1548297149a061418a889d054e25540c38a07121208a411b899f01b3048c0f1809905e202e406c816f027e1a2c327402b805602fc309860d054e061c0eb81850c76080411c88cd115e243c36181230e6a23ea11cc22904721c9c4b389170d86127c08f8275131d08e617881cf056e177c3c38099093e047c11c8122856f048c1a386c310de0adc4934347912a252c15bc099093e047c11cc0b9009d080600d889713fe080425c86c30452048c2aa8a97132a07c623f81e30132070a0ebca07113a2a9c0c281d7153a1b0c23e8909156e08a409185ef0e55075e0eb849f023e09d448441d79156073c11482f11225073e2d7845e8353106c70b85190a4a000a065c5bb09660b2c28c85b2817f08bc00ac2a705420aa4309860d0c2e0a5c50989ed0056005405f80cb035211142fb84b3088608dc21b843b1946075c0e7874c83af12cc69384c10999073e259852f01ca071c23141a98966110c2a1858d086e10ec0d481d7039e118a0d4c5f503521d5a065c2970c1a0aa41508a13054e27b401580150966032c2a181f1047212c43384239839e075c3ac85f3052107c614b8d671cad032e14b844500c610e472b40bf8886290411b84451b5214c411c8a330a7617dc19e8cd2802b124c25980850ba61ed427b86c30c5e122c31084a3046e111411c8015086217dc065848109a611bc0a884de802b29342eb80bf037613642a28014817f1a5c1488937087219c41b3848f186d00ae15482a114260a9c4f682370c260a5c521802b0e3a1a840f88ca3137602fc24980850ba6065c15b40bf93761c74350871506d202fc520845f11be060c15b40bf8d86294c05f839a856f0adc49b41f180561c74350871506d20aa41508a13054e27b4309860d03e224dc52183470ed22a1c51c434783e224dc52182b7044a26ea0f8ca430306237c22f8a410d86124c5298347073500ae1548a430542284c15389ed0c26183430b82970056124c52680850ba61b0c52081f10306065c46f811704ea127451c41f18f3e1b142e8419786361124650402b9486284c11b829706c2065c09e811f126e060c18d8ca111be17c46f680b1005606ec44084d10b7610f41c08a531b9e25ea0cbca4303e21a8c2a18c8b1912111c2dd8e17148200ac2818d0918e612740cb43619486045c0f886a3088e2904684844f093e24dc0c188df0d4e220422f83470e22294c34a8da906a6194c6fb8986868f290c08b80bf03e21a8c2238a411a12127c49b81831bba237a05fc7150e3a19e435080bf11be060c49b8a87042502fe6fa8cd501ee02fc4bd427589ae117a121c361136d08ce11984b3184508ce71a823309663072119c13b0966307a029c0e300a612cc256844d090e1e0420d8413029206240a8858f08de190c08f823309f20f1c2bc42338016144c6404053889a038c20d84b30aaa1e6411980530e9a190c0a48513023e320a119c44d01c6106c2aa87990966338c3148643029214d408f878281f3138413c40e38966000e22680c5000603e428984fd04661a8c1d9822f0312047c248843319ae031430b80e28467031407c851309fa08cc0a4811f04771e844aa42338466000c07c844d018a144c11482af09fa36343768187005a04ec1c587b9083e1932119c0f9018a155c27e814d034712dc4a640f9818a000c0c180a901f21a8c60581938456072207cc185018a060c054802d01f229dc44e809b121103e63be80b50cda08cc30e40b58c9208ea016c36d1815000e22680c5000600b40c18185016a13f46c785f300721ee4025849b0d86064c0ec86ed0486282432489ec816b00b405a831b094a031408b817f00be38d407c4193940e03f448440b5805a11340c280c50006))) (q (q (ReplayFast.packedGroup 6 0x2e11782b30bf6002a011c22f0806000431c8e3d004600de25983a10ac60f4a011c4ad0806000471c804501ca14ec37d8023006e099417985bd0882113201bc1db0001008e00086fb002a06242018037039a0acc18d823f052a008c2264037895a00540c48403000238e400585fb063608fc0bf8ca31405002e20180011c72011471e8271002a12cc0058b851895002e25989cf044a280a000c4ad002a100c00585590002039402d837f0076363c718807f080e12fc260822f0022062406385f10b2a0c6c71582b30bf609ba000c0150806002c2ac84b30b2e00043dc8c5318b2199c6ef8e79067e317c62285e31881000600a800b000202a4201822b006e122c310844d00721b8c032822f099201fc3bf80070f1500e625981c9005900de00080ff002a08ac45d8037001602a420184b31c4a378c37184f1005a0e1c2af84b4806f040c11584030966000400a800b0152156420480e9010a08bc01b4001802a100c00584b301660f442b6857101421b8c03286671bbe1d7c712807f045e00e421180150806002c2ac80730966189404f8e41009631746228c5f000210a2050c4b3002a002c05983d10ada100c2ac87b9045e027e07f8624806f12d41c5863f013d002e20184b3006e002c11783b3044a1dfc14183951c5e0e941098a030ada11341cd807715a20f141de400b806e002c2d28225080608bc3bf8059895a12cc257844d00b2165426086b1068a38c4020813680b312fc1138e3100820f4a005c037002a100c1128551096639dc2d2800b0b2a13a425f851f040a38c41dd8e25008a1d341f586290c0a0db201bc4ad002a100c25980c5095e1134217803508da00dc35586b11cd608ac69c85a507a100de25980c51bbe12bc201844d006a10e41a784370f52108c00a822f076608ac0c68037178230340e480770ada0e6a01bc4b30b2e182c01b833f06e609e45d84037896601646544035818a00d45b38b65078900d601a83c5159e0dcc5a5403595a20dcc5a64015880604641a982470b1e0fbc22680370ac200542da84ad0c4212340a883c50b4e05540c68ddf000e1dec0da40158966091c01b858f07de13dc22680a106a60c0c0c18187091a07e401a8335080e363400881b51be21bb411280150e3e1e32060c16d01810bee15483668403122c3bb403180620bea02ec05d040108162458204825f017418540538426014a07ac0f5025d09be259826e86870f9c38242ef85ce0d6a01bc151006d070624481c0858b12246a842bf842629fa153c48b07ad0a662de837c8507121c328424b89120f520dbc3110ec504660db8119050601dc6d78212836f061c0c1821c8233061c0c1821d030e0c340178a4114a60a0c52885c7061a061c528831114260a940db802f14820afc15a8077089a046408b843b0bae27b4153810304961a1c3a84119857e0ad4183869f005627b408186c8805f12b40a8802f08860464310866282331a8c10c8187030612cc08c8bbd0a260de410ec2c5126d04660c38183096614043ad8225073604645ce40b789760e6a017c44300ee061c017839b00e6060c0a884b3048e163c1a980b7006e119420f8e45135608743a78139069d00be256807302a212cc14c802f048e163c01b86c30a790a6603b8283830e0e6a13bc63f154509ce514863f1455093e07f8276846b0a9c3a1811f056a09ca0bac2410222160c12784eb02ea15241414175846a090412784eb0b06044451186910cee0a0c23984a9013605d409142838966317211ac241049e13ac2c18111153e29b447c82a709060a0c11a8c4f055e2862141c24114da23e41ff8123030a10fa127c24f06860a0c11483ac8507121414186910dfa0bbc14c83870b9218cc5404343849e23dc31d88f4849f173408182410b0604441278c67045215fa127c3430452093a1a1c421070e157c114872a863b084c54642c98d86177a163c7a514110aee528890d08c22a820f2c2ad0a71070e08882570109069631e8db481070d0c313858280f3086c2f58634809b1604207879d140d009e2aa802714ee24144cd8bf10d221bf43198a88804f0e2c2bf802700ee01344c188e905e21c3c07e80ff034a27ca026c57f004e01dc05680791176013420187a301fa19fa026ce2f131a12cc3794027871615fc2aa80ad088a111c0e180271176264c4c6848301020fe40cc833b0d1e1c3418e40278aaa15fc222844703860e2c056802711fa013447b847b07f20e2c2aa83b10dee1c0437e86bd11de127415d84e7058e0b24368404d873e23ba013c447088a120c1788bf107ee1b2c39684510e7236e434586910d1e009c16081e5009a33f437e870d075e0ec419d84ed08b20c741b28a950dc23064041431d81fe103c2e28085022212cc20441c38716260c4748a7114d60bc40e7847f0b8a070c0428055058227cc2b78a3080f301dc2e783a7015a165c2ae83dd00f20c7420683c3098a0fb2206c55d00560fb635a86730cf21be45f883af06760cf447b844304d2038a1eec4b3181d0f0e5cb81d917f90efe3c789f28703323448b41a387022a7a0a6c3bf034605341dfc5fd026212520f5c1eb0a0217c21decb9d177a0f745e243b3896616ca084c48d02110e061d58a3c86db242c07f8a9e86cf118444a436190fa20ec230889085d724fc5198a7b09ba261a113c4bf0a2e14840fc40c18e3e) (ReplayFast.packedGroup 6 0xa94296805f84ee2902019c58f07e6385c2054031845602b40c1822f029200c4259822b0dbe02b2018c4b3052e074402f8c79044a08bc000859709c20dac39e8d1f00f600cc01883650b26018410e407b8966012a02fc1d1038a08bc0008597023e04844a5821d00c204e4081810104722eac5d484e10c1e370a00cc01900be00b40008447096601ec0c18193011e02cc5f48001088e150c05b8b9717fa04e40e18be0816f08bc0a481210002150c25980c50b2e02e41bb860b0c2202dc1b584e11812396460340b7844a140c2858531016e04440e28bd902722e3a05cc2250e7a1cec35285911b8602dc0e281d1171e2fbc09c818b193e2f6205bcb9117e604e412881bb17b614c408840b38002150c2cb81c703b20e245f98bfd17ee2f945fc851509c20174300408f8002150c2cb802b011e04ec09f8beb17ce2e2c1bb81d30e7a00c45f1408f852e060c1178001088e023c1c28085059e0b3408885fb0516071c059408f852e060c1158001088e150c04783890166044428885310a520782059cb89027a2f52047c2970002150c25980c5038e023c5ea8bd917c22f7427081f0811f060c0168001088e150c08884d50a62174c2d2852b032e17f203dc4ad0c4208bc0a4877f045612bc0008189129606d42c783f301ee144414c846f00c207641c4807b011e09bc015895880c308bc0c4858f0b8a08ac0008543016624dc05b829700c217040f081bb062d02de112822b0d5e0e02059c3f90db20da4207847b05d5018601585991265017e016822f029208941158001088e150c259816d093e047c152818902e606d42c7869b01ee1444342871b1c46050414b802b00e603140f083570de206ec213831707f227e41518a3c803300b4112822b0002150c00c85f90072016627483b2805f03dc2c9821c803308bc0178183043a08ac000844700b2378c016822f0292089424f811f054a05cc34c838707361adc02f8243157200644d1405f8002150c25986b3190901660178183005a08bc0a48001088e150c25983b30b0a015c1c3802b043a0ee42ad811f0c1618440418c9080af00b41178149044a08ac01fc39b048608741c189a2807300042a185f905960eca017c001005a08bc0c98189044a08ac223802f063617c4058803906620e1c312839b19f212f201cc22f03261894117822b1c8202c400084470a8612cc1c3839b0bba01cc06287950766378c01c86050c16305a01cc0010a8612cc6728611183500be000802d045e05240c982250456111c18783870c4a00bc720848302c200ac33c86d90646284c39f8121049e2902017c001088e0cc41c386250736090c23d80ff1346154c05c402d888a000200ac4431541002e02f80610be10006000807700290006117800b031200bc0008894802b000411782250016062401780151296165c01640358f862902016cdaf057d00564a5830d0ea9003e112822f045621544448051107e2fc434886b908961db40f18856801712b4117800b03061dfc115844d002a00b46ef875f04d204d473c8d410dde14040f584c9001e001469c83b3059a0b5c01a856d04620e1201ac4ad045e1dfc11584b30b2e0e6c20c80770c0e096c5d88bc1174e2ee40fa80f8805b12b400a800b045e1a8c11284b301c63954709802d03b2074c202803b04ca363c0bf831b0bf632e2016c015001608bc0718e130d46060c259874d005a0f2405b8c0b19ae15b430884c6805b002c117801501c6384c3518799016d0056256800b045e113425786a30efe12cc29f853b03ba16b473085bf002a0f3423783a105b202da00ac00b1cc21a8c0c1822b096602b40e48c0a8017084c0c18225045612cc00580ad1a7211dc2448dab094e110c00a802d1a8e1aac0bd8034805b08941178001096603141b781db0d8e18c401580bd1395005625681830456002c69c8477088608bc3bf82251c7a06541e580590765002e221800b0306000401688951cf204d46ef80010966165c01c83d1006e16b400a8c0d180a2fd46098be90c1603e201cc1351cf2377c11580010966165c3cd807717ea304c5f48b950ab2015c0ec81d30dfe012c27185e2805b12b400582c3006e060c117877f044a0004259859f085e39dc44a801507662b9c1e3400b83060894117822b0002002c01683370072110c1a2814b02c6130c25f803e807300042598077172a110c3cd402d8426002c112822f096600b40ee85a903b6110c71c8a03094e09bc3188077077900b60058183045e0004259844301ca22540168c0d18160dc45ca855900b607645ef866b04ca1f0c29b402d806e060c0008443002b089400a80238ada19ac6d483b30cca165200ac22f045618943e183d88017060c117822b000212cc00583d1088616b42b6839b0c4a1f0c1ec802c801708bc11580010966110c00581dd03b200b4376879b0f2d002e117822b000212cc06281db0d8e1e5c3cd86be800312cc00a80010016008c11581dd03b616b4363802b00720f441c586ba807300040118039002a08bc0c482130966002c0ee81db0d8e00ac112822b015a34e46d5836f094e17ec3188da9017a090a050c0bf14a100e6201844c8047000429d8015080612cc6a386e30a1e27240ed85b8801700042018e39000a351c201844d0806000431c8015004608bc0c4812b001636a40bb821304e212cc2d483f10779)) (q (ReplayFast.packedGroup 6 0x1f42004c019022e0004223883f06c20bec33e4005803206240bc8001088a1dfc011873106a602b431084470aaa15840048007000a066c0f380f304d60a04156827f049a0b7c31780170b4a000403e85430966003c0e8860700920dec109804b077a3034605838d0492062a004c189001200640bc8001088a1dfc398802306a602b431084470a8612cc2cb80af0ad218f409980f3003e0a0415681ad00220b7c049862f08d2004c1a88503002e076460687730096092411c40178002111c2a1838b0ae61aa2008c62109160b4404880970709002600c81790efe0d4c31080170012004409382b30f6a0bfc2b081e7001900660008019072212cc0178ba7005e000400c837b0966007463e40238002111c2a1866b1b52085c011401d805e000400c822f088e150c2598597003a00c412c834d07360e1c03a8037013a31fc02587171aaa019a01bc001088e00b41178149003200bc00e8031069a0e1c112818300820a9466f869d0cb6127c2598be90002150c14d83b30b0a084c0608362806308bc0c18041074e06840188171042500c611284b301ae1ba200ec02f003a000400c8391067600b41178149044a08ac2238543096606240188e1f007200dc0118d15073618946d08047013231040f285b8808f02045ea87c3027e12641568be4807312cc0c98be8805f0074000801906f600b411781490456111c08f8041030600c470f802f027200e40238259032601640228111056e0d54261819680b304f409c80010a86165c5eb8be117b6019c0e2873b00ba2f62023c02d045e052400c800106f60074223811f0082060c018802f027200e4212822b1c3e0e441128543006e008c0468d151b421dfc25985b918be2bfc156830504f500e61128001088e12cc68a8da118ad00be0008447045e00640168149023e010401c802e80830624030821c805f0064000832d003a0e441bd833b005a08bc0a482250456111c2a181830062387c5c98193069600dc01780230c160e6c312815d0ec900e6016822f0292047c00080190722111c2a18425005e0d2c0228041008e00e45cb8183032500be00e800100320e4411782250456111c2a1805f005e060c018827d1736064c01b8d1500463684312805901fe2e82017c001088e0624017821c80bf0064117802d0002111c22e835500be0624123821c80bf000400c8447005a08bc22e8355003a0cec0a482250456150c0c1803104fa00dc011862500b21f14015815c80b308bc01a40478a12047c11780010b2e00841a58045008e010401c818303262e345c481af047100e60c481b5043900c618d85f0805f15a41f7401d803a00041178225061e00b40a48447005e00e45508001088e00b411780190bfa05242598a1b0bd204841f48030807300e40c1862500b2290201cc21d00be28f41748a9e805f007401685fd00320cec117814907f20ea401780390c4a060c10e812504e6284a01cc0190002111c01c8061848e0d3201cc02d045e052400c801d06760ea4112822b073200c42aa856d11be064c13a4031800200b42fe8019072208bc22387b509aa0acc3c8402f845e0cec1d4800106f608941158543005e00c41d9858500720fbc10840318002150c11782b3072208ac36a81e106760ea41bd8225088e16941e5826f00d234d4332806100621892030c22f0ada163c1cc8193180500be117833b075208941158001088e150c02885a5079600bc2b68531069a14ac1cc8193038a300a017c625030600bc31340518002150c1d987b50b0a00e63128183007d0076117802b01410066256802d045e0524112822b0002111c2a18019003a1eb40e080370b4a15ac2b68469074600e40c4806102fe0c6c02885fd038e07641c4852b04de0a7c2fd8d530b8a18940158e41039e068a030c0010a8612cc03580ce80a308bc01c8019000200743d6856d005a111c0c4831b0bfa05f4259839b0c4a00943034039803200740e083a3045608946a4846b00021eb42b6822f0efe111c2a181830072020c2c18627020e04240e5851106ba06e418f4039895a089400c801d03060004223822b045e00b40a487ad0ada07041d18d4908d215ac3bf8543096600c417e8627020e042407b835d018a0d7c3908d530a46179c183821d0b260874015852d034500c6112818301a20004223822b045e12cc01880510cde18d2018c001088e12cc03c839a803b0064112822b0002111c2a1809500620e84045817b004616542908343003a029a018c4ad012a0064117877f095e000422384b30f6615b40188d8b003a0894117822b007101660df87c2804b0524012873f07560bbc1394031803212cc3d9856d0ad60894117822b0002111c2ed80310073062469c803d1b5612b42d2822f0002150c0bf82d5059a0c6c45e82b30bf6080c13783890de100c600c84b30f6615b404a801d830608bc1cd8213005a08bc0a4821d023e05c200cc4ad005a08bc0a48225045612bc0008447096600640568e45030605a40b28031038e07640e9835d011600741cb805900720a442fd87c708cd0166112822b0002150c3ae805880af12b416d83fa803b12b400e825e806308ac00c80ad02ca00c40008543096631fc00085430966015c09c8c5880af00042a1803389662f02018c019045602b40b28183005a08bc0a482250002111c01885030a0e1414019821d00ae) (ReplayFast.packedGroup 6 0x35a000c00102ea001208dc4bd000904662868004809b00040264027800a00040134115876e0012089c4ad0f79042600081a8800700040014107800208ea082c001050d04060008753000903ee299800481f312ec00240f589b60012079c00108f903b6685800481d713bc00240e98d260012073c75100090396000820081b7036c00240e1895a07a203bc0770009037e000864a81bb00043a040d78c660012069c00103a9033e000870281971c3c00240c786720012062c0010e550306000870a817f000422b40bd8002126a05dc0010925013e02780048173000423c40b780020982059ca87000902ae33680048143273c002409f9ada001204ec0e70009026e0fb80048133139c0024097834e0012049c61f0009024627d8004811f35bc002408d9c220012045cd990009021e6f9800481071ce400240818da6001203ec001015501ee06f800480f30264002407581760012037c0bd000901b604e800480d7026c002406980022932033c001156d018600089d680bf000454e405d81c2001202cc0dd0009015e000857a80a300042be404b800215fa024c0011449011e0008a3a8087000454d40418002287201fc001152500e60008990806f00044a9403580022922018c001140d00be0008974805b00044cf402580022422011c001115500860008904803f0004069401d800229da00cc0011495005e12a800480271954002400980022ad2002c0010012061c41f80051112227411485870245003e07f820b02860ad43418e150681001e22180e2800b000400283210ef900160028007001300043be40079142000400384450912061c41f800911462f3402a88550b8a0bc42218895029e1a3c38684110676003c0ce85450a3a021c332400f896622540c3883f005610a403982af05b9002600084f4800f000444e8897030a061c424883f0bbe0d1c44a80550d86171443780fd046900164408185114221d44248001030e20fc44e888f094206dc07e80ff10de0b2444a4001844a006400084470a8612cc002818703061114398813103660524004821d07360a9460c869906d2001c07b8c9301da01b46da81130b2618f4156802b0676078408d8ab9154218d4315832a800f00640028001088a003c00481830262111c0098169002e08dc15683e101d613a40034017800a061c0008009030608742238019088a1cc410980c10456150c2c180170056086c3c285eb04a630ec3058c3e802f000422380050012160c0c38183043a00642228731001e084c060822b029200fc3c9858515ee001a009c019000a12cc00084450e62061c0048183043a0a940a4839b022e111c31387b10b060b8400b8635092e31a2007c005030e00040048183043a0a9425984450292306434d871b0d0a127c00c81b3022e111c2a1800f002608ac31387b10b060b8400b8c69084e0d5c00e80c506aa13e41d98585007e18143058ce2803b000403981150289005e10e83f9002e00ac2388a3c802f0fe460c8cfd0dae0c8c5204013800a00040c18445003208ac3ba400f800a061c0008009030608742598445029200640d9813102b2111c2a180f701da36d40b381130b2608ac31e8237005601447288392801312cc000844503060064223854306a6091c1a683030eea06943d84007895a12cc246818302a200640008543076605ec14d846f0c7a03d2002c005045e00b40038019031205dc08b8001088e12cc1cd8625006a03fc11580091c8216ac06b8c1c800f0014016801b045e00042238625006a020419d84ad0032001c0168001001e08ac21584890966150c31e822f031205e43bf80130986132c26884e9047e34bc0bd80c5079e07641464013895a00641178189000e00b4000800f045610ac0938489000a0e6c2238e0d0efe150c200801302f60ecc02b846f0aaa15ac16980290bb6099c0c884550c45004e00c8007005a0004007822b0a8612cc03783430b4a1eda007c007045602b2003c001000e08ac002802d00360064117818902ee045c223854309660e6c3128e410012004c31e800f0426049c24e85fd004a2f4c38980bd0f8626c2009c22f005a000400286250036111c19d80810069003e00084b30f560e8c1ae801f17be1ccc150400980320004223854309661a042c580ed015e219c02182b70e120312003c005005a0064117818902ee000422385430966165c003858b01da02bc433811100860ab4010824103c20a241cd8607181a012c2838238800f08ac002822f0032045c0008447000e1894720820b0069001e002822f0002111c259802b0662027c5ef4005845e008c00c800106a602b425984470a86165c00281c9000e02bc004800f181a2fec1bb813f0e7a2e5435281d31b12012a007c4b317bd00261a980230392001c00281890efe02b401584ad003205e400084450c42122c223854317fa18443058c01180617f41f280cb050a0ed43178788800f000403e8019088a066c003818900460d4c223854300120ecc2aa856103ce0044088800e802318840f7400f800a0004222802300321cc41a980ad088e12cc00789cf00560efc5ef85390a6e0414131862c801312b40008019088a001c3bf86210916111c2d287b50f321cdc07d4005800211140a48023096600643988353015a045c2238297000a1ed43cc819303b237f42e280090c0e0aec00085430966)))) (q (q (ReplayFast.packedGroup 6 0xe743a4804f012a0084162860b08b5016600380750d4219ec059807b003601462228076809f001c00480750942027404982b51b3900ee003800900ea128403c803b0155010e393800f800a00ac00480070942003c1888d85023a046434d868501ce010c5e6805880870014004802b001e001c03a80c3006a05b4013805113ea010c15880d10e96007c613400f801205640b6804f001e0624028c0350012001c25c805d130d003e002804f00a200ac004800700ea009c25c80550aaa15942e280ab12da016403b816f132a110c4c7847f001e07b408b8967037a10f202cc005001211142238995068e263a028c00902b205b4068805100b2062400480070972257c02ec55501550166002802b000e00240ac8075094205b407583e71ba6308a028c035000e075c4e0404f800a002401a800700ea12845e682a70aaa010c4e083130b121754063832701d610d434c869d08a6116415c86790d82196c3a2815f041e09b42d08139025e182c6344043979a0884008403b8106024c2cd865e806b0024003806b01f6166c04b82b50115009e30d80098012061c01280050012001c31d890f004e23b45e688bb033e088c4604027800e01d4250832f1182088445d8725013a016416082b50ce61adc04c4021800e111408a801a8013008430a8005017600140a8848d0c92001c03a84a102da18841f7858f09ee009c0048567065e26ec10f831900a225ec268854d0a9e01b42db80a5009e0ff43624009800a0fbc01385550c9200ac0038075179a25ec0cf89bb006a11142238219148200241fc84751b0500d60038075094201dc074808705820ad433986750d6e1a140f980a3028d009e00286491426163c2e28005000e355c34d86590d0a00ac08e80e7088a08642f481150b3a1862010c069000a00ac003807509420c3404f869d19fa19dc360865b0dae32340108025017a00b45e6821f003a0184074839f011a0c8c1ef8095057206d410680f703fe04ba010c025000a00ac1868007013e33f436b8c8d017a00b41f7858f0aee155400e802100be17640c0803080430014003809f0d321be4250847b036e028c1ed4007800a001c478818700a5005e19e807709662ee200ac0051482192402f4011800a159c00e4009800a29044f681030b9608d2003c009000e0012004c01100120564361844313120bc40ad401180122a0c008807913110046002802b01fe066434780110d0a1114009c077028d004600283471509002e11180d4801300140038005054e1554004805314ca088400b89c6801300145e680078e520c72002ca8f000a06144ac8091121a00240058447000a001c5e6801501661a641b480550b8a12e42aa845f01562632005c005000e12e42aa8091121a03ec53d4009802a12741ac8009023e01d405982bd0d3611642f04009800a06144ac4007800e010c0024007951e0244002890d002a02cc34c867915721c8c1148012800b02f400280910311001604880070012004400580210e3200141788977179a0202002c011151e0244002401181220172005c00b14a100160028013006a009c0654005979a0a9c0028a3080171b0c54782e7141203f40058bcd054e001453d400b85ce024400980cb088e01da003c00900220c6c5478015084600ec223835903d603e400581dd000d00ee52880218122005401082e71542036407f847f0b8a1e641c280850aaa0c0450480131346180c1608414800f01fc01d8006802300540488a290242108c2fe8011151e02bc0bc80b1018a317c0608718818b00545148121012215d4060c29d057502c600a8423088e105c1ac81eb01f102be00a8121084617f40488c41190a12ac07e80ff058d004625980b101222a3c18d8011015e04340888447018102be00a8423010a174c12b819680230c6c2458091151e054c3108015084604a4060844702221354057808505fe004411b85d304ae0a642a787a701c2042c1a140c1802a108c1ac81eb1c6a03e2058c0f70122005421185fd145204840588c850b161b0c2f240b1802a28a40908091084612ac2ba82e706120a7436e40918306061c0838a8f002a061c03a849f02a2123421180bd024a18842c780b30d3a196c04580e9012a111c0da80f7053216dc1ce83e30182294455082e30a8e14b450484751451009e1f38076800b15540024015802a009c0218229018a2a3c55c818700ea03b44864043830a03ca013c0bd002b009c0a484430122049c00a8183008602061538555151e020453d800501ae0b9c3808a410d2a0662021c1830716010c0cc86910cf219dc36c8059016200d4253812b145100d651b803514621cb44bb412b85ce0c22021ca81008629ac396898c8123049c0c1805d8042236a00ac127030604ac010805d01622f34093818302561dc4222801300ee024423f801480bb0174095c445179a049c0c188db12ee01dc17880790196110c38c405d979a049c0c18771094e04ac009844500ee0174065867701fe1b6c2218309142d04ae09381830041049e2228107024a2a3c250807501d104961868a50804f009c5548445179a061c0c284b90aaa110c48689a300f20bc409380ab024a252a093ca81024b01dc07f80ca81570bc403c81190cba024a013c4b3030e061425c802704421c7c06880c1003e30ca040c0ab004201ac53d40218c3a0082002c0810412) (q (ReplayFast.packedGroup 5 0x2512009c001000a000c007822303ba37540ec801300c602e400f860b05c9005e00080050006061c2218559001e252c11181dd03a6076402d805504ca02e400f80110a9613146784013801e005422186eb048a00040028003001e077400a8187088615644a581d9002603fc01585b0802b05340008005031e2532009c001115d00460008005001e01cc011803705ea004a007c1850007000c0008183020d002601580048007002400188de8013000408380050006060c324802480070014008800f0012052405e80030c92111c5208207039e1e744f640118012052405e82e105da0b9c17887bf070a27b44bd85c50bb215dc52080110cc2046a007c0050012052400184c500ee003c019810501ea014a007c1dd001d0026002800302b2002422284c5002e02a400c80150966303200cc1dd002f00140018445088601dc26280090066192431c8a33002e290200ac0b50009002622280050012000c03b84430c9200544bd82f1002700ac214400f800a000c262802b03b212cc65d4009979a02f2003c0ff0e5e117a001c007000602fc00c4007800a000c31f8066800701a400280030552001c018805f08fe081c0f680510291001e0038003179a021400e85c5011e1a3c342870d00be001415480ff08be00240094007800a000c0ac802b000e011c080802f08fe03fc0cc82f108521a3c03b870d009a0fe4004c4450291001e002802b00060564173805f021200b40df869100f2026c16086b900621f3c0f94003888e12cc001800480030014000807300350006010800f0012001c0b6803507ce007407d85550002034401384b9044202da000c00902b205b40c48009000e003c010803507ce0074035815900ea000401c8229015900e6002802b17a100060078021006a0f9c00e8009000e03ec2aa84b902b200e400082b1006100e62238020806b0014010800700ea00ac01a8c23088e05b40048159000e01d40c480390ece307201cc00f0012056415880dc806b05b40048159031235946f38021088e043c2228071065216e200dc02b0042003c004800701b60074223844500ea05bc01f801b08522f34178803880430014007800902b2001c0b68077005608b4010877909662ecc0c482af0091008603b800700ea00842598b9c804300140048077000e01d4015816f045a003c0ac816d0966308c0ef8189185e0abc158860b0c22010461b8c350886240a007c005000e18ec00780270076010c01085890442276a010c005006a003c1c3800700ea1284027809500b21c1c3a486f507c60e7401084c500ee168406485550676092a010c005000e128403a800f006a0e1c02c870707c6) (ReplayFast.packedGroup 4 0x2dfc1628541008a11ac6a483250019006e1f389c90006015400380cf0b46011427987af069203c40148112802f0fd41c787ab0f5a0e8402b40138002001c12e80d300962fb45cc813d17fd003e001844d083a061400780df06ea0052007c0030562003a008c0050002000c00d8257030a111403b8007044600ac05c801f1769003e002800700561f2a003c013088a0014000800f003a252c001801700aa1b940c38011000e0bdc1e080148023000c0078187003a005c649802102220bdc00880148043007428d8002802308dc0b581aa800f152c00280010006005c02a8011001e01cc015863b000e22b200bc013088a004c2238003002e17f40108023038e06aa011c003002e00842fe800f1926074c32340218cca008200bc00f0006005c00a83150046191411e82af0519008e00e8003001e005c00a8315019a085c2c18665097213dc14f823f051d00762238012802f1114009c00f000608a40ec81c703ba004c18a801d1ac20a4467485130886005c01185830cca12e4240807c80470004002800300aa152c21c84b30a5d0076000801303a6000c0c3800f003a110c2fb85590c8e0064010c583042e0be43e0401d83ba0a4c0718ddb0037000400780030033015407940138002000c091800f044637540ec801300ca01fc096823300de))) (q (q (ReplayFast.packedGroup 3 0x1dba005c001001203cc001800d0362191c27f82ab07c208dc17b8187000e12e42e981fd00160044267800f13a202240534011800e055c007c4b30141002e18a821500160292006c003030a0004006800f0222000c20f8018801f061c001400d8006061c00182b10022003c223800d0006061400889c91b6a007401e80170026039400a8e1706e9005e00689c9003a00f400182f7030a00446da8223001e006c00b401d8452000a00dc4b90ba6120400a81bb0355005e1f389c9000e000c71280170b4638a46d08333064a1344077400d8006088c17b81850022003c02a8229088e272401e8db50026005c1f3801b0f5a) (ReplayFast.packedGroup 2 0x11144a58077173e0014007c2b10021002e2218014801300240018007065212cc2238077000b00140158bb28013000c0c2800500060c540068187000e002c00482ab0c8e389c009802b001d004e0fd8d388013002400182af0025002e004800300160ca4009c0011296004400684b3189500460008003030e)) (q (ReplayFast.packedGroup 1 0x1c00285b900060614004800b0002000c0c2894b0012003c2228014801f000c0c2800d000e01dc0078b9e800b000400181850012003400386890886) (ReplayFast.packedGroup 0 0x4b3001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23444 : (runProg 6 (evenMask 217) (s23444,get4 s23444 0) p23444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4640 u103 103) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1137 88),(R Z5644 u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2133,Z6989,Z2133,Z2133⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z194,(R (R (R Z4858 u63 63) u72 72) u127 127),Z194,Z194⟩,⟨Z1396,(R (R Z5820 u103 103) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2337 45),(R Z7372 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3432⟩,⟨⟨(R u12 Z474 12),Z5185,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1535 93),Z6212,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2558 113),Z3679⟩,⟨⟨(R u80 Z806 80),Z5475,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u108 Z1849 108),Z6682,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2785,Z4134⟩⟩,⟨⟨⟨Z35,(R (R Z4719 u63 63) u127 127),Z35,Z35⟩,⟨(R u88 Z1229 88),Z5698,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2182,(R Z7087 u40 40),Z2182,Z2182⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z269,(R (R (R (R Z4902 u63 63) u72 72) u124 124) u127 127),Z269,Z269⟩,⟨(R u12 Z1423 12),(R (R (R Z5851 u63 63) u124 124) u127 127),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2397 45),(R Z7543 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3467⟩,⟨⟨(R u12 Z522 12),Z5240,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1606,(R Z6370 u40 40),Z1606,Z1606⟩,(R u113 Z2613 113),Z3735⟩,⟨⟨(R Z906 u20 20),(R Z5506 u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1905 109),Z6762,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2863 u24 24) u40 40),(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4769 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R (R Z5737 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2241,(R Z7180 u40 40),Z2241,Z2241⟩,(R u64 Z3278 64)⟩,⟨⟨Z320,(R (R Z5114 u63 63) u127 127),Z320,Z320⟩,⟨(R u29 Z1474 29),Z5960,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),(R Z7710 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5289 u103 103) u124 124),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1729,Z6516,Z1729,Z1729⟩,(R u84 Z2670 84),Z3800⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5558 u63 63) u127 127),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1961,(R Z6857 u40 40),Z1961,Z1961⟩,(R u113 Z2939 113),(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4824 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R (R (R Z5787 u63 63) u124 124) u127 127),Z1355,Z1355⟩,⟨(R u109 Z2316 109),Z7278,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3341⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5156 u63 63) u127 127),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1500,Z6060,Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R Z7803 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨(R Z695 u16 16),Z5434,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1812 u103 103),Z6592,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2762,Z3875⟩,⟨⟨(R u84 Z1039 84),(R (R Z5597 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z2000 u40 40),Z6911,(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R Z2996 u124 124),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1165,(R (R (R Z5651 u63 63) u124 124) u127 127),Z1165,Z1165⟩,⟨Z2156,Z6999,Z2156,Z2156⟩,Z3056⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1406,(R (R Z5832 u103 103) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2357 109),Z7385,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3439⟩,⟨⟨Z502,(R (R Z5189 u63 63) u127 127),Z502,Z502⟩,⟨(R u29 Z1554 29),Z6228,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2578 49),Z3707⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u108 Z1853 108),Z6714,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2797,Z4154⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4728 u63 63) u124 124) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R (R Z5706 u63 63) u124 124) u127 127),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R Z2212 u44 44),Z7125,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z295 u72 72),Z5064,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u12 Z1432 12),(R (R (R Z5861 u63 63) u124 124) u127 127),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2435,(R Z7589 u40 40),Z2435,Z2435⟩,Z3496⟩,⟨⟨Z555,(R Z5255 u124 124),Z555,Z555⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6412,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u113 Z2617 113),Z3756⟩,⟨⟨(R u84 Z923 84),(R (R Z5520 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1943,Z6793,Z1943,Z1943⟩,(R u88 Z2873 88),Z4320⟩⟩,⟨⟨⟨Z87,(R (R (R Z4783 u63 63) u72 72) u127 127),Z87,Z87⟩,⟨Z1327,(R Z5747 u124 124),Z1327,Z1327⟩,⟨(R u108 (R Z2290 u76 76) 108),Z7239,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,(R u64 Z3282 64)⟩,⟨⟨Z343,(R Z5124 u124 124),Z343,Z343⟩,⟨(R u29 Z1481 29),Z5988,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2511 113),(R Z7742 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3569⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5296,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1750,Z6536,Z1750,Z1750⟩,(R u49 Z2682 49),Z3832⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5567,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1968,(R Z6861 u40 40),Z1968,Z1968⟩,Z2959,Z4450⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4831 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1359,Z5798,Z1359,Z1359⟩,⟨(R u109 Z2322 109),Z7285,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3359⟩,⟨⟨(R u1 Z415 1),(R Z5162 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1504 29),Z6080,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),(R Z7810 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3642⟩,⟨⟨(R u80 Z711 80),Z5443,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1817 u103 103),(R Z6610 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2771,(R Z3979 u72 72)⟩,⟨⟨Z1095,(R Z5605 u124 124),Z1095,Z1095⟩,⟨Z2068,(R Z6924 u40 40),Z2068,Z2068⟩,Z3009,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1172 u24 24),Z5661,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2162 u44 44),(R Z7013 u40 40),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z4886 u72 72) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1410,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1410,Z1410⟩,⟨(R u109 Z2362 109),Z7395,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3455⟩,⟨⟨(R Z508 u76 76),Z5213,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1565 29),Z6260,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2589 49),Z3715⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5495,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u108 Z1859 108),Z6720,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z2837 u103 103) u127 127),Z4163⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4751 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5722 u124 124),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u108 Z2218 108),(R Z7147 u40 40),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R Z3205 u128 128)⟩,⟨⟨Z300,Z5091,Z300,Z300⟩,⟨(R u84 Z1450 84),(R (R Z5868 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u80 Z2476 80),(R Z7610 u40 40),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3503⟩,⟨⟨(R Z561 u76 76),Z5264,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2650 u20 20),Z3763⟩,⟨⟨(R Z958 u20 20),Z5535,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1948 u40 40),(R Z6810 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u88 Z2885 88),Z4344⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4810 u72 72) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R (R (R Z5751 u63 63) u124 124) u127 127),Z1343,Z1343⟩,⟨(R u45 Z2298 45),Z7246,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3319⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5137 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),(R Z6000 u40 40),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),Z7754,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5307 u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1761,Z6552,Z1761,Z1761⟩,(R u113 Z2719 113),Z3854⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5579,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1973,Z6890,Z1973,Z1973⟩,Z2978,Z4494⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4838 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R Z5804 u124 124),Z1369,Z1369⟩,⟨Z2329,Z7323,Z2329,Z2329⟩,Z3392⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1508 29),(R Z6138 u40 40),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),Z7837,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3653⟩,⟨⟨(R Z746 u16 16),Z5457,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1828,(R Z6620 u40 40),Z1828,Z1828⟩,Z2776,(R Z4030 u72 72)⟩,⟨⟨(R Z1118 u24 24),Z5618,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6951 u40 40),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z3023,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4707 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1181 88),Z5691,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2174 108),Z7029,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R Z3076 u44 44)⟩,⟨⟨Z261,(R (R Z4895 u72 72) u124 124),Z261,Z261⟩,⟨Z1414,(R (R Z5846 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2384 45),(R Z7531 u40 40),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3462⟩,⟨⟨(R u12 Z515 12),Z5224,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1590 93),Z6280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2603 113),Z3721⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5502 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1864 108),Z6726,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2841,(R Z4179 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4761 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2224 108),Z7159,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3209⟩,⟨⟨Z308,(R Z5099 u124 124),Z308,Z308⟩,⟨(R u29 Z1470 29),(R (R (R Z5872 u63 63) u124 124) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2493 49),(R Z7697 u40 40),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3531⟩,⟨⟨(R u12 Z567 12),(R (R Z5276 u63 63) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6496,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2654 u20 20),Z3774⟩,⟨⟨(R u84 Z970 84),Z5540,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1954,(R Z6840 u40 40),Z1954,Z1954⟩,Z2916,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4817 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1350,(R (R Z5773 u63 63) u127 127),Z1350,Z1350⟩,⟨(R u45 Z2306 45),(R Z7266 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3333⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5144,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),Z6020,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),(R Z7771 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨Z671,(R (R (R Z5311 u63 63) u124 124) u127 127),Z671,Z671⟩,⟨Z1770,(R Z6572 u40 40),Z1770,Z1770⟩,Z2748,Z3860⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R (R Z5585 u63 63) u124 124) u127 127),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1989,Z6904,Z1989,Z1989⟩,Z2991,Z4534⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4852 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1389,(R Z5814 u124 124),Z1389,Z1389⟩,⟨(R u45 Z2333 45),(R Z7354 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3397⟩,⟨⟨(R u12 Z462 12),Z5176,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1530 93),Z6184,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2554 113),Z3672⟩,⟨⟨(R u80 Z756 80),Z5462,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1845,Z6664,Z1845,Z1845⟩,Z2781,(R (R (R Z4048 u63 63) u72 72) u127 127)⟩,⟨⟨(R u88 Z1125 88),(R Z5635 u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z2084 45),Z6983,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4619 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4643 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,(R (R Z5646 u63 63) u127 127),Z1140,Z1140⟩,⟨Z2136,Z6990,Z2136,Z2136⟩,(R Z3051 u127 127)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1400,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2338 45),(R Z7374 u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3433⟩,⟨⟨(R u12 Z475 12),(R (R Z5186 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1536 93),Z6216,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2575,Z3680⟩,⟨⟨(R u80 Z807 80),(R Z5478 u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1850,Z6683,Z1850,Z1850⟩,Z2786,Z4138⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4720 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5701 u63 63) u127 127),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2189,(R Z7120 u40 40),Z2189,Z2189⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z291,(R (R (R Z4903 u63 63) u72 72) u127 127),Z291,Z291⟩,⟨(R u12 Z1425 12),(R (R Z5852 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2409 109),(R Z7544 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3488⟩,⟨⟨Z524,(R Z5244 u124 124),Z524,Z524⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6371 u40 40),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2614 113),Z3737⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5507 u63 63) u124 124) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1906 109),Z6766,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2867,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4772 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1321,(R (R Z5742 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u108 Z2269 108),(R Z7207 u40 40),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u64 Z3279 64)⟩,⟨⟨Z323,Z5116,Z323,Z323⟩,⟨(R u29 Z1476 29),Z5964,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2508 113),Z7719,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3542⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z5290 u103 103),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1735,Z6520,Z1735,Z1735⟩,(R u84 Z2673 84),Z3823⟩,⟨⟨(R u84 Z1018 84),(R (R Z5563 u103 103) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1962,(R Z6858 u40 40),Z1962,Z1962⟩,Z2942,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R (R Z5788 u63 63) u127 127),Z1356,Z1356⟩,⟨(R u109 Z2317 109),Z7280,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3351⟩,⟨⟨Z406,Z5158,Z406,Z406⟩,⟨(R u29 Z1501 29),Z6068,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R Z7805 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨Z696,Z5436,Z696,Z696⟩,⟨(R Z1813 u103 103),Z6596,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2763,Z3878⟩,⟨⟨(R u29 Z1044 29),(R Z5600 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2001 u40 40),Z6918,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2997,(R (R Z4552 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4659,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,(R (R Z5652 u63 63) u127 127),Z1167,Z1167⟩,⟨(R Z2157 u44 44),(R Z7001 u40 40),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u64 Z3057 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4880 u72 72) u103 103) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,(R Z5833 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2358 109),Z7386,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3451⟩,⟨⟨Z504,(R Z5190 u124 124),Z504,Z504⟩,⟨(R u29 Z1555 29),Z6244,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2579 49),Z3708⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5490,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1854,Z6715,Z1854,Z1854⟩,Z2803,Z4155⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4730 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5707 u63 63) u127 127),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R Z2213 u44 44),(R Z7129 u40 40),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u64 Z3170 64)⟩,⟨⟨(R Z296 u72 72),Z5069,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1440,(R (R Z5862 u63 63) u127 127),Z1440,Z1440⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z7597 u40 40),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3498⟩,⟨⟨Z557,(R (R Z5257 u63 63) u127 127),Z557,Z557⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6416,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2626,Z3758⟩,⟨⟨(R u84 Z924 84),Z5527,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1945 u40 40),Z6796,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u88 Z2876 88),Z4331⟩⟩,⟨⟨⟨Z88,(R Z4799 u72 72),Z88,Z88⟩,⟨Z1330,Z5748,Z1330,Z1330⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z7240 u40 40),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z347 u72 72),Z5125,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1483 29),Z5992,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2512 113),(R Z7743 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5297 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1751,(R Z6538 u40 40),Z1751,Z1751⟩,(R u113 Z2708 113),Z3837⟩,⟨⟨(R u84 Z1023 84),(R Z5569 u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1969,Z6869,Z1969,Z1969⟩,Z2962,Z4455⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4835 u72 72) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,(R Z5799 u124 124),Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z7288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3373⟩,⟨⟨Z429,Z5163,Z429,Z429⟩,⟨(R u29 Z1505 29),Z6104,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),(R Z7813 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3644⟩,⟨⟨Z722,(R Z5451 u124 124),Z722,Z722⟩,⟨Z1818,(R Z6612 u40 40),Z1818,Z1818⟩,Z2772,(R Z3992 u72 72)⟩,⟨⟨Z1101,Z5606,Z1101,Z1101⟩,⟨Z2070,Z6926,Z2070,Z2070⟩,Z3015,(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4683 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1173 u24 24),(R (R Z5662 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2164 108),(R Z7014 u40 40),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u64 Z3065 64)⟩,⟨⟨Z244,(R Z4887 u72 72),Z244,Z244⟩,⟨Z1411,Z5839,Z1411,Z1411⟩,⟨(R u109 Z2363 109),(R Z7493 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3456⟩,⟨⟨(R Z509 u76 76),Z5218,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1567 29),(R Z6264 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2590 49),Z3716⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5496 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1860,Z6722,Z1860,Z1860⟩,(R (R Z2838 u103 103) u127 127),Z4167⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4754 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,(R (R Z5724 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u108 Z2219 108),(R Z7148 u40 40),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z303,Z5093,Z303,Z303⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5869 u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7618,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3505⟩,⟨⟨(R Z562 u76 76),(R Z5265 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6436,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2651 u20 20),Z3764⟩,⟨⟨(R Z959 u20 20),Z5536,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1949,(R Z6831 u40 40),Z1949,Z1949⟩,(R Z2887 u128 128),Z4350⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4811 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1345,(R (R Z5752 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u45 Z2299 45),(R Z7249 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3320⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5139,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1488 93),Z6008,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2516 113),Z7757,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3594⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5308,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1762,Z6556,Z1762,Z1762⟩,(R u113 Z2726 113),Z3855⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5580 u63 63) u127 127),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1974,Z6899,Z1974,Z1974⟩,Z2979,(R Z4502 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z4846 u72 72) u124 124),Z141,Z141⟩,⟨Z1374,(R (R Z5806 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u45 Z2330 45),Z7326,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3393⟩,⟨⟨(R u65 Z446 65),Z5173,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),(R Z6140 u40 40),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),Z7838,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩,⟨⟨(R Z747 u16 16),Z5458,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1834,(R Z6624 u40 40),Z1834,Z1834⟩,Z2777,(R Z4035 u72 72)⟩,⟨⟨(R Z1119 u24 24),(R Z5622 u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6960,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R Z3024 u63 63),Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4708 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1184 88),(R (R Z5692 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z2176 108),Z7034,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3105⟩,⟨⟨Z262,(R (R (R Z4897 u63 63) u72 72) u127 127),Z262,Z262⟩,⟨(R u12 Z1416 12),(R Z5847 u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2386 45),(R Z7540 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3463⟩,⟨⟨(R u12 Z516 12),(R Z5232 u124 124),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1591 93),Z6284,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2604 113),Z3722⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5503 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,Z6729,Z1867,Z1867⟩,(R u64 Z2842 64),Z4183⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4765 u72 72) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),Z5734,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2225 108),Z7160,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u64 Z3275 64)⟩,⟨⟨Z309,(R (R Z5101 u63 63) u127 127),Z309,Z309⟩,⟨(R u29 Z1471 29),Z5874,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2496 49),(R Z7706 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3533⟩,⟨⟨(R u12 Z568 12),Z5281,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1712,Z6500,Z1712,Z1712⟩,(R u84 Z2661 84),Z3793⟩,⟨⟨(R u84 Z971 84),(R (R Z5541 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1956,Z6843,Z1956,Z1956⟩,(R u113 Z2921 113),Z4401⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4819 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1352,(R (R Z5778 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u45 Z2312 45),(R Z7267 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3335⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5145 u124 124),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1495 93),Z6024,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,(R Z7773 u40 40),Z2522,Z2522⟩,Z3617⟩,⟨⟨(R Z692 u16 16),(R (R Z5312 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1788,Z6580,Z1788,Z1788⟩,Z2749,Z3861⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5586 u63 63) u127 127),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1995,Z6906,Z1995,Z1995⟩,(R Z2993 u124 124),Z4547⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4854 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1390,(R (R (R Z5815 u63 63) u124 124) u127 127),Z1390,Z1390⟩,⟨(R u45 Z2334 45),Z7357,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3399⟩,⟨⟨(R u12 Z463 12),(R (R Z5177 u63 63) u127 127),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1531 93),Z6192,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2555 113),Z3674⟩,⟨⟨(R u80 Z757 80),(R (R Z5463 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u108 Z1846 108),Z6668,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2782,Z4122⟩,⟨⟨(R u88 Z1133 88),Z5636,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 Z2095 45),(R Z6984 u40 40),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R (R Z3047 u124 124) u127 127),(R (R Z4620 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,Z5648,Z1146,Z1146⟩,⟨Z2145,(R Z6993 u40 40),Z2145,Z2145⟩,(R u64 Z3053 64)⟩,⟨⟨(R u1 Z207 1),(R (R Z4873 u72 72) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1402,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1402,Z1402⟩,⟨(R u45 Z2339 45),(R Z7375 u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3434⟩,⟨⟨Z478,(R Z5187 u124 124),Z478,Z478⟩,⟨Z1552,Z6220,Z1552,Z1552⟩,(R u49 Z2576 49),Z3684⟩,⟨⟨(R u80 Z813 80),Z5479,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1851,Z6684,Z1851,Z1851⟩,Z2787,Z4140⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4726 u63 63) u124 124) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5704 u63 63) u127 127),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2209,Z7122,Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z293,Z5058,Z293,Z293⟩,⟨Z1426,(R (R Z5856 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u109 Z2412 109),Z7552,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3489⟩,⟨⟨Z531,Z5245,Z531,Z531⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6372 u40 40),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u113 Z2615 113),Z3738⟩,⟨⟨(R u84 Z920 84),(R (R Z5508 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1920 u103 103),Z6770,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u88 Z2870 88),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4775 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1322,(R Z5744 u124 124),Z1322,Z1322⟩,⟨(R u108 Z2273 108),(R Z7219 u40 40),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u64 Z3280 64)⟩,⟨⟨Z326,Z5118,Z326,Z326⟩,⟨(R u29 Z1477 29),Z5968,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),Z7725,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3564⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z5291 u63 63) u103 103) u127 127),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1736,Z6524,Z1736,Z1736⟩,(R Z2675 u124 124),Z3829⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z5564 u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1963,(R Z6859 u40 40),Z1963,Z1963⟩,Z2946,Z4422⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4827 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1357,Z1357⟩,⟨(R u109 Z2319 109),Z7281,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3352⟩,⟨⟨(R u1 Z408 1),Z5159,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),(R Z6070 u40 40),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),(R Z7806 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3639⟩,⟨⟨(R u80 Z708 80),(R Z5440 u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1814 u103 103),(R Z6606 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2768,Z3879⟩,⟨⟨(R u29 Z1050 29),Z5601,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z2002 u40 40),Z6921,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z2998 u124 124),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4667,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1169 u24 24),Z5654,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2158 u44 44),(R Z7010 u40 40),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u64 Z3059 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z4881 u72 72) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1408,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2359 109),Z7390,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3452⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5191 u63 63) u124 124) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1556 29),Z6252,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2587 49),Z3710⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5491 u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u108 Z1855 108),Z6717,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z2834 u103 103) u127 127),Z4156⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4731 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1242 88),(R (R Z5716 u63 63) u127 127),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z2214 u44 44),(R Z7137 u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3183⟩,⟨⟨(R Z297 u72 72),Z5071,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1441 84),(R (R Z5865 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7607 u40 40),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3500⟩,⟨⟨(R Z559 u76 76),(R Z5260 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6420 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2628,Z3759⟩,⟨⟨Z934,(R (R Z5531 u63 63) u127 127),Z934,Z934⟩,⟨(R Z1946 u40 40),(R Z6798 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u88 Z2879 88),Z4334⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4800 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1336,(R (R Z5749 u63 63) u127 127),Z1336,Z1336⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z7242,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,(R u64 Z3284 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5126 u63 63) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),Z5996,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2513 113),(R Z7745 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3578⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5302 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1759,(R Z6540 u40 40),Z1759,Z1759⟩,(R u113 Z2713 113),Z3849⟩,⟨⟨(R u84 Z1024 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1971,Z6876,Z1971,Z1971⟩,Z2965,(R Z4458 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4836 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1362,Z5800,Z1362,Z1362⟩,⟨(R u109 Z2326 109),Z7290,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩,⟨⟨(R u65 Z434 65),(R (R Z5164 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1506 29),Z6128,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),(R Z7815 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3649⟩,⟨⟨Z724,(R (R Z5453 u63 63) u127 127),Z724,Z724⟩,⟨Z1821,(R Z6614 u40 40),Z1821,Z1821⟩,Z2774,(R Z4015 u72 72)⟩,⟨⟨Z1112,(R (R Z5607 u63 63) u127 127),Z1112,Z1112⟩,⟨Z2073,Z6927,Z2073,Z2073⟩,(R Z3021 u63 63),(R Z4591 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4687,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1177 88),(R (R Z5679 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u108 Z2165 108),Z7022,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3067⟩,⟨⟨Z247,(R (R (R Z4888 u63 63) u72 72) u127 127),Z247,Z247⟩,⟨Z1412,(R Z5840 u124 124),Z1412,Z1412⟩,⟨(R u109 Z2364 109),(R Z7514 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3458⟩,⟨⟨(R Z511 u76 76),Z5220,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1580 93),Z6272,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2591 49),Z3718⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5498 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u108 Z1861 108),(R Z6723 u40 40),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z2839 u103 103) u127 127),Z4170⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4755 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),(R Z5726 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2220 108),(R Z7149 u40 40),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z304,Z5096,Z304,Z304⟩,⟨(R u29 Z1468 29),(R (R (R Z5870 u63 63) u124 124) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),Z7625,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩,⟨⟨(R Z563 u76 76),Z5266,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2652 u20 20),Z3767⟩,⟨⟨(R Z960 u20 20),Z5538,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1950 u40 40),Z6835,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2893,(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1347,(R (R Z5760 u63 63) u127 127),Z1347,Z1347⟩,⟨(R u45 Z2302 45),Z7252,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3325⟩,⟨⟨(R Z352 u103 103),Z5141,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1489 93),Z6012,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2517 113),Z7761,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5309 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1763,Z6564,Z1763,Z1763⟩,Z2734,Z3856⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z5581 u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1975,Z6901,Z1975,Z1975⟩,Z2989,Z4527⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1380,(R (R Z5810 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u45 Z2331 45),(R Z7345 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3394⟩,⟨⟨(R u65 Z447 65),Z5174,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1510 29),Z6148,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),Z7844,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3660⟩,⟨⟨(R Z748 u16 16),Z5460,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6656,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,Z2778,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩,⟨⟨(R Z1121 u24 24),(R (R Z5624 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6963 u40 40),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3041,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,Z5694,Z1193,Z1193⟩,⟨(R u108 Z2177 108),(R Z7045 u40 40),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z263,(R (R (R Z4900 u63 63) u72 72) u127 127),Z263,Z263⟩,⟨(R u12 Z1419 12),(R (R Z5849 u63 63) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2393 45),(R Z7541 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3464⟩,⟨⟨(R u12 Z518 12),Z5233,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1593 93),Z6288,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2605 113),Z3724⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5504,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1871,(R Z6740 u40 40),Z1871,Z1871⟩,(R u64 Z2845 64),(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4766 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),(R Z5735 u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2231,Z7165,Z2231,Z2231⟩,(R u64 Z3276 64)⟩,⟨⟨Z310,Z5110,Z310,Z310⟩,⟨(R u29 Z1472 29),Z5902,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2505 49),(R Z7707 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3534⟩,⟨⟨(R u12 Z573 12),Z5283,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1723,(R Z6504 u40 40),Z1723,Z1723⟩,(R u84 Z2664 84),Z3794⟩,⟨⟨Z980,(R (R Z5550 u63 63) u127 127),Z980,Z980⟩,⟨Z1957,(R Z6848 u40 40),Z1957,Z1957⟩,(R u113 Z2927 113),Z4402⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4821 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,(R (R Z5782 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R Z7269 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z5146,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1498 93),Z6057,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),(R Z7774 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3618⟩,⟨⟨(R Z693 u16 16),Z5426,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1789,Z6584,Z1789,Z1789⟩,Z2750,Z3866⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5587,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1996,Z6907,Z1996,Z1996⟩,(R Z2994 u124 124),Z4548⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4856 u72 72) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1393,(R (R Z5816 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u45 Z2335 45),(R Z7362 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3401⟩,⟨⟨(R u12 Z471 12),(R Z5180 u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1532 93),Z6200,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2556 113),Z3675⟩,⟨⟨(R u80 Z758 80),(R (R Z5472 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1847,Z6680,Z1847,Z1847⟩,Z2783,Z4130⟩,⟨⟨(R u88 Z1134 88),(R (R Z5637 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2110 109),Z6986,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3048 u124 124) u127 127),(R Z4627 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R (R Z5649 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2154,Z6998,Z2154,Z2154⟩,Z3054⟩,⟨⟨(R u65 Z221 65),(R Z4874 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1403,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1403,Z1403⟩,⟨(R u109 Z2356 109),Z7383,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3437⟩,⟨⟨Z491,Z5188,Z491,Z491⟩,⟨Z1553,Z6224,Z1553,Z1553⟩,(R u49 Z2577 49),Z3688⟩,⟨⟨(R u80 Z819 80),(R (R Z5480 u63 63) u127 127),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u108 Z1852 108),Z6704,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2791,Z4151⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4727 u63 63) u124 124) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1236 88),(R Z5705 u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2211 u44 44),Z7124,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3158⟩,⟨⟨(R Z294 u72 72),Z5060,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u12 Z1429 12),(R (R Z5859 u63 63) u127 127),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2421 109),Z7559,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3495⟩,⟨⟨Z550,(R (R Z5246 u63 63) u127 127),Z550,Z550⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6408,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u113 Z2616 113),Z3741⟩,⟨⟨(R u84 Z922 84),(R Z5518 u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1924,(R Z6771 u40 40),Z1924,Z1924⟩,Z2872,Z4318⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4781 u72 72) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1323,(R (R Z5746 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u108 Z2279 108),Z7238,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u64 Z3281 64)⟩,⟨⟨Z340,Z5120,Z340,Z340⟩,⟨(R u29 Z1480 29),Z5980,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2510 113),(R Z7733 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3566⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z5295 u124 124),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1737,Z6528,Z1737,Z1737⟩,Z2681,Z3830⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1967,(R Z6860 u40 40),Z1967,Z1967⟩,Z2958,Z4436⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4829 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,Z5797,Z1358,Z1358⟩,⟨(R u109 Z2320 109),Z7284,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3357⟩,⟨⟨(R u1 Z414 1),Z5161,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1503 29),(R Z6072 u40 40),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2528 49),(R Z7809 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3641⟩,⟨⟨(R u80 Z709 80),(R (R Z5442 u63 63) u127 127),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1815,(R Z6608 u40 40),Z1815,Z1815⟩,Z2769,Z3881⟩,⟨⟨Z1091,Z5603,Z1091,Z1091⟩,⟨Z2067,Z6922,Z2067,Z2067⟩,Z2999,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4671 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1171 u24 24),(R Z5660 u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2159 u44 44),(R Z7011 u40 40),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3061⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1409,(R (R (R (R Z5836 u63 63) u103 103) u124 124) u127 127),Z1409,Z1409⟩,⟨(R u109 Z2361 109),Z7393,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3454⟩,⟨⟨(R Z507 u76 76),(R (R Z5192 u63 63) u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1564 29),Z6256,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2588 49),Z3712⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5493 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u108 Z1858 108),Z6718,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2836 u103 103),(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4732 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5719,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u108 Z2217 108),(R Z7146 u40 40),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3202⟩,⟨⟨(R Z299 u72 72),(R (R Z5072 u63 63) u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u84 Z1444 84),(R (R (R Z5867 u63 63) u124 124) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z7609 u40 40),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3501⟩,⟨⟨(R Z560 u76 76),Z5261,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6428,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2645,Z3761⟩,⟨⟨Z936,(R Z5534 u103 103),Z936,Z936⟩,⟨(R Z1947 u40 40),Z6809,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u88 Z2882 88),Z4336⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4802 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,(R Z5750 u124 124),Z1341,Z1341⟩,⟨(R u45 Z2297 45),Z7245,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3317⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5135 u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),(R Z5998 u40 40),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2514 113),(R Z7746 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5306 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1760,Z6548,Z1760,Z1760⟩,(R u113 Z2714 113),Z3850⟩,⟨⟨(R u84 Z1025 84),Z5577,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1972,Z6879,Z1972,Z1972⟩,Z2970,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1368,(R (R Z5801 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u109 Z2328 109),(R Z7312 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3385⟩,⟨⟨(R u65 Z440 65),(R (R Z5169 u103 103) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),Z6132,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z7835,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3651⟩,⟨⟨(R Z745 u16 16),Z5455,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1822,(R Z6616 u40 40),Z1822,Z1822⟩,Z2775,(R Z4023 u72 72)⟩,⟨⟨(R Z1116 u24 24),(R (R Z5616 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6946,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R Z3022 u63 63),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4691 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1180 88),(R Z5690 u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2172,Z7024,Z2172,Z2172⟩,(R u64 Z3070 64)⟩,⟨⟨Z250,(R (R (R Z4893 u63 63) u72 72) u127 127),Z250,Z250⟩,⟨Z1413,(R (R Z5842 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2365 109),(R Z7523 u40 40),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3460⟩,⟨⟨Z512,(R (R Z5221 u63 63) u127 127),Z512,Z512⟩,⟨(R u93 Z1582 93),Z6276,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2602 113),Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5501,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1862 108),Z6725,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2840,Z4175⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4757 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),(R (R Z5729 u103 103) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2223 108),(R Z7150 u40 40),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R Z3208 u128 128)⟩,⟨⟨Z307,Z5098,Z307,Z307⟩,⟨(R u29 Z1469 29),(R (R Z5871 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2492 49),(R Z7689 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3528⟩,⟨⟨Z564,(R (R Z5267 u63 63) u127 127),Z564,Z564⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6444,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2653 u20 20),Z3773⟩,⟨⟨(R u84 Z967 84),(R Z5539 u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1951,Z6837,Z1951,Z1951⟩,(R u49 Z2895 49),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4815 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1349,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1349,Z1349⟩,⟨(R u45 Z2303 45),(R Z7257 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3328⟩,⟨⟨Z354,Z5142,Z354,Z354⟩,⟨(R u93 Z1492 93),Z6016,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R Z7770 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5310 u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1765,(R Z6570 u40 40),Z1765,Z1765⟩,Z2743,Z3857⟩,⟨⟨(R u84 Z1031 84),(R (R Z5583 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1976,Z6903,Z1976,Z1976⟩,Z2990,Z4531⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4851 u72 72) u103 103),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1383,(R (R Z5813 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u45 Z2332 45),Z7351,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3395⟩,⟨⟨Z459,(R Z5175 u124 124),Z459,Z459⟩,⟨(R u93 Z1527 93),Z6160,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z7846,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3671⟩,⟨⟨(R u80 Z755 80),(R Z5461 u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6660,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z2780,(R (R (R Z4047 u63 63) u72 72) u127 127)⟩,⟨⟨(R u88 Z1124 88),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z2082 u72 72),Z6982,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z3045,(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4718 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5697 u63 63) u127 127),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u108 Z2178 108),(R Z7060 u40 40),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z267,(R (R Z4901 u72 72) u124 124),Z267,Z267⟩,⟨Z1420,(R Z5850 u124 124),Z1420,Z1420⟩,⟨(R u45 Z2395 45),(R Z7542 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3465⟩,⟨⟨(R u12 Z519 12),(R (R Z5234 u63 63) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1604 u127 127),(R Z6369 u40 40),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2612 113),Z3733⟩,⟨⟨Z883,(R (R Z5505 u63 63) u127 127),Z883,Z883⟩,⟨(R u45 Z1873 45),(R Z6756 u40 40),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u64 Z2851 64),(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),Z5736,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,Z7170,Z2235,Z2235⟩,(R u64 Z3277 64)⟩,⟨⟨Z316,(R Z5112 u124 124),Z316,Z316⟩,⟨(R u29 Z1473 29),Z5956,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),(R Z7708 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3536⟩,⟨⟨(R u12 Z579 12),(R (R Z5284 u63 63) u127 127),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1726,Z6512,Z1726,Z1726⟩,(R u84 Z2667 84),Z3799⟩,⟨⟨Z988,Z5554,Z988,Z988⟩,⟨Z1960,Z6850,Z1960,Z1960⟩,(R u113 Z2933 113),Z4403⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4823 u72 72) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1354,(R (R Z5785 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R Z7270 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z5147 u63 63) u127 127),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1499 93),Z6059,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),Z7789,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R Z694 u16 16),(R (R Z5430 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1801,Z6588,Z1801,Z1801⟩,Z2754,Z3868⟩,⟨⟨(R u84 Z1035 84),(R Z5595 u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1999 u40 40),(R Z6909 u40 40),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z2995 u124 124),(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4857 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1394,(R Z5819 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2336 45),(R Z7371 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3410⟩,⟨⟨(R u12 Z472 12),(R (R Z5182 u63 63) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1533 93),(R Z6204 u40 40),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2557 113),Z3677⟩,⟨⟨Z776,Z5474,Z776,Z776⟩,⟨Z1848,Z6681,Z1848,Z1848⟩,Z2784,Z4132⟩,⟨⟨(R u88 Z1135 88),(R (R Z5642 u63 63) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z2122 109),Z6987,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3049 u124 124),(R Z4635 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23444 ok23444)
