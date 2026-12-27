import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s26288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 57349) (lf 57349)) (node (lf 119307280490633) (lf 7379517363785671557136) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 14496784472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 1153040261929697302) (lf 15101272279) (lf 15101272279))) (node (node (lf 1122313) (lf 3260771) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 963864888726618140) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12685058205) (lf 118756383326216) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 17181573200) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 117657945268248) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964965) (lf 123156577288232) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 118756651761676) (lf 1646665) (lf 1646665)) (node (lf 202317522370664) (lf 882802295128490022) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 46732801155093) (lf 819754099167117364) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 698139315229851656) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 114359142055956) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248919741) (lf 8707800059272789360708) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 156134677913612) (lf 756691609017712664) (lf 156134677913612) (lf 156134677913612)) (node (lf 101717107974313) (lf 1044926383417786406) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843421) (lf 107763280150566) (lf 1843421) (lf 1843421))) (node (node (lf 92919001325703) (lf 3195253) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174565) (lf 963882480912924700) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292319) (lf 7969741112153366380552) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 7231871364596804927524) (lf 7986798631) (lf 7986798631))) (node (node (lf 87420906365067) (lf 918820090991370268) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812916909) (lf 7084369475098456277038) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259970569) (lf 1153011673955860492) (lf 57729259970569) (lf 57729259970569)) (node (lf 1675403390463148084) (lf 7969930279830390702118) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 810733705035423876) (lf 117660629622848) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 64325255864357) (lf 96767426265100) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681671) (lf 7231871355800711905300) (lf 16040681671) (lf 16040681671)) (node (lf 3227907) (lf 9002983999846767853648) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 6641611576436974796824) (lf 303139) (lf 303139)) (node (lf 12953526425) (lf 1044953871208480856) (lf 12953526425) (lf 12953526425)) (node (lf 827427) (lf 15973351534) (lf 827427) (lf 827427))) (node (node (lf 7379454317793767399558) (lf 15033720899) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824393) (lf 98966650388532) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620231151800) (lf 1153022668803866632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257865) (lf 7305739405685070168100) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 10940039252) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594852366) (lf 900818887158333492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311039013061) (lf 90169483231246) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577880247) (lf 140749837828152) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145171) (lf 123158993141827) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025301) (lf 1044920335231418382) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432081) (lf 101165136543766) (lf 14027432081) (lf 14027432081)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 95119098552453) (lf 900803493995544600) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564827) (lf 8559955857719852957704) (lf 1564827) (lf 1564827)) (node (lf 1990819) (lf 127556503011396) (lf 1990819) (lf 1990819))) (node (node (lf 42334217674757) (lf 734172511369134104) (lf 42334217674757) (lf 42334217674757)) (node (lf 8560118005452542083208) (lf 15033679956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 918844288368394372) (lf 9002983960264349253640) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726093) (lf 8560181053094384680996) (lf 15906726093) (lf 15906726093))) (node (node (lf 792713258540826760) (lf 92369916166184) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524526761) (lf 963880284305555520) (lf 97318524526761) (lf 97318524526761)) (node (lf 1679437) (lf 7969732108252646506510) (lf 1679437) (lf 1679437)) (node (lf 17248985273) (lf 8560172056890246201400) (lf 17248985273) (lf 17248985273))) (node (node (lf 48929945346057) (lf 963853892804870160) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424633159703) (lf 10403102742) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308436063486509076) (lf 9076536757075279380502) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3424537)))) (node (node (node (node (lf 548871) (lf 3424553) (lf 548871) (lf 548871)) (node (lf 972878684850667668) (lf 900799095949033488) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772813353) (lf 16375832692) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 107763145932836) (lf 14564384921) (lf 14564384921))) (node (node (lf 40133852209159) (lf 3260777) (lf 40133852209159) (lf 40133852209159)) (node (lf 96218610196615) (lf 810733700471226396) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548445) (lf 17180983304) (lf 1548445) (lf 1548445)) (node (lf 16443547813) (lf 17181638744) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 86871888125980) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068316684945203691532) (lf 810742496564248620) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 134149814779916) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317388120144) (lf 1107982276497424422) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 86321931657363) (lf 117659824316468) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 747682759421771784) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 134150351650836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140753864720572) (lf 1153040265016705092) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (node (lf 846763051944411276) (lf 117658348617752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526455) (lf 1044936279022436408) (lf 12953526455) (lf 12953526455)) (node (lf 1810589) (lf 127554489745446) (lf 1810589) (lf 1810589))) (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999399) (lf 123159664885788) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047702584) (lf 828759097586679816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 8707610890496253411364) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 123155771580444) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488486564) (lf 1008916279371300910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745161) (lf 1071953477733564428) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007283) (lf 1153040263003439142) (lf 2007283) (lf 2007283))) (node (node (lf 10256632912558071889926) (lf 123158390112320) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93089501971846011145191444) (lf 972862741059141644) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114362766901390) (lf 1071953478270435348) (lf 114362766901390) (lf 114362766901390)) (node (lf 3318163) (lf 9003074076237361938520) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 963865987969826840) (lf 1351843) (lf 1351843)) (node (lf 499763) (lf 1071984265065775208) (lf 499763) (lf 499763)) (node (lf 1892581) (lf 107764488110136) (lf 1892581) (lf 1892581))) (node (node (lf 2885787659) (lf 86871082819600) (lf 2885787659) (lf 2885787659)) (node (lf 101716705222821) (lf 100066162016310) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 8560172030501967134728) (lf 565315) (lf 565315)) (node (lf 15638012073) (lf 8781478931584518651940) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361882121) (lf 15033679907) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015240155303) (lf 1008918478797242420) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668971721) (lf 107761669537806) (lf 128107668971721) (lf 128107668971721)) (node (lf 1112522164304265398) (lf 1062957276011003972) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145159) (lf 15033073731) (lf 118209782145159) (lf 118209782145159)) (node (lf 6936804533563976614036) (lf 10403086356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556881) (lf 118757322850326) (lf 123709085556881) (lf 123709085556881)) (lf 3326223))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 963882480644489240) (lf 125906229502117) (lf 125906229502117)) (node (lf 855787295240175770) (lf 7231799291609604079624) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7852597349) (lf 17181474884) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720907) (lf 756688304778575896) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485291) (lf 1008901985317273640) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 6051171644292049518604) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 9076689887159191650340) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 1543675923) (lf 1543675923)) (node (lf 97318524493969) (lf 1008918479602548800) (lf 97318524493969) (lf 97318524493969)) (node (lf 59928551661581) (lf 882802293517877262) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248887001) (lf 8560226100085774745656) (lf 17248887001) (lf 17248887001))) (node (node (lf 48932092846101) (lf 1008892088101863440) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957927) (lf 1044920335768289302) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 882802294054748182) (lf 118211661586583) (lf 118211661586583)) (lf 3440925)))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 1138821) (lf 1138821)) (node (lf 1286299) (lf 123154966675472) (lf 1286299) (lf 1286299)) (node (lf 31339772715033) (lf 828752501791981604) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 127554355527716) (lf 1810643) (lf 1810643))) (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059360903) (lf 1008906382558543900) (lf 100617059360903) (lf 100617059360903)) (node (lf 532543) (lf 7231862342004387381256) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 17181802604) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068532865973856010252) (lf 7379562415175108132908) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745223) (lf 7231862344203410636812) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443662547) (lf 8560118003799113007142) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 864791194952532022) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 972862740790706184) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 792723704303091732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105569) (lf 8560226107782356140102) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 1409359877) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 7527028270378879615000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703145) (lf 972885282054144068) (lf 106115288703145) (lf 106115288703145)) (node (lf 141302345441489) (lf 17181229094) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112224777) (lf 900814494077878316) (lf 57727112224777) (lf 57727112224777)) (node (lf 175926223028280) (lf 1044931879700856840) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911015) (lf 891809494249029668) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 92369916772392) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 7379517383576880857140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 7674728317161321299980) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007221) (lf 882806693846089784) (lf 2007221) (lf 2007221))) (node (node (lf 87421443301511) (lf 109956800512067) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025198314593222676) (lf 1107970729880502284) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 7674737328758622568468) (lf 1712209) (lf 1712209)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3211591) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 810731501447970840) (lf 1351717) (lf 1351717)) (node (lf 417835) (lf 76974940848136) (lf 417835) (lf 417835)) (node (lf 1876131) (lf 127555697705016) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 900809545336029200) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 123158188507200) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 8560181037701221892104) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 7305793448880598712356) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724190736521) (lf 774711505823563816) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458762415) (lf 1008911881861595190) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443769540) (lf 127552879132686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17249001705) (lf 140751448440912) (lf 17249001705) (lf 17249001705))) (node (node (lf 7896026202252887867526) (lf 15034138819) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 828747553519894548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 6789140491931134230550) (lf 16309182611) (lf 16309182611)) (lf 3490065))) (node (node (node (lf 11208302727) (lf 3211609) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 123159664853016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094074925) (lf 1153003977105915912) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 129755660517446) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 810737553325326360) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745468587) (lf 963870387090145320) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 8781316788803793485836) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909415) (lf 1153040262869221412) (lf 909415) (lf 909415))) (node (node (lf 14161191059) (lf 918828892922937388) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 1008918480139419720) (lf 106114751766673) (lf 106114751766673)) (node (lf 1495254455284244492) (lf 6051207677487115059220) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 1153056760913526968) (lf 1153051259327840312) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10330573028832560971784) (lf 123155906691088) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669463) (lf 140747891458070) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 7674674279463350894614) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 1286173) (lf 7379400274593406222360) (lf 1286173) (lf 1286173)) (node (lf 35737953443865) (lf 1071946881670430756) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 135250937036836) (lf 1728667) (lf 1728667))) (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 1008911880116764700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575607) (lf 1153011673687425032) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 17181868148) (lf 7986864231) (lf 7986864231))) (node (node (lf 1215980696489771014) (lf 900809546141335580) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 130303739125901) (lf 1008918478260371500) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 8707601870102859120652) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108019665060905138) (lf 1153022670817132582) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 702645114753925252) (lf 123157516673078) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339638579221) (lf 1107970729612066824) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027415695) (lf 8560027921910960783380) (lf 14027415695) (lf 14027415695)) (node (lf 3162371) (lf 1153040265150922822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 2483134469) (lf 2483134469)) (node (lf 104464276209814) (lf 7379472332187444281368) (lf 104464276209814) (lf 104464276209814)) (node (lf 12416622761) (lf 972886381565771846) (lf 12416622761) (lf 12416622761)) (node (lf 140752589652176) (lf 13960085584) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 918829992099020846) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728433) (lf 7674674271766769500168) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076870068535266164902) (lf 1098975077108449316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480967) (lf 105564056305728) (lf 10671480967) (lf 10671480967)) (node (lf 61026049777679) (lf 864790090139303988) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 81373390077966) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986896951) (lf 1044936280431722552) (lf 7986896951) (lf 7986896951))) (node (node (lf 118207768879239) (lf 123158725681224) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322573461) (lf 96767426281486) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 1153055654958497812) (lf 5436416017) (lf 5436416017)) (lf 3260681))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 963870386016403480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548459) (lf 6789068426640514777096) (lf 1548459) (lf 1548459)) (node (lf 1892515) (lf 17181376568) (lf 1892515) (lf 1892515))) (node (node (lf 42334217674763) (lf 79170474893328) (lf 42334217674763) (lf 42334217674763)) (node (lf 128105521160329) (lf 123158725378120) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681079912863791333380) (lf 8560226073697495678984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742797) (lf 9002893903664964468772) (lf 7315742797) (lf 7315742797))) (node (node (lf 97316510998665) (lf 864783498371137576) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781442908838841073806) (lf 123157516812342) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443753096) (lf 6125057700878335901710) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798329) (lf 140753327489132) (lf 16577798329) (lf 16577798329))) (node (node (lf 13745439023113) (lf 6641512492847125954576) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508519) (lf 1071941933398343700) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610133) (lf 8560027923010472411158) (lf 64327403610133) (lf 64327403610133)) (lf 3162391))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 123155906789404) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 101164197019656) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 17181491270) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 900803493190197272) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772016811) (lf 7527172394363048755240) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 91268860657676) (lf 15503909063) (lf 15503909063)) (node (lf 131407344877742) (lf 9003074047650059616292) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 864786796906020910) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 123159665279052) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510062301381) (lf 11812372500) (lf 121510062301381) (lf 121510062301381)) (node (lf 1153055660596461752) (lf 8560181070686570725444) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 101715094462601) (lf 1008901983706660880) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 12349300792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 7969930271034297679894) (lf 48933972287513) (lf 48933972287513)) (lf 3326245))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 90117) (lf 90117)) (node (lf 119309428007049) (lf 1008906381753237520) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653868811560468630) (lf 15570526312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 91270471270436) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13745036271623) (lf 3342691) (lf 13745036271623) (lf 13745036271623)) (node (lf 88859811084653856798556166) (lf 1008900885000323100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548469) (lf 127552476479496) (lf 1548469) (lf 1548469)) (node (lf 15906676933) (lf 127557845188696) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 123155503407128) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538124849165) (lf 123159664984104) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453701) (lf 127552744914956) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657385143260479568) (lf 972874287676063782) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801187861) (lf 864790095440904244) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 698140414741495816) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 118757188632596) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443613373) (lf 1153035866970128452) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 1279055281468375052) (lf 810734804546256920) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12416639157) (lf 108863463579718) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 108862791794726) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3277173) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 1008918477186629660) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819226783) (lf 8560036922513145774088) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 7305658340891777351716) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387275) (lf 89620667334684) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304007577741) (lf 963870387492798510) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333810761) (lf 6789149493632830849036) (lf 57730333810761) (lf 57730333810761)) (node (lf 13724904574675183108148) (lf 1153035864956862502) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 123158187737123) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 828747552983023628) (lf 64325255864341) (lf 64325255864341)) (node (lf 13624729743) (lf 7969741118750436147220) (lf 13624729743) (lf 13624729743)) (node (lf 3260675) (lf 1153040265822011472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 7379481339386699038744) (lf 319523) (lf 319523)) (node (lf 12416524441) (lf 1071975468972752984) (lf 12416524441) (lf 12416524441)) (node (lf 942183) (lf 16376004724) (lf 942183) (lf 942183))) (node (node (lf 7379454317793767399556) (lf 684626310546522128) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289447) (lf 117659825061940) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231151792) (lf 7305793433487435923464) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257833) (lf 7969822192339821985828) (lf 15638257833) (lf 15638257833))) (node (node (lf 9346855575561) (lf 14362591267) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328850567594819598) (lf 1008916279773954100) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912455598217) (lf 91268994875406) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781975) (lf 891820490170613828) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488007) (lf 14361985059) (lf 100615985488007) (lf 100615985488007)) (node (lf 103915996881045) (lf 1071941932995690510) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 107762206408726) (lf 15101206729) (lf 15101206729)) (lf 3162383))) (node (node (node (lf 2617368583) (lf 3440973) (lf 2617368583) (lf 2617368583)) (node (lf 99517145063557) (lf 963880281621200920) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466539) (lf 9002677715489687502856) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 130855037943876) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 702645109250031640) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118009301034123400) (lf 15034138782) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412634141899923931268) (lf 1153040260990173192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726061) (lf 8707755005684329529380) (lf 15906726061) (lf 15906726061))) (node (node (lf 936828446616682632) (lf 123156577935400) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106114751783085) (lf 1008916280579260480) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 8560027918612425900046) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443580633) (lf 1153029269094957112) (lf 16443580633) (lf 16443580633))) (node (node (lf 48932092846103) (lf 1008889889078575120) (lf 48932092846103) (lf 48932092846103)) (node (lf 93694038668630720082395158) (lf 738675561106538518) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 1153011674626949142) (lf 119311441748167) (lf 119311441748167)) (lf 3490073)))) (node (node (node (node (lf 155659) (lf 3457321) (lf 155659) (lf 155659)) (node (lf 7969822186296669536392) (lf 963880281084330000) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 16510050422) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272265) (lf 108862657576996) (lf 15101272265) (lf 15101272265))) (node (node (lf 13745036271621) (lf 3342697) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005338443943) (lf 963869286773194780) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564735) (lf 6125057697579801018376) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 130857453863016) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 756694358065217564) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068532865973856059428) (lf 1008905284120641580) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852103) (lf 17181016076) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990771) (lf 140749300875302) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190675) (lf 123157383241780) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 828747552714588168) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 135249863294996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140753327849660) (lf 1153051260133146692) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 123155906756632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107875993) (lf 1071957876786708536) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709890961617) (lf 129753513033766) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 92919001325701) (lf 3277175) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241161) (lf 92369580621864) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702584) (lf 882802293115224072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 9002758795676143108132) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 123156242333724) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 1008918478394589230) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135164195684672269221896) (lf 140749300662284) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443662517) (lf 1153049059096592422) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421443301523) (lf 918844280247222339) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593337380) (lf 1044920335097200652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130855844003982) (lf 140749300727828) (lf 130855844003982) (lf 130855844003982)) (node (lf 3326211) (lf 1153051261475323992) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 1008901984243531800) (lf 1368227) (lf 1368227)) (node (lf 499755) (lf 1108013062084804712) (lf 499755) (lf 499755)) (node (lf 1925349) (lf 108863999754296) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 756694357259911184) (lf 9597722763) (lf 9597722763)) (node (lf 97318121808009) (lf 123157517418550) (lf 97318121808009) (lf 97318121808009)) (node (lf 581699) (lf 1153029265873731592) (lf 581699) (lf 581699)) (node (lf 1049465172316979368) (lf 9002839860469435924516) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1225023080250851340) (lf 15033720990) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 97318524477583) (lf 123157382594612) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311039013001) (lf 108861181181966) (lf 119311039013001) (lf 119311039013001)) (node (lf 17249001717) (lf 140750643134532) (lf 17249001717) (lf 17249001717))) (node (node (lf 6715326495144419672198) (lf 15033983060) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 738675560972320788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229187940496) (lf 130851950936086) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3408145))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (node (lf 125905692565637) (lf 1008918476918194200) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575925) (lf 7305586267904576503816) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 114362497499206) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 774708756306296856) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020251147) (lf 963869287578501160) (lf 3020251147) (lf 3020251147)) (node (lf 1468229558448218178) (lf 81373255860236) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1067481769849749676) (lf 1153030367264423972) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3422724115) (lf 810742501865848876) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783057) (lf 123158187900992) (lf 106114751783057) (lf 106114751783057)) (node (lf 1495254455284244548) (lf 140749300678670) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 17248886969) (lf 1153035866164822072) (lf 17248886969) (lf 17248886969))) (node (node (lf 48932092846089) (lf 900806796556959760) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107957911) (lf 1071941933532561430) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 1107982275423682582) (lf 135804116066455) (lf 135804116066455)) (lf 3473693)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 1302683) (lf 123159664787472) (lf 1302683) (lf 1302683)) (node (lf 35737953542185) (lf 882795697320525860) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 129753378816036) (lf 1810635) (lf 1810635))) (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875364007) (lf 7379562406379015110684) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309039) (lf 7969732104954111623176) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 134156391448686) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582788) (lf 810733699330375708) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318390292645) (lf 1008911881190506540) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964745) (lf 7305649320498383061004) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662515) (lf 8707691956389057855526) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 117659959320630) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 1044920334828765192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 6789140490831622602772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105537) (lf 1153035867104346182) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 2483101701) (lf 2483101701)) (node (lf 105014031999119) (lf 1008898685708599320) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288703129) (lf 1044942876092203076) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214430691536) (lf 12349472824) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 94568603877420) (lf 57728185999369) (lf 57728185999369)) (node (lf 175926223011896) (lf 140749300629512) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577781959) (lf 972874287541846052) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480971) (lf 94568940027948) (lf 10671480971) (lf 10671480971)) (node (lf 1433647) (lf 7527091336166825705524) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 8707745985290935238668) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547829) (lf 891813893100847160) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985504407) (lf 117661166534723) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740197) (lf 698139315632504846) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 8560181044298291658772) (lf 5436448841) (lf 5436448841)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 1008905282778464280) (lf 29140078370853) (lf 29140078370853)) (node (lf 1414164371881738282) (lf 7969624018563054534664) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925351) (lf 129754720993336) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 900827137522073616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716705222793) (lf 918844285750181960) (lf 101716705222793) (lf 101716705222793)) (node (lf 1728707) (lf 9002902895471056437256) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 7969876235535350530084) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015053) (lf 783718705078321192) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221903) (lf 7527172402059630149686) (lf 131403519221903) (lf 131403519221903)) (node (lf 7969930299079227113608) (lf 129751902421006) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17249001689) (lf 1062968271127281752) (lf 17249001689) (lf 17249001689))) (node (node (lf 7896026205551489900678) (lf 5756068777307456864272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 882790749048438804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771729391762) (lf 7231862349700968775702) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3277145) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 774706007795662876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074909) (lf 90169080578056) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 130855172161606) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 819744752580083736) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234443) (lf 1008906383363850280) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 1153002877862707212) (lf 14430052551) (lf 14430052551)) (node (lf 909359) (lf 8781695104366632828964) (lf 909359) (lf 909359))) (node (node (lf 12013723795) (lf 123156846370860) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 123158724771912) (lf 106114751733905) (lf 106114751733905)) (node (lf 1495254455082844172) (lf 7674521155976508391444) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1153056760913395896) (lf 1153052358839484472) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 84122774184073) (lf 7527028265980833103888) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 11007123492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270018969750) (lf 7674728322658879438870) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 1279055281468375052) (lf 7526974227183351070744) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11511025036863824265240) (lf 828753601303609382) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1663131) (lf 17181212708) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 900805693018800156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575599) (lf 792724803009429512) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 17181884534) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448974183116652550) (lf 900805692213452828) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318390243469) (lf 123156845723692) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 8781388846397831544844) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007157) (lf 7674728331454972461094) (lf 2007157) (lf 2007157))) (node (node (lf 810733705035423890) (lf 123158390030390) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 29140480991253) (lf 140747891343368) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730823) (lf 8707601874500905631764) (lf 16040730823) (lf 16040730823)) (node (lf 3187075) (lf 1153055658313941062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 104464276209806) (lf 7527046284777389129752) (lf 104464276209806) (lf 104464276209806)) (node (lf 12416622745) (lf 1044943975603830854) (lf 12416622745) (lf 12416622745)) (node (lf 140752589619408) (lf 14496956504) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 95668115505198) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695665) (lf 7969822176946659196936) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 1107982276363206692) (lf 1908841) (lf 1908841))) (node (node (lf 11745222791) (lf 109961766568003) (lf 11745222791) (lf 11745222791)) (node (lf 11142112669538808283150) (lf 963875885453672500) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906183) (lf 6051198666989325418510) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798647) (lf 1071957878195994680) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782161559) (lf 112155823800387) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 828747553117241358) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513254010118275088) (lf 90170020102166) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3293449))) (node (node (node (lf 1543577607) (lf 3424585) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 1008906382290108440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548443) (lf 7231790284410349322248) (lf 1548443) (lf 1548443)) (node (lf 1990891) (lf 108864805060676) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 123156242235408) (lf 24740957921293) (lf 24740957921293)) (node (lf 6789194545579406164104) (lf 112160789921868) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115941660810297348) (lf 1153035862943596552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693645) (lf 9076680879959936892964) (lf 7315693645) (lf 7315693645))) (node (node (lf 114908697043081) (lf 900812295390167080) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959783715651726) (lf 123159665098806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679563) (lf 6789140487533087719438) (lf 1679563) (lf 1679563)) (node (lf 16577667257) (lf 140753864360052) (lf 16577667257) (lf 16577667257))) (node (node (lf 31337759301653) (lf 7379382255796850196496) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424767508503) (lf 1098963531162615828) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 8707601875600417259542) (lf 64327135043605) (lf 64327135043605)) (lf 3277079))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 30239724216359) (lf 7379454319987958022172) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559197) (lf 107761266884616) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 118761215164496) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293082253) (lf 918823944382414872) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 900812290088566824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 11812306956) (lf 14430036103) (lf 14430036103)) (node (lf 7449976937) (lf 9076861023945032040484) (lf 7449976937) (lf 7449976937))) (node (node (lf 15944596496403) (lf 918829992434565166) (lf 15944596496403) (lf 15944596496403)) (node (lf 864788446912544912) (lf 15034138708) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323589) (lf 101165002326036) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248985325) (lf 1153030369411907652) (lf 17248985325) (lf 17248985325))) (node (node (lf 119307280507017) (lf 7379508356586416799760) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 13154607172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 189121973354568) (lf 8560226081394077073430) (lf 189121973354568) (lf 189121973354568)) (lf 3162407))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (node (lf 828746454143238280) (lf 963875883037753360) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 15838961772) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 11812503588) (lf 14564384969) (lf 14564384969))) (node (node (lf 22541129293831) (lf 3178857) (lf 22541129293831) (lf 22541129293831)) (node (lf 88859811120682653817520134) (lf 1008901984511967260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12684992669) (lf 130851011411976) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 134154915053656) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 123158389784600) (lf 112711552835717) (lf 112711552835717)) (node (lf 59927477723173) (lf 1008901985585709100) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166964805) (lf 129751768203276) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317522370640) (lf 1044931881714122790) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 46732801122309) (lf 900818892459933748) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 10402988040) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 127553281785876) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753864851676) (lf 8560262135479863541828) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1597579) (lf 3473719) (lf 1597579) (lf 1597579)) (node (lf 103914386137229) (lf 900806797093830680) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719529) (lf 882806692436803640) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810637) (lf 114360350015526) (lf 1810637) (lf 1810637))) (node (node (lf 110512261111943) (lf 3309941) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 117658213842972) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144030826654) (lf 9002758780282980319240) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040927463) (lf 7969741127546529169444) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956875) (lf 85767544659996) (lf 9731956875) (lf 9731956875)) (node (lf 130303739076749) (lf 1008906383766503470) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 1153012773467504652) (lf 48933703852041) (lf 48933703852041)) (node (lf 13724904574675183108148) (lf 8560262118987189125158) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 30238247673875) (lf 123158188548160) (lf 30238247673875) (lf 30238247673875)) (node (lf 64325524299813) (lf 882790748511567884) (lf 64325524299813) (lf 64325524299813)) (node (lf 16040648847) (lf 9002758786880050085908) (lf 16040648847) (lf 16040648847)) (node (lf 3285391) (lf 1153051260938453072) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 7527055291976643887128) (lf 352291) (lf 352291)) (node (lf 7084382990303170461848) (lf 1098997066737025112) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 942187) (lf 16510222454) (lf 942187) (lf 942187))) (node (node (lf 1138699) (lf 684626312694005776) (lf 1138699) (lf 1138699)) (node (lf 128105521160359) (lf 123157383200820) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231119024) (lf 7674728314962298044424) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241481) (lf 8560118002699601379364) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898509) (lf 14362632350) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510375) (lf 918833285667848244) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502109321) (lf 11812323342) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781943) (lf 936856486444400708) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532423) (lf 14361985091) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702859460757) (lf 1098963530759962638) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027399313) (lf 108861718052886) (lf 14027399313) (lf 14027399313)) (lf 3211535))) (node (node (node (lf 4764852231) (lf 3457357) (lf 4764852231) (lf 4764852231)) (node (lf 125906229469349) (lf 1008916277894905880) (lf 125906229469349) (lf 125906229469349)) (node (lf 1466523) (lf 1153002877594271752) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 134153572876356) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 86871619690520) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8560118009301034107016) (lf 7379472340983537303592) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026930679425286276) (lf 1153049057083326472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676941) (lf 8781541981979301953572) (lf 15906676941) (lf 15906676941))) (node (node (lf 936845489248239752) (lf 123156577148968) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524526737) (lf 918839882737614912) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535388872717) (lf 8707601871202370748430) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443580601) (lf 1153030368606601272) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759285257) (lf 7379400270195359711248) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 882790749182656534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 792724803948953622) (lf 119311441649815) (lf 119311441649815)) (lf 3375389)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 1008916277358034960) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953558569) (lf 2097307) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272217) (lf 114360215797796) (lf 15101272217) (lf 15101272217))) (node (node (lf 40133852209157) (lf 3359083) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875314855) (lf 1008905283046899740) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592311) (lf 792723703497785352) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041038983332) (lf 17181769832) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046280383705464964) (lf 774708756574732316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532857727317475340) (lf 7379517379178834346028) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874311) (lf 6125057699778824273932) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986913395) (lf 7231952430489609371686) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 123157382455348) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 882790748243132424) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 17181081620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 134156258083004) (lf 1153055658179723332) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 990895282651873428) (lf 6715371531134182948888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12416639145) (lf 891820488761327684) (lf 12416639145) (lf 12416639145)) (node (lf 141302345474265) (lf 130853024677926) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110511187370117) (lf 3309943) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833158153) (lf 117659019755560) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 891809492369981448) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 1153012775078117412) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671497359) (lf 123155771842588) (lf 10671497359) (lf 10671497359)) (node (lf 8707709976289488486540) (lf 123156979941422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614661) (lf 7674674273965792755724) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443662517) (lf 1153055656166457382) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834835) (lf 918844288233209928) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 1071941932861472780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855843971214) (lf 7674674278363839266836) (lf 130855843971214) (lf 130855843971214)) (node (lf 3350935) (lf 1153055659521900632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 7379508360984463310872) (lf 1400995) (lf 1400995)) (node (lf 516147) (lf 1108016360619688046) (lf 516147) (lf 516147)) (node (lf 1990885) (lf 114361557975096) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 810737552788455440) (lf 11476770955) (lf 11476770955)) (node (lf 128104984289445) (lf 105563720155200) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 7674737322161552801800) (lf 1614019) (lf 1614019)) (node (lf 1630363545496281130) (lf 9076626836764408348708) (lf 1630363545496281130) (lf 1630363545496281130))) (node (node (lf 1225023080250851336) (lf 15033679939) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 131403519221927) (lf 123159665082420) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 114358739402766) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577896681) (lf 1044943977013116998) (lf 16577896681) (lf 16577896681))) (node (node (lf 7895918115861830975622) (lf 15034138787) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 747682760227078164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 6125057705276382412822) (lf 16309215443) (lf 16309215443)) (lf 3440913))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436549) (lf 117657945407512) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575917) (lf 7674521149379438624776) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 118760544075846) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787531) (lf 774702703288090648) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154468875) (lf 1008905283852206120) (lf 3154468875) (lf 3154468875)) (node (lf 1468213065706651654) (lf 6051198665889813790732) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1957999) (lf 8560262117887677497380) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 819749701120606252) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 123159665180736) (lf 106114751766697) (lf 106114751766697)) (node (lf 1495239061920055308) (lf 7674674275065304383502) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17248755897) (lf 8781623057767711047736) (lf 17248755897) (lf 17248755897))) (node (node (lf 10330428896601853558792) (lf 86871082958864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107859607) (lf 1098963531296833558) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068102) (lf 140749300744214) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1335429) (lf 1335429)) (node (lf 1269907) (lf 711654513232281624) (lf 1269907) (lf 1269907)) (node (lf 35737953542169) (lf 972867689868099620) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 130852890460196) (lf 1810587) (lf 1810587))) (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 864776895999770652) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 516151) (lf 8560027915313891016712) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 135255903092846) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 130304007577771) (lf 900814489111822380) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259986953) (lf 7969732107153134878732) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880275) (lf 8781478932684030279718) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 117660831891510) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 1071941932593037320) (lf 1482805) (lf 1482805)) (node (lf 14027415751) (lf 7231862348601457147924) (lf 14027415751) (lf 14027415751)) (node (lf 17248821441) (lf 8560262136579375169606) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 6420241640352802766872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953526453) (lf 1071964473856475204) (lf 12953526453) (lf 12953526453)) (node (lf 123709823844560) (lf 13154779204) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920724715757726105608) (lf 123156846329900) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 141300197744817) (lf 7231952413996934955016) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781927) (lf 1044931881579905060) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 95668451655726) (lf 11745222795) (lf 11745222795)) (node (lf 25841409253391) (lf 1008906384169156660) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013063) (lf 7969930265536739541004) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547829) (lf 936849889374634040) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171548823) (lf 123158725419080) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740181) (lf 10403037198) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535388905489) (lf 8560226080294565445652) (lf 44535388905489) (lf 44535388905489)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3260743) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338053) (lf 7379517368183718068248) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564861) (lf 81372987424776) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 130854232637496) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 918813493921603600) (lf 1155085) (lf 1155085)) (node (lf 128105521225897) (lf 109961766666312) (lf 128105521225897) (lf 128105521225897)) (node (lf 46734412161093) (lf 1153030365385375752) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 8560172045895129923620) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015049) (lf 810740302842593320) (lf 97316511015049) (lf 97316511015049)) (node (lf 7010555477762724118670) (lf 1008916279908171830) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 130851414065166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17249001657) (lf 1098997068146311256) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026205551422750854) (lf 6198790635077291409424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 972862741596012564) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 7305649325995941199894) (lf 64327403610181) (lf 64327403610181)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3293529) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 900806797362266140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094009373) (lf 91268592222216) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 134153707094086) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 864780748853870616) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772000427) (lf 7379562412976084877352) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 6051207673089068548108) (lf 15503794375) (lf 15503794375)) (node (lf 16040943791) (lf 9076843009546522525732) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 123156845584428) (lf 14161207443) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 123159665246280) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130305886871749) (lf 90169885884436) (lf 130305886871749) (lf 130305886871749)) (node (lf 1108019664322756792) (lf 7674737355146901635140) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 101715094462613) (lf 1008898685171728400) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 11141341222) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 8560172038198548529174) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 156132597465100) (lf 963856092365029400) (lf 156132597465100) (lf 156132597465100)) (node (lf 11511056563710617518104) (lf 882796796832153638) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 120960373571738) (lf 11812519974) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 79791760605869319544422404) (lf 3539313) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 963880281889636380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 6789149491433807593480) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 792724804888477732) (lf 7449927719) (lf 7449927719))) (node (node (lf 1215997189231337478) (lf 900827138327379996) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 130304007577765) (lf 123159665016876) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 9002749775282748817420) (lf 57730333745221) (lf 57730333745221)) (node (lf 1675403390463279188) (lf 1153029267886997542) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 810731505810817156) (lf 918839888039215168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412517) (lf 10403020812) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027382927) (lf 9076536755975767752724) (lf 14027382927) (lf 14027382927)) (node (lf 3195139) (lf 8560262142076933308496) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 2483200005) (lf 2483200005)) (node (lf 855771350710796430) (lf 774702704428941336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288604825) (lf 1071965573368102982) (lf 106115288604825) (lf 106115288604825)) (node (lf 843877) (lf 15570698344) (lf 843877) (lf 843877))) (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 123156980547630) (lf 128104447402149) (lf 128104447402149)) (node (lf 869299194305118384) (lf 8560117987306438590472) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047028777) (lf 140749300858916) (lf 7047028777) (lf 7047028777))) (node (node (lf 11745353871) (lf 112161126072396) (lf 11745353871) (lf 11745353871)) (node (lf 11142328850567594852390) (lf 1008911881727377460) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119310502125705) (lf 82472901722126) (lf 119310502125705) (lf 119310502125705)) (node (lf 1684411689229664310) (lf 1098979475960266808) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 100615985488019) (lf 117661435002947) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 882790748645785614) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 91269531746326) (lf 14027432137) (lf 14027432137)) (lf 3326217))) (node (node (node (lf 2617319431) (lf 3539273) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 963875883574624280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564851) (lf 7305577260705321746440) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 114362363281476) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 123154966536208) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009301034123428) (lf 123158993813580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713432342661) (lf 8560262102494514708488) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315497005) (lf 1153029267752779812) (lf 7315497005) (lf 7315497005))) (node (node (lf 114910844559501) (lf 900827139132686376) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715618958) (lf 7527172407557188288576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 7231862345302922264590) (lf 13758980235) (lf 13758980235)) (node (lf 17248985321) (lf 140753998577782) (lf 17248985321) (lf 17248985321))) (node (node (lf 48929945346069) (lf 7526956208386795044880) (lf 48929945346069) (lf 48929945346069)) (node (lf 30239992635415) (lf 1107970730417373204) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257522401300) (lf 8781388851895389683734) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326231))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 56628540203047) (lf 1008898685977034780) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581245) (lf 108860778528776) (lf 1581245) (lf 1581245)) (node (lf 15638241477) (lf 127557308317776) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479126669) (lf 918817891968114712) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 1008916278968647720) (lf 1417261) (lf 1417261)) (node (lf 15503777927) (lf 101164465455116) (lf 15503777927) (lf 15503777927)) (node (lf 7449944145) (lf 1153051257985663012) (lf 7449944145) (lf 7449944145))) (node (node (lf 29139004497941) (lf 918829986596020270) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912512144) (lf 698134917183275016) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912724033677) (lf 107762072190996) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248985309) (lf 7969930296323065118788) (lf 17248985309) (lf 17248985309))) (node (node (lf 119309428007063) (lf 963869285967888400) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 13288824902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549287205720621080) (lf 1153035863883120662) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3211559))))) (node (node (node (node (node (lf 286727) (lf 3375401) (lf 286727) (lf 286727)) (node (lf 972861642219094152) (lf 1008911879311458320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558581) (lf 15973179502) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441666201) (lf 101166076067876) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 40133315338247) (lf 3211625) (lf 40133315338247) (lf 40133315338247)) (node (lf 100617059377319) (lf 7379508363183486566428) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548461) (lf 134149546344456) (lf 1548461) (lf 1548461)) (node (lf 16443547845) (lf 135254426697816) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 89620802142236) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403915789) (lf 7379508371979579588652) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 130851279847436) (lf 57729259987013) (lf 57729259987013)) (node (lf 202317522337872) (lf 1098975077242667046) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 83418980840614172431630340) (lf 98966985932852) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 738675560167014408) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629901) (lf 130851816718356) (lf 130306960629901) (lf 130306960629901)) (node (lf 140753864851644) (lf 9002983993249698086980) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (node (lf 121506572181645) (lf 86871619829784) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719513) (lf 972878684984377400) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832738461) (lf 118758396592166) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3342709) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 123155771981852) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 1153012773199069192) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 8560036937906308562980) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 117658213703708) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936768500368374268044) (lf 1008911881324724270) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 972874285931233292) (lf 57729796874249) (lf 57729796874249)) (node (lf 1675403389523623988) (lf 8707836071577133973542) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 30238247673863) (lf 123158187761728) (lf 30238247673863) (lf 30238247673863)) (node (lf 64324987297813) (lf 936833944040112140) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855844004038) (lf 828759098391986196) (lf 130855844004038) (lf 130855844004038)) (node (lf 3293443) (lf 1153055658985029712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 783709903683698712) (lf 417827) (lf 417827)) (node (lf 516157) (lf 140751985139800) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 2097328) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 702640711203520528) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402121) (lf 900819991636017206) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620096901296) (lf 7969876220142187741192) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241449) (lf 8707691955289546227748) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361898505) (lf 14362591299) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524510351) (lf 963882482523537460) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 101164599672846) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577650871) (lf 1044942877501489220) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 15033720916) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702322458773) (lf 698140415546802196) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 114359276273686) (lf 15101206673) (lf 15101206673)) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3539277) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 918817892505059352) (lf 99517413499013) (lf 99517413499013)) (node (lf 1400987) (lf 82472499068936) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 135253084520516) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 756694357796782104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 1008900885805629480) (lf 1400875) (lf 1400875)) (node (lf 1026932878448541828) (lf 1153055654153191432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 9002902910864219226148) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 123158389915688) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 963882483328843840) (lf 106114751783081) (lf 106114751783081)) (node (lf 59928820162573) (lf 1153011674090078222) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443449529) (lf 7969930289725995352120) (lf 16443449529) (lf 16443449529))) (node (node (lf 48929945329673) (lf 963856091828158480) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407855638) (lf 972862741730230294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 828759098526203926) (lf 135804116164807) (lf 135804116164807)) (lf 3391773)))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 972878684850651272) (lf 1008918476381323280) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953558553) (lf 747687708499165220) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 118758262374436) (lf 14564270233) (lf 14564270233))) (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 127004935774343) (lf 7379517370382741323804) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592303) (lf 6789140484234552836104) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 130857722298476) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 783715955829489692) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068532865973856059404) (lf 1008906383632285740) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453641) (lf 6789140486433576091660) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577896691) (lf 7969822193439333613606) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 123158390014004) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 891797947497889800) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 6125057704176870785044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 210014640652350) (lf 7969930297422576746566) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 990895282651873420) (lf 7379454317788934766616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416639129) (lf 936856485035114564) (lf 12416639129) (lf 12416639129)) (node (lf 141302345474257) (lf 134151559610406) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110512261111941) (lf 3342711) (lf 110512261111941) (lf 110512261111941)) (node (lf 57728185999397) (lf 123156577894440) (lf 57728185999397) (lf 57728185999397)) (node (lf 175926223028284) (lf 972874285662797832) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 882802294994272292) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745239183) (lf 123158389817372) (lf 11745239183) (lf 11745239183)) (node (lf 8707709974640019669132) (lf 123159665033262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 1153022669072302092) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007269) (lf 1153056755678101542) (lf 2007269) (lf 2007269))) (node (node (lf 118207768879251) (lf 109962102210632) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 1098963530625744908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130855441318030) (lf 1153022669609173012) (lf 130855441318030) (lf 130855441318030)) (node (lf 3482023) (lf 1153055660864077932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 7527082313574408159256) (lf 1466531) (lf 1466531)) (node (lf 516139) (lf 140753864188020) (lf 516139) (lf 516139)) (node (lf 1876163) (lf 118759604551736) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 819744752043212816) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160357) (lf 117660630368320) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 7969885227341442498568) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1153022670682914852) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250834952) (lf 15033983134) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 105015240155279) (lf 7379562420672666271798) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668906121) (lf 118756785979406) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577896665) (lf 972891880533196880) (lf 16577896665) (lf 16577896665))) (node (node (lf 7896026205551489900690) (lf 15034138691) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002839869819446395028) (lf 96767426330644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 792723704437309462) (lf 14430134419) (lf 14430134419)) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3473749) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 123155503546392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575901) (lf 8559964864919107715080) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 127556637229126) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 783709902542848024) (lf 95118293049483) (lf 95118293049483)) (node (lf 7181033515) (lf 7527091329569755938856) (lf 7181033515) (lf 7181033515)) (node (lf 12027736542807803314182) (lf 6789068428839538032652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960495) (lf 8707836070477622345764) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 864785697394393132) (lf 12013707411) (lf 12013707411)) (node (lf 97318390276241) (lf 918844280784126024) (lf 97318390276241) (lf 97318390276241)) (node (lf 12249124497688531337228) (lf 82473304375316) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15638143161) (lf 1153040264211398712) (lf 15638143161) (lf 15638143161))) (node (node (lf 10330573028832560988180) (lf 117658348552208) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669479) (lf 1107970730551590934) (lf 135802102669479) (lf 135802102669479)) (node (lf 972895731106496662) (lf 7305739397988488773654) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1597573) (lf 1597573)) (node (lf 1269899) (lf 6346382606463792283672) (lf 1269899) (lf 1269899)) (node (lf 31339638497305) (lf 1044925283906158628) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 134151425392676) (lf 1728715) (lf 1728715))) (node (node (lf 79790579942186610048679940) (lf 3441009) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707362447522) (lf 963875883843059740) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 516143) (lf 9002749773083725561864) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 17181818990) (lf 7047274535) (lf 7047274535))) (node (node (lf 25839664226315) (lf 864780749122306076) (lf 25839664226315) (lf 25839664226315)) (node (lf 95119232770189) (lf 1008916279237083180) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852101) (lf 8560027917512914272268) (lf 48933703852101) (lf 48933703852101)) (node (lf 16309182643) (lf 9002839861568947552294) (lf 16309182643) (lf 16309182643))) (node (node (lf 6641530511650192507012) (lf 123157517459510) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 1098963530357309448) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730827) (lf 7969732111551181389844) (lf 16040730827) (lf 16040730827)) (node (lf 17248821441) (lf 8707836089169320017990) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 87421510402190) (lf 6641602569237720039448) (lf 87421510402190) (lf 87421510402190)) (node (lf 101716973658265) (lf 1098986071620747332) (lf 101716973658265) (lf 101716973658265)) (node (lf 140752589652184) (lf 13288996934) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920940896786378440712) (lf 900815593589506094) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 106115557171377) (lf 7305739390291907379208) (lf 106115557171377) (lf 106115557171377)) (node (lf 15503777959) (lf 1062946280089419812) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 98966986539060) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049810471) (lf 7379562419573154644020) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 1153051256375050252) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023543) (lf 972878686393663544) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 123158724673603) (lf 100615582834823) (lf 100615582834823)) (node (lf 99517816152213) (lf 738675560569667598) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 1153040261795479572) (lf 5436448785) (lf 5436448785)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 819738700702728216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548467) (lf 6051198663690790535176) (lf 1548467) (lf 1548467)) (node (lf 1892547) (lf 134152767569976) (lf 1892547) (lf 1892547))) (node (node (lf 24740152582155) (lf 89619862028304) (lf 24740152582155) (lf 24740152582155)) (node (lf 128104984289417) (lf 117661167239240) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926090784102505085681668) (lf 7969930263337716285448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941613) (lf 8707745998485074772004) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559503) (lf 819747502097350696) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651750) (lf 1008918478931460150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262138234951729288) (lf 17181032462) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798361) (lf 140751985311832) (lf 16577798361) (lf 16577798361))) (node (node (lf 1253401) (lf 6346364587667236257808) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 1044920335634071572) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 7969732112650693017622) (lf 48933972254741) (lf 48933972254741)) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3342681) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 86871888265244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 11812274184) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 135253218738246) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 900809545872900120) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452171) (lf 1008911880922071080) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 90169349013516) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 1153049058962374692) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 123158389948460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544936) (lf 123158993207372) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 112713566560397) (lf 91269397528596) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153056760108089528) (lf 7969885260326791331908) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 119307280507029) (lf 1008900884195016720) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 1441947) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1153029266813255702) (lf 1777753) (lf 1777753)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 1597575) (lf 1597575)) (node (lf 156134677913620) (lf 1008892088638734360) (lf 156134677913620) (lf 156134677913620)) (node (lf 106115288719541) (lf 972868789379727398) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 101166210285606) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432583) (lf 3178869) (lf 84122371432583) (lf 84122371432583)) (node (lf 1384489) (lf 1008916278163341340) (lf 1384489) (lf 1384489)) (node (lf 12819292335) (lf 7231871349203642138632) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 6789149506826970382372) (lf 7986798663) (lf 7986798663))) (node (node (lf 1215997189164187654) (lf 918823944650850332) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 103915728511117) (lf 1008905284254859310) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166948361) (lf 9076536751577721241612) (lf 48933166948361) (lf 48933166948361)) (node (lf 1675403390463279156) (lf 1153030367398641702) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 810733704834072708) (lf 105564055699520) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638464533) (lf 738675560435449868) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730767) (lf 792724803814735892) (lf 16040730767) (lf 16040730767)) (node (lf 3219847) (lf 8707836094666878156880) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 1008900884731887640) (lf 1335331) (lf 1335331)) (node (lf 12953526441) (lf 1044949473161969744) (lf 12953526441) (lf 12953526441)) (node (lf 942181) (lf 15839133804) (lf 942181) (lf 942181))) (node (node (lf 7379454317793297612932) (lf 98966985793588) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222823) (lf 900818892124389428) (lf 101716705222823) (lf 101716705222823)) (node (lf 9445602264933595545776) (lf 9002839845076273135624) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13282128667113555558440) (lf 7231952429390097743908) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6420178585566483398790) (lf 112160789856323) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11142328842320922066958) (lf 7527172400960118521908) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595147913) (lf 6051207674188580175886) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880279) (lf 1107986675215024184) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532435) (lf 123158993854540) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 972862741193359374) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 11812388886) (lf 15101206733) (lf 15101206733)) (lf 3195149))) (node (node (node (lf 4764803079) (lf 3375437) (lf 4764803079) (lf 4764803079)) (node (lf 99517413531813) (lf 1008911879848329240) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564843) (lf 7674512142180183867400) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 118760409858116) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 123158389719056) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560081976655523119240) (lf 14362591316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026932878649893058) (lf 8707836055084459556872) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13429720636300764741676) (lf 7969885242734605287460) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559497) (lf 918826693899681832) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959233624260750) (lf 900825484228100160) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 7305649321597894688782) (lf 1663115) (lf 1663115)) (node (lf 17248985305) (lf 7674728341350577111096) (lf 17248985305) (lf 17248985305))) (node (node (lf 31337759301641) (lf 684626313834856464) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424633258023) (lf 140747891441684) (lf 65424633258023) (lf 65424633258023)) (node (lf 1531287650685190164) (lf 9002749780780306956310) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 7084324429206577840156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058221) (lf 114358336749576) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 130855843250256) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 89620398899224) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 1008918477991936040) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 108861046964236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726417) (lf 828759099599945766) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190542357) (lf 123156980588590) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446778294416) (lf 698136016694919176) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130306155323533) (lf 108861583835156) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248919773) (lf 8560226106682844512324) (lf 17248919773) (lf 17248919773))) (node (node (lf 101715094446217) (lf 1008905282241593360) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 13959913552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 189121973256216) (lf 8707836062781040951318) (lf 189121973256216) (lf 189121973256216)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p26288 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ca137c249009a09ba822c55b0b51410e8218d831c9e076c6e45043a08635ec0f18d6ea08707a40ee8dc0a08305b40cb48139136204a81fc6950d7d40f606581088477116c22a823aa07704cc015429d8942128c14e5039893e0fe281bc16d039940d62038a5ea067037c55150318f36221212cc24100720c1c12c502f82da0672816c0cb027d40ae065810c9f9b084c7e6861ca0530db421f80c2a04f173c2f648239162208a7fcc4a31ff140962ec8a50845f08441174fff887e12f27fec0cb0215228645a88a09fc30934179802a9a87017c6a1484f87b20a123cdc79b109e13ba7dfc01d0cc5388e35184ef899613ba6e3c3510df11c963928dc58fea228e44888a29b7b0e1c2344d5180a606626a7c24b0d62198a6a6c8410f69352e45a87b69a9321044424d43899613bc04d8d3d909e22cc3da486d916221b269cc4cd0a8a28be02484e49113123c255482b88de12b226cc4c909b113ae26584ea8ff722cc42747f19c0a38f41528e1c8fc3185430d858a8f73090412c47ad80de02ea3d2c07f0b511e7e264866b0a3213623cec7c10fe51df62ad858a8d231c4430e468f873e19b401e825a8a5b19ac28e86be898f106c3fd88b3104d08f60b68198822706d411e410f821e004408944c589423efa11cc21304710686312878a8337066c00981a0800b002c002856501c9030e263845509890306061800f0181107602984e0858b16742f742b9801a1e7c3ce408791621f82042c67d09bd002612583ed058a0a6a003d00f0f71000602d805d00be01640a08087010602146de80091a96371471b8e2300ae0d2c8118e6f049614b434782b9052a0fb41fa83f31c962ff4003800106fa0de425382fd08f21074234882906261e7c70587f10a6b19b412c42b980ae408c737800700020ae415f8e0b0a6a392a296c057204639bc125800700021a4414c829d1c960ae41fb8e0b1cee19b4349852c8013052402d80590012371c2ce8d3c8d23092c3d640098292017c02c80090d2235347ff8e7e8d23002402c859d0b363552004cdbd0292021404180870282017402c8057000e00040048e391a9a38941a5824b0d6e408c7fb82991cfa0fb415c86911c9a383429ac66d0a5b1afc44388890f3e1e943f8882b04b2107417e84a706f500260428083010e017402c80571ffa00246a1852d204616746a8452d84961adc1a58d510a6e0b0c29a901c80133ff4042808700ba01642968d430d76133c02b86b71fee0fb41fb859d176a002427f85950bca17a430e87770efa1dd2296cffd1b7a0214041808700ba01646a1805704961adc29687ad857e0fb414d452d86961adc12586bb099e015c00484ff0bca17ac2968535945e0a6a296c34b05720d841438d41161a0c1c3bb87750ef6354a004c24b0a6a14b46a78d490f5a3f840048d410ad234e415c8d5300a20c743428272a047092c35582c30531408639e863f0d7d407e1c78468a03b133c29b86a909fd406e1c383faa02f014c0ce5009a02220a2439c7a510e617f2802c16d03a128be0dd8a2e9ce322444154dbd80b6017402c805707aa39c48048d3d1b7a36fc1a58ff69ce30f540a48085010e017402f805900ae001c0008e6b1a9638dc711834b04960a7414a86490ca61a3c35886ab057239cc7378e0b0cda1eb435f9005110e1e7c3f8825905fa0c1c80b8e70a013052402e8059201238946a1c59d1a8540261ea814900b2015c7fb90091c720d2c6a6500980ae0f547fb86b7099e050402e80592036402429684ff0bd216542ce8bb50c3a15e431085caa0370f5402b824b0d6e0a6c7fb8085010e01647fe834d06960b0c15c8d551aa21eb46a04ffd8292017c02c8ffca033133412480550055405e2bd86ea8f531ea445250158bd218725e1cbc30c39404e345805509c5404645a87f08ff305bc23447ad8d2219ac00380011fc21afc06f888b04b20d263d687f881a7085c06940098bae00221a2c349068a11a2004c009000219ac34886bf1fba136a807c89110e5403630f855b0b7e162a805c6850dd540266a48e3506963882803c6b50535401672d8ff71c41400e125829ca00305b40e54ffb8ab63fea7ffc59f0b4a39aa7fece391a8a167471b4ffb8b7a16aa7fcc213027a08ea7f6c2111fd93fde12586b705393fd623d84c28f8322a43e04fe18d223f827f5c2111fd53fce42587d791221f5a447c8a9111d3fc645a88469fdf1adc14d480f916e203a7edc2111fb53fb63138feb88f608ba7f4c84d10f21fda7f3c6250b213f962fe8847116a21c27d9c6271f653f8e40e88b10fd13f6e3148fda9fc30024000866b09b23f7e35f8fdd908e22d44434fdb891208ba7ecc3671fb1226617883568f5f1ebc44c4fd9887a12f27ebc24d049e11a27eac2f106593f4e08a835e9fa3121c374878c9f8312347e047e790721f4645b87e68f631ec43e84fcf84be11fc1934fcd82ea08e27e5c839103722dc40d4fc989a2134c30e4fc7870e3f16178847f08d13f0e240819104593f061c183e69f7f084c0d982389f7b1a1c2724fbb8fde210645987fa8f671ecc420487d8f3621f432348199136206240ac8bb10293ee60b6802a9f6f084c11d48b9917622e27dac47709793ece1088107090a08ba7d8c48f0fdb11bc3e5c4af01b612ce41f82210f621fb2258c7e7116e1f2a116c2110459111e25984470961) (q (ReplayFast.packedGroup 6 0x3864442887b1c361d2c70b48ab91560b5c70244d7806e175c2b284d6915742fc0378e0d115607ec05d90d31c0a01bc16081591a8222d47058e0319ee01940b3816d0996090c71180c71aea214401b82b8915742fc0378e0d1156383c45a816d1aea07a453148aba1a60a7c0f98e0f1a8238447058d7500ca1a547ee88ab1c11434e03790d189fe1abc85d8e10a19f05b445a50bf9c1a42fc70250cd8c2e16a2865ce110a1a382a85fc06f05ae38442868e0b09fe1abc85dc6fd1c2942ce707850b1c1541de074802a9fbf159401d866b1fbe1e7a82fc6230455417608d905905053f0685e86349a9b16b445dc34d0d620a6245bc8b71dbe140c76948b78a2e142c768400d8fae003245ac1cd03a212847db48b38d6e13fa458c6a909fd22ae34a84ef0ff6221481f866509c91f660ee87d88d233f2434847dd83ba1f7214dc2bf0535226e02e8d4c91231a5c859488d8d3641da441c043217d220603690ba90f7144485248798d4a428231ec0670c7914d6266905e89e301ac2784241848214d212bc24104ad0976120825c84b7090412d44d78992135a421c4071f8109fe121827e8507090c141428184860a0241ac51d20b91f4e42187d28fc721ec3f147ab906a1eaa3e4c8350f911e9e43c87a690eb21e443a485790f2215a432c89b10c9202e44d880a8f9f226c3e7485b9162216a40ec8b11039202645888088f4722dc3d14861916e2182366c8bb0d99208645d88209067224445547bf916a1efa3ccc8b30f311b3644686cc8c8f220c32348319102191a229c83108a520be41984528f4720bc229400d8f4600323d0c7a100191e663cc800c8f4f1e9c00647ab8f5600321a3c065068d4326311863485b3080c16c507980d641e202fc51300bd0a76125829c84b319c412c4e2380d6388a089c21302251a3e157868e883b133420e4085899a02120bbc21502ed0bee12682fa8533092c14c429784960a5a114c211045108ae108822a846308441184277849209da13ac24904e909c6124827084e70924139429584960a52270c4cd09c1139e26684e689ff133c27f4393849e0e4a2e9c4d30ba508de1098236846b084c11a44e3899a138a26fc4cd09bd0fde03d83f68bd71acc2f5400980f60022068c24d01a1408e03b90229fef01fc7fb5013899a404a7e8c6251fa1431e34b8fdca18b01940358d58a187118c22f83faa18306ac01550bf85a6401e0ac80b89fbb14747ee43318e1e1d22142c6970486401c142432b8656116419850bd8c2616aa85dc2d302aa02e282ec03f20b942e60cb80210211414e349900720a542de30985a89f8f127c7e348a9872a0672402c83510090eee15483ba8f8f22a43e38118a16b156c2c74fdd807e14b47ee905ca1670aa442790079a921afa1fbc24b07ee401a858c2b910a142be30b85f487df0ccc08d43e984960fbc35a8296868b156c2d3429b84960a6c14c83e90689420e125908290d722dc435505d899219ac82e50ad8fce12a2348c6910c3a05d42e950ab86460dfa457c693115d136e26484daa153090c14243bb84861a5c1dd40d18da6034283bc243068e0ce483b50218286026a457c88b115e40827f7c24b1fdd027601881e70139429e09a802a9fdf0fb47f750a58cd240fa841c6b52105428e0b481dd035117ae267807d0bd613fa850c2d70d95002e005811aa13f19cc2ed8722a13b0f64263884e8f8722cc3e1482d917620b4229418782d207742eb803f030d426e0f385d90bf913b627680988f7b19e484244ed8f7a20d442c84cb09d9426624183c8908f13240f48846a12f132442350958402424e02280baa0eb01ac83a9078915b092c7f748718e8e0ffa423c5d7007e17f44388875116a21e442388ad09b618fc39e458380d6160a83ad075100921de3d487228fbb05a42eb81a90bfa1f7441a8876a1231d1c2f944e5899a1392844c847116a01ac84447d9807e175c0b484db03522114320c8b30fb118f6320863d07770f5c14243b587760ed42344583a0e6160c427508f8ab616aa427c243109d408e1a59022a0d3195c32c802a89e3132c1f084f120f2160e83488568aef160c2bb861c868f1a6c27740d1868e0c5406882faa11b18841e9405f80be41ca43fc8b510fe191a426c24b05351ea63d4884ca117352c04c508990a2388a843c0210221213e350884ea10b1b3c375508387de0a6a840c1f5200941fe17c84689a97352c423507d844a067a83dc03520c141e612186a3050900263558008a0ef215c8348282a0eb20d442c8e22a0e7132c2785071869a408a837c20305a60302836c70d0e793ef6007801f1f7941ae7f88850a0d321e4401479b8f362112833c3230b0a0432832c6670d7d418e35f87fb1109418626486730baa136a517c4cf0a6628ba82fc70f0d0e198a82ec5d709b5416e2668fbca0a70f8482944f18d3e13c23ddc8790f7510060fd806f017d0ffe1ff845d08011a3e120868ea0a7090c82950598ffe415e45487c6a0ab003c0e64d4d84860a9c1418d4d0139414e34b806705091f6e44887da85b30b642a780c087a7171c31a43cf87a6115c1e7505189e617b27f7c07f1fdd413e0da85f0a09b010c05c80190219412e0e98d7b03ce393a0e9c1e503d6360a0e7c1d30036073a824d049209638441568e50a0970ac41598e06a093320c63c82af18e5411e62a8c87074e) (ReplayFast.packedGroup 6 0x29c7068e0305a60cc434a82d31d7e19ac608869700c202dc05a80af053e140435f828520a6221c44283d51d9a3fc442087fb11560a0c7118d0f06723b04764853d0a6a1acc2d081168d2b1a5c03080b7053e14041dd83d71006210442b88851c461ab434a853d21b63b42356c1a303c6160c1ff8a588d2b436c76945838d7e19a43358ed90e963b72198c2d3053e1404299854506623b0476184f11c463b343fd888510f63b2c3a58ece86631a5c1eb87c680cb01946a0417ba11222aa032c29f014e140470680651bb2373434b817b1baa388c3fd88850662344c6e943318a0215146eb887b20ca377c6ed877b1bc505ee6ec8dcd0d2e018c1698be3016e02d4057829f0a0214f42998dd71122374c35990db1fba14b41ea8d71110e3fc46ee88ab0b4233d408bc117066205ec30e43318e2a1d220bdc2270331045e010817102de18741138109063e066c19883ca80cb0b4c05380a5016e02d4057829f0a0205ec08b888d0aa2160c14f86ad1d463a84032869509de19ac83146ad853e383486886ad1d823afc711866b20ea21441ea8ff103a200840b686ff1b263b1c01f83231a351ab6031829f0d5a07441ea8d1d21511ab6031829f042a05d468e8283109e1ab268dc4d90ac20432356c339053e1ab471187fb110a1afc334866b1db21d3c76d46ad86663ba477286ad1a353476401884110ae22147118ed11a2719ac35f488d822e05ec16980a7014a02dc14f85011a26160e60b8ee11d4e3b1403285831c46223486890751dea216477983d50d5a20140e8828302ea0ccc68dd0b70dab187436a86f89a270b4c05280b7016a02bc14f85011c1a344c7608e9f20ea0f540e8802120ce1bfc7634d138a8a0a7c2808d131d463a94032869509de1fec442887b20ca3aac754877b1d59344e2a280a5016e02d4057829f0a0238348688d131dbe41d41ea81d10042419c68d4d13814a02dc14f85010f8e0f5468981d08f8f018c14290a90f8e19a440188571c463b9c3bd8eea9a2702d4057829f0a02008483387c707b2382c71187fb110a419443d8efb1df21d2c77e47c780c60a14854866710063b8c42b8e22822f05ec16980a7014a02dc05a80af053e140429e8533022e3a7c86785359d8a1a5c8734117853e383408b8e111c06018c34b85351da619ac86d83d503a21afc010816d110e344c6cb8ff1007e1e7a29ac06303d214d486d83d503a205b44ef45358a6a36541ea9004822f0a7c7068e111c06090c03186970f8e3b4c264866b21b60f540e8802102ce05b40ba8d97007e344c26c884510821e6468e81170505347660a89dd0ab618742c38d1b8dfe3bba689c5610ac604341918eee8f8f1a5c0318e0921b63f741ea81d102da35d229ac2850a6a19a476c4535850a199c76b877b1db905ee16980a7014a02dc14f85011c1a05ec68d8d8f0a6a34343e38ea31ba23a823e3c24311861f1c2648ed09a1b344c6868d111c4619ac3fd8885207d1f1e063806321a2230c768803b21b114d6280829f016e346c05280b50a8a347429a81e90f8e344c6868ced02da432c83a47c7828a031c6cc8ea300ca1a543e384ee9b33230c7054d8f9d823a7c4618d0e9a3b3b7c75288c31a29346e7708ea71186345a29acd8f1a26343403285830d2a388c44690751a3e1fec68d83d50d5a22140e8887b20ca009c68e8d190d9e14d26c7c14513c1230e03180c7028a388c3e3c7c710a505ee16980a7014a02dc05a8e0d0a7a14cc4614005800a363c74f8ec5218e364a002c4c91d4a365c68a8eed0486018c01b8145018e22ac42288490f321f040bd80049b1f07a46c78ced1b323f7e34b8fdea1b719ac14247ff9daa3a8468880630d2e42a40a280c70ffd4366455884510821e64854816721970f540e848c39186433c4efcd751c0e07a470748c3a1ae22d446188c502ce05b470489df1b1e33b46cc8063018e00ec86d49df9c12230c462803f13be3a9468a8eed00c6432a4efce090bae277a3cdcec51a1e1e6c75f48ab807622aa836c3e120d942ce33984da814f029c859823715ad432e06390da91171f2444547a18f42046a859d0cb2166381470690d921c5434634b86a31dc1432e70690cb216701cc45884ff0c9242cc7068d3921c137766ec86fd1bb942ce70690b300e622c486842c185823812875c47b045943a62508234a1cf3afc6c98ec51fba3b0a872c38902ed436e86d88aaa1c7382c2818e08a1c3382428c8e108f43415c3d0479b807622ac34a879a9bc30b0403888ba9ba31a54032803b0f3622aa448cdd91ba2374c6f08dcd0cd6018c44850df8d0642d286ec0731161436633e88790b5915762ae80d2a17f0f5c1ec8de0916f1e9c40140a7814e4362200c6790d95029e45b84010086029c70648b780de42fc45884010092004c70688b703f622d286dc7991089436603784011417004c45a40a7814e282c86bcd41028a33da85fc401002601bc45a806f21ae07e40fd90bf1c0d435e0378401002602ac45a47ff8f8e1ffa86ac6af09fd1006200806f1c0e07e405f82d31c09434670885231c1d41661419059023922ae2b2879e880301bc70688ab017e10040f990bf116216b485986a50d9635d470784050cfa19ec70483cf1c2e175c1d18b40a17f383c7068e1121a216b470590bf21a722ec70250bf8d2a148c8628e0309de298e15485830ff6))) (q (q (ReplayFast.packedGroup 6 0x21ce34b86be90d320b4406830e806300c428f84da90b3013413948498d162122167c051059d0bee33b82fa8e271c4c1c94857809641f21e3c0510d120f1c13a4855809e1382429c68b00aa139a3cfc34b0f3d21460178059204114be2f2852f1165212602a84e4908b178c30e480586720b02401c05320b51ffe2d1861c859f0b3c33f83bd04e91f1e1d087c68fb719dc26c47c78cea096a34dc69b005e05246a146a98d521b2a3d6c38707f91e7e0ab83788f37096c38ad00908351ade28085ca8d5b05b411c469582ba0dfa2ffc6b7053116ee1898468868f01641a385939a7a02622c6c1fb0f5914f603383d7215114b61c3849f07f913c60d68fe089b7175c26d44ef8d1609ca0bdc87310a900de0b480c7006e05ea274c06f03f202e20bdc4cb216205ea006c03f099205a4006818689af01cc29f80bc87d701242a380bc8777064424083318c4e08b217dc0411152096a160c69705560a0a04ec05d0556027215cc58d0c26164a0bdc06909dd059e3948662823b1c34830873d1066212a08dc31900cb1b4c0324117902620ba054c2f90cc5029e30b85aa8077186c2d44003807613a400180a7015201c46a68e0481530b1c70840a79c1a000c05386fd00e2434c70a40a78582000a032c0cd05f500ee70280a700060b0401d8e0d000601c445d90ba8077382c29f8e10800b127426140039c0a3504701800300ca0014053854f1c1e3834053824300c614047118855201e046c0bd88510f7e3fc42658331022e02a40ac8cf7023a031c01d856501ca0ae410c816703310cc686b8043014a006c0378dbb0bfe17ec0f181dd0baa381c6ba819d0782385a08bc0a7023605ec351853f022e14f46dd8e0703c627820bdc5010a9e383c7118855201e075c2fe85d51c2e1d7470d411d9aea135c67b411b8a8e382208bc06f0661001605380030a7e382a001c065014e38340028117000635646b18d611abe434486285451aba140408d815902f633a208dc66b211222ac67490310dfe40fc6b282a90646359c2c18d5a8007045c0028065014e38341f585511c061404705811b0006050486b8e110dfe384c19184f106fd000e70882030a02388c429905710a23fc403186ff0776056408e81190666000c296879f0ac241341be832309763bf2296ced706460de21ddce2310a23fc470488ab0eda348208dc52d1c22388c42c880521a2381c031811b0776374a296ce2310a6415c031806f03f6029486b879b0a5a0aa44618d0c8b4312ec1be458389760dfa08dc66b05521afc44388851fe2046c455806f03f6029468643eb8a8a383a08bcd411c06001403290d107d6045a296c06f014a14b468b45358c421e121f5ce0d014e14041f585350a7b029c2808e0b1b76388c70d885510661d543b08e1920da385a29ac06f014a435c7058e2310a6415c0318cf70a5b031c08c43eb814e07e40ff80630a02382c6ba8dbb1c4621543ed90a307c238643aa8e1a822f384400281168237018c42087fb0776388c6ea4117814e14047058e0714c6388a002ce03000a350205ac3eb03a10016053853d00ca001470780731c1a02d408b888321ae38440318cf7018e22ac01d8565108a21243e187c10236039c19982fd06ee13c625d8e1a8663282c05c4117814e07fc70881d70a0235d441a85d71fc902d605385331c1102960219006800b38440528004815f126c26040a58552381a002c0a70a6601cc29e85011c1a00140528883015e3bb47698fdf1a2902be0398883015e382470886970a5a221c7f888ab19ea13c468f87551a4102be039888300c638240578d17028a031c2b280b510d216ea05ac7c3023102be34b866b0a5a3f74142888707aa3fc48408330814b029c299853d03fe02bc7074005814e14f47078e0d014e140429980630a7a019405280b5000a045c0ac8e110d2e160c44388851fe221048548535115633d41eb8d0e8a6b374c1eb8ebe822f001405a807300c602e40228e110d2e045c6a48582800b01cc05a800502b2433c70886970b06221c7f88e091fba0cc64558cec816b02d444883ff06623afc7668ec509e319ac8294331a17e078c51640b580e6018c121800502b2433c29a89df016a23a476a8ef51a2e22d442780c70076059c45b40b58d2e018c29a89df11d222d40b380b521b63f741ec8d9c816b018c1218edb1b2a344442780c7006e22da002c06300e602e40098043008a07441ea87ff21b6001468b814513a9029605380630a66019428080a5016a384434b8583110a210470383bb1b75045e34b85350776374c7ee8d70816b07cc057ce110d2e38247ee8d74814b018c2998501014a3b3477a8edb0d2e436c7ee90bf03e63672052c5330a02029444883ff07c22bc2052c6a100c614cc29e850103e6439c1ec8e0921b63842032c0a70d92019475a806505ba029c052829f0a0202d474e8eb109e202ba05ac29f0a0214cc7018eaf0cd6414c057cebb0eaa3af2052c065014e0b7414f8501014a3a7434b8eb11c461fec44286bf20ca19a475b8ebd0ef63ae2052c0a5016e02bc14f85010a7a14cc05a8d3f1ab235846ae86971fba34ec0b690810842067205ac29f1c063acc757869700c619ac7ee828507aa373c8408d9080cb384403282d3053e029c28080b51ab2356c033869707760f5c4018857050a14043358d5d0a6613bc6af40b580ca) (ReplayFast.packedGroup 6 0x2f2c05f80a501722f34299858b17ae1bac1b29121053e41a414c8bb917e52f5e10a8217222514ce30c85470a8a449429985ef04962ee40014bcf88b6185437586810f112f3610a82170cba197c0154bcb80e62fdc440803700752ee65fa82a518052e8614f8c1d17ed00de01b815f17ed150e3b5878884872f248a78bfa806f150c0d1829f0c32030405c85010a96153429c805700da01c42f79117179a2f2c3428c1d04e60c9401b8c3317ae453c620403784861a5c5dc8ba1184600dc5e74bcb8c32068c2f78bcb1826453c60a82a51881304e60982a518652f2e5eb82a51795307618e9020979b18640d185ef183e30745e6914f8bae0774536514d87ae22aa8a5c67f059a1b2a893c687224d45267dd87b8a28f012c08450238c36408c83885aea28b056c8a1c0430179450645d85aaa27f186c10b8213027e0d4c2d35137869601dc45d9136a27b0a8c04d513b874e176c5a244e380e6012489285330ca2138a89cc3390d3a417289bc61b0bfe169a89ac5210a5230c22ffc07f0bfd44ae41c84a8a253204c41e469b8a1e1a6a6a7c01d003e1a948944c398d9e1ac423084650cf244ac6a7874107f930b661691350a0e147461c4c2d985a30cc2888c30a26b44d461d51138c9e194401545438d0601242a19112a217442c5fd51358a0a3102899cfe909b144c626785a6a24b085410b84cd009200aa5f5c215042e2e7c80c9124801300245f5512f8e521e22896c7290e3144ae12591298cf2119430c86cf0cc61d943ac8718a24f150426f5125805e00d45d2417b8bae05ea891c87b20f62f523cec79d01cd30be22d846514c630bc02883cca2431dac3b28788a23f447c28985091861447e616851f18712e7e019802f173d44763a8874d0f11446e10a821100a2066288cc6cf1a9d445e10a82110331179610a82130bca0732349c6930d7d44561338326a22715ec271511187420f644c05069842a085c834510f8692191a886c45b0c2a1d8c3b48788a2172ff42838c029a9713646a5809aa213442402a8049170d44265c68047182530be10a821704e60924327802a974f2e9c2b3856317492e9e5d38569185d441e3ae878c82f705ec8395105877e09c2881c0e30441440624683e3104712b4411883aa1ff09341258354a1fb3f6c02590c6a1f706fc0e2802a8e5b1cb439a8662a1f3023c0a750f78942071c11c50f5894206cc11a50f3836a08da878c1b5047143be25081c3046942be343880309ca040c11843118c2e17c2186c31108960c327c8d0af0b5d3dfe23a80db044133667bf8cd90a123e42876c4890f11439e3008634a1c71b5c770c6291dc1431e31490c6a1c3110c1b490d6832306441e750dd88da3b9286dc68904ed43663148fc2a1af0a2416d435d89f616ba1acc35d08be0d62869c1af0c1217c2868c28707fd432e07e8fdaa18f122411650c581aa204285fc4891fb615fc0d050bb8d6a0a5a859c6d720cd42c62e78176a147126c1bc508d888242263c984c09fb3126c7ec508188fa1e544ef507d902a203283ac7971a7d41b62208efaa0cf11f43c550638dae358e310847d1ac5415e3ca8dcc886711dc21984c0a0a701dc14a504d85d209ec19e503f8bd622cc1fd50378abe034a818c49b06d612f2810c68504e5402642285aea00f0ba443450058c46373a7f2c07b0529204623883830812094c1d4881106213f7e75e8f591fbb1a141384fb988f635727dac6f30f1d3bee23d84c09df31a24342878c9deb03f47f64ef386ce130a774c7670c6d3b9e23e87931a793b96174830e9dc702041704ee189121e2a76fc7910c6d3b6e2ad8588889b11b476a88390956113c226830f075a204640e88109dab203c40d8ed49db303547ed43d38c1a0f4a76ac30f08a20eb2769c7911da31cc43c44ecd8dae1e32092c55f02493b2614890389d8f0dc4760c4411bb5357e3828d5f11293ade07b8eb69d7718348464eb9882612aa75bc0eb0055049609280d29d631a0c2724eaf890e1e4431087889d531834751c7911b99386631186369c271ac414b4de385463c1213ac68504e9377e22084c09bbb3f6c31483230f15376e3c980c29bb3097c6eb877b0651375e12f83ca9a7711e41b18d3a9bab03ec7ed4dd384f60f926e8c4410185373e2e386389b9b188431b4dbb8c4234fa6cec6030c6d36660bc83ce9b2f180c31a4d9580ee00aa6c9c6230f2e363e30686369ae31e5c6b3c5c7104b188431c4819903220926b2c4350185358e3cb878a9ac31e5c2614d5f90c215c2417c38304f620bc40c833c9abb12646ac4d5b893211f46acc4290981353623e8d3c9a2f128c68b4d4982fa087a6a1c3d11a83118c1944d1181c6344269fc6010c6d34f61b58d3b8936130a690c62321d534761c1882c9a23135468e8d110add347e688856c9a3b11c40718d1b8306088a68bc12b1f6d3456095835a9a271aac14b4d1190ca1faa687c68904e1343607d822e8fbf1f443ef4cf58932107c7da4ce98e6e0ff2578c28706a9298e33f8270945b188c7f54a0b8c4608ba4efc499084e13024eac1f3206d23a633f88c3808e09ca45bc53f21b922ae3e383a10e2922a60b681f700960672448c0410f8e3fa4830488d80ea3ee2441c6a3050519b633680330f6e1ed480888410482096c160847105d21a5c02e82c121520e0c2498341103220ba43dc5db2165)) (q (ReplayFast.packedGroup 6 0x15460e4031806e2e0429d8b91171a002c01887650e9a2e2c5c48b9907b21a844234031801600dc29d8b911702175c01f8b970ce6418442588a3001a1d645cc870d0e39003601b829f08b611943d283cd063a298a005c0370a762e4414f85010a0a1aa45c74007980a14ec01b829f042a084c1a3800b04a21a1460e831d00a24414007802d04e20e54003800d22122e4c5c88b81172e19ac28e84db0bae212c3eb900f1146061c84f8b830e1a2e641f881cb03ae17f2006cc0305562fd2003cc0500161a1414f831d04e20e541a391050a76307402a8051005a003c0268251006e18640ea805b210617c402f8031000e2f045df8bb3178a2ef489a800d20f500c65f48be5178e2f9c5f78bed0cd600c42eb870d10ed001e02c8007188230c45d48bd5188a44d40a181d92116448a006cff3030d001e1098943001a2f740038bb0801b084c0068bdb17a6175456f400d800e2eac5d78ba5226a41ec38687a8800f078402c8143018e00346198c37226a426c003809880bf18642f8802d22122e445c08b7d17062dfc26481870bae05a406380610faa270c3cc400b8016300202dd13700ee1522005c037132a0fbc005800f00ee2edc02d81410286080c5d5405b853e14ec1a38037132a07545f183ef1882002c03f8c3b0a26305c01981e100b613b2005c29f0a760d1c01b899503aa2f8c1f78c17006631040f0805b0c32420c62585f10486002c3da80990a02144c4598c3a8017078402d829f0ff61f0c320805f187617fc456833306960f545db800b0351090e01b899507de08440a08243176e050c0a38bab187e0c8c2bf810e83ab085430c821300f60fdc1f68fef0bda07522a4c15704850fbe1588bf2868f00dc1a383ef0d322ee21f7cb8b11022e4a1a3c037132614ec14f8c1d063a0144026800f005a015445d85490f3e2e1401b8993053e2e845dd80590c9631046148bab1866147c0f580c7028602641a387b518761f0c1f785fe8c97016489a82b317a22e8c6128c2703ce20d40a1908a8a93264c14f800f1176275229dc037053e116c23285490c9614ec3428c1d063a014413883cd0ec6264c89b8bcc9327264c5c98b8905522e2a5e6c61b0a9214ec14f8c1d001e45025ddcc2b056631225d0cbc105662eea29dc64b0a9200dc14f861b0f4a44dc5d08b8b110214ec5c94ba18a920a7c01b864b0f4a44dc30d8ba10a762ee25d0c549053e00dc32587a5226e186c34c853b8a9614ec2d447a5979a2e1c5c482a11715192e2a480370c962e843b787a497430a7c22d86150d0a0c7488285830f111e9614f861b132a44dc8a0861b0f4a2652101c211042e080a325c76f179e0c8c14f864b001e30742a48037174226525e7c29f0c96003c60e8549006e2f3c3b7899500fe01dc8224bcf853e192c0078c1d0a9200dc108821702222e843b78994974301dc0b1464b8a9200dc14f845b0c2a192c5d08c1d063a0134882878909762f2e1bb812f02c52e863b7829f006e265445d854913ab186c89b85aa8c97152401b829f0c92192c34186790d0a2f5c4ea899505321db41b28bce932b2e844ca8b9293ab186c30a80f90b1515264ea85c50a9230044ea815d053e2f2c3428c1d063a01445fe876f0ec630ba5fec29f04e20e5410b821520322fac5fd8c0317920aac159852117ea2fe4841910518163024386887b0f531ea484f4bcb98022f2c600829f17f91526600829f001e30742a44bfd8ede2ff25dbcbc105622eda5f1cbe905622f8a600c0371709275601b8b85053e30043428c1d063a0144138837f086a116c23283cd0ec62fe41598c029327264c4ea4c01853e15265e5876f0a922ff62a58bcd979a0ab41538c0e979b306c1518c1097972fcc1588c02977330a41588c108d330acc34c4ba1974230841518c1697430aac1588c0e93ab30a41558c1a932b2e241528b8693270acc1538c2091030abc1598b868d332e4c1568c168a971aac2004243842e084c1a5813e84070c8c08441f98d0a0c94139403797ee080c01b806f053e085410981f904960fdc3558de1224a302c4268401180e2fec34c83d50a02153c2a58c01039a27540eb9097179100de1018bf7048600dc14f888103f307e45fa48819742011410a845b0422118423280710d5621341fe874d0796067a121c037053e1184232820317c207e45fa824b00e21aac892884d07fa10043ab853f0412090a0fcc03717f20a7c15081f88fbb085410b8993132a00aa101c037053e2fe460182af03f32fcc5d08bf6806f0a7c30c803703ae07fc10181f9179622041259083224a17c45dc87dd116630b45f08bfd18022f245fd8c0b00d205ea3eec24b224a07e410181ff042a085c28080ad20d200ac42684cf07aa2f845fe8bc900d22fec3ee8c0097731aac217884c910322045dc4bcb80da01c40398bcb17730a7c5fb8bb917422fca5e5c61b179500de01b8bf69797353c2d7488188b618548904037853e2e8401b821504262f8403781cd03960fc41f68bf311022ee25d0c0471839220630c854b0d521dbc2f6454b8c3214fc2a785ec806f00dc0218bf7008a011c024829f0a96186c30a858b08b611945ce8bf317f62f245ff8565181a1dec1e8913b1811152e0af80c10a9614e412146a98cf21aa2121c619034617bc1218c008a671cc41e8403783460a7c30d845b0c2a00dc5d08bf71102) (ReplayFast.packedGroup 6 0x305e13183c8982b09441e54c1382f2087a600c625180130467bf8b04908f1e341e786d7108d303e10981b308ca128423483fd0d6a0bd401b82989817064c1e44c0188de0b3c7bf8b1897fb11bc1674bef80da01d410341fd83fa08e25f6c2f708d12fa627985ac97cf13542b7453788ba118c29b4be584a20f3a5f1c24f17352f76206899697b706d42a44bd997ee3f1a5ebc92f15522f140894bd5842612840d983fd106a2f4e17a846897a311fc13487330795136e26d833c8f631ec40a64bcf836243025cbc107172d2f3635d8ee2978f11fc23483c904ce3f825e2c13920750cee410881504f6103419d43e588a20cdc1f2413b8276429a09bc21507123f12098c13702612f0e1338193079d2f067918dfd07ae3daa5dfc2dd00e20b925dec27b1c3d2eee40987ea8677374c228833a97732a441678b56976f2a141678b2a976740b4007902a97631c343d44baf831a06540154bad8fce12ba5d5c48f15791f7630287dc97530f341e5911b08d12e962318459079504c6098802a97471944327846308b20bdc1e683cb00a2062c0154ba184723f340e8497787161c623d4c7a9007d09ce1e583cd00a209ca41fc97312ee198a3f1c7e3107d2e7e587840f147d2e6e1c4802a973311fc7e28fd70716198a5cbc62704612e5623482e7061d1ec63d8883e81533f5c0548468972712345654b7d891e2df25c5c22f045a012c8154b898fce111a5c3caf7164e2d448298b8384f638725c0c2e7065d2dfe67d8e39028a35125bec48d16492c8e1c5846895e32a9c1678b7690af215c1e84a6388d23f5c17a866294b31344898495d88fe25722ddcaff059e29f21d9c47f076616ea52bc04f09cd29463138e810afe08ba4eac1a30469270e63b8e1d132b01c414a499386fe391a4aec329076611a24adc3b3065d250e7dd90a891d316f485a48bb890a041c19648b3906e12a2441c4a108d1220620c844690f7198c41a829307f521de1c387a490af118c197484b86560cbc178837c908f094418648358e821d14331480581be43e23eec4f30be51f6e03191388a971a1c2a545438ab6150a349c6690d25047633a811c8faf173c86947d588fa42323e1c4871bb91ed62398d488f4b11fc6eb409d8a5202723cfc05d100902d60b980b48d5311d488144038906100a1d1c61f074507d603981f48d3301043ed466b80d6220a2f2c07d0bc900fe01f887a8c971214686452f80fa14ba034c06920e50ee624e8fb685831a14160416f877205ba0eac68703a913be02a84ee8c8318a4876461b85a223a203fc07f116517f610884890f1a1b94370861d0b9a198a2c9c49d21e1160611790fd021915e614390388aeb156c2df85aa8aa711b4254454b89be189c8574549894604f411a4543a1be162a29bc38906ad13b60e390e889b722e43c783df105913660968fb688cf127c5784465836612841fc44038e621e1a1f8c47d093a42321abc35706b6032c6ca43ef88fe10e412f8d411bad0e8e2ad85bf0b1d0d362db814a8697014c75843478c4e08ba17dc6e903410b3e06e82208597011c1658c1c858301341928276850b156c30e85790b55090e2ba85810c39080e0258225210e215a0b7c16f0e2507e602e82c083eb14e48a241dda0220bea0eac05309cd06a633e8a2e830f19f40bdc53109c905a65fb8c050422085c1918186823b0e9c12d40998b7a411202fc3d70509016e10a821712ba256c015400d8cee01040064059808219dc3dc4037803e3efa006c4d91fd21ee2005c6cf0d5e1be2003c00717ed002602681f8800f301401b80070012002c3d287650012002c01b87a50ed6185422d87888017002414f845b0c2a3074028800b0a860032005c679063a1cc41384009853e186c02d854b02f6002c0d4800880170a7c0bd816900161cdc3ac874d0132307418e800f185d00260b4829f02f630f401b853b0a960474621861b00b6185430c8bc30a02002c02f8b9f1832016415681e1001230aa0bdc6ab11760d3400f807b18720a5a02cc059175a31340a1859320e5017e33c86ab0a96140402d861b0c2a186460e831d00a2017c007827120e221342118bc3188630f46268bd9186a30ac02c81eb02f505a6376829f0a96016c30d8169035314dc2d54169853e016c0b4411d8422085c191811d02ba154c0c3c04f0b0a04420b4c61b0dda16ba08ec2110646080c087804f0afe154a04ccc19189a0ab43ac8c2a801700dc005876b1735002e14f800b0a9600dc02d853b0c3202645c1807b07ee414483890230c3640742d54099853e002c355805b0c3602644568297069a16ba04cc1a308b6118430a8465223a0ff2018c5d907462942005c0370a762e4414f846108ca2e240188b8300162e040ee809917161e941fc820b05420f5c60e91090bae295a04ccb8317022e440ee8b8908c2119430c87590be2100c5cc83e1040e2962005c03700622e0c5c4853b053e119c23084650c3205a43d287590be2100c5cc86a107c2002c3ee8d4f172a1bcc591813b06bd002e01b8759173214ec5c8802d00a62e34005811c806300dc5c4829f006202643d2816980a2307204cc0370a762e443ac82cf03ea2e645c386a101320f540b48b8d0016010408ec765023a2e5a0b4c2150422014c2118196813318641099001039e01f42f64031806e0a7c22d86150062017c89087a480bf)))) (q (q (ReplayFast.packedGroup 6 0x1c9c38685d51c8a1d6c71d470fa032323433786e91bba01c421184050e62390c36b83950eaa1dac3b684471c8a38f471d8839107a20ec38686690fa21ebc043871f18522ee438788a5011e1af443a89c30bf60f842ec81ec9bbb050457b8a5f15322da404780dd18ee33ec35a8c418086310237dcc8d00e240640a08af714be2a640478c770df63f445b480dd16d633ec0bf86b5008640846bc46fb878235e40bf8b6a8cdf38fc038839502821cc421184031fa2390c3aa876b0cde391471e870d0e3e227c3fd86ff0df638e472085cb0b36384c2808e371c463872646c43b00e12e1e45685ae97072d4457b8b27170e2e0c14a8ad10ef306c411b470f95d21de457f435786ae3ad46f18cb086af323415582b11d3901c680c80711bba3b241ab870f08fe1cc47e88fe921373fe484bc44710721f4453c908b88de2bc410f82cf02fe29aa7f4c6291fb60c8c3c6470f9bba3fe438743579fd230941ab8af69fd31cc4178847f070e127c5d4435794be0d5c7f44ec99d9237721abcaf708fe3f1c30a8357000d3b2680c82691ff22b426eec0711b2b40640a0837c986f11bc1fec17f043d01de1528e1e80e301dc5ec807086af1b5c398878c80e3050403b83fd06ae01c480c8c3715ee297c6ca8b5080e30bc46ee806d00e20d521abc07717b2406413490d900ee0ff409b82f10e623f445e18a9916d203744d289a9028233ec08583571ffa006437b884d06a90ff603b84a3093e0ff43878c37984a38ca387d01915a10ff603b84a32032421a18bc1b71d9101de80c847f211601dc7198bf704d230dc3878fd7070e1cc42348bd317a20f2c1e6883504ce0c5c1fe8fdb0479422e80c8e330e1e12848458ad11456423620c8aaea1174064719870f0942421e1348ad0a1071cc47e8470f8e1e09a4612470f95ee2c9c5a8870f170541ee14a8efea03310d480c495d88fe25741948615077e1e32646cc8d054a326a838c4e710a6013c1935069877e0ef472185db1af130d623f82671869418624e84c0a077100c811c6d70ae1408600d8198a03b1ac437c473588fe1cd43738786a0331e4c6ed847f0982117423f873108060c741e5500f86461e1a800c6f315093fce06e821c9fdf03bc0694fe988222d427e2cbc5046d3efe2e6873f0e5625da1f7c55b07dd3e4671883d91cb1377623f86b51bb93cee30485f29dc7141c6664ddda22a02e26ebcdab03b237b2613c23900ea3eda609c47f032a04041144bc781721ad402282288d6b010c05c44f1978a08d225ec6130b5d0fbe27985a680ef0fbc23f84bd1352050457b8e3317ee1c3c1c3846909e20ff435a829900ee43bc56844f19c661c3c1c3807b05321aac71e82af0566381463b826709e2309a387c279052e270c35582b31c790fbe23f84bd164e26944d48bc704be0b6c16e83ef16a20e1c1fd83f90f4a0f243538c1300de1c3c33d80450056198c10b8bd287df11fc25e8b2707de2f1a6e9c04301750fbe12f82dd02821b245b185b91c66387471c83d90b9639143a683ef174a15fc7e74bc788fe12f44d4814115ee2e0c7198bf71c3a2d44153838707f231dc0378c27035a2f1a616cc2d194d3656047841118f135ae008813e9a9f174c30e4d499a920ab41538e029a9331d41508c729a83350415482a71905350671482b318e90ede1db84689a1b16e40a64c2788fe01bc61380b899d33c6465382ad1d5933961c583ca984f099c6134c4d84f6104464e4c4b8c120832624c75d05c1311603781d0978f11fc2348bc703263f82621c0711099310600c810a987f2f4c3318835051a0fea61ecb2b04f62d5a61dccb3132a3c2a61cc5f903e130de482841912cd30d6080832698671d1c0e383fc986301ec7c84c2fa1763fdc14a807b0be530b664c82a519c930ae87b8a709853292c52d8a33170628ac7fb829514e207142f94c27808a0f22612cc250832103c5794c2594b610345194a65811e024c5324c13871205b41e44bd5888e12bc2378847943e103c548461b87120f2a134d0d9087609a430d8bd504d2308424884af10721f4430d8731108e2c745ed8c228c37308424884af0c3620dc41c8387117220543e88c13150a2a0c37982e914f20cf413c846498270e1c60886f318461e3c0d984a119d1186e6108491095e20dc40a861b150a2a0c54886f305d2136a30dc491095e20e43e888371172304460986f30f1e1cdc7d88b1d156a06d43988609079e1dd430d820a98473dfc55a4c2188de11b45414bd78fa216ea5dbcbc51f6d09a613487311fa22edc2378bd4976f124425788390fa22edc1678bd595522f6c53c4bb796f22f6c56e426988761cc45e1826904be1e941e7824f08ba0e240bc8bd508de2eda5eac491095e20e43e8821f176f2f5c53c42698e623f4421d848302820df45db838717a20f2c124826908de24bc5ea8a7884d3124425788390fa21cc421d8483070e0f340bc8268976f2edc2378a851522308453e4bb7892212bc41c87d1177216ec5db8c21881a09ec77f86f31c263cea607cd2b028635aa134c38709060f2c134821f14f22aa423284a1181e044c03b865505313006856821a97732a442378bb88ef316dc379870487cb0f943c742018ef20804824484781b611b424187d1101e300460988468b23156c2c888e91091307e2db8b78983b44a486e4c1b975a0b3a60cc0db19f5) (q (ReplayFast.packedGroup 6 0x1b947228e3d0e1a19a438f88a1110e161c75a8c768b0f03044ca85010d26230c3f8432580e201940a08be506ea30743988e43072a0c943b687550ed638ec7228e3d0e1a19a438f889f11421fec443805718ee37744e1852910ce023c349405781821ad4280805700e641cc71b43258e62120c19284030f12161c08749c39386292a387c70f1506037458c4325864a190275acddd01b6287c0478a7c9c47297c0478af69bc71ad402180190211377651f808f15cd365652d808f15e535061c08868983b0194038814104d210dc1ba8b8297cb10d40324bd7983a357a433c49710cd2ea636b87868e1f036c81945378b9e1872032c07117ae350429b862909020504398878d06f61c3c86390d91fb643f4719818d01aa01945d48497173e0ba45f289a9134a1bcc3ef8e4116d21b3c37c86af178a15fc8224b9f973e2c4a5d4c38709422ea2433c2e914be296c2368d5f0de6136c41b470f8a6e120431487310f1a1b5c0a08bd700e20dec6a08211160a2c9c134849108da357c5258839101e219c3878b2490cf0e1c4334bb79f922eda6a0c53717ae3f6c06a8481157a125c6a082e915a21cc45f2c46d1abe2f9441c4d5f88da12ba6a0c07115692f5e3c98bd69947021c0f74c9d8562096a646c0df069930ce2508c3290b31a2442c83c88d130f2434483cc90cf12844334c1180fa0742441c38711052f964078be50f452f5e29b8bcd8e6219025ccc179218d219e1e5846904a20b9c185485f87961a14139457180ca11a229bc07102821cc4241853715062a141748571153209a4610848f095e20e4407837b1c66211c1c383cb04a2217c766830a8ae31e4c2b8485f8c4a2a8c3efc0df0dba17ea2b8c5370e62120c3c48625154601c40a0810f0f0e1b5c5428a79093a0fc425f83790fbe118c0388a8301be29e42db886710be15c2433c6f3092e16dc0388a8301be0ba4497892b102a0d0419e811504f240dc11a85711552219c43090fb0fa62254131814f179a1c0a3efc3cb1752099436986ea8a6f120c39887df1822323406d82e917ae14dc17484751f622e62646c1410fbe01c41bd8b1304d238cc5cf8ab521ee2c72608c7df164e11bc6088c8b907230d624884ae98530dec67d47df8f261f7a60ac0dd0bf51f7e03887df09061cc43c387890dae189460a8b1901ba16dc0388b1b156a0fc451f817f1fe61fac432903a8fbf1e4c3ef4c1180e21f4460847df80e22c1406d84830e621e1c3c486d70c4a3dfc59587eb0b6e1f7a60ac47501b60ba47bf8bbb061d136e24b881509b52f5e23a87e5101a086c5eb83088a6f11d41e583cd04a205e429b43e5892622e441083e510592f961c08c15061114de29b821a97af05e45f24b9987020e1c416849316a12dc624b86f30681270e0478ae892bb16e40a74775838e08d237dc1151f6d14de5dd830889eb327464582af19450e2e55a80db14f10c663f58813061906466a08c791c3e0aac728407180e210e423f838b00e2097c18c82111f8e18a4398878d0dc61b9c80c81910f4a13d44d4899b12ba241227ac38908ba093c1788361186a11fc12f832704222efc29b86a517310e2e038843908fe0c64398807104be40640c887a5079e2e94127845d07160e1c1c4819509e919be7f48e3289eb18a43c686e30dce1b5c7e882110df6270c7e48b7d0dae198c3618bbf09ea111c41b883d11721ebc33786f30e0a1e3c2dc85b70e6e2de45b886050ee919be3378b2e977f03bc1918bbf005513d65eb840f09e22f1427a8b5a97af13c45e284f514e1270e5658a2b12bb3fa4387c40f1c651bee4d48b2716d217ec56880d516da19be2788bc509eb40dc87d43c18f86391a192c3c1218d0c663378319203219bc54c86fb0e623f4455185b7064a1b8c37386d7028201c4542848f087224bc495825f053e0bf41ca87a507160e1c331884717aa395c7038e4d107a19d412b85cb0f5e404428084f50e12221c8528e4a8cdf1c3c038836108fe0bc412f83270e620c9421c825f0f4a0f3c1c4866e8e1f01c421c870f08de1cc4038825f0f4a0f3c1c3817916fa12bc452c8390fa2087a387c6fb0dae1cc47e8901900e2097c5b480dd0b6e1c3c43ac7eb0fbf21942b8470f9fe605e421c83ce8df71cc419280710872097c23f87a5079e2e941c4832f0cdf012c0cc45fb8b6e1bcc6af4325a03209a454c89a5135201c421b825f0e623f443d28bc3079e2e945b4838b02f216dc06e8b6b1fe61fac43283250dae1b9c371856f0cc6139c26a86c316c602dc30784f50aad0c9680c845d0e623f44038825f08fe05041978ffd1f6e2b4218ccff914f101c618c8071064a11fc86383c11fd10c961928071080a406421d87311fa2426c57b8a5f15322dac5b4808f02fe16dc06e8ff3077f12c40a743259b2a0c620f8c7df03e10c66038847f072a0c9431490c71f663f6c1e0878d1c861b9c18c43258cde0bc46468071080a40641ca83bf0dce1ba43988e431bba0c942fd844714fa20e42378bd68bf7391c3aa876b0eda391471e8e3b0e1a19a435e871f114a21d42fd432588fe0e5418c8324877f19bc1788c8d00e2101423f895d0652128c1df8fd1212e1bea337c07108fe0e5433786e70dd21c3c8638fdb07820c64721470f8e1e391a192c47f20e20c9c8348e3486330bf418c832520e2381471a8675008209743fa88a30e3e) (ReplayFast.packedGroup 6 0x1d16216857921a2115c349c74502cd113e3c9843d022e11f41cc8aae887b3fe408b439989363bca08bc399156a0e6408b8abc83431b943978784822f10f41cc811714f1059e31281a10f121b843728166822f0ba400480db158a2b445d586931072045c2a9443d873229e41cc8009158a10f41cc8abc887b0ba406d8497022e0ba41cc84970f96205c45e80db08ea2abc379833d04f2113c21e8f7f0fca20b41c08383159612641fd87370f1d113e0048141145605f421f844e87330e6458287d51626123c0048b0b150611cc25788390fa20a2c58d44b3891e0d4625984ae822f0d4408b47cb81b61a4a08bc0db08ea045c10d43998faa00241cc8a8d167a3ec458f43998faa11c41cc840510b22a1454c900105d2125c3e584a890b3101423880db10b22ba45938491095220e43e8821b02fa110c525485981b6101423882e9092e216410d817d0d2620e42a98af70886297a42cc49705d210143f287d11072154c57b842d0de6136c5a8439988e20e645428a9920020ba424b84af0f9720dc40a84db06822a44554811509d90e662388399164e12443e5439988e20ba47bf8309892e1f943e88839095e1bcc26d882d16da2d441c08c32822f0e7c1cc811706110d462388350908f05f40c18a6e90473b945dd91028fab208c3ea8ae69047208c3ea8a7c88a720742294823893a002406d87d515da2ba417484970de61a4c40b88229087125c24a8b248fab10fc3ea48238df60d023eac7930f8b11f4830469388ea1f4440787a304360e6c1844669958a101c565458399461fa22acc40b082a2d42227ccfd1af6012c85c4397871a15e21c5c42501850d463f287eb105a204c228839706110d0e1c6846884df34ac1378ebc867f0d0c227833e864b1d1c0dd88710bfe3cea15dc82310850a2e2398183043d0a263e88839182d09a60a0810f0e1e34ba132c7e9103a0ea20eec4a91f960eaa03bc077166a104c5a840778812103459e40719fc60eb2032c013003602e201bc023002a042a004c0090846120c01b80650012127c1c3821120fe3f5c038828707f61cc41e582650e8e274441a407180e200dc3148009070e1cc442f405f80ee394201bc0090846019400483870906017c01b85790e620f341e582630479072e2418ed0806f05040388065090600241c3849f006e36541bf8cfb0e1e1cc4312885e80bf05040388065090600241c3849f006e017c7ec8579181609a40db81ad13522694062802b173a2fb202fc14100e201942418009070e127c01b872100e205041bf8269018a33ea01bc03702123ad410b8858806f013402583c8801301947fc873100123f6c2418071028200dc312878900be072c21c8583071633ea0e5c07100123f6c1c58cfc818b2c4c06d8a9880bf120c312878d0dae01c46ca80091fb61f542028b9f018a30845c9884717aa017c06d8839061a1f441288d99043503166ca8ad0806f01c46ca80091fb61f540a0870f19f60dfc21c8cfd173e00dc5c9828b1772015e3e88c24806f01c40048fdb0e1e365454c8b690dba16dc43a86a880132b2c01b848300ae18a4398878d018a16142bf800908721f541458e571c9a392457085b90baa2b64727860515c500de24180570c521cc43c680c50dc21b9407890c7031a43f40048d9500ca26a44d28b6d00563efc144803711861b0c3a184f90d71031656587d51b2a035402b86290e62120c3c686d700e2050487e902b218e06347e381cb021a2b44062800908720a7c03283330516351c6e0844700c220e44078861156a2b7408f830d0b6e1f140ee856e8517103c5154057828201c408786251d92002406a8d950faa120c032873108721e3434983250dca1b842bf8585021240f400c80210046085c0e5805705762c8c331828b11860d7a15dc6d708ba122c1a883cb04a20b3402f830d173e393472a86fd1ca1017e407883917aa2b4202bc439053e05047218e331c7238d46a28dbf0ce6051c0308c77017614043648e3d00be387414582bb19ca198a004cd950faa01c40a085590c52120c1ca87310c821e34004837f18e63814721876b0eaa19d471e8e450e1a1c7c44f88a70ff60d2402b8c77006632722acc14100e2043c31287d51bc6365424183950e621e343c4837f18e600242bf858518ee1dac3b68e050ab229943344d9580ca126c3904d6d94b62d646ca8a910e4f05fc62a4721890610d4844463f8e4e18fc39047d5a10e019424d87d490b32fb442c4d2d9a5a32e40a18d6ca07711b41854ecd827a15247e488c31d9a1bac36885ab0d2240ce2d784f30b95408636885aea03328ac0478aae9ffb003c0cc485f8906217c3c64fe9879a01441e54859a28e21627e3c019001e0432766c5490ab616bc30e85e90d213b26012801702113ad61928109042e11a2605c263181537766f18c7698e730741bf8e32984b20e45ea4c1d984a2d4452f841115ed2e1e5c3835e8abb0bdc078855c982f12342544be583460f8a136c19504da0f3a399c2f7206d1cae1c387330e5621ea461c6f50dee198a433c1c3037a00aa349c04b009a0f3a192c46305ee04240258c1680cb019421183248cd300cc31285610f1a390c2c2857f0cea38d471c851b2266096a2c3cc8318ea0a94639432580ca10e45f28c1d090601c4032839502820dd43988e43064a3f6c67d870f0c4a1e243c687550ed6))) (q (q (ReplayFast.packedGroup 6 0x1224078894b129e059c015828f8d86028414782e088a72af43ea842510861c6c55a8ae114562b2c23882e90302102c22983ac8ae3102c1d64559802200840ce442587062b2a146cab508e20ba406f8868838f015c0048571038e3b843718425134a26a432086810c521adc33186c3051a110c7ed90c721fa0b040c48bbe851b26a477086410d021b8c4d286290d6e198c59e8b5111362da42db81410ab22db43a187c3051a13e481386b1a18e43f40ce428d8ece181435841c780ae10942b88ee10c821a0431486e3134a26a435b842d106a198c14683ff038e2db22b8c057084a269477086410d0218a410881410e5215c47668009167a2d441c18495162611c436b8b2705d22ba47ed4571884a05044d282111dc2190434086290e52122400484a11d9a2cf45898471134a26a436b8141164e0dec17484970ae2059c3318b690da6037c6a084688ae310b4361828d05c60b740238276884b3b843208489042212748308fdb218e130c212816f06ce0db42b84ae981aa21a245ec80f0f460e74185489b890e0bea3bac41517121ed235bc487225d183e24384688577101c15d407188e601c414544b38046007409f43e788160f9a1c0c4931a390996239817d04ca1ed208bc7170b9e0e4a02bc11700ae3fe4557411780ae045c1c0860f00122b143ba8ad108d612cc203889b0fa220e435b489b95220a2c5ac44b394f2124423584b3095910f63f2843c8eeb121c568894f12960024562889b06c20bc4233849f085a2fdc7198469082a0e341c78a2b0276230c3638774913f05e41d445598ab240d21d5c3830755226e1b08287093e226229cc539017517462e88718910f0e0c20391008d6f30d45a8460f9ff2015e02b8aaf00ae183c53c46b18b963cd2307c05700122b1408b805708e6183c1c08bab164d0e061c081168c1f0e0424b8ad108e612bc259c8390fa20a2c570443d85162daa1c0c36d087e376a0eec47305162bc202bc43d00ae2ba457b849714fa11bc0048aed095e20e43e8828b160106162378c1a811743dc5a64057887a00241c0884300ae2a1458f8b25164e11bc2038b9f0959015e1c08843022e0bf4004808b00ae121c45e84b3125224b45468a91200211ac1c18407095e20dc41c883d1172136c3e8881b0f5e1e3c17787370e761ce430781b50c12413c2f98611154e13cc54f85b90e0a1c1c36b86670f1a191c38d834903ba0eb40c287b88c1f0024546892d1252045c0a08a1f0c1e2a8c2db87050e0e1b6c43f819b15e2221c0c090650d6e3602307ca1f151a0b9430744b3890e002423784af106e20e43e882cf0d622cd45a486f309661ba431284db01aa0b9c2c8832e8d6311bc25788390fa220dc1458af108de121c3748fd10e362d640ee83830966094441680d517010c261fe8b4a80af022c1c08843022e121c17d805708860c220eec383080e0772184c00906122a345489001154611ac1c184070b6e12b47b9889b1ed620dc0da859b07ca1cdc79d4309801211bc184889f16910c2623784b3095e037441c8b770fa20a2a02bc117090e0bec02b42e583022a9a02bc0090336015c5468a1f154e09060c08d8c80af015c845408b8702210c21e811700122a6459e8b5108e60b94379808b088609045b480dd059e16dc3f287eb117221943c78b6b16da1cdc0da86090ada17cc26a84f316c50906379838308e6269c4d182fd1fa21c6c5b5828b03061f943f483091172207443682ef0f1e0ebc39d87390bbe19dc887805881171bcc0048b3d16a20e0c54c8473134e268c08b82fd14be05f42ac860f16d203741678c150b6e1f943f587e90db61b641f287cf0f5e207439d8739029e1c1c1d4887d01161fbc120460f9fa21d840cd8d7a85cb2a640048b3d08e6121c17d8b69059e1fa440e87eb10ca1f3c5a8838310861f94416882116d6060c06e81410de616dc0a5814f022a0cd40408bb90d620b94364808516c6172c26a8f4485cb110c24382fb0c1e0b8c17286e30582407469446b1890e2dac17d8b6916a20e0c35882c30d9202145b185cb09aa3c6a358c48705f6408c307c4430f161e1c309871b0e5e0ebc12882e11fee16a42d785cb0d62183c8018557001e139a5dccb510706297c11b855917c90e0621e800907022a1458f8b2708de2eae61a8b9f90721f441458b2c94cb1f446454381887a045c1c090f7117b00245a6849708d612bc41c87d11552113e1458b7a8703128410984871fae10b40048a99167a26a437d84730dd23f4438d87290e5e2dac61f828b03060e04231838d0fd220741d78251089e0cba453c46f113f0374259489b88d612bc41c87d115e20a2c55446fb8942002454c8b3d16d211cc06e82cf0b6e1fac3e786fb029521d620a90ad0f691dd613080ab05c916ee124824b05b910f621e877515e60024576838315d229f4239811708f21e4c1f882fb14662bfc2dd817d08161fa440e83ad0e361e1c36b8c14897f1e4c21484be8eeb10f408b800915da29f4239849d08f21e4c17d8aff0b7603742db87eb0f9e052c08a8775160501c60c1807090b3066c0bf8d7a89e3010c085444f820a03cc43384f0887b045c1b6849d08f23ffa08bc43d022e3fe455a443d889e10f453c444f887a113c23a8491095e20e43e88c228fab0024562444f889e10f456846a38a261a8c44d41a18c4a06823e5c18319d5) (ReplayFast.packedGroup 6 0xa8c79246fb88fe013c02988568d531aa477f8f050566326a354c6a919620aa465446a985560a9c79c46a389fe19542e945af854238122cfc48104223f5c5cd846881fb03f41a344c58c2e16ba25fc7b1088d05961b780b102c2167c0b24319825a43ca17cc12d21e90bae35487e71abd0b9607186dd06321aa213ac4a109b1077607186dd1045044e36e881080e3001403889ff0cd22b12038c07108f612fc00282eb03ba09d469d8a03070627d4204849513f21bcc13d89f1093a044a0eec2eb00e211ec25f81dd0cd23bd469e8843155e2ad455e8acb15ba094c23882e505d21b7426241dd85d601c40028a03000a12fc4fa81dd13ed0bae7dc807084eb03ec1b882291fea117c193832d00a209d2038c2eb0cd201c456242e58de64132038c07105d619a453c407185f2374437d86a305f2356c1758669097e1c0c69d8abd0de609ec0cd82e500e11c0e6ad8a5b05f205f40cd8d788df70be46e886a305f20bac33484bf08fa207c0cd82e5156a094c6c846a385d612fc3348aae85f312fc17586691ab60dc41b5884314f22abc55e84730de62ad417c8aca898b41f418543798c2a42cc00342eb85d600144f842eb897e00144fa89ff05d6102420b8a03098a278a175c4bf05d63fe400289ff018612744fa89f90de6125c2148a0307060de2175c4bf05d63fe400289ff14060e0c24a849d13ea27e4379837984f6044a175cff9097e0bac1bc44bf887e12fa334c49d09b112fe061800506e627c421f87c488f30e0c146445384a62cf2212c1b705220ffa1f8cc0f196501b60368d6b01750f0621682872186119a1dfc0330d4501de03b8af315da101c57b43af8202063c11442bb891a0aea032c06518890e5e373872f0f0d0bee2398d1a83bb3b848638fdb0dae05e4862416d835a0e5a089c2391f6e068c08a83e310320cfa062c1b900da083202bc485172d001600287d5000a05b4062814105f611e40898d3b00122bb4529808f163e1bcc02b8b3504f630ec7188c891bc23a5a02bc479093a3562002c0c50782001406283af1136015c248846b095e20e43e881dd14f10ebe002814102da0bee7238ff906f9080606e83bf059d044e24e8dde814b127411c4057818a226c5b485b702da2a6423982cf01ba1fac3e7814f0296388c08a805715a2128c0898b6c80af2da42db8a9901ba11cc16787eb0f9e053c711814115a20df437d8b82800b015c0528dd1000a05b480c816d018a11e4004814118ee1ac400d8bc6814b03143e1805780ae3744004819b05ca35e2038cda91c26367a02bc0c506c611e417d805702da029422083f108a61c0c2128a7908e6077425f87e50fd61fa440a87af103a01c420482ad054e0acc1d78b2480e30bec25f866900e2080438d900f19dd08060bc82fb00ae11cc0ee80710fd21c6c40e878707520c8c18e82a30402344c691470388f2277c052445394f2077433487eb0f9e053c2db8adc875f1bcc24b833d067e11440a383af08a61c0a334c0dd15b912fe0c18ae080e301c457040a588f20d8c17d80570012066c17282eb014a31546b689c30de609ec6c38e131aed029602b8141132a02946bb8ceb187a0374542827b15210bae23c8d5c814b310405242e584de211c50f426f82fa0b92134c40917790316062816d0282129c4c940c582da00240628b3d04d21de400481410c821cbc394881284d300245468b4b04d2294c0cd817f1b1909a600483f1158905be85184c0818b05b40048141018a05bc57b837f1626094c8718fde82df08440b68009028211ec0b786290c823b8440f872f0e52386c12989730cd212fa0b7c16d15ce190477084bf0dae126c7dc906d02dd03160b680090282015c134837f16260314129826e84d3015c0048141105e2a0c23e8b1b0306356c587840905d61c6c3c486250e1e09a40878441033633ca417c16d00ae0024129847d1c36207e6878fdd0f0d204e5628ee10c8218a44c582111d991de60a08379000a1f52334cecd156905be38d847108f608445798a3316020e0c2058181075a207c40990c71fb605bc06a8b94897f05b4004814106f200143208d0f156a2abc1298e0488a71c6c5d4444d88fa126425f42f985d220ba175ca83161e2c6c1c1807082db0a7c0b641c788d60eb206bc2eb01ae0c3a0b6c1c700ae114c0b6844d0782002402b8ee10c821ca439784890c5208440a082f90cd1113602b816d08a6071c7238ee10c821ca4397800902820d843bc8ac508d6190477083610e361b5c223883910363f6c86380d502f20eb42268383161d1de6244862904220be62518fd71d9905b622981c700ae0f04004877902da07de235846d161505b6004816d092212bc41e87cf03ed05b686386b102da0e3457441f78c821ca4397849f042212247eb8ee1050e253c55a88c303ee2b7437582f919191de632087290e5e127c10884891fae3b8431481411d991a7634e86a10f1d1d1658f84071649114e0e38057094e05042298e468d871cfc2e685ec8d272f143bc802a8b6b16d40a7428d85d211c43d1400588f600120e3c1c7051a2b4217cc2f91fa507de22184890e8a059c34986c30eee07dc8634ae9885a15e2229c7c306f50a3602b90290c8212241cc843f1f72114c42187d5084a0a3455e4869a06616aa146c7d5218e062487e8fdb1dc21b5c434828d15b921a60048ee10582)) (q (ReplayFast.packedGroup 6 0x3daa322cdf71e3a19141eb8f628c8b3e0c2d98af317c62bba29ec3d51885114e0fa8097177e1b1c0af837d08a60dfa0fac1a10cfa19e433f87590e9a1d4429e8829202207d47b88efd1f162be47d741f58d8e025c3a8874d0eb2199433f867d040606840ad853d105240443228f4b0a2e07d2322cbd51e9614140208f650f8e3e6a29ec53d02b60684101867d0cfe1d643a6875117aa39a42828f650c7f2a547cd41f59d7a010412c825b1a5607d460d453d8d4e1b1c04b88b70e8e310c36285eb02b6068433f87590e9a1d447858ded1e823af47ad81e307ae0e8420d42838e46190c29e415b8eae1d447ab87510eae19e433e86c70342025c101815b02be056431d82b90c7e16cc57f415b8d4e1b1c04b815b116e1d1c62186c50bd606841018bbf0cfa19e433f87590e9a1d5c060837d06fe135c0eb8453005a010c15c864505063d9a322c5b90b6627ca141ce0d1f4237e48a68f2082b7056c3a887571f31056e3a887570e9a1d6433286c50cfe19e433e86c70406025c7c4850315ca1fcc44787f51146056c141863f82be39ea141c7510eae19fc33c86c7177e025c101874d0eb21994362867d1f12140c57287f3111e1fd4451828302b73d4c7aa8f411d66140c1d08f4f0c7e1c7c26a86450dbe0bf41838d2702b63b846114ae58ea21d5c3a687590cfe19f40d08f8915ca2bd257cc0410f8d2bd675980411e821f1c7aa4ae5812e068433c867f0eae2b940af81591c1a3e7c12c8d3495cb1d443638bbf05070e5c1bf40978cfa1d5c3a880971f121d443ab87590d8a19e433e8203012e3dbc0d086c70cfe19943a68ae505062ea457a851b19c52bd666b8e0d175e0e8428487c71f1e1fbc3fa85eb1082228c6fc871f03be190c455853d07aa22b47904ae59dde337c7d480330a123e5c2f58dff03be22ac1ea83d7115a3c9a141c7510eae1d6410180971ede06845df86c70cfe19943a6828319c2324c1d0804104b632bc3f987f5111e228c31f871f09aa191436f82fd060e1a5462942838ea21d5c3ac86c50406025c7b781a10d8e19fc3a680350a123bc46058fad11560f5461e40978342080c5df86c70cfa19fc36286650eb21d343a880970506339c64c8cc1152b01042ea83a117ca1f1a141c7510e9a1d6433286c50cfe19f43638bbf0406068466580978a26147c76e8f8d1ec607ac01983a104b622ac3f787f50fee0f5442088a30f761c7c3218e5b0bd622b478e853d00ba025c141814106660df46f44a899b8a096a3c2ce071c3e0a8c63c445385e21b1c33c867f03ea166c5c3832e85cb3cf42ea8f308343080c5df86c70cfa19e433f87590e9a1d5c3a88ee108060e5c0d087850c420b942298a89152a104c6204a95951a2d2407185b309aa1b746998f810d2a3d22544ca9515122d1407185b30dba34dc7d286951eb12a5620982531d9d114e2298b0908263962229cb1908a6104c585445389aa3d8a172cb1308a62ce45b28a9504a60b92229c4530dba2da2229c45309aa2da2229c4531dad080e5df86c70cf219fc362874d0ea22b9457a8ee108060e5c3c381a115262cdc5af8b1116ba060c12980e30dba366c1018d1895cb1b1c33e86790d8a1d343ab8751160e0e5c0d08afb15ca2fb457c4b078ea21d5c3a687590d8a19fc33c867d160e104c6398c3f04a60e5c3c28621162d31ce3a8874d0d8a19e43c2862116e531061298c3f9d963afc2ea8ec2960f100c1cb81a116822c1c59f8bed8dba2fb261ecf990bd622b470083d71e51309665a85d5197d2efe33c874d0ea22efa5f6cbed1f5d308e5cb9142983738347d383a11ed5305600d8ffc981f075c0608c0f03d6147c7b14c0f9996330428281e319aa17ac6384c0b8a12077c7cc85eb1c012fb67d585d51f152f966e2863e97c7187c3194bd59dd6141476e4b8788b2115436386c50b2a16745c3835f0e8e01fa5dfc47d0f0d2ef63ca878892b711fc231895a977711f46b04bb98b8618d25cac79320cd2bc63988af08e672e5429085151e850e5e243839682db10ac0b6411d807a04722e8c1350e650e461c885d0975f00cc706466d855619b22fec6290bf92eae2388ed4964311fc6ec47d989921f6203ec07d207d125624a8b20973f11bc5cf481193262044663851919b92ea67d08f870a3633825d3c47504412e7e8568220973701f427f4b978032003c08447798b0a1de21fbc3f70bd92e567a385091e992e0e6588cab0a0e32b25c0c64909fd2c967fc837495e3120c3c64ae988ba11541e54ae78042004c0864a638c521e3252bcc771c7a0aac70e48838426220a4efc46f0441264e4c98f850a123e524e1c993198e141c66749938a2a14847bb494fa026137c20e8687079d215e3148b8a84c7098c02983ce8df7015437d484789061cb43c645898c4a1622421c48117c60f341e58249175d20be31385889047092412582e0903f25c406d891e9027092440940f981f200aa02fc05f1c0d0046008800f027d206623f8a629027092c16d48119f1e3e7428a8cd68fab2e9c60247c588fe350a3d8c68309bd1de63418a5689eb351c726814519f90ace3bc82b30f620a9415884f485671de415982a909e91ec664782ab1d3d1de63bc87b105420ab427a47b19e220a8c65e47799d8a3a9c1538c948e1f064c0c58bc48e071c0c38782a505623282387cc9305563a92381ceed19ba) (ReplayFast.packedGroup 6 0x24bc0c1898f08761442289c2e51e6d14462f380b3041d142e10886291f91107e1c3841f0799141621c825f079d134e4e5817f12090b4664482a31c610b1e7428e4f0742383a161cd490f09009603582c7021626b401281878c463b7a085c61f0b7e18d2012c2c700d6247416188d3002e00942b080dd02162e740c342c78c422ee2161c65d0cae133c26885c70b52175c52c41878c423f22035c06b0586061c16384d3099e0b4428e8e6e89a7133428285111cc10b1e32b864f099a068416385051c690b1e2678e3685870b0c7418187058e0b5c71d42c389a6133416144d3899e39b2163c4cf1cda140432b864f0d96133474182c38a0e397a0c3c2c3030e144c16342d1899e133472d42479326144c294851f1ef106a628285111991061e16182d10352061c26785050a3a33443a6824713a10f061b4812f07810b46168818713a10b4616884cd099e270c66e84cf09a600b42f642d1899e06a42828cd3035217540c389ca848f133c26985ec8353133463d418783520b442828513099a091c5c6818685a306a412384cf05a22e3c0c342d183520b1e26684cf0a3e396a161c4cf099a397c7368509190106a60d482c3030f061c6e642c3899e13341618cc7199e140c66b42c3899e1334161850f0a363dda161c4cf099a3df42848f8e8353133c266911f172101ae267806b0585061e26884d30c5e1872035c5010cae193c267818700d639e4365875d053e00b43b4876b1cea39dc7368e4b0e1a147c63e82d11c160e840d4406b830e140432b864f0a1214140358e89191200b43b1876f1d363a643658e59053e0b441638e1b1c623e4402090791f761f1a035c1870a0a142428086570c9e00b43ae87690ed632047428e871c9e1a7c365829f05a20b1c7078e27008201ac1ec89430f8d061e28086570c9e133c2668e691cb61b2c3ae829f005a1da43b58e651cce397c724870d0d3e144c63d82c71c4201ac1ec90a9100220cc0c34247848e133c266850a8c5b1484771450b8a4a330c2858cc48a4b145c2828ccc848f147c2924245848a091c3d145838b062ffc3168e808ce7037468f462d8c5a3f2231fc7e910da177231ec4910959179e46f8009131d175e09786f88b0718c4606862b1f91149626784cd0a4a144c7ba453d8c92194c37541a98cea010454481a888371ccc5c142c385863a0c73d850d1cd90b361668d7d0baa3622166c5d90bae3992161c2c31cfa144473542c38a46142c73742bd8a8e19f443c42638c42098a073c0c701cd0a0e0af80c084c711f45de420b8c5621120f1c183141106a62ea86730e45061e34f873c812f161c15882ab1c0502160bf858307f900c624186211da500b63a8888f006200b41638e30805b1d443ab802d0062223c042809705863ca428f8ca6812f223c3a8802d00621d5c042863f1911021678e82c31e9500c63a8802d1cd21d443ab874d02b6223c01680310a02141404285eb1cf102163a887570e9a056c447802d0062147c04b808505a2322204bc7510eae1d340ad888f005a00c428f8ce705ae3d6a042c7510eae1d340ad888f005a00c42ea851f053e02141d0809718e20b5c6f640858ea2223c64c82d71d7900c614f85010d4e3e247d680310a7a338c7cc8035181617ac70083d70c7e22ac8a58ef080630b5c7ab402d911e056c3ac874d0eae1d44018802d010a3ca41618f56810b0b34280850b0a4a06a4141820b0bd602140f1818684170b4415e8ca683531b1c1638f1e830f06a42928c99030e0e84131805318ca082c81242cd9e460b0c7a8402d80621d440168e80812f078c04b402d8ea21d5c7448751005a142c73c402d8ea21d5c3a68031050600b4447841b1de20b347ab441b8ea21d5c3a68031050600b4447841b0a4a38341668f50883706a43a887570e9a00c4141802d111e32641668cb2812f0f5c20d8827012e210431e42839f5a3e9c29281a919cd00b63a88757006214042f5802d0109025e41488271142210414140859bfa380429281a918e100b60ad83d702b6223c14f8501012e1d5c3a881a909ca00b4029867f115500c645b85010bd6223c0ad87590e9a1d5c3a88085030e311c5f881e3189e098c0298049041600c45ef40858a0222dc2ce86a7152a003c2cd84ff0bce0a140424a95812e139245bc0970a0222dc02484e493e71d4470d48b7916e1d443ab8e890a2639e245bc7511911131e2639078911f140404b86a70d951b1e363888f1f32143c7d1488f8a2614947c946c799c6336c2858cd48cff19fc67181e918c919fe0f581e51b6d19ae67482a705423262332c39f074236e231fc51f1ead14f629e8ce30a123e2229ec5050a26332a229c96317ba269212bc95712b2101c4aa4203806644f20fac31b09dd06862a690a082b71d443ac8e58812f1d643a8867d0406056c22980971eca14147b140978e9a1994362867f0cfa1b1c5df81a1012e07d422987510d4e1d64101815b17aa1b7c322815f06fa0dfc607833305fa095c282863e84af3dec7c683a104ae1fbc3fa88411ce219ac20d853d1e391b7e28b850b1ef519167c185051f25114e0ad80970342080c363867d0cfe1b143ac874d0d4e1d5c3a885eb116e114c3a38c430c8a145c70680410dbe2f046fe8fa703c622aa36fc20302b61d443ab87590cfa1b1c0d086c50bd6114c04b88b70e8e1a9c62186450a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x128424f84b3055e0dec16d85bb16fe153405d42af81aa22841a3895e8553036c202824b049e119476c89068173127c1bd400381aa02e47ed8002827f126423d8fd6817305041ea82a9055e050409f80b9053e092c00a801d049e09241a2413f855e035409f80b9853e050421380df053e050400a801d01720b6424c84b709ae023c5c28fd689af03544088fed11f50b660a084f4855f0a7c0a08015003a0abc16c84d709d202e4475808f170a13d42b2c499096e3f5a27ac29f06fd13a60a08427884e0dfa26bc0d5027f3f6c09f42d9853e05041258015003a093c12482d9068b1e1423280b885b31284109829f02823f5c25b8b24855f05041ea82a99c6602f61258e1d0492381412587f1053e005400e82a318ee13a416c80bd01720fac6df8e3b0a0207fc71a80671af219dc3ec4003868a243406e897106a60a7c0a08015003a09241258d49017a0354154829f0282005400e82490496352405e80d505420abc0018e28868b037c06d8353068a247a1a9c24b049216bc70e4345853e050400a801d0492092c6a480bd01aa0d14154ce0305523844001c4d707d6153400182b8868b0a7c00a801d0492092c6a480bd05420abc1838e291c56135c2a6800380060d1209fc29f01aa05041258015003a0924011805f0f0a135c1f580bd1c6639242a684f51c9a04fc2b28353068a207a450c95101b6242a408c8e101b623aa1f3c38307cd02ae055826105b51496143901a848f091c6368df103ca35ca123c24718be077c6d6424783b6076465c41a980122832068c247102214940d48cc2813313cc04c40b5893a309c05283b9042611f46b187951776130406880b48cff0064007867e911f03745cf488d8dd222ea10ec21d09aa347a43dc48f05d521e62e090b48eff04b411b4719894604ac11a467f9052049c11b464f8b7e18e2200c47b0c46282c200822c8a9f173c0df85f0899f3114009858c8803029400b83b887b713cc2f7439185e20e421adc2f106b60d941c8c3551faa193c193413585e203bc09a9036859b10ec10442cb88de229426742c789aa15aa0d0c033054601748a490a8815b0f6c1eb8f08814737ac1ec8de480cb001446d40038d4a0b5c33c84010d9e068429f80031b8e019400e80a310f63f5a051d13f0075019636786630d9e1be41a987291119000e16b84010a7e153c352867903420b2c36782bd0ea21d743b58dc70f261dfc3c0837d21560d4c2e8800310f24334032803b1fad019633183910e320e3c4bb80a300ca08d4117819b208602b444782cd1b063724163867e859b0b34536488f9af6393c8a78dc0815b35f46e18e49073e19fa051c0ad014600aa446d0b70f1221ee190847d06fd21e616b84010a7e153c3528679034221b6866905080071a9433c81a100060b5c200853f0a9e43344f99050806b00d428d805d1a95005e065804b002d219e7db8455045d1d664c2817d1231194e3298423070e195432487588d6f1884244822d141643f47db82390196005a1cbc4870d6e0e5c3c586e30cc5218e0be84151712086a200c6a508011abe36786af0cc5211e26e81030b150d2e2df90c90422156c30f860b0c0218341a5861d1f6e411411b817509423042343c61f0b9218e2027c04f0ef2139c343878c802f005c4464843802e210a40cc017103120d600b88468e1f005c387459f802e167a419c01710cd1a4e00b86929053005c5e74827802e3f120b3c01702cd1cae00b872a9003005c461413b802e04ea3dac017178904c600b81308153005c0544759802e21ea2fec0170bf91cf600b88348e67005c87d472d802e1cb2391c0171d6d1b1e00b8fe08cc7005c331402b802e00aa353c05d0cda080a34fc04909c11a162038c168cff076c511420380ba080a33ec0bb008a08c2146c39d051a20e22c7c3a113090d2e00b85bf0ab6188c108861d0696040c5e2817182e23f3422a822c8697188c2c7858b0696417a10ec17f043903e6129830c81db005c07680f88cbb005c07a90768caf370463c81d91af5193e00b8685223118d600990548c631b74541462f8f6a0a2c537458388d63ae2268c89b0ebe3f42014c12b21e900964368862802f00a40128583002e13421adc2f106ca0d6a2f3c46b082a12b229dc4a31a2913462d88a58899f11bc31e41fd83fa4182266c0fb064d0ac661682a305623caa168c2d11c3502d605a84688867341c70a83071d1d05be0b780c280b714342938cc2803f123c25740178cae197437c8017099e13442d4835317ee3f243108028802f195c32e86f90866193c267801f002e133401486310b8618ac2df8fc908b62fdc886878b0a7642141b0910b00b5077623a81dc8a1711ec3c98d5c8867009401444318a2a33120f8c3fd02fe07c220fc7310f261902035c0fd1baa18d2014c0290a1624ba014c029135211bc0358a65043d0a662488d5e80531e4c038802912ce0a643c9843085330e542f340298f2600a421a829f08ee0e5432784330bce030c22e83710e6209ca014c435053e11dc1ca82190cae00a400f8017120a06642f39031053210d423b806b1af635dc20882a9133636146ae875d083d134e24e872080d718bc03584d288630dcc21880c28c6b1bac770462f973224ba2ebc731079b120c1e6406b80d618244e8451f9c9631e428a8e508a231e4c002406b80d626e40bc89cb218e) (q (ReplayFast.packedGroup 6 0x10b44c5892b134a265c31783a505110d4e0068962868f09241a2824b1aed0d166ba82a318a90cc630f864e85b7060c47042d982fa248a157c6231771025e04b85871c520a8c7084001849609240008e471c663874702875d0ea2390c8888e44851b110c220895884ff368c6d285d51b4107c60588812801b00340f5c7911acd00de0bf8181122100367518651002a182c27280270c1a06743c8801d049202ec358803703d623dc3ac88d1123235f46758c551aea037406d808f001907ae751860d004e1ac43058015003a02ec0f586590c0213fc32884e5033a09240f888f111c2060c13f41f1849207c40c0827f84fe35fc2848d7c84ff317462d8c570a0e31843b7876318b20e8463141f1919a2444048872683d73a8c0138601002a18340ce860b0f22188400e824911fe261c4d78941016a267c20a8dcf0176235c04890470ece31e20ddc091187106ce2fc81f0806f00540118109113600da09fc7911b7502f62e18632816f1e8c89540a988e621d202fc05f0816101c47a405f91e2103c4c14003802a009c127824903320f22000c24f0492017c054871b0002120c1e54001816e000c0008141126e084c05e8015004602e47eb810908fa30a205ec0031ff224da05bc00301521c6c02f824909422ba449b4003817a02a402f80030002050400a802704920e5409f80b7036606ec0f58455033a0aba0f5c24b049e1d1c1fd41bb82820924000805f015206cc0118015021a156c08486270422009c3308d4e836733dc1d08cfc827f02f402f81410496005400e824f0176119409f81bb128904fe02f824b049e02f40a08015003a02ec232824900be02a40a0824b049e40e41fc8499091624cc49c8935027e0e841bd8e04827f381c1468552817b02a402f800300020504124824b05b60b8438d829f002a093c01186c9017a0dec199849f0af20fec2f587510eae04fc3208108827f092c1248cf719f233f46808c5119fe07ac1df40bd84960054127824900460f5424c83fb07f21d443ab85eb1aba11ec0848cf719f233f46808c5119fe0e840f584c68153017c00181410496092405e8499093e0514001805f015202f424c849f0282092c09f83ff0e9a06ca09fc27f0282005400e80bb03ae0f54000800300be02f42508455053e1964127824903e606ec1e484ff027e0abc67e8ceb19fe33dc1cf84c6855f005401181090662043209fc24b0492387c701813f1aed09fe0a080bd0932127c02f80030d9206ce1bd85ba828b0dec16d413f873e24da05ec0a900be000c000814104960054126824f00460f541fd83f9017204245ce846919fa092467b829f002a1d3c3a68d011046340c05e8ceb078a07cc82040bd873e1a3c0f487148173093c1268211091211a2054ce430282005401180011a12042409f8c09091202e47eb405f885a000e0a080010006017c4a883d5085213d405e405f92a2092c00a801d0492008c0a28109021a189c054805f0f0a38cc09f869507d642ac76d40a9802a008c084810d12a2092c00e82491a9204fc35a896f0776104c4b540038002093412782af03662e740018959093211f423440038002000c0d98cfd173a0abc0a086590ca2198412784a719f60dd424f80a91fb6120c1248cf7002a009c4aa839f033e33aa0d9c0030282196432880150cc2093c0118109042206cc719813f06ea127c24480a88367050400a802302120abc001813f12b209fc4988015049a007401184a10366167c473841512a909fe125824f04fe0fe209fc211027d0abe001800102820054011814502120844140813f06fd0a061a98e32828b092c1248cf719f20a8467e40038002000c0a0842906fe33ea001c141002a008c08484890282005401181090852084432c86510cc2093c1ea8003017a05141ba40038422000c32c86510cc2093c4a98145893e02a2001c4290282005401180010666000c084821105d21014126824f07aa0dd405e895908da123c2a98837105a0514234827f894224c20a2c2491c0a08942408d7907362552001cb9d19f615941ba40018002036c06f80d5000611542508907068e24f2001c00101b60354140821305520abc0a2800301aa05047ed827f06f638ca157c00101b603547fc82819fb6241a13fc42d114100060018951085a00042508932800300040a28bf902823f5c719847d06f5000612481451c0e00e41258e1f17f2000c4a886590ca2198412783d50666127c2bc80a907f600043fe901104b21ee472986750f06395a000d079050209fc7258697000217ac728853f18f105160a284050496093c49982130942119447582af055225ba157c41512d600c44b942a988fa3f5a0a2c40505520abc0a282490292036c25b41cd9c7e0c1c702414997e60c1c60241458552101415781450496093c1fc80db0282005400e8027068a16c40a480bb084e0b647eb8213176a0734279913e82930aa420282af049e0d140a480db049a12ca1a2c34509ae036c06a865f0ca21bac7ed842710223f5c0488bff0b7a246226bc0db049a093c259cb8509650d1606d81410cbe194400a801d01761bac2138fd70b7a2ffa0a2c0df01b605140a18345096f093412784b388d2109e241848908fa24444088415122d0d160a08015003a08445c28bff123e16f405d42d997ee3f5a157c0df000603540a0824b002a007412484550932) (ReplayFast.packedGroup 6 0xd20ffc1c7001a3a5c001828912de092422a83011d1d01760e38e970006092470a811d0512122c22a880d106e224c0ff8257095e25bc02e86d706031b74219899d02ba189404dd107074901761248e151d2e01947478701061e1c143bd82a501aa00e42d88e9312b20b6c72a82d3190a058c02e8527022a19b404d42db849e092420283a10796260a12bc2491c2a0a240e3865f0ca2095c4b78475060a245c1ba8e8e84af071c32f8651049e092402f844708da0b6c7ed90c701fa10141e5815d03aa1bac4b88e7f1cc6158c74741ff912620dc22584af12de0ba418089790e020da41528958823b197c32c824b1b8e38b202fc46d08de2432006ce4707b2115414481c70cbe196400682a909421be402f8e3307f204744a9405f80be07fc398825683ff093c124840500be0f2c12b41f18cee00d2006c1f10019047612582490ed61d843b687550872047416f839f03fd0036144800d134907c672383d90512071c1fd81f107fd017e202824d049e017a0f8c405049a093c49a8931093e017e00081f11642017a1ffc3fb049638741ec848b038e01942238837117224d4097869d1a8a018c82c43fb8666197c32c86f907f31bcc72043ef80d60054013824f049206646c68533006d0f66723824904960f6414043eb849609241ecc76b0fe10e7e3148dd5073d0d161258e3080d7071c32f865100d5071e006806511b502762038383038d0196006894b0282003403283450172122c244862905120272056c24d049202b21a2c00d051224ac4d2846f0012262c24884af10721f441a243798f260de2144c28907af00344a543c997ea2ed419c8c06813b128c250809d12fd0b3e23982ce878b093c1249098877f13cc43643bb88de218a161c6f312f1074e3018d97036a43cc2ce85f2833f0d7c1bd400d8062003204ec65f0cb20ccc37c824b047e09341248791134a23044cb80090de6262c2358383080e12bc41b8839107a0f9426d881b0f9e1ebc39c873b05de0ba44e68973033e1c1438386d70cce1e34197887f0e361d7c3b080d50f6e0eb47b68f15013a053a0cfc5b10b7216dc4da83ef137d02b6374832e8007197c32c8dc708aa0934124836f015a000c19780fb02b205743c88455049609240cf896305661d8485e878c833f092c00a802704921dac3ae8ae9033e0b0c0e98960874b3a3c73f86ff1d150d4e379890e8213092c1248e2d1c2a0a94745400382120dbc001815f014624c2001c109064602b41b2836f0cbe19646e384b51baa19642d68163003a129400180b309fe0c9621783248007058c2d68015003a009c05f853f0332000c121c0371b0e361437e8d8083e711bc10f410989420c8c36b80ad06ca0dbc32f86591b8e12d42458dd5021207cc2d885c702be090c3798705113a24ac22987b31055090e051895283e708dc32c801d004e058c2d681f303a202cc27f41f3802a00740da84f3017d0426125897912b22644379827b1c5902b61b7845502aa054c1268249015a0cba051c24b0492028a056c24b04921dec75789630147025c3b582c28083156c0138661201a042c12185a70bc6174a001c47f0846000a01ec4210a4900b609685c71f81000614f86510496005400e824f0492008c1a981d7088607c42dd88130d9200041ca84e5007a210c57483cf03e642541fc804101461d440ad802d1d7a3d6c7a588911ead010600a8023021224544678c1912d900f612582490eba1d347858ebd1e823d747a583d90cee01043cd400186a6110c2dd86c910260a7c12483a5000205e401e83bb0ea2047201ec1d7007a02b40fd8772874b1d74723400186a6110c2dd86c9049200043a8815b005a3af42c78f5a80030d4c22181f10b76204c1258d7903e60ffc0518001119d0d4e1d2835287771db43b485ba86a70d4c0138015032e00dc6bc411d9c0a390c7228e3b1af219d438685d9074e1c9408e43a586a610e4241800286a7005400e802306a610e43988842873f197c32884890f1a0dd607e86ea86a7009c358434788de42b461b42a98496093425182a885b711ac236896a85b30ba437984da806f00dc16d88fe806f00dc16c89868457036c43140678c5208aa01ecf41049609246f68f0b1d7a36ac03383d7073e00f484e88ab1eba1d347ad40ad8492056c01689850cca3af202fc05f1302264420a88f281470d1c05680a31bcd02b61f080ad1dfd0d1e79f80ad1bd50d1614589c6851b0934127847d051907fe00a802703fe065a154c12b06a90a365fb84688513084c24e82a883a7074c144828d068a110c16dc2db11e10d160e98289051a1944125801504920b8436484e5068a0d1c72b85db1c910d1e006839f13150d1670b85db1c110a361258249068a0b0c124824b012e1dbc1468e170bb2383a146c24b051a38bc1518c86868b25540c1890a851b092c12483a70bb2255404b876f1c4e0a8c6404289849609246ba8d771b120d1414488e712aa242c1d083a5051635ec3e8842f051a20e460b8956851309241258d77068a31546ba80331b120a2420288ab07420b841ec88f11b161d5c10742899b1209246ba8d7b088610fc21688f111c223d447983a505120a2a0e9c24b006e35dc01b834706a6092c1248d7518aa3624019805d06ea10140e987c705c21fbc3ab8841109e362a1bac0371b1209246ba834706a6075c0068d7b087e))) (q (q (ReplayFast.packedGroup 6 0xc0e3801d02a6156c2e08037006a0504328801500823f5c3c0858909ca009c33080990ba615da020c5610ca2092c00a824900762fd45f98bff170a01040f884e517f50106280824b04922fd45f98bff170a080c3db8ff10d322fec0b485310dfe300a00ec0030c4a071c43c8781003a01047eb82131271010600e81c70006010409689388083196432f8dc7020e071a00ec1c7000617042ad865f0cb200746e385ab0cb2197c00e8dc708c2071c001862510f217040968041129500760e380ad06d2000c31288790ef61e042e0877d0146158401b803501723f5c02f8213170a0fd400e8beb038e0504328824b002a09242578b9d18122fd45f988370cea0324416839d04b61fdc3dd82030a021392056c1c70006028c2e080371795028e07f80ac80070a2401a8003014600dc059834102920ddc7fc89308293092c1248761189102ce01a8003038e02cc1b4895912be254448580c789220baa059c03500061e441f940038146071c32f865904960934127824900060d941b7860f090e254c19781530df20f22051c1c70cbe1944126824f0dd6000c1b7860f042624c201bc1c70cbe194401b80b30dd60dbc05140b3838e05640aa815f006a050432f8659049602cc3f0908f17ea2ed45ce82bd00c6031c60186970df20ccc82e40b3806e071c0ac815502be0fec32f86590b5a371c3c08fd6806f071c0ac815502be194401b90b5057228bc85b4037838e05640aa815f049a092401b845b0076138c19787d5173a05244b84037838e093412780b3038e056432f8659002a009c7ed80371fae371c05182d30162065c0cc83c481470a240514197838e05647ed815f002a009c16b80b1032d00de0e381591fb6057c01a865f0cb2120c01b809b06d20b5c05886f9002a009c0cbc1970485026e4af86dd12a100de0e3803502b205540af81410cbe19641258d051c56354c06387db01361be41b4895f12a2038c4854035851200d43c88035053e00dc4a540b38006183a051c3d7006f071c7fc84d900060dda01ac1c7049609241a2803502b20c7c19182ab01461d943c34035868a00dc190829f0cb21944125824905621b2c01a82d0814719ac78c8ecf0546330201ac035038d00de1a283df04920934197847f0146071c14f824b049200dc1528e1a806f19643288015004e1b2c0598036868b0a7c0e3865f0cb2194400a8027068a057c0aa815905621b2c059853f0a8e42dc3be86eb1fb6100c01bc199006e3632158c2b107f10a9674682a51c610fee3288625145e1df21fcc2491c350d16124824b05a10ac6158834487ef25a4175897a87eb123c49a43f38cbe19643288661134a20fc4df897f10f624aa158c2a51d190aae1588c2d1d5a0aac77b43ef8c162ee2051c24b0492028c16843df849a0924242832e87bb128c30743d9915a0fda0b3c79308fa059a1e3c6250f190e963c88534873f0fd41f9846880c3018406387a086eb2b9c35841fb83f6133a1adc57d10a90d3e37e86a68687003c009859d116a08da1a0c48914c501a6009800f03a100fe034906b007d0c3e24f836521fe0c3a19dc8330a910c3e24f82f106aa0a44243830f0e4608541a1430f890e127c1788bf7203e0d6a0fcc42303f10c16249833a8607189c42343018a3218b2056c48701590b6e05c86b6857711c445e4257984e2e8211fc213176d07fe244866e83f3127c395416b891e2f5a0b1c46b057504762358886820f156c2e085aa80af12247e886e9020e015c1e3884a821312245288ee081cb2fdc126824f001a183a02ec485099900ce32f8659001a371c019403581660fba019c00d023a092474b8e1500660424150876b1ca900ce0e3800d1d2e000c0198c8502b2341c0af8e7f006a05546aa80c70492385401c811d00c60c0402e80650916115411f824f061e026c3bd8e9302c60c0c0ff84af105a20e4182839d0fa21fcc3fb87c101ca087c0bc816b07a222fc3d341638072058a04dc2490866254416b83a4806b197c328825680673a5c1248e150602071c0068003023a019422a865f0ca2005401182a3006a071c0068e9700060a2406a8fdb006625bc0ff8475122d00ce06a8fdb038e003408e82491c2a3a5c001803305460c3c02e848b013500ce1248e150066003408e82a31d2e0c040e3800300ca197c3288d5502ae054c73f8d0703f2032412bc5610ace1bac74741f9838e00346aa81531fb60d3c02e88151d2e000c144848b068225e404dc09b00be20b2064c2ff0192058e3ce87b88137092470a8033001a04741518e970602017440a81c70006122c22a8451089212bc41e87af013635541a0834f02a625a46838307060a1c043f7884103f1026e1248e1505463a5c18081c700ca197c32880150046058c01acd0702ba39fc04d86eb02223a3c31490c70f1a075473185630069026e0ae8e7f0602189412b809a82c704540408e970492385418081c701aa058c2d882da860319c433a83011d1d0c3e17f833512a20da44b442db8492385401982a31d2e0c1416d8706860b096412d8e8f073a0c063bd8e9285b71a5c03187ef0fee21043dd90a910a20f7c1ee85010a2a3a546e585eb1ce507fe006805d038e3a5c00182491c2a0a24245845512de07fc3bd8e9305b63954180895906d225e4174882d073a10e44c143018ed6042212bc56102b216146428e630546) (ReplayFast.packedGroup 6 0x2532012c00d082a102c20b89a7133225943c9844d000a0dcc46e4019801a009446e89c9218e3f6c87e81790312035400c89c101e202b44a640198b6e0062012c00d139218a4264864b12ea431c7ed90cb02f203544e085dd0dba0092112cfdb218e13241128e4f1cbe3a243b082ae844b089411382bd0ef20b0e770875f06810af6264814d1c910abe3bc834085530ee424e8fdb218e005c11c42a58c5204b411b886721fa03a4016425b8b9e06fc0c690e4836f003449641ad835a06dc076424f824208da093c0a30efd048609381210039092628888dc83ab431c7ed90fd01e20ae20acc71b1fa100960128572809f1224314804f00ce014c0ea84e70d060d020a6c7670eda1e22098c423049100662648018801b00340a6813f0262093c0ac800d099218846b1826300621b5c38d89890306177c43788650ad618e42df89bc849f1e5c0064159801a1e5c2d88824801b04fc00689a0829b04fc4938111128d04c609f89c482170dc467a40198ada00942ee400d82160064306824f0b8e0f4c309861f05aa056418c800c8033042c0a680190f221a1a00cc1310032093c4d58921055226ea0f8c7910c650536085801911fa172430f90e7120104c631185c721ce006486589bc82170b4c18f8131029a042c127801913560c84168414d8032042c47e413182620b4c4728131049e24ec18f85f702620b4c12785b901220af4157885d01aa1f4c0a6811505aa16fc80681f104b631fa098c31f05a600641278131135623f42dc8091058617dc15e82af1376217406a82a50fa624840a68623022a219a161c01911fa093c4d582c3064317e44dd42c3803223f412782d1135504c618f82d30216093c19081310bee093c16185b90672238c477848f0fda134447642c3858626c219cc5f70b7e187c04882af01aa40342a18d3918fd0c862ad861f0426152409e857503e21bdc80a8b9a863f0b4c00c88d5118a232409888c708de124425788390fa230dc46c42db8f22226a169c2d309223fe400c860d021625f437982db124211bc257883711721e3c39b89bd209e18440e942db8c1a061a16ac019127d0b4e3068019021624fa168c1410992132c0488c811cbe096c73642c392360a9447c42bd8992132c048852a82e3188c3068fdb218e43f43c880311152067414482370b3205c2158c4e109be003c5c042af81221324265814f0a56216c3e6425b809201cc05d42418e360d0200cc62104b600643c880311b1e244c49288e30336090200cc2af05b6128c3108561094e093c158801903d643f48638fdb0912084c26484cb06f63f1c57381f90b02026c867855f0c3a17a40278f42803343f48638fdb0912084c26484cb03120ae4027809b003203a42af81b506f618743518f428563158426482b08573062405642b19fb6122431087910f86013c7a542af84b6242431187911a7e251a12dc24f04b616cc09f89b284b7096c15781eb11910abe2b086210f22363c12784c9099639a47408e791a7e0d0c27042a98bf20a9212dc5b704b50a96264817f0c7e30da146c38718650a26311863885031e4431c425b899219cc5fe424f8c420fba126c60b055d06861f081a0849700dc11a40b789220ba423680b684930e1c1e6424388d605f4600423f831203b2117c36108cd08862bd87b08407156c313804102e308440b8861c83f3122442b41f18b7e41120d4c1a91685055e2e58157097907360e68cbb05463b0a0e6c2a1054e324a0e3c485045d065e6bd8197038e28640c18a60838f05f40c08a9a832f2a1c526817f168105ee367902082cf0e9c5d840018002059a0b4c0010675005e000801682b3000433f415580021aba0a4c001072d04ee0008652826300041a5411180021002076c0010cb9039600080ec8193000441a40b980021c3a059c001106502b6000869281470004414409b8002209a035c00103f10196000880080bf000411f405d800204ea020c0010f6900de0008130806b00042fe403380021cf2016c0010e6500ae000872c804f000439140238002198a00ec00100550036016812d21aa16a2000c0010019000e114845504710006001801d07d6000200ec0031c8d003600182810003003400180e500010036006806511950036001801d1216003405c401d803a256449880030552254c247802301ca25441748d5f106e20e441687d10492000c0728e051c8e25441278221043e07340bc839b0f021dec1e88954803b000c00e89308047000c126824908da11bc4a8805d1215007624e828c802b0ba45b84003800600d400e833112c600540e3801d06d2156c2e0865f0cb21be42d540158006071c00e85c11d02092470d824b1c6218941988035028204540aa8153191221e4685877d002a396416a8e8d0a4e0d3a00ac24b1912092470d840505c200543c48e9909060e844c54015981a194400a87831fae00cc34d817b1cf1007612580031c6230341448035038e00740138fd7091600cc011812d0946355c161835306720fdc1b789528047071c011836f1261008e00e82491c36197c32c8651002a198401186eb02223a443c58d0b0c420c1c41f4027800600741248e1b051200d40e3865f0ca2005401184870dd604447488d0b01360c1c1b489710ace0fcc2e38e80803b122403540038512000c2ad81c70b82197c32c801d02a6009c6e385aa804f)) (q (ReplayFast.packedGroup 6 0xb020e4c291039221c208bc11708d1035e00e80d701a50e6e179839a886717d43a985ee87b7181c1ed4431870605f42b8405d88420172213c34915e10a3e05c828e87bb0bc41ee4421842a14da103c04900a6081a20cc4870d821d741a4878c8133189c04c4401a19a17d21cfc6290e860e7c0a4439387261954426428d88460a321ffc6110be10fee13383d087ef336418084311ee90f4e248849709290f260e2802d0d8e034a080c0ef02010f1680b80450aad0ec636086c500450e8627c87430be50e7e39f874b0681092e251824a82030404016439d8c26034a1a0c34906810e3626285ee814310dc1b0825f0142435a1c2c46b0d090ae60dc82b881af03bc06b4377871a183a0e3c4850c22173c0e3822d020206721a8c0730a710d2e27d8f3a806f128c7db8239037e00da1a2d0531f6d0c0e04d845d21610b3613d83e2858313ec2f942b9835e0072147c609059908ae12d8c13013601040e2802d0d8e0e6a0f7c609075e43cc0da8f3b0a9e413c03c8611003a032c0e34175a1e2117487981b5026602b415c90b0800305d402c90c70312075432087290ba63b043e184410c523fac7e19067058211f4108816f00021604067861c8003110486381890c523fac000828f057907563c9805882eb016420f86b10c522e547f5817515ce15fc3c981fd0c7200120bac17500b211f43c98d5d0c523fac5ca841f0582431c0dd86411a760c8c061843f0eca2f1c14a8357155906ee00d800f033905d63148059093a43ac87e805e82e3436c160834080bf1ab402f411fa17e18ea02cc11f00b21e44198411f83fa016408f81710c421e4405e817509223aa41fb4175837612440ba41bb806212440c28a8b153a06ec55241718c421e440b88d8f145200c43c881710922188405e8ac315be2b5c0ddc46b082a060425487e3037505d60188b4701522a820a3c3d31109047e567805916ce07f408f8a9701ba00c459d82cf0fd61f3c3108ea90f2229741e283a0823f0e3c02c40b7870a02da041c46f06a101660fe805915522db40048b4d08d6124425788390fa2113a02cc05901063fe457140d782020072041c1fd165e2b8c04181d5163a1f7c5bc4083a18e063c1bb8fda80b307f402c8a7116da00245a68b1d08e2020c1158aa881072db40fe805914e200245a68415088e20ec0438837163a020c5718c1f0ab616c42dc8b75060618a41088009169a29c430e8b7b0302035c5978549027a15740ba904502d2304206bc81500122d3423882e90de6005426d8115028e2d6c0f684a113a9020e5b681fd14e22b8c0048b4d08e218a41088415088e20ec043883d0f5e1f3c41c8861101e20dc0418b790ab6035c5978549027a1a445bd834103021b5c0dd870516ea1bb47fd40d78c52084440a82e90de6005438284db022a1b5c5ad834109420d2a041c0df0dba15bc40283c90296053c0b580d7061a1c1438486770106047c378888b0d7d07460c081ee80b301645714173884614b202ccff900b207f45388b6d165e00245a68aa9091e10541a38b7a80b32b8c5b681fd001201641a28c1f14e205cc24384a304220bc480f8135027a15240b4839f02020d7c027806700ca0144113872f0dce1a320b9c21105e2128c3078629027a15240b981d1188a1c4c1c9807b06821c5c1aa835f0c3a0d841918597088a0e7469643498dce1b8c011405983fa01645388b6d000a2cbc0048b4d091e10542f3883d0f5e3ecc60f86f30e0a1b5c1a087611c6501661be829f05fa07f45388b6d165e00245a6849108d610542f386f3106e20e441e883b1172206c43587af010e3ecc3c78c1f0e0a1c1c36b83410e362dec0c081bb0bbe0ec404e88af069201621fcc42d0e6221da1fbca1d030a29a21fac6dd0e090ebe24283ae87e71b740b543eb881e223a030c3eb0fdd0036006806087df00343d543eb801a1e621efc00d0c8d0f5e006883087a7003443e43cd812234321d1c3a31d6240321e4c0910b690f16048895c87432d8405ec60b01790e7620c841515d50e6e2af8fee872f023c659437781de0ae219cc27b081a3bfa0feca130f2227bc509838f13ce18841bb8a05092207f40548338871f1e440b8c1711c310dde4f780b514250d4e3cb833083fb363c4f040b5893a11f43ca80b503fa415a1a7c17300f607421a5c69104690d16178805706c222321a1c7951a750ce601889fc84931e5c6ae4019871e44b2006c00d13920ce44818249134e00644e7834309220d1c0548405081e26341468998868700344a6433b88de30d219cc00d129a273c18c88dd001a09244d38019001226342378491095e20e43e8828b139109260068249001a19a44a642d58f2601c2157c1211f6d080e2e689768033003400c894c813308442de855b0132187418185cf00810066006892d1fb60b54025800d125a0ce448189cf003203c40168203046d006600689c90032273c2fc89b7125a1324265804f055d0ce6006892d05aa0624025800d013606d44e74321816608d218fc02d04690b5600690c712590b4e7e5809c855f13cc72d4025891200942a582af00cd0b460dc8fdb057b03c4081801c81db03b47ed42278cf619e41a0422589f617ba0dbc43b079d010e065820717de010c00e402580a6200c7588340803306dc00689cf044a0064481800d080a00944c6841f134e103c4cc83871866) (ReplayFast.packedGroup 6 0x1244014809f08de12ac41b80b105f205840938821102a1bcc13d84db067e114408a83e3034608da058c8211172121c55e86f30f1e2b8c39b83250c122b2c252827b09b60b9c22883e303460e841ff85f10b9a109c08b409f816229e2014caaf06322c0a003c4910242027c61080e3095610140038ff905b9001e0148ab5155e1b742c1800702da2b12071cc2110723fe440787d1156a2abc53c86dd01c603e41868223158a09440bc8731036d027e7ed90c721b2062407680d502f2027c03b8165022606c438c4113956a2abc0898ac482db120c3988387089a09cc18b8ba282cb2c3c0b291290aa505965878af3166a1b7407c409fa18e0624076809f1fb610bc21281650e9e1d4c3204165885e06b41064121824207140b683190315058618c8b5a824f0c6459740b186322aa2055c491157a2ad456286f308da0ba420384db1165008605a80b1024e02ac7fc8acb1baa29e42488021158a101c5cf80d5025e0a6a093c491024e3fe411741279fb6431c86c8171050608fa058c0b5088602c4143836f1baa02c40938abd0efe04b40d581b1004e0582093c36f09221bcc720816501aa03dc0758083024e29e2143c121038a05b40c58225836a312a0c5cb1d03ba2aa2090cfdb218e43f40c480d501d204840568abc82430fcc0568ab481df3efc24383a104d60d24112861115e1028623780ee80431cc405081210a0a00840c5422f956a0bac53c41c582da2ad40ee8a7882db2c140e28a8481570d94143816d045e10ac05542dd955e103456540ab8252048c055801c82430d941788120853702c41b481608507027c87041938b662f9a0c5c18b03260072090c0a1024109c637786d905de1b320e2c1dd018e2c9a067c62320e9033651682631ac61a043ca862108fa160429e86eb019a033c32d86cf053505ae7729129063d052e310846881df0a2c20990ac816b02d407781118f2600144f18669145503be05a8a5f14d605ac4f180090b6e294c2358491030a12bc50f883d1fb643f43e780d50296045416e811101de08dc0168a7082d702d452f8a6b022205ac51f8dd5143e11bc243849109b21dfc22e845f095e20e453887d1037e07140f9802702f204940168a6f0516294c39883fa82d7124436e82eb143e3f6c15280d502d60c2a088ca2b016b104408887950c4234fc05a82631ac611f405e86390c6e05343b180c306da0c741419049144104466b182630d021bac367803104e204440cd834d148a286c5278a670de6060c6c3434d8062066c6b8810f069a0d7c51a8a17146e28f4379818319e10d7e0188d630dae1e5431080bd086211e40ee8a41148e3444521411184e2358c13186810dd61b44367865b0f2a188408842718062098c6b186810f2a11f41cc835f04e2113c0cd810f08ce28ec50d8a4f14ce28c44ee818306e5119e1af844f021e00c4233834d0336285c51b87cb1479119e1af844f0062358c3ca86d70c42119a23cc7950c422854234cd3f0169119e05e8ff9144a10c450a8a231a22289a227c44f06bf1e546a6429b853604460888a2d0422401430e8e1915ce2ecc80485d28537084424d8d3d098613047e38b8b05360d7a120c4d50dae09042f044118f221042232c853065d10c62d985b713b50dde178849f06ed10463108d3f1ace01621a6c34d01be037450b434d93a6038c4eb42cf81ba0d3425882ce8617345c524408588e6102c04242f788ee3572179c1531fb5070624981c085a31db43b58702859b0d945ec426d8c52120413642a38e3206f435840b3870e1284109860f05e611fc5e980b284db1cc4578888308461b4c8058ba4839308f411c41318e6204c202fc62921fa017c86341c188220b320b9c471082e094c07c830b01aa114421840b388461cc45e88fe9006602cc3d6413ba1fa40bc863406b882a0a8a011c747093e0844240842302760e1c7df8173039241fc01181c100d61a24136801d07960bdc16842a3881e2cca0e8c40b03a10a8611a81bf038a009c2768213090e183c19382a3054111862e6912c88a71084358444f89361c8416e444d893e36f201ec03d10bd10c644f8066878717141df438b825e0c3a1b9c0db04a633b2196c49708f10bd61b9838a84d7009c1a4832d06560bd4363826b0045035e36380d68547003c1514243882a090a153c2a7185d0ede239843085a30f0c1db4171809a05c20d7c1af05a100663a08018845f0bc4117403d893e00f209dc49f0275112e36f864487d3123c55c43c98b8a2fa21cec0f703310e4e2478d5e86eb00b411c431f88da2222114cae7033904860138fce8077171401d8743077d03d612d822901ea03a4090802d046d08a612d8229049e00b4090831e845312040ca8228863f3edc22f839d10cd09de13b8051009a019a171c7550eda17ca16ec3751fb502ee16e82e3008e02ea156c7550eda17c2153c5ff07d20fb42f942918092139a01dc4f3007613cc5f48291219a1b520d0c6a103410a8e009826107250a8611a81bf063e157c1e4429189e642da0e6c1cd05460a4415382a1193e175465242a7992e175464842a3855a0a9c7558ea50baa3a820e6cc3f089607341518c2488973c5c78785d51e1911060ef8c5483d3412c62a8c7903d2320208bc619022d10de10a87f884bf097c5d28fce85833fdc8298e13052a42ec6184291839a328203ad02d00ea)))) (q (q (q (ReplayFast.packedGroup 6 0x39242b480331545011e5688a7915c200f6248834680672da41f4803c80570b54006802b05e20d94019804715a2128c1aa82a116d9011e0958ad0806700ac0038023008e1244019840f010a001c011800d0056011c1b282f103ae0184109812b09460f741aa82a1069e1c62030c49100ed00ce2488032808f00341b282f1090e0c3c24f812b024604a45fb8377203e009c00e826b064e011c149826111321a9452b8aae80672cd40548a90805701ac019802300562d4201dc7b108c900ae5938007167a102c1c18b6d153205f42398493001a099410f87e50fd220b440e82ed076e2b4433a802b0c0a04b401d402b93460bf45b18b6b08e6102c0d9802b011a025404481a500c21ee2019c06b0066001c59a840f16fa008c042ca8d009b11bc25488390fa20c22019c02300d611ac5be8007006601dc2f386f3025a20dc41c883b11722054410881b048a021c054878f15222a8c55484db0e721cec13882ed04de0e0c003841508d6050404e83a90cea0f7c1eb87c911461c7402681a707c2046419f4077815229e2035c077000e008c035407784ea2b42035c06b01162b12035c77514f243dc554406580ee17e41204033950a02a458f4007801a008400680b51d8e001a010c0ff0dd20082011cdd5001900863128878801b003401080230cd22c4a011c0230cd20082011c0211ff20034010802300662a6459381dd16d21894058403381ea2db2011c0210cd2008a015c5f90109008e0108ff9001a2cf42388021164e0ba40118b6921962a640158b510706124c416843c8057003459e8021164e008c5b4862500d5008e23886dd03ba2a647ed90fd01aa03a4772880d102a005408a802305b22d42011c4a10641008655a80211dce008455e80230f26107c0e58a790c4a077456e402385aa0086568800d804600ac5418021001a2c3c246803300ca028c51f4065894643c458e400d804200340158b190c4a027c019c02b15690086006802b163218940118a83156a00840588b0a804300843ba8a3e805700cc68b802a80c718742e68064807b0d1c5bb402b80c600cc0158023184200340558625007a02c6578812d0b8202c2055cb571656103c16c88370c7900f65be8299106e20e43e8803d0c4a02ac5d380d5025a170443c80b1a11e002c82240ab950a0b64548409f825613b42a4855b0b8216ac0e181bd208a039486a85d10efa13740b4406b894204b411a855b0b8216ac0e181bd208a0394005887880c709d4019c02b004600cc5c98d5f10721f4453c8c3715c100f65518b4900d62d5c0be85e70706018a019c03d0056008c006809f15ba189457886e10dca108c019409f892229e40548ac4807b003401e4063813e20e201ecadd0c4a018a015c4a7000e008c01e8ff90c4a29e4248855b0b8204bc6af8837107222e43e88ae30842423c57090450dda1bd437b828b09f61e3c56280e50e6e00ac06485430406055201ec4a7000e18940118c2100c600f405583190922357c41b8b2f05b22d6a055ca4b14b60b6441b8392807b0be401e4063957a12442ad8d5f106e2b8c40a8421002a0454031403d985628aa019c731070e00cc01e40638b82041c822800b09f6018a04fc81b0fa2086c1d483ad060e0bfc15d406381ca42d2011c00d0912008c07e8b188047122407e846d004600342488add04ea2d5c2078553106e345c16c8b2a8047122425380fd000d00362538561000e00340118a83092202a45858063013e2c3c051c40f068e2c6a04fc7310906075c1c38131084612847f481c880c7003455a4023801a2ad41528b1c801b129c2b0800708da008c248800d00c6031c548840f095620dc16c8d17150901360e883e70bee17e439b83c3153d003601186dd094e1584003800d1ff23f6c06a82a5165e01342078b5a801b18a401184910dba129c2b08007001a2bc46af883910c2027c0978ae3009e2b8403b8ad90c0a171427983c90f7a154204fc4911abe20dc2368acb05b22af203bc5b3058d003624886dd08da15840a0802900ee0ccc6af88391076203c40d8861010e2b2c562840f025e0e0c0b98ae3155e0da40278ae1030202741d4871b04aa190404f800d023a07440f6827905ca02043b582de801b25240d181a50fba2b640c984d5001a35a204fc7530eaa144a03bc0ab1595008e13a802300c7124411740238dba129c2b0800703ae122401184a104da0a8c35890c71fb606f421b823502360bcc71f402395c6124424486dd1abe20e44078063070e1cc4211802300ee0f2a031c4911abe20f43d788391036203c41b881511722b8c3a383d50dba129c2b0800712922b1420a8173155e0f0455e82e907e6005437980b7067a036407080630f1e1c1438083ef0b6622ba03bc25120760ba455e404d88da05aa014c4890c523be413b4007800e02d456e831916f1008618c8b1c800f02d40038ad106322db2003c0b50042001c01483651ff2013455782dd08262f64562404d9ff20d946ea8491155e29e423784ab106e20e441e838b025e22e43e887af15c601dc5718609025e0d9417884870f1e1cdc3eb809f0dae0ca47ea8ae1009a035407582fb057203bc562409f8e021c1435e85b1077e2b6203bc6ed06b222b4262860907b20e32014c0070052101403b82dd064a2b8a03bc2f900ee1cc45e184d90efe117c0d581b10146009c09240299baa) (ReplayFast.packedGroup 6 0x10d403840a3800e028a053c5b70401028e28889f8813f00c46c986b0812f195c63381e51add02565e48b8503b22f82046cbf706ce116c30a8379012a023425d814d0c6d02561098aae811b1e5c1b3836b06c6116c0b7408996c62ca457e833916a9021e2ca861c810b075c10c885880e7032c0a884f0806b188c7e18034801b110c00640558c4207c2021c621010d00fe03984fe805f31e47288bf90a4e147c29085291c9a3924727802f007e01fc2cd852f1a8e178c2ca82850416404c893835b129e10747038e5719fa001c6bd8657040a0e9c0a189d8805f31e472885271c9a147c017859d1a8d00be0c88e1f18f239442948e4f0a4239242938e4d0a3e02143fe802f05c21a2c02a8042810b1e7c2cd8e54805f1efc808802f1c0e02141108e52805f07d4277901319fa0bf42b08143005e039a042c25906b633f203cc5a3108900fe63c8e510a4e147c2ce8e4c80733aec0034001806a000430486291dbe000c4f84035807200040448035000900e601c80010c1202343148edf15a20004879808521e100e60008609030e02340fb8001007243cc24884890c5200142578035107a16043d7803f0dda2ad456e85b707e900e686381891fb6000430481f9057a0014062875500f100d60d786270c12156c1d08421006a1d2c3bd8038811b00041cf800100ea0ebc09a87d705720d2c00e407580020e7c00081ef011a182403a8fda811b00041d78609090a0e6c15c8f3b06220ffc11684fb011901e60dc80791e7502360c7818901ad022e235803c811318343c8811e810f1e440a4408588aa2e2a041c7110ba502060028a0680f7156c30e407786f635e2035c46b003d000e8798175036a000a034cb971ba5018e2358c168077215401d40618f26052a02ec73f08c1011e1e2819c80871504272403f8abe21a2006c00d041d00ce2388253006500f6169868480731f7479d802509f60af47f3403388120eaa005c0a700164332001c013031e010c001402b80c60d72013c55b00b9008e0ed8440804319343248748802f0e84365400d802e0832003c00d00420034243802b0046084c00382f106ca14ec09584a316460e441aa813701ee009c03d824a800f008c334803f000e00340118dd5005602cc0eb8061183a00f40198047092e01dc13d803918763c2c7f28dd68073100c39a873101660e54243831d00d20f4401c845d068900fe030800d0056008c059800703ae375401e8c15052a05e460e803308061cd43988395008e00fc13d8f191e1600e618e832305fa3cb46928ead0cea00e412e87ef0fea1fec451871f0c861c2c38683491e5e056c3ad86b305563ca478f815f0522112c27540699e322ba41a2403f95ee0b2c53e403d800e075c030800d0056008c0598c1d0e62375424380470066125c03b827b007a01a401f885309ce1b9c194845f010d00fe00684870056018401180b30e62001c0eb8c1d1baa011c24b8077006609ec01e8069072a01ac04080831fee0a5c85d86ab052a265403d841b007e1db4171855716e900fe79e8f311bce369c799803f1e7d020e77f8f071e02367c3b6876b0eaa3c0c7828f090a3a1ce43d4408183320ef400d907a80d70034243802b00c2008c0598731000e075c60e8dd5008e125c03b803304f600f4034806b07a20f3c231876d0ed61d5419380d501023fdc4ca841b0aae2a7c0418b6281033a747838f011b3e3c0c7828f090a3a059a035c1d70332006c1c4829507963c1c780876d0eaa3c0c2a785d516f501a600780f704ce0a541938eff08c61dac1e8804506ad00f6003800d0046375403081d7005602cc60e8731090e01ac5788069010a0c6c429808b011a1db43b580811fee384c4ca855702ae034454f8b73007a2d8a040c00d090e001c0eb802b00463754398806b15e201a4042831b00c202cc60e80470066125c03b831310a6022c046895b04260ecc3b682510c26184413d8089034608cc069802d012a020415a88071016208441e81c1089218f45b640959c4e2db404a81e718e9025613f82cb154d023601580230bae11741c482ae8117214c0eb8c1d008e00cc24b807704f605e40cc83bd00360a547898f0d1a4615a45b482cb15450216045823d07a20f3c22e8389010a256a045c23908be0cbc0a9823680d300ac0358af10c22001c00680231baa01840eb80b3183a011c24b80770e62084c243800f01ee099c37d8295065e118c22f8ba507a208e43b6876b0eaa05e402280690d1a25dc16885ed103213dc04582cb154e17e454f408b96d617e45b1406b801a008c0158731063a121c03583d108ba1362035c00d000e008c6ea81d700d600ac398800d063a121c00380230426375403080b303ae30740238033092e01dc371831501162ba43b5800f008a0a5404b408b83ae2c8c21b83b5033235440078045052a0acc1d88769011501de03b8af681170734626809516e502260bb824e810f0cac3e280f703910216613802680ef29f41a38b0080d708f43bf4047964e2a145968b7d068d00ce5a88b7d00d5008e006802306e200ac6b287930047018400381d700663074011804680d72a441a38b5880c300ac00381d7001a0dbc39884390a0a1e9412f838901f60e72019c02b001a0b34085800d00560fe43988487070e108c1e58bd11fd2001c0118033211a2b42019ce33063a0c6c7298cfd09ce)) (q (ReplayFast.packedGroup 6 0x114a017c02d08aa000c0058559001a01040a08099000a18a40238580805b017c006401f812228ca006c00b0006003400f8a8d143e2a8c0cd826f00ca43dc54c8a9108d600f40ac8044803f0104288800321ee3fe401b800d0016007c06a802d005e2d22016c003020a03cc1ba802d03360c0a017c0b516d22df4121401f8082001400190f71ff2002c00f8a53163e2cd459e848f081e013200fc003001a007c05a877516d1007e01b800b0006066c2ad804121ee3fe424386251fa21ba44748fe70b220324024832b09a21d843ae801f03d200bc52f840714b500de020800b000600dc06d804e806f01040058003006e013e5858a3f02fa00140cd804e806f002c001819b00c6019401b8045077605fc5a540638016000c02080050336294c5378183009f1e4c022c04102823fe403b400d808205042b0800d021e011402780030ac202d4020800500163fe487b8063161e2c2c582840b114e33f467d84bb1625018e0ee80c719f601c4593404f8082003402280ab0c62002c54684711ff243dc5428a9109260e0c803404581ba037c055400d8082000c2b080b500c643dc2438045022a04f4032804f001a2df40548a850006158405a8041022a04f4027840b0706002c54c85b708d60e1425f883701220f941c0801f0e6e0b9c30287dd20a208cc08b40658a220102027c2cf1521011603190f71ff201141dc806321ee000c7fc8561016a3edc24580a9009d011602080030ac202d40058929150a2a442db83b91532011411b846b070a0a7c0d18837107a1bcc08e816309b609c43e787af04fa1ce419a83cd0e0e1c14333814710e5018e87b8041000a1e4c0058b35151a000c2b080b500823fe459e8b7d07d501165428a91088a29f416082688083001c02089e90006278c00589ff05aa281c7fc90f707a6105402240418006001c4f1800b13fe0aa4503841508d612445088181008215244fc84ab106e20e445c8065141e019c0318a0c80cf1f7439b8fb480cb000c00389e3001627fc1548a07082a01042a4849108d612ac41b881513f23ecc4fb801505b204542768a0280c7218443580648083002c001813a8017001c2698ff90012002c03189e88017431c00189e3051a280c503840f092227e4109806313d2096c0ca80410c522bc436b86f3088e20dc41e88b90f5e1e3c38287370b62002c30e855f003a00b427d840080c7000c4f1828d1406281c2078491008b0d1c508403b8ab6002c2c4401f80122d8c5948b43153e01ac41c87d105162dca001cea921e6018c0da8609041a08240228133015a173c2f785a5017204e400183a121e20a7487b8bdb0b26007c54c8a85151a2a44203846b070a387c72a8837066e0e0200fd0f300c606d43048209017205e487b8bdb0b26007c59387450595007e03181b50c1208240bc803b08de007a01dd0f717b6164c01d401f914a007a031c1b50c120c645ed8593080a10bc221843b00ce0ffc3ee87d70be6074c879800301361674103806300e6281c4ff8a0d13f2280c4f48a1104f601d417d87d110720e1203ac2a701aa1df450784d506fa3c02039c59317b60c64202842f088610ec0da80670c120ffc0e9800300c61f5c04d820721e2122c3ee85f321e6167415380a1007602040398075010a09ec58f40a1885e2a145488a9f04f602167138e250a2e3882040c0a100e601d42c18b2d012620f413d880b1c4e389429182b680c72bdc5798a7d15da2c0414587e700c501d60d48a9f01422dca039ca91166a02845ac40678eaa18240da90f300ce367431d86110589019e87987550e6e110c5ed843b085e0c642c98115000a281c4ff89f9140627d418288370709013e0068b5080772d440038059001b013c54c80371626001c040800d0ab6420c7e8862509a21d84210803b036a08241128045013500ee59e8b6b14be102c042400d800e281c5b485b7009e2a6406e8b27006e2c4c04084870bf61b5c5b5806714be06d430490f321e2117c03a8b630076172c26a8f451a620df4039800c80eb0f6c3ee86110e961e32033cb27140e020454c80dd0bf62dac36d86f30b6e124c0eb821d02fe00247f98b63167a066c3f2860508e60e0c167840b1af635e441084db07ca029c19a85a1057e0b2406883e2809f001c5038037162602047d98b690b6e08ac03a8b3d14be102c5b5804f008e2d8c2e584d5038e04ec1568f5e808f0e7c31487dd09e618140df81010d86019c20c8046806f001c50380d714be03645a88037153211d406d8009167a05f410d87e505b2032a01bc007140e035c10990c721fa18a40708059006e02dc59387df00f62da2070c007140e3f6c06a862921fa431c578818d0dae3fe404d8b270bf62da402c80f10059036600390f700b1035e06b8bdb21e643dc0da8b27022a2d4400a8817065a0a3c59e40d7800e0162065cff9164d0156300805480b7032c1fb830100b502562f2809481a7171c00340d183c2383c0d08e2681970fdc065851b0a063342065ccc90a1e3de2064ceb109c2416c1e340c588f6092205bc5cf033902ce0f580068163188414040af8f22188431c8601085a053422a823b0b32095a055ca83015e02ac54181eb094e29cc5418ff906f61e4472340af9506180454040aba0ae29fa051cff9158901c605180af015612e403840ab8156126c84440af8f2611dc05780ab8976) (ReplayFast.packedGroup 6 0x6401440018096000201dc03b000101e605880008087010c00040778746000203ac3a5000101ce198800080e33484000406f84c60002035c5750001019e6b1800080c73abc0004061a01a000202fc601000100f62df8000806b1e44000402b8f2e0002014c637000100963158000803f188c00040198c420002006c61f0001002e30680008013182c00040078c720002002c2890001000e030801e800300ac288800115a200140a08002800300140a080010007002c0ea4001800e000c0a08ac5145611ac0008a79186a20e43e8800c8007050401e81d50016050401e8793001200d40128ad1092210541a380028013075c0a0803d04221e4c003862915a22b148638fdb21fa10540bc80b7001201ec014813b0ab2043438d82ad03fd00260048141007a1d1c2448629218e43f409d84530ab202dc21985f10ab6006427c875f0682160202ac7930282015401bc037007901563c9862908f61e2400287c31dd2030a00fc01f027e07f2027cdd30cf90036006828b1589013600f8d21031a027a025ca2d0096171c2df8228808f31840288c5c8083011c020805f00ba32f2023cf5f197201947b44041996a01147b040399bf6017c6fa4033806600e473080471cdd00e602e80511cb500d653c800b155100ce7358e5d009a39f2017c02f0221009e0138c7b1906013463e4027804e39840278e6e804f016c0328e5a801b2b8409f8ade8007000c36b8ae10f223b84019400395c21e44001806b13da009c0308055021229da001c06b13da009c030800d144e00e40018ae115b618843c88031158211ac20a80a714ee122424885e7097e20f408a87cf0f5e053c38280d501be1bcc1188ab3157606ec849836107e1009e019824d15c10036253806b13da018c570400380062b3403589ed15c2019c01a8a271556220441e87af0c46009c55980410f222b6c77080bd0dae0032033c0271566000c0338acc804f01ac4f68003159a2b840138a2700c700d4019c05514ed009e001806b05fa0dfc4f68aab03ae023c0198a7701b6009a019cae10c461e44001806b13da075c17e837f15562b841cb80bd0181000e570906315c21e5c555806b13da1884018826315821c6c0378ac9081202f4031806100061c2444a88971036202401982b7156609ec1a18aba80df00c45608ae10f2e420421480c5144e066c53b817d082e36ba035c1eb15c101560358ab315c2031c56d85bf00aa2b7a035c21900cf124457080b305b6019a006c00d00061c22033ca7713da061456d40038d7a000a032c5210005018e049800280c316e4001405f8a36000a02ec5190005016e28a800280af143c00140518a1a000a027c509000501362838002808f140c00140458a4e000a020c0b300ad00062538000806b050401a40318062001a01ec005003d00ee15480cf018a073a01cc091000500de19880cc805f0d4c05a401780de005a016c7ff00f2020a006c5b30005001e003800c8057001c00f40279bba33ea012c0050f26002459e8025091e028c58f402580122cf410c802f095e20e43e88c37169500562aa805b00050036004801e800700340018b610006003409f8b62801b0034030800d0f2a188469f8ad6801b001c2888a0c800702cc016800d007a0cec41c87d1002a000c4f58f7f1561000e23780b3094e0164001802507fa277c51c80db13b500960598a091efe2c5200ac2db006d003601680391f662ac42488d5f106e205405980370422187c25385bf001a009c55b8015022a009401d40278ab60844012882f0b161b940818059004e108401582bc80730e3c01b402d805a00de56c800b16e900b60168ea9016900b601c8791200a1244253804508d610541c784ad107a1ebc41c881b005a1e44320871b1dc21b5c5698ad5156227ac0c080430b6e1c2404e8ad70e8613e438286bb006e180484886ed0eee0fb435c4039892200f42378031008e02d401c8bad092201340c281f303c60102026cb3f05162dba023c491094e02a4022402d894e1e447708641071e00b438d80b5008e0112016c4a70f2200b43068fdb0c76057472340478dae2b4c248846b082a12b441c8ad5030240145d580df13d501160188b41166e011401e838f157d0116248846f175a30da020c03113f5008e32b8023012d00f654f862100621e44543803d13ca29d40308d8f0c6e2a4c50c819b082a065c3b380af074a3abc53d8fdd0182023c823403d83d62a7a01bcb550f222d546b38037169e2d540308ac6806f2b1c5008037161a2d540188ea9071e2cc452a8a8f01b60eea01bca0116aa0b6c5a98491030a2a3c1c78ac6803f007c4f8402f805e2cf42378a8c805f11ac2398a98805b2f34000402995a2022c565401f801607f200bc635017d003630f807a8017002c863800c80170034020800b0006005c002876d0eaa00f200bc017005a128c25080371fee000c0208141001606ec0179093001a0aa4014837d183a1aa4654801f011100a600b802d0946128401b8ff709f2000c0208141001606ec017909308ba003417080bb00a20674154814106f601741cf83490586153a00bc02d0946128401b8ff709f2000c0208141001606ec017909308ba00341548045000a1d743b4876b00ba089c1a0801700520512022c1bf0d6100f62a786b0806f0034005800302760104002800d0c52002c00184330c2e))) (q (q (ReplayFast.packedGroup 4 0x1040ed81df003e091c62d805d18c1007e0cd87c3006d005605980170002007c0108014803f007c010c76300dd007e0048849005602cc00b80070002002c02f802f0072014c40184e50ee2007c2858020803f066c6a884770c35005e6ed80090016030400380a506da0d9c0368031002e01a400f80610045007e0048083009201da00bc01f008d001e000802b0016017c004803b002e12740618007098202cc0068457018207ec34f807d05ae00ca00bc635039e005c17a858c8077002c01d80010056002402680b303360112000c47d000200ac02f800b0982357424e81ce809b00ac02f800b09a60bdc0e740018056030c069800b005e0024052804f00e60004060806d06da008e004805f00de019c397853d0dd600fc0bd40018056002c01780c301a6008c0288055009a1f0c0004051801600bc01180310335013e06180d309360d9c77d84c1018211dc03d404780e211ec0dd804e807300e4023824703b2079402b8dee808f00e4044824703b631bc0288c6a8073011c01c8db300ae36d2022c073016a000c0428c7e8073011c02d80451b6100a6014803900ca01146f94089997232dc0288cbc810b36040f28e4c8107151434f4047808e317a040c0b320dd016e02d805118bd01ee0cd80228097025405a402998da31a402e8c6e8033) (ReplayFast.packedGroup 3 0x1a8c27e804300be00240128003000e00f40058001000a003404385d30cb619343b386eb00e9003610b8211042a012c60a801c800f1654009800f0d462fdc30e4005804a034c040803f06a219540098bf70ba6021a001c00101a6002402f800b0006030421f8058800700043b3876f0012009c110807480030004059805f00b10006004805f000e02940598015000201bc158800d1f7a416c86a801300d600b404680108003000c0598017000e0004004801f0051000e00a802b0166005c00380010016017c01780091162000c0028c14800702cc0018246803f376c01580b3002e001c000800b005e002403780310ec6)) (q (ReplayFast.packedGroup 1 0x43b3814d00de115422c819e800b00f400180010ece002402f8005003613fc031853d00e9001600480250006002c02f8001000a00f4003800d010e) (ReplayFast.packedGroup 0 0x1a801900f200043b38063000a000c2cd859d0012017c03f802501a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26288 : (runProg 6 (evenMask 217) (s26288,get4 s26288 0) p26288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h47 h56 h63 h64 h80 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u47 (R u45 Z2297 45) 47)
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u45 Z2385 45) 47) 63)
  have u43 := (R u63 (R u47 (R u45 Z2394 45) 47) 63)
  have u15 := (R u63 (R u47 (R u45 Z2398 45) 47) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s26288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z606,Z4839,Z606,Z606⟩,⟨Z1411,(R (R Z6322 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u124 Z2274 124),(R Z7382 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z141,Z3771,Z141,Z141⟩,⟨Z958,(R Z5096 u43 43),Z958,Z958⟩,⟨(R u93 Z1532 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,(R Z4099 u43 43),Z290,Z290⟩,⟨Z1102,(R (R Z5398 u48 48) u106 106),Z1102,Z1102⟩,⟨Z1818,(R (R Z6939 u16 16) u80 80),Z1818,Z1818⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7568 u24 24),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z475,Z4422,Z475,Z475⟩,⟨Z1254,Z5962,Z1254,Z1254⟩,⟨Z1967,(R (R Z7194 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u126 Z3199 126),Z7743,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R Z4921 u15 15),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1441,Z6426,Z1441,Z1441⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7413 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z175,Z3843,Z175,Z175⟩,⟨Z991,(R Z5159 u43 43),Z991,Z991⟩,⟨(R u93 Z1591 93),Z6811,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),Z7491,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z328,Z4155,Z328,Z328⟩,⟨Z1136,Z5521,Z1136,Z1136⟩,⟨Z1834,(R Z6958 u64 64),Z1834,Z1834⟩,⟨(R (R Z2969 u60 60) u62 62),Z7605,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4531 u43 43),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1322,(R Z6054 u24 24),Z1322,Z1322⟩,⟨(R u103 Z2015 103),Z7217,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3321,Z7800,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4966,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1458 124),Z6630,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2494 49),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z192,(R Z3955 u48 48),Z192,Z192⟩,⟨Z1021,(R (R Z5240 u15 15) u106 106),Z1021,Z1021⟩,⟨(R Z1655 u80 80),(R Z6838 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u124 Z2662 124),Z7513,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,(R (R Z4226 u15 15) u106 106),Z353,Z353⟩,⟨(R Z1172 u24 24),(R Z5610 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1855,(R (R Z7068 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u124 Z3029 124),(R (R Z7642 u24 24) u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z554,(R Z4603 u48 48),Z554,Z554⟩,⟨Z1349,Z6146,Z1349,Z1349⟩,⟨(R u103 Z2060 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z921,(R Z5014 u106 106),Z921,Z921⟩,⟨(R u93 Z1491 93),Z6758,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2519 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z266,Z4050,Z266,Z266⟩,⟨Z1039,(R (R (R Z5293 u15 15) u48 48) u106 106),Z1039,Z1039⟩,⟨(R Z1760 u106 106),Z6866,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u126 Z2768 126),Z7533,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4286 u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1228,(R Z5711 u43 43),Z1228,Z1228⟩,⟨Z1924,Z7088,Z1924,Z1924⟩,⟨(R u124 Z3091 124),Z7691,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z574,(R Z4745 u43 43),Z574,Z574⟩,⟨Z1380,(R (R Z6234 u16 16) u80 80),Z1380,Z1380⟩,⟨(R Z2162 u46 46),Z7318,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3510,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z614 u80 80),(R Z4861 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1415,(R (R Z6338 u16 16) u80 80),Z1415,Z1415⟩,⟨(R u124 Z2278 124),(R (R Z7401 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z150,Z3797,Z150,Z150⟩,⟨Z968,(R Z5120 u106 106),Z968,Z968⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2557 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,(R Z4123 u15 15),Z294,Z294⟩,⟨(R Z1116 u24 24),(R Z5436 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1822,(R (R Z6943 u16 16) u80 80),Z1822,Z1822⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7576 u24 24),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z486,(R Z4447 u43 43),Z486,Z486⟩,⟨(R u93 Z1286 93),Z5978,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,(R (R Z7199 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7753 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z718 u80 80),(R (R Z4931 u15 15) u43 43),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1446 124),Z6510,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7417 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z180,Z3854,Z180,Z180⟩,⟨Z998,(R (R Z5178 u43 43) u48 48),Z998,Z998⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6818 u24 24),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2604 113),Z7496,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,(R Z4169 u48 48),Z332,Z332⟩,⟨Z1143,(R Z5546 u48 48),Z1143,Z1143⟩,⟨Z1838,(R Z6978 u24 24),Z1838,Z1838⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7617 u64 64),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z536 u43 43),(R Z4536 u48 48),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1328,Z6074,Z1328,Z1328⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7234 u24 24),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z3326,Z7824,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4973 u43 43),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1469 29),Z6658,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2506 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3983 u15 15),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1026,(R (R Z5251 u15 15) u106 106),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6842,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2674 124),Z7518,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z366,(R (R Z4233 u15 15) u48 48),Z366,Z366⟩,⟨Z1179,(R Z5620 u48 48),Z1179,Z1179⟩,⟨Z1861,(R (R Z7072 u16 16) u80 80),Z1861,Z1861⟩,⟨(R Z3051 u127 127),(R Z7647 u24 24),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z558,(R (R Z4655 u48 48) u106 106),Z558,Z558⟩,⟨Z1354,(R (R Z6174 u16 16) u80 80),Z1354,Z1354⟩,⟨Z2071,(R (R Z7300 u16 16) u80 80),Z2071,Z2071⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,(R Z5023 u43 43),Z927,Z927⟩,⟨(R (R u93 Z1499 93) u125 125),Z6769,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2524 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z275,Z4059,Z275,Z275⟩,⟨(R u29 Z1044 29),(R Z5335 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z6887,Z1765,Z1765⟩,⟨(R u126 Z2780 126),Z7537,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4314,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1233,(R Z5720 u48 48),Z1233,Z1233⟩,⟨Z1943,(R Z7108 u24 24),Z1943,Z1943⟩,⟨(R u124 Z3095 124),Z7706,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z581,(R Z4763 u48 48),Z581,Z581⟩,⟨Z1388,Z6270,Z1388,Z1388⟩,⟨Z2230,(R Z7333 u24 24),Z2230,Z2230⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4884 u48 48) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1421,Z6358,Z1421,Z1421⟩,⟨(R u109 Z2314 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z159,Z3823,Z159,Z159⟩,⟨Z979,(R Z5133 u48 48),Z979,Z979⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6796,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2576 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z4138,Z298,Z298⟩,⟨(R Z1121 u24 24),Z5454,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1826,Z6949,Z1826,Z1826⟩,⟨(R u113 Z2927 113),Z7582,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4470,Z497,Z497⟩,⟨(R u93 Z1299 93),Z6002,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,(R Z7203 u24 24),Z1975,Z1975⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7770,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z722,Z4943,Z722,Z722⟩,⟨Z1450,Z6542,Z1450,Z1450⟩,⟨Z2478,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,⟨Z1005,(R Z5212 u15 15),Z1005,Z1005⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6823 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7503 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,(R Z4190 u15 15),Z340,Z340⟩,⟨Z1147,Z5588,Z1147,Z1147⟩,⟨Z1847,Z6993,Z1847,Z1847⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7633 u24 24),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z543,(R Z4563 u106 106),Z543,Z543⟩,⟨Z1333,Z6094,Z1333,Z1333⟩,⟨Z2030,Z7257,Z2030,Z2030⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R Z4984 u106 106),Z883,Z883⟩,⟨(R u29 Z1477 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2510 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4010,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1031,(R (R Z5263 u15 15) u48 48),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6850,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2713 113),Z7522,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z380,Z4254,Z380,Z380⟩,⟨Z1183,(R Z5658 u48 48),Z1183,Z1183⟩,⟨Z1865,(R (R Z7076 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u124 Z3083 124),(R (R Z7666 u24 24) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z562,(R (R Z4676 u43 43) u48 48),Z562,Z562⟩,⟨Z1358,Z6190,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z7309,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,(R (R Z5042 u43 43) u48 48),Z931,Z931⟩,⟨(R u29 Z1505 29),(R Z6778 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z4070,Z282,Z282⟩,⟨(R u93 Z1070 93),(R Z5357 u43 43),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u43 43),Z6913,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u63 (R u56 Z2792 56) 63),(R Z7551 u64 64),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4334,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1241,(R Z5756 u48 48),Z1241,Z1241⟩,⟨(R (R Z1948 u37 37) u46 46),Z7174,(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,⟨(R u124 Z3100 124),(R Z7726 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4779 u15 15) u48 48),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1396,(R Z6290 u64 64),Z1396,Z1396⟩,⟨(R Z2238 u111 111),Z7345,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z671,Z4911,Z671,Z671⟩,⟨Z1430,Z6386,Z1430,Z1430⟩,⟨(R u109 Z2324 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z163,Z3829,Z163,Z163⟩,⟨Z985,(R Z5143 u48 48),Z985,Z985⟩,⟨(R u93 Z1580 93),(R Z6805 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4150,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1131,(R Z5476 u48 48),Z1131,Z1131⟩,⟨Z1830,Z6954,Z1830,Z1830⟩,⟨(R Z2942 u125 125),(R Z7587 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4495 u48 48),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1310,Z6022,Z1310,Z1310⟩,⟨(R u103 Z2007 103),Z7209,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3317,(R Z7781 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4956,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u124 Z1454 124),Z6574,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z188,Z3880,Z188,Z188⟩,⟨Z1016,(R Z5226 u15 15),Z1016,Z1016⟩,⟨Z1647,Z6831,Z1647,Z1647⟩,⟨Z2626,(R Z7509 u24 24),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z344 103),(R Z4210 u15 15),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1167,(R Z5601 u106 106),Z1167,Z1167⟩,⟨Z1851,(R (R Z7038 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u63 Z3012 63),(R Z7637 u24 24),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z547,(R Z4572 u48 48),Z547,Z547⟩,⟨Z1343,(R Z6122 u24 24),Z1343,Z1343⟩,⟨(R u56 Z2049 56),(R Z7291 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z906,(R Z4996 u43 43),Z906,Z906⟩,⟨(R u93 Z1486 93),Z6753,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z257,(R Z4023 u106 106),Z257,Z257⟩,⟨Z1035,(R (R Z5272 u15 15) u48 48),Z1035,Z1035⟩,⟨Z1735,Z6857,Z1735,Z1735⟩,⟨(R u56 Z2737 56),Z7528,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z391,Z4270,Z391,Z391⟩,⟨Z1197,(R (R Z5688 u48 48) u106 106),Z1197,Z1197⟩,⟨Z1870,Z7082,Z1870,Z1870⟩,⟨(R u124 Z3087 124),(R (R Z7681 u24 24) u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z567,Z4738,Z567,Z567⟩,⟨Z1369,Z6218,Z1369,Z1369⟩,⟨Z2152,Z7314,Z2152,Z2152⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R Z5068 u15 15) u48 48),Z936,Z936⟩,⟨(R u93 Z1528 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z4083,Z286,Z286⟩,⟨(R u93 Z1083 93),Z5373,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),(R (R Z6933 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7558,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨(R Z1250 u120 120),(R (R Z5802 u43 43) u48 48),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1961,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1961,Z1961⟩,⟨(R u124 Z3104 124),Z7735,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z599,(R Z4821 u48 48),Z599,Z599⟩,⟨Z1407,(R (R Z6306 u16 16) u80 80),Z1407,Z1407⟩,⟨Z2257,Z7370,Z2257,Z2257⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z611,(R Z4844 u48 48),Z611,Z611⟩,⟨Z1412,(R (R Z6326 u16 16) u80 80),Z1412,Z1412⟩,⟨Z2275,(R (R Z7398 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z146,Z3774,Z146,Z146⟩,⟨Z959,(R Z5097 u48 48),Z959,Z959⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6787 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2554 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,(R Z4103 u48 48),Z291,Z291⟩,⟨Z1112,(R (R Z5403 u43 43) u48 48),Z1112,Z1112⟩,⟨Z1819,(R (R Z6940 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u56 (R Z2863 u24 24) 56),(R Z7571 u24 24),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z478,Z4426,Z478,Z478⟩,⟨(R u29 Z1255 29),Z5966,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,(R (R Z7195 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u126 Z3202 126),(R Z7747 u64 64),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z696 u13 13) u46 46),(R Z4924 u15 15),(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨(R u124 Z1443 124),(R Z6458 u24 24),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2359 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3847,Z176,Z176⟩,⟨Z992,(R Z5160 u48 48),Z992,Z992⟩,⟨(R u93 Z1593 93),Z6812,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),Z7492,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z329,(R Z4162 u106 106),Z329,Z329⟩,⟨Z1137,(R Z5526 u43 43),Z1137,Z1137⟩,⟨Z1835,Z6960,Z1835,Z1835⟩,⟨(R Z2970 u60 60),(R Z7611 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z512,(R Z4533 u48 48),Z512,Z512⟩,⟨Z1323,Z6058,Z1323,Z1323⟩,⟨(R u103 Z2016 103),Z7220,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3323,(R Z7802 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4969,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1459 124),Z6638,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2496 49),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z193,Z3973,Z193,Z193⟩,⟨Z1022,(R (R Z5241 u15 15) u43 43),Z1022,Z1022⟩,⟨(R Z1656 u80 80),Z6839,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u124 Z2663 124),Z7515,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z354,(R (R Z4229 u15 15) u43 43),Z354,Z354⟩,⟨(R Z1173 u24 24),(R Z5612 u48 48),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1857,(R (R Z7069 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u124 Z3033 124),(R Z7643 u24 24),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z555,(R (R Z4649 u43 43) u106 106),Z555,Z555⟩,⟨Z1350,Z6154,Z1350,Z1350⟩,⟨(R u103 Z2061 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z923,(R Z5015 u43 43),Z923,Z923⟩,⟨(R u93 Z1493 93),Z6761,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,Z4051,Z267,Z267⟩,⟨Z1040,(R (R (R Z5298 u15 15) u43 43) u48 48),Z1040,Z1040⟩,⟨Z1761,(R Z6868 u64 64),Z1761,Z1761⟩,⟨(R u126 Z2769 126),Z7534,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4294 u48 48),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1229,(R Z5712 u48 48),Z1229,Z1229⟩,⟨Z1936,Z7089,Z1936,Z1936⟩,⟨(R u124 Z3092 124),(R Z7696 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z575,(R Z4746 u48 48),Z575,Z575⟩,⟨Z1381,Z6238,Z1381,Z1381⟩,⟨Z2217,(R Z7319 u64 64),Z2217,Z2217⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z615,(R Z4862 u43 43),Z615,Z615⟩,⟨Z1416,(R (R Z6342 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u124 Z2285 124),(R (R Z7402 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z152,Z3800,Z152,Z152⟩,⟨Z969,(R Z5121 u43 43),Z969,Z969⟩,⟨Z1553,Z6793,Z1553,Z1553⟩,⟨(R u113 Z2558 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z4126,Z295,Z295⟩,⟨(R Z1117 u24 24),(R Z5438 u48 48),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1823,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1823,Z1823⟩,⟨Z2893,(R (R Z7577 u24 24) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z488,(R Z4450 u48 48),Z488,Z488⟩,⟨(R u93 Z1287 93),Z5986,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,(R (R Z7200 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7762 u64 64),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z719 u80 80),(R (R Z4932 u15 15) u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1447,Z6518,Z1447,Z1447⟩,⟨Z2472,(R (R Z7418 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z181,Z3855,Z181,Z181⟩,⟨Z999,(R (R Z5201 u15 15) u106 106),Z999,Z999⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6819 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z7498,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,(R Z4170 u48 48),Z334,Z334⟩,⟨Z1144,(R Z5554 u48 48),Z1144,Z1144⟩,⟨Z1840,(R (R Z6981 u24 24) u64 64),Z1840,Z1840⟩,⟨(R u124 Z2976 124),(R Z7622 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z539,Z4555,Z539,Z539⟩,⟨Z1329,Z6078,Z1329,Z1329⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z7237 u24 24) u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z3327,(R Z7826 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4974 u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1470 29),Z6666,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2507 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3986,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1027,(R (R Z5253 u15 15) u48 48),Z1027,Z1027⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6847 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2677 u120 120),Z7519,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4234 u15 15) u48 48),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1180,(R (R Z5633 u48 48) u106 106),Z1180,Z1180⟩,⟨Z1862,(R (R Z7073 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u124 Z3079 124),(R (R Z7651 u24 24) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z559,(R (R Z4656 u48 48) u106 106),Z559,Z559⟩,⟨Z1355,Z6178,Z1355,Z1355⟩,⟨(R Z2082 u120 120),(R (R Z7303 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z928,(R Z5024 u48 48),Z928,Z928⟩,⟨(R u29 Z1501 29),Z6770,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z4062,Z276,Z276⟩,⟨(R u29 Z1050 29),(R Z5346 u43 43),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1786 u39 39) u43 43),(R (R Z6902 u16 16) u80 80),(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,⟨(R Z2783 u120 120),(R Z7538 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4318,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1235,(R (R Z5733 u48 48) u106 106),Z1235,Z1235⟩,⟨(R (R Z1945 u37 37) u46 46),(R (R Z7117 u24 24) u64 64),(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,⟨(R u124 Z3096 124),(R Z7711 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z585,(R Z4774 u15 15),Z585,Z585⟩,⟨Z1389,Z6278,Z1389,Z1389⟩,⟨Z2235,(R Z7341 u24 24),Z2235,Z2235⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4889 u43 43) u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1424,Z6362,Z1424,Z1424⟩,⟨(R u109 Z2315 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z160,Z3826,Z160,Z160⟩,⟨Z980,Z5138,Z980,Z980⟩,⟨(R u29 Z1564 29),Z6799,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z299,Z4139,Z299,Z299⟩,⟨Z1122,(R Z5459 u48 48),Z1122,Z1122⟩,⟨Z1827,Z6950,Z1827,Z1827⟩,⟨(R u113 Z2928 113),Z7583,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R Z4490 u43 43),Z499,Z499⟩,⟨Z1304,Z6006,Z1304,Z1304⟩,⟨Z1976,Z7204,Z1976,Z1976⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7775 u64 64),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z767,(R Z4947 u48 48),Z767,Z767⟩,⟨Z1451,Z6546,Z1451,Z1451⟩,⟨(R Z2482 u111 111),(R (R (R Z7423 u16 16) u24 24) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z185,Z3866,Z185,Z185⟩,⟨Z1009,(R (R Z5215 u15 15) u106 106),Z1009,Z1009⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6828 u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2615 113),(R Z7505 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4194 u15 15),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1148,Z5589,Z1148,Z1148⟩,⟨Z1848,Z6996,Z1848,Z1848⟩,⟨(R u124 Z2987 124),(R Z7634 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z544,(R Z4567 u43 43),Z544,Z544⟩,⟨Z1335,Z6102,Z1335,Z1335⟩,⟨(R u56 Z2042 56),Z7259,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,(R Z4986 u48 48),Z894,Z894⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6724,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2511 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z4012,Z244,Z244⟩,⟨Z1032,(R Z5268 u15 15),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),Z7524,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z382,Z4258,Z382,Z382⟩,⟨Z1184,Z5663,Z1184,Z1184⟩,⟨Z1866,(R (R Z7077 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u124 Z3084 124),(R Z7668 u24 24),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z563,Z4733,Z563,Z563⟩,⟨Z1359,Z6194,Z1359,Z1359⟩,⟨(R Z2133 u106 106),Z7310,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,(R Z5058 u15 15),Z932,Z932⟩,⟨(R u29 Z1506 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2530 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z4074,Z283,Z283⟩,⟨(R u93 Z1076 93),(R Z5358 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),(R Z6916 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7553,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4350 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1244,(R (R Z5769 u48 48) u106 106),Z1244,Z1244⟩,⟨(R (R Z1949 u37 37) u46 46),Z7180,(R (R Z1949 u37 37) u46 46),(R (R Z1949 u37 37) u46 46)⟩,⟨(R u124 Z3101 124),(R Z7729 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z593,Z4790,Z593,Z593⟩,⟨Z1400,(R (R Z6294 u16 16) u80 80),Z1400,Z1400⟩,⟨(R Z2240 u111 111),Z7354,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z692 u13 13) u16 16),Z4912,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1437 u60 60),Z6406,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2326 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z164,Z3830,Z164,Z164⟩,⟨Z986,(R Z5150 u106 106),Z986,Z986⟩,⟨(R u93 Z1581 93),(R Z6806 u24 24),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4151,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1133,(R (R Z5489 u48 48) u106 106),Z1133,Z1133⟩,⟨Z1831,Z6955,Z1831,Z1831⟩,⟨Z2946,Z7589,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u106 106),(R Z4496 u48 48),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1315,(R Z6026 u64 64),Z1315,Z1315⟩,⟨(R u103 Z2009 103),Z7210,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3318,(R Z7795 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4957,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u124 Z1455 124),Z6578,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R (R Z7427 u16 16) u24 24) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨Z1018,(R (R Z5228 u15 15) u106 106),Z1018,Z1018⟩,⟨Z1650,Z6832,Z1650,Z1650⟩,⟨Z2628,(R Z7510 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z345 103),(R Z4215 u15 15),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1169 u24 24),(R Z5602 u43 43),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1852,Z7039,Z1852,Z1852⟩,⟨(R u63 Z3017 63),(R Z7639 u24 24),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z548,(R Z4595 u106 106),Z548,Z548⟩,⟨Z1345,Z6126,Z1345,Z1345⟩,⟨(R (R Z2052 u39 39) u48 48),(R (R Z7293 u16 16) u80 80),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3654,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z907,(R Z4997 u48 48),Z907,Z907⟩,⟨(R u93 Z1487 93),Z6754,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2515 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,(R Z4030 u48 48),Z261,Z261⟩,⟨Z1036,(R (R Z5278 u15 15) u106 106),Z1036,Z1036⟩,⟨Z1736,(R Z6862 u64 64),Z1736,Z1736⟩,⟨(R u56 Z2746 56),Z7529,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z392,Z4274,Z392,Z392⟩,⟨Z1198,(R (R Z5693 u43 43) u48 48),Z1198,Z1198⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7084,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z3088 124),(R (R Z7686 u24 24) u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z568,Z4741,Z568,Z568⟩,⟨Z1370,Z6222,Z1370,Z1370⟩,⟨Z2156,Z7315,Z2156,Z2156⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z941,Z5078,Z941,Z941⟩,⟨(R u93 Z1529 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z287,Z4086,Z287,Z287⟩,⟨Z1091,(R Z5375 u106 106),Z1091,Z1091⟩,⟨(R u103 Z1809 103),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u56 Z2841 56),Z7559,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z460,Z4386,Z460,Z460⟩,⟨(R Z1251 u120 120),(R (R (R Z5838 u43 43) u48 48) u106 106),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1962,(R (R Z7191 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u126 Z3195 126),(R Z7740 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z600,Z4828,Z600,Z600⟩,⟨Z1408,(R (R Z6310 u16 16) u80 80),Z1408,Z1408⟩,⟨(R (R (R Z2263 u43 43) u48 48) u60 60),Z7371,(R (R (R Z2263 u43 43) u48 48) u60 60),(R (R (R Z2263 u43 43) u48 48) u60 60)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z612 u80 80),(R Z4853 u43 43),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1413,(R (R Z6330 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u124 Z2276 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z147,Z3793,Z147,Z147⟩,⟨Z960,(R Z5110 u48 48),Z960,Z960⟩,⟨(R u93 Z1534 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,(R Z4104 u48 48),Z292,Z292⟩,⟨Z1113,(R Z5426 u48 48),Z1113,Z1113⟩,⟨Z1820,(R (R Z6941 u16 16) u80 80),Z1820,Z1820⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7572 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z479,Z4430,Z479,Z479⟩,⟨(R u29 Z1260 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,(R (R Z7196 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7748,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z714,(R Z4927 u15 15),Z714,Z714⟩,⟨Z1444,Z6494,Z1444,Z1444⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7415 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z177,Z3848,Z177,Z177⟩,⟨Z993,(R (R Z5172 u43 43) u106 106),Z993,Z993⟩,⟨(R Z1604 u127 127),Z6815,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2602 113),Z7494,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4163 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1140,(R Z5527 u48 48),Z1140,Z1140⟩,⟨Z1836,(R Z6970 u64 64),Z1836,Z1836⟩,⟨(R Z2971 u62 62),Z7612,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z515,(R Z4534 u48 48),Z515,Z515⟩,⟨Z1325,Z6062,Z1325,Z1325⟩,⟨(R u103 Z2022 103),Z7224,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3324,(R Z7811 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4970,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1460,Z6642,Z1460,Z1460⟩,⟨(R u49 Z2499 49),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z194,Z3975,Z194,Z194⟩,⟨Z1024,(R (R Z5242 u15 15) u48 48),Z1024,Z1024⟩,⟨(R Z1657 u80 80),Z6840,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u124 Z2668 124),Z7516,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z357,(R (R Z4230 u15 15) u43 43),Z357,Z357⟩,⟨Z1175,(R Z5618 u106 106),Z1175,Z1175⟩,⟨Z1859,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1859,Z1859⟩,⟨(R u124 Z3034 124),(R Z7644 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z556,(R (R Z4651 u43 43) u106 106),Z556,Z556⟩,⟨Z1352,Z6158,Z1352,Z1352⟩,⟨(R u103 Z2063 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z924,(R Z5016 u48 48),Z924,Z924⟩,⟨(R u93 Z1494 93),(R Z6763 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,(R (R Z7450 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z269,(R Z4055 u15 15),Z269,Z269⟩,⟨Z1041,Z5317,Z1041,Z1041⟩,⟨(R Z1762 u106 106),(R Z6873 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2777 126),Z7535,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4295 u48 48),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1230,(R Z5718 u106 106),Z1230,Z1230⟩,⟨Z1937,Z7090,Z1937,Z1937⟩,⟨(R u124 Z3093 124),(R Z7704 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z579,Z4758,Z579,Z579⟩,⟨Z1382,Z6254,Z1382,Z1382⟩,⟨Z2224,(R Z7320 u24 24),Z2224,Z2224⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),(R Z4863 u48 48),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1418,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1418,Z1418⟩,⟨(R u124 Z2287 124),(R (R Z7403 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z156,Z3801,Z156,Z156⟩,⟨Z971,(R Z5122 u48 48),Z971,Z971⟩,⟨(R u29 Z1554 29),(R Z6794 u24 24),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2574,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z296,Z4130,Z296,Z296⟩,⟨(R Z1118 u24 24),Z5444,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1824,Z6946,Z1824,Z1824⟩,⟨(R u49 Z2895 49),Z7578,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,(R Z4451 u48 48),Z491,Z491⟩,⟨(R u93 Z1292 93),Z5990,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1973,Z1973⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7767 u64 64),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨(R Z720 u80 80),Z4940,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1448 124),Z6534,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2473,(R (R Z7419 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z182,Z3856,Z182,Z182⟩,⟨Z1003,(R (R Z5202 u15 15) u43 43),Z1003,Z1003⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6820 u24 24),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7500 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4171 u48 48),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1145,(R (R Z5567 u48 48) u106 106),Z1145,Z1145⟩,⟨Z1845,Z6984,Z1845,Z1845⟩,⟨(R u126 Z2979 126),(R Z7631 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z541,Z4556,Z541,Z541⟩,⟨Z1330,Z6086,Z1330,Z1330⟩,⟨(R (R u103 Z2028 103) u111 111),Z7240,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z3328,(R Z7831 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4981,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),Z6694,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2508 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1028,(R (R Z5261 u15 15) u106 106),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6848,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2705 u37 37) u61 61),Z7520,(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4235 u15 15) u48 48),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1181,(R (R Z5638 u43 43) u48 48),Z1181,Z1181⟩,⟨Z1863,(R (R Z7074 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u124 Z3080 124),(R Z7654 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z560,(R (R Z4674 u43 43) u48 48),Z560,Z560⟩,⟨Z1356,Z6182,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z7307,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z929,(R (R Z5036 u43 43) u106 106),Z929,Z929⟩,⟨(R u29 Z1502 29),Z6771,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z277,Z4063,Z277,Z277⟩,⟨(R u29 Z1056 29),(R Z5347 u48 48),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1787 u39 39) u43 43),Z6903,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨Z2787,Z7546,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1238,(R (R Z5738 u43 43) u48 48),Z1238,Z1238⟩,⟨(R (R Z1946 u37 37) u46 46),Z7120,(R (R Z1946 u37 37) u46 46),(R (R Z1946 u37 37) u46 46)⟩,⟨(R u124 Z3097 124),Z7714,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4777 u15 15) u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1394,Z6282,Z1394,Z1394⟩,⟨(R Z2236 u111 111),(R (R Z7342 u24 24) u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4904 u15 15),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1425,Z6374,Z1425,Z1425⟩,⟨(R u109 Z2317 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z161,Z3827,Z161,Z161⟩,⟨Z983,(R Z5141 u106 106),Z983,Z983⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6800,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2578 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,⟨Z1125,(R Z5466 u106 106),Z1125,Z1125⟩,⟨Z1828,Z6952,Z1828,Z1828⟩,⟨(R u113 Z2933 113),Z7584,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,(R Z4492 u43 43),Z502,Z502⟩,⟨Z1307,Z6014,Z1307,Z1307⟩,⟨(R u103 Z2004 103),Z7205,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u126 Z3306 126),Z7776,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),Z4952,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u124 Z1452 124),Z6554,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R Z1010 u24 24),(R (R Z5217 u15 15) u48 48),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1641,Z6829,Z1641,Z1641⟩,⟨(R u113 Z2616 113),(R Z7506 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4198 u15 15),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1160,(R Z5593 u48 48),Z1160,Z1160⟩,⟨Z1849,Z7009,Z1849,Z1849⟩,⟨(R u126 Z2990 126),(R Z7635 u24 24),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z545,(R Z4570 u48 48),Z545,Z545⟩,⟨Z1336,(R (R Z6110 u16 16) u80 80),Z1336,Z1336⟩,⟨Z2043,Z7266,Z2043,Z2043⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z900,Z4992,Z900,Z900⟩,⟨(R u93 Z1484 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z4015,Z247,Z247⟩,⟨Z1033,(R (R Z5270 u15 15) u106 106),Z1033,Z1033⟩,⟨Z1723,(R Z6855 u64 64),Z1723,Z1723⟩,⟨(R u113 Z2719 113),Z7525,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z385,Z4262,Z385,Z385⟩,⟨Z1195,(R Z5667 u48 48),Z1195,Z1195⟩,⟨Z1867,(R (R Z7078 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u124 Z3085 124),(R Z7670 u24 24),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z564,Z4735,Z564,Z564⟩,⟨Z1360,Z6206,Z1360,Z1360⟩,⟨Z2150,Z7311,Z2150,Z2150⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3730,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,(R Z5063 u15 15),Z933,Z933⟩,⟨(R u29 Z1508 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z284,Z4078,Z284,Z284⟩,⟨(R u93 Z1077 93),Z5363,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1797 103),Z6918,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u103 Z2829 103),Z7555,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4351 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1248,(R (R Z5774 u43 43) u48 48),Z1248,Z1248⟩,⟨Z1956,(R (R Z7188 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u124 Z3102 124),Z7733,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z594,(R Z4794 u48 48),Z594,Z594⟩,⟨Z1403,(R (R Z6298 u16 16) u80 80),Z1403,Z1403⟩,⟨(R Z2241 u111 111),Z7356,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R Z4915 u43 43),(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R Z1438 u60 60),Z6410,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z165,Z3832,Z165,Z165⟩,⟨Z988,(R Z5151 u43 43),Z988,Z988⟩,⟨(R u93 Z1582 93),Z6807,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),(R Z7489 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4152,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1134,(R (R Z5494 u43 43) u48 48),Z1134,Z1134⟩,⟨Z1832,Z6956,Z1832,Z1832⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7596 u64 64),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z509 u106 106),Z4518,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1316,(R (R Z6042 u16 16) u80 80),Z1316,Z1316⟩,⟨(R u103 Z2010 103),Z7213,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z3319,Z7797,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z776 u111 111),(R Z4959 u106 106),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1456,Z6586,Z1456,Z1456⟩,⟨(R u49 Z2490 49),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z190,Z3882,Z190,Z190⟩,⟨Z1019,(R (R Z5230 u15 15) u48 48),Z1019,Z1019⟩,⟨(R Z1653 u80 80),Z6833,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2647 56),(R (R Z7511 u24 24) u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4218 u15 15),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1170 u24 24),(R Z5603 u48 48),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1853,(R (R Z7053 u16 16) u80 80),Z1853,Z1853⟩,⟨(R (R Z3023 u43 43) u60 60),(R Z7640 u24 24),(R (R Z3023 u43 43) u60 60),(R (R Z3023 u43 43) u60 60)⟩⟩,⟨⟨Z550,(R Z4599 u43 43),Z550,Z550⟩,⟨Z1347,Z6130,Z1347,Z1347⟩,⟨(R u103 Z2057 103),(R (R Z7294 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3660,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z908,(R Z5006 u43 43),Z908,Z908⟩,⟨(R u93 Z1489 93),Z6755,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,(R Z4031 u48 48),Z262,Z262⟩,⟨Z1037,(R (R Z5280 u15 15) u48 48),Z1037,Z1037⟩,⟨Z1751,Z6863,Z1751,Z1751⟩,⟨(R u56 Z2750 56),(R Z7530 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z395,Z4276,Z395,Z395⟩,⟨Z1199,Z5708,Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z7085,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z3089 124),(R (R Z7687 u24 24) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z569,Z4742,Z569,Z569⟩,⟨Z1374,Z6226,Z1374,Z1374⟩,⟨(R (R Z2158 u41 41) u46 46),Z7316,(R (R Z2158 u41 41) u46 46),(R (R Z2158 u41 41) u46 46)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z954,(R Z5083 u48 48),Z954,Z954⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z6784 u16 16) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2551 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z288,Z4087,Z288,Z288⟩,⟨Z1095,(R Z5377 u48 48),Z1095,Z1095⟩,⟨(R u103 Z1810 103),(R (R Z6935 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u56 Z2846 56),(R Z7560 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z471,Z4387,Z471,Z471⟩,⟨(R Z1252 u120 120),Z5954,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1963,(R (R Z7192 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u126 Z3196 126),Z7741,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z601,(R Z4832 u43 43),Z601,Z601⟩,⟨Z1409,(R (R Z6314 u16 16) u80 80),Z1409,Z1409⟩,⟨(R (R Z2266 u43 43) u60 60),(R Z7376 u64 64),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3508,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z613 u80 80),(R Z4854 u48 48),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,(R (R Z6334 u16 16) u80 80),Z1414,Z1414⟩,⟨Z2277,(R (R Z7400 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z148,Z3794,Z148,Z148⟩,⟨Z967,Z5117,Z967,Z967⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6790 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2556 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,(R Z4122 u15 15),Z293,Z293⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨Z1821,(R (R Z6942 u16 16) u80 80),Z1821,Z1821⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7575 u24 24),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z483,(R Z4442 u106 106),Z483,Z483⟩,⟨(R u93 Z1281 93),Z5974,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1970,(R (R Z7198 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7751,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z715,(R (R Z4930 u15 15) u106 106),Z715,Z715⟩,⟨Z1445,Z6506,Z1445,Z1445⟩,⟨(R u109 Z2364 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3849,Z178,Z178⟩,⟨Z997,(R (R Z5173 u48 48) u106 106),Z997,Z997⟩,⟨Z1606,(R Z6817 u64 64),Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z7495,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,(R Z4167 u43 43),Z331,Z331⟩,⟨Z1142,(R Z5537 u48 48),Z1142,Z1142⟩,⟨Z1837,(R Z6975 u24 24),Z1837,Z1837⟩,⟨(R (R Z2972 u60 60) u62 62),Z7613,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z520,(R Z4535 u48 48),Z520,Z520⟩,⟨Z1327,Z6070,Z1327,Z1327⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z7227 u24 24),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z3325,(R Z7816 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4972 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1468 29),(R Z6650 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3979,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1025,(R Z5248 u15 15),Z1025,Z1025⟩,⟨(R Z1658 u80 80),Z6841,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u124 Z2669 124),Z7517,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z360,(R (R Z4231 u15 15) u43 43),Z360,Z360⟩,⟨Z1177,(R Z5619 u43 43),Z1177,Z1177⟩,⟨Z1860,(R (R Z7071 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u124 Z3035 124),(R Z7646 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z557,(R (R Z4654 u48 48) u106 106),Z557,Z557⟩,⟨Z1353,Z6170,Z1353,Z1353⟩,⟨(R u103 Z2065 103),(R (R Z7299 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3679,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,(R Z5022 u106 106),Z926,Z926⟩,⟨(R u93 Z1496 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z4058,Z270,Z270⟩,⟨Z1042,(R Z5322 u48 48),Z1042,Z1042⟩,⟨(R Z1763 u106 106),(R Z6882 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2778 126),Z7536,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z406,(R Z4296 u48 48),Z406,Z406⟩,⟨Z1232,(R Z5719 u43 43),Z1232,Z1232⟩,⟨Z1940,(R Z7094 u64 64),Z1940,Z1940⟩,⟨(R u124 Z3094 124),Z7705,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z580,(R Z4762 u43 43),Z580,Z580⟩,⟨Z1383,Z6266,Z1383,Z1383⟩,⟨Z2229,(R Z7332 u24 24),Z2229,Z2229⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),(R Z4871 u48 48),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1419,Z6350,Z1419,Z1419⟩,⟨(R u124 Z2288 124),(R (R Z7404 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z158,Z3813,Z158,Z158⟩,⟨Z972,Z5128,Z972,Z972⟩,⟨(R u29 Z1555 29),Z6795,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R (R Z7479 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z297,Z4134,Z297,Z297⟩,⟨(R Z1119 u24 24),(R Z5449 u48 48),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1825,Z6948,Z1825,Z1825⟩,⟨(R u113 Z2921 113),Z7581,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,(R Z4452 u48 48),Z496,Z496⟩,⟨(R u93 Z1293 93),Z5994,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z7202,Z1974,Z1974⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7769,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z4942,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1449 124),Z6538,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2475,(R (R Z7420 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z183,Z3857,Z183,Z183⟩,⟨Z1004,(R (R Z5203 u15 15) u48 48),Z1004,Z1004⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6822 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R Z7502 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4172 u48 48),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1146,(R (R Z5572 u43 43) u48 48),Z1146,Z1146⟩,⟨Z1846,(R Z6991 u64 64),Z1846,Z1846⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7632 u64 64),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z542,(R Z4562 u106 106),Z542,Z542⟩,⟨Z1332,Z6090,Z1332,Z1332⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7247 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z3335,(R Z7847 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4982,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1474 29),(R Z6706 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2509 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4002,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1030,(R (R Z5262 u15 15) u43 43),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6849,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7521 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4236 u15 15) u48 48),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1182,Z5653,Z1182,Z1182⟩,⟨Z1864,(R (R Z7075 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u124 Z3081 124),(R Z7660 u24 24),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z561,(R (R Z4675 u43 43) u48 48),Z561,Z561⟩,⟨Z1357,(R Z6186 u24 24),Z1357,Z1357⟩,⟨(R u109 Z2122 109),(R Z7308 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,(R (R Z5037 u48 48) u106 106),Z930,Z930⟩,⟨(R u29 Z1503 29),Z6773,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z4067,Z281,Z281⟩,⟨(R u29 Z1057 29),Z5354,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1788 u39 39),Z6906,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2791 56),Z7547,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4326,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1239,(R Z5754 u106 106),Z1239,Z1239⟩,⟨(R Z1947 u37 37),(R (R Z7173 u16 16) u80 80),(R Z1947 u37 37),(R Z1947 u37 37)⟩,⟨(R u124 Z3098 124),(R Z7717 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4778 u15 15) u43 43),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1395,Z6286,Z1395,Z1395⟩,⟨(R Z2237 u111 111),Z7344,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4906,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1427,Z6378,Z1427,Z1427⟩,⟨(R u109 Z2322 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z162,Z3828,Z162,Z162⟩,⟨Z984,(R Z5142 u43 43),Z984,Z984⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6803,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2579 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z303,Z4146,Z303,Z303⟩,⟨Z1127,(R Z5468 u48 48),Z1127,Z1127⟩,⟨Z1829,Z6953,Z1829,Z1829⟩,⟨(R u113 Z2939 113),Z7585,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z506,(R Z4494 u48 48),Z506,Z506⟩,⟨Z1309,Z6018,Z1309,Z1309⟩,⟨(R u103 Z2006 103),Z7208,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u124 Z3309 124),Z7777,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4953,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1453,Z6558,Z1453,Z1453⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,⟨(R Z1014 u24 24),(R Z5225 u15 15),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1643,Z6830,Z1643,Z1643⟩,⟨(R u113 Z2617 113),(R Z7507 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,(R Z4202 u15 15),Z343,Z343⟩,⟨Z1161,Z5598,Z1161,Z1161⟩,⟨Z1850,(R Z7030 u64 64),Z1850,Z1850⟩,⟨Z2999,(R Z7636 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z546,(R Z4571 u48 48),Z546,Z546⟩,⟨Z1341,Z6114,Z1341,Z1341⟩,⟨(R u56 Z2046 56),(R Z7277 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨Z905,(R Z4995 u106 106),Z905,Z905⟩,⟨(R u93 Z1485 93),Z6750,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2513 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z250,(R Z4022 u106 106),Z250,Z250⟩,⟨Z1034,(R (R Z5271 u15 15) u43 43),Z1034,Z1034⟩,⟨Z1734,Z6856,Z1734,Z1734⟩,⟨Z2734,Z7526,Z2734,Z2734⟩⟩,⟨⟨Z389,Z4266,Z389,Z389⟩,⟨Z1196,(R Z5675 u48 48),Z1196,Z1196⟩,⟨Z1868,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1868,Z1868⟩,⟨(R u124 Z3086 124),(R (R Z7672 u24 24) u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z565,Z4736,Z565,Z565⟩,⟨Z1368,Z6210,Z1368,Z1368⟩,⟨Z2151,Z7313,Z2151,Z2151⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3732,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,(R (R Z5066 u15 15) u106 106),Z934,Z934⟩,⟨(R u93 Z1527 93),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z4082,Z285,Z285⟩,⟨(R u93 Z1082 93),(R Z5368 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,(R (R Z6932 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u103 Z2832 103),(R Z7556 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z455,(R Z4352 u48 48),Z455,Z455⟩,⟨(R Z1249 u120 120),(R (R Z5797 u48 48) u106 106),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1957,(R (R Z7189 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u124 Z3103 124),Z7734,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z595,(R Z4808 u48 48),Z595,Z595⟩,⟨Z1406,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1406,Z1406⟩,⟨Z2242,(R Z7361 u64 64),Z2242,Z2242⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R Z4916 u48 48),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1440,Z6422,Z1440,Z1440⟩,⟨(R u109 Z2357 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z172,Z3842,Z172,Z172⟩,⟨Z989,(R Z5152 u48 48),Z989,Z989⟩,⟨(R u93 Z1590 93),Z6808,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z7490,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4154,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1135,(R Z5516 u48 48),Z1135,Z1135⟩,⟨Z1833,Z6957,Z1833,Z1833⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7604 u64 64),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4526 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1321,Z6046,Z1321,Z1321⟩,⟨(R u103 Z2013 103),(R Z7215 u24 24),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3320,Z7798,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z830,(R Z4961 u48 48),Z830,Z830⟩,⟨(R u124 Z1457 124),Z6606,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2492 49),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z191,Z3923,Z191,Z191⟩,⟨Z1020,(R Z5237 u15 15),Z1020,Z1020⟩,⟨Z1654,Z6836,Z1654,Z1654⟩,⟨(R Z2652 u60 60),Z7512,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z347,(R Z4219 u15 15),Z347,Z347⟩,⟨(R Z1171 u24 24),Z5608,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1854,Z7054,Z1854,Z1854⟩,⟨(R u124 Z3028 124),(R Z7641 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z551,(R Z4602 u48 48),Z551,Z551⟩,⟨Z1348,Z6142,Z1348,Z1348⟩,⟨(R u103 Z2058 103),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z920,(R Z5007 u48 48),Z920,Z920⟩,⟨(R u93 Z1490 93),Z6756,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,(R Z4032 u48 48),Z263,Z263⟩,⟨Z1038,(R (R (R Z5292 u15 15) u43 43) u106 106),Z1038,Z1038⟩,⟨(R Z1759 u106 106),Z6864,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2759 u62 62),Z7532,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z398,Z4278,Z398,Z398⟩,⟨Z1200,(R Z5710 u106 106),Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7086,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z3090 124),Z7689,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z573,(R Z4744 u106 106),Z573,Z573⟩,⟨Z1375,(R Z6230 u64 64),Z1375,Z1375⟩,⟨(R (R Z2161 u41 41) u46 46),Z7317,(R (R Z2161 u41 41) u46 46),(R (R Z2161 u41 41) u46 46)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z957,Z5091,Z957,Z957⟩,⟨(R u93 Z1531 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,(R Z4094 u106 106),Z289,Z289⟩,⟨Z1101,(R Z5385 u48 48),Z1101,Z1101⟩,⟨Z1815,(R (R Z6937 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u56 Z2852 56),(R Z7567 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z472,(R Z4402 u48 48),Z472,Z472⟩,⟨(R Z1253 u120 120),Z5958,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1966,(R (R Z7193 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u126 Z3198 126),Z7742,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z605,(R Z4833 u48 48),Z605,Z605⟩,⟨Z1410,(R (R Z6318 u16 16) u80 80),Z1410,Z1410⟩,⟨(R (R (R Z2267 u43 43) u48 48) u60 60),Z7378,(R (R (R Z2267 u43 43) u48 48) u60 60),(R (R (R Z2267 u43 43) u48 48) u60 60)⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26288 ok26288)
