import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 8560036937906308562980) (lf 57349)) (node (lf 97318390292645) (lf 131952334995552) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175328511995280900106) (lf 954862082686713908) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792478765) (lf 1130533261190987832) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305739406784581795878) (lf 7305658333200028598407)) (node (lf 93091568025198314593337364) (lf 1135017065582231568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 9372080996614564446262) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662171752) (lf 792724803009429512) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46732801122323) (lf 139646432993296) (lf 140753059053672) (lf 46732801122323)) (node (lf 516139) (lf 1135017065582231592) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 9298122895628379537484) (lf 1728715) (lf 1728715)) (node (lf 8523800663) (lf 6789077437138304417806) (lf 8523800663) (lf 8523800663))) (node (node (lf 29140078370853) (lf 1597504) (lf 140753863868504) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 8855392013067104190508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 1130534357749841932) (lf 7852564517) (lf 7852564517)) (node (lf 140204310388959) (lf 9076536755975767752724) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204363) (lf 3424567) (lf 828752497295687716) (lf 1204363)) (node (lf 1433647) (lf 139646432772112) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 12080382004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 138001997561926) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 3309935) (lf 936839987864404006) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 1080980466318344208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 16912449600) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856689) (lf 1153022668803866632) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295670933) (lf 138549404860456) (lf 9002947957855609290808) (lf 14295670933)) (node (lf 4362575925) (lf 116554675683368) (lf 4362575925) (lf 4362575925)) (node (lf 2072797) (lf 139652339056726) (lf 2072797) (lf 2072797)) (node (lf 1144050111280365782) (lf 9002749776382260445198) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 30239724216359) (lf 1144024264971190339) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 819750796135940142) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 138000521658388) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 1153055654958497812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9076689887159191650340) (lf 9463472261)) (node (lf 96218744414351) (lf 1080959575597105168) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 900819985864589366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 138004682096728) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988683) (lf 3506557) (lf 936849889374634040) (lf 11610988683)) (node (lf 135802505339063) (lf 95661806960680) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 7822338331533634011208) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 9076861008551869251592) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 95668450885678) (lf 7674737355146901635140) (lf 963870385950048390)) (node (lf 8523358271) (lf 7379508371979579588652) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323098192) (lf 1135024762163822678) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1693418338862825560) (lf 1062946278613024782) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 31338833174537) (lf 1135019269370642508) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 7896125293534955274286) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1130537656955863062) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 7674593214670058078230) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 8781695104366632828964) (lf 1543626759)) (node (lf 1466419) (lf 100062001020944) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078722576) (lf 8855355989767643299894) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203907735783) (lf 1130538762775740532) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11678113930) (lf 4496818192) (lf 140750777352262) (lf 11678113930)) (node (lf 31339772813353) (lf 100062001020968) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 1135017065582428232) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 828759097855115276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120958896734348) (lf 98966986031156) (lf 9076861042636729712710) (lf 120958896734348)) (node (lf 175926223011896) (lf 1135001672419377196) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892547) (lf 1130531058946473992) (lf 1892547) (lf 1892547)) (node (lf 114852565098911132447113276) (lf 140747018534926) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15772000427) (lf 16913031292) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 9371909855430677545006) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 138001058758712) (lf 128108541542600) (lf 128108541542600)) (node (lf 3162391) (lf 140749300744214) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 828759099465728036) (lf 155655)) (node (lf 97318390243469) (lf 138546787385411) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053954476615417994) (lf 1144013269854847028) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 140754334187576) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 22541129293829) (lf 3342691) (lf 8707691956389057855526) (lf 22541129293829)) (node (lf 99517816152213) (lf 112156629106704) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 1135017065582231616) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 1153012773199069192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981059645083369476) (lf 10939269160) (lf 140753864360052) (lf 10182981059645083369476)) (node (lf 1564861) (lf 963882476215304232) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1144026463994642508) (lf 1810525) (lf 1810525)) (node (lf 69826975260759) (lf 675618015336906766) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88253503491431971867082756) (lf 131952334995520) (lf 9076870070726705397868) (lf 88253503491431971867082756)) (node (lf 112713432342661) (lf 9371909854331165917228) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1130494775464869902) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099734106302) (lf 828759098391986196) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 9002839860469435924516) (lf 7158066364012550996100)) (node (lf 11142328850567594852390) (lf 11543085072) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 112713566560397) (lf 7896161325630509187124) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 1130537660177088582) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476770955) (lf 3457393) (lf 1153035864956862502) (lf 11476770955)) (node (lf 31339772698647) (lf 138546787385360) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1080980466318344256) (lf 1761367) (lf 1761367)) (node (lf 141303419314385) (lf 8560172030501967134728) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237015) (lf 810742501865848876) (lf 1062950674377670712) (lf 1237015)) (node (lf 8389107765) (lf 138546787385384) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 138554572243056) (lf 794719) (lf 794719)) (node (lf 1144050110474928310) (lf 6789149494732342476814) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88859811120685952352403462) (lf 954875276826345507) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 918829986595995694) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 1130517865612050452) (lf 7986798663) (lf 7986798663)) (node (lf 3260675) (lf 7231862349700968775702) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 8707800041680603316260) (lf 10000375941)) (node (lf 7010555477762724118670) (lf 98960341893136) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 963870381587300406) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929839) (lf 1130533264412213352) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13758472325) (lf 3408255) (lf 1071957878195994680) (lf 13758472325)) (node (lf 135801968418983) (lf 1080959575597105192) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 116561655005256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880243) (lf 1152999579327774732) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237129) (lf 95668451147822) (lf 936856480538820676) (lf 1237129)) (node (lf 516143) (lf 8855247897879028072492) (lf 516143) (lf 516143)) (node (lf 827427) (lf 1144052852273938528) (lf 827427) (lf 827427)) (node (lf 1693417238545760312) (lf 140749300678670) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 57728185999397) (lf 14228676692) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964745) (lf 9371864819434403758126) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161893) (lf 138000521805862) (lf 7584161893) (lf 7584161893)) (node (lf 3244301) (lf 9002758787979561713686) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 9076861023945032040484) (lf 4764917767)) (node (lf 16308936883) (lf 112155286831120) (lf 16308936883) (lf 16308936883)) (node (lf 16107839692) (lf 117659958689846) (lf 16107839692) (lf 16107839692)) (node (lf 140203773452463) (lf 792710509358055432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898505) (lf 112163272884240) (lf 1071971072335528016) (lf 44531361898505)) (node (lf 3825655849) (lf 112155286831144) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 117661435084876) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 828739303156154380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 157236471513110) (lf 900827140072210486) (lf 1098992666073038928) (lf 157236471513110)) (node (lf 680003) (lf 9371846803936382615596) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131196) (lf 1153056754067488782) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8633859947400709554314) (lf 963886874261880899) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 9298239972726016966702) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 16845766744) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 1153030366324899862) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 96768029818916) (lf 1138821)) (node (lf 103915460010125) (lf 1144052854756982908) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 7822338320538517733428) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429613) (lf 138001863344196) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 7305793449980110340134) (lf 79791760605864921497911300)) (node (lf 101716973625493) (lf 14227767312) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 112156629106752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 1044931879700856840) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408787) (lf 112163272884264) (lf 882806687940509752) (lf 14295408787)) (node (lf 1564851) (lf 1144026463994478632) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 117661971955796) (lf 6241820749) (lf 6241820749)) (node (lf 69826975031351) (lf 792723703900438542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 918844288233209928) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 9298239971626505338924) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1130512367651176462) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002353) (lf 1098975076034707476) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 7674728330355460833316) (lf 2483101701)) (node (lf 97318524510351) (lf 1135001672419213328) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 9371900851529957670964) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 1130531063778312272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 909820592747806859) (lf 3449251) (lf 140748629147686) (lf 909820592747806859)) (node (lf 65424633258007) (lf 1144052852273938448) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 1135024762163740736) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445818464107210014928) (lf 8560181037701221892104) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838921751) (lf 954857689941966892) (lf 8707908139066776682552) (lf 5838921751)) (node (lf 16980091061) (lf 783720897457799212) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 8855401042256591503444) (lf 17114587351) (lf 17114587351)) (node (lf 7986913337) (lf 8560036925811680657422) (lf 7986913337) (lf 7986913337))) (node (node (lf 819750800901554310) (lf 112161125564492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 95663954591790) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 1130537656821645332) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 8560027923010472411158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 1153035864822644772) (lf 13221666949)) (node (lf 8781505959783715618958) (lf 98962489376784) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 109963377180726) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541573222) (lf 140754334580840) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1140973579) (lf 1335363) (lf 107763951403076) (lf 1140973579)) (node (lf 7010591510958326464662) (lf 900818886352863272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 138551887888456) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566579) (lf 6789140486433576091660) (lf 8389566579) (lf 8389566579))) (node (node (lf 1515669) (lf 819754099167117364) (lf 140750642413636) (lf 1515669)) (node (lf 17114325175) (lf 7527091331768779194412) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1130484879457419272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089211) (lf 9002839848374808018958) (lf 2089211) (lf 2089211))) (node (node (lf 10920940896786378440712) (lf 786499) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120437257) (lf 131953073193006) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 1130517866820010022) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375377) (lf 882802294054748182) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 891809494383247398) (lf 11208302727)) (node (lf 1482805) (lf 131948912050192) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 139650191573046) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374702) (lf 6125057697579801018376) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1225023080250851336) (lf 117653516083216) (lf 127555160834136) (lf 1225023080250851336)) (node (lf 4362543145) (lf 138546787123240) (lf 4362543145) (lf 4362543145)) (node (lf 12765696389844770111562) (lf 139651667968076) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1135041812513980596) (lf 1153035863212032012) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 319523) (lf 963870381587324982) (lf 9076843033735778336848) (lf 319523)) (node (lf 1728707) (lf 918828888426643500) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 138000521592844) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 792723704303091732) (lf 2089087) (lf 2089087))) (node (node (lf 59926403964941) (lf 1080980466318344227) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 7379517383576880857140) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 138005085290612) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 9076861016248450646038) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 140749300858916) (lf 1138823)) (node (lf 8707655931444491223180) (lf 112155286634512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 9298077846437966217268) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 1130537660042870852) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004103) (lf 3162479) (lf 891803991590617126) (lf 13490004103)) (node (lf 134702322458773) (lf 16912449552) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 14227767360) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363505) (lf 7305739390291907379208) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1482901) (lf 117660831105064) (lf 7674737348549831868472) (lf 1482901)) (node (lf 2056371) (lf 16107044904) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 139652204838996) (lf 16980353237) (lf 16980353237)) (node (lf 140204310323415) (lf 7674584203072756809742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1026915284114751620) (lf 963880277192015939) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 819750793988456494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 1130534357884059662) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304291885296) (lf 9002839851673342902292) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 891802892078989348) (lf 4630618117)) (node (lf 131403519221927) (lf 918829986595848208) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 1144013269855109172) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 1130538760359821392) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42334217707533) (lf 3391869) (lf 9076861025044543668262) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 900814488306286632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 139646433230912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818464106941382832) (lf 1153035862943596552) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159239) (lf 1135001675037114412) (lf 9003083065844430651448) (lf 12282159239)) (node (lf 1564735) (lf 783720899605282860) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1135023662652194900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7852597337) (lf 891809492772634638) (lf 7852597337) (lf 7852597337))) (node (node (lf 8486322024707295297670) (lf 1080976071694614604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 109962840309806) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 138000521674774) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 792724803948953622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1098968476817227812) (lf 1006706695)) (node (lf 131953275027628) (lf 900819985864507408) (lf 131953275027628) (lf 131953275027628)) (node (lf 62127843385361) (lf 9371846809433940754486) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541540398) (lf 1130538762238869612) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 9961448974183116652550) (lf 98960543219728) (lf 108863463030854) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 100059853537320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 8855392028460266979400) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566517) (lf 8560027917512914272268) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220749) (lf 12080144436) (lf 8560226107782356140102) (lf 1220749)) (node (lf 1441187619047702584) (lf 9297978762848117375020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1130511267736879112) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347548) (lf 8560181040999756775438) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7181017131) (lf 16107044931) (lf 7181017131) (lf 7181017131)) (node (lf 57730333810761) (lf 9298113871936450363438) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388489) (lf 1130534359494672422) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178773) (lf 1044931880640380950) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 1098975077242667046) (lf 13355835527)) (node (lf 64325255864341) (lf 13422362640) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1080963973644025910) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 738665111585325064) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 138546786885648) (lf 17181311064) (lf 12013707411)) (node (lf 516157) (lf 954873077803057192) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 9298113888429124780108) (lf 2056413) (lf 2056413)) (node (lf 1135041811574325428) (lf 792714907807285262) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1368227) (lf 112155286855744) (lf 1153055658985029712) (lf 1368227)) (node (lf 46734412128261) (lf 11543511084) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 1130517865075179532) (lf 7852630117) (lf 7852630117)) (node (lf 141304358953183) (lf 7674584206371291693076) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11068532865973856059428) (lf 1080981565829988419) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560226109437932765320) (lf 9297978767246163886132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1130512370469748792) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 7231871364596804927524) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 8707610890496253411364) (lf 90117)) (node (lf 97318390292621) (lf 131954482479200) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 98962489475124) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930661) (lf 1130534360702631992) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1122313) (lf 3195235) (lf 7674674288259443916838) (lf 1122313)) (node (lf 93091568025198314593222676) (lf 1144024264971190288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133264076821) (lf 13422362688) (lf 51133264076821) (lf 51133264076821)) (node (lf 1657386792662171728) (lf 6789149491433807593480) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1243022085866012676) (lf 94568939094056) (lf 1108015262517346412) (lf 1243022085866012676)) (node (lf 1007679) (lf 1144024264971190312) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 9371909871923351961676) (lf 2056403) (lf 2056403)) (node (lf 8523800631) (lf 7231799294908138962958) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528894308389) (lf 116559171977280) (lf 140753998102616) (lf 55528894308389)) (node (lf 97926681115943859833552900) (lf 9298113870836938735660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1130537656284774412) (lf 6778560549) (lf 6778560549)) (node (lf 140204310388927) (lf 1153011674492731412) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335435) (lf 3277113) (lf 8560118002699601379364) (lf 1335435)) (node (lf 25841409253391) (lf 819749693805658128) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323595) (lf 131953475846196) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 1130531063107223622) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 3342703) (lf 8560226090190170095654) (lf 2885787659)) (node (lf 9002857884217955877012) (lf 1135023662652096528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 17046683712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347153) (lf 7305793433487435923464) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12147925125) (lf 138551552344104) (lf 9076734934150581715000) (lf 12147925125)) (node (lf 4362575917) (lf 1080980466318344232) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 16107044960) (lf 1826911) (lf 1826911)) (node (lf 1144050111280365750) (lf 9076536752677232869390) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88858040197222780681601030) (lf 13691543628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 8855256906177794457646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 1130504671472320532) (lf 7986864231) (lf 7986864231)) (node (lf 3195139) (lf 6125057705276382412822) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 1153030367264423972) (lf 10000343173)) (node (lf 131403384971431) (lf 1135002771930857488) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 918834384642506806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 138005084799064) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472331) (lf 3539325) (lf 101166881636408) (lf 13758472331)) (node (lf 101717107859607) (lf 11677319208) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 7896125307828606435400) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 1153055654153191432) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237141) (lf 918829992434565166) (lf 891820484265033796) (lf 1237141)) (node (lf 4228309039) (lf 98967589650476) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 9372026971011221946454) (lf 843877) (lf 843877)) (node (lf 1693418338862825528) (lf 1071953477867782158) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 57728185999399) (lf 1144026466477916236) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 918829987938271278) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1130512369127571492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 747680007421476886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 9003056033251550101540) (lf 2617368583)) (node (lf 3691421747) (lf 1135007169977434128) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 9298077847537477845046) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058031) (lf 140753863925876) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11678113926) (lf 109964249595920) (lf 114361021169744) (lf 11678113926)) (node (lf 3825655861) (lf 1135007169977434152) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438565960) (lf 1144024264971386952) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576181) (lf 936845488912203788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6375858199) (lf 1135006073083625524) (lf 1044949469739286608) (lf 6375858199)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1130533257969762312) (lf 1892515) (lf 1892515)) (node (lf 141304224719085) (lf 1153049057485979662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745452171) (lf 17046986878) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 1080959575597514798) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957033582792) (lf 138001864065092) (lf 131957033582792) (lf 131957033582792)) (node (lf 3211543) (lf 828744800714293270) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548871) (lf 3326251) (lf 882802294994272292) (lf 548871)) (node (lf 130304007577765) (lf 138551552344160) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 7822320306140008218676) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1130512371275055172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 40134926016521) (lf 3178857) (lf 9002839861568947552294) (lf 40134926016521)) (node (lf 134702322573477) (lf 1080976068271767568) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1144024264971190336) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 828759097586679816) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1243039680132456452) (lf 109964249595944) (lf 140753998577782) (lf 1243039680132456452)) (node (lf 1548467) (lf 112156629106728) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 9298239989218691383372) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260727) (lf 8559964868217642598414) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274378863047984037892) (lf 138549404860480) (lf 9076897092324469669996) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 1080958476085887020) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 96766553710606) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099733975230) (lf 891809493175287828) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3375425) (lf 9076626836764408348708) (lf 1089541)) (node (lf 11142328850567594852366) (lf 954857684640038928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871693) (lf 954862083492184116) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 1130538759688732742) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624254603) (lf 3482023) (lf 1044926379995103270) (lf 13624254603)) (node (lf 65424767508519) (lf 139646433230864) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 1135023662652096576) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419314353) (lf 1153029265873731592) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691175955) (lf 94568939257900) (lf 1098979471933505592) (lf 3691175955)) (node (lf 8389107757) (lf 139646433230888) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 139654083887216) (lf 8523604055) (lf 8523604055)) (node (lf 9372058511608756486326) (lf 7305658328797149446158) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100617059360903) (lf 954875282128011340) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023044231) (lf 11677466670) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 137998642118676) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 7305649325995941199894) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 8781587017975575740452) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 918833285130780688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 100062001102902) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 1130534363923857512) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13758734477) (lf 3441023) (lf 1098979475960266808) (lf 13758734477)) (node (lf 135801968418967) (lf 1144009971319816232) (lf 135801968418967) (lf 135801968418967)) (node (lf 999917328870719638) (lf 117661166649416) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16309182643) (lf 6051207673089068548108) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515671) (lf 1080959579020197934) (lf 8560226106682844512324) (lf 1515671)) (node (lf 8523341871) (lf 9297969755648862617644) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 9372081028500401651824) (lf 876647) (lf 876647)) (node (lf 1024123) (lf 7305739393590442262542) (lf 1024123) (lf 1024123))) (node (node (lf 57727112224777) (lf 14362001475) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 116559910174766) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258185) (lf 1130504672680280102) (lf 7047258185) (lf 7047258185)) (node (lf 3293453) (lf 9076545764274534137878) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 1153051257985663012) (lf 4765048839)) (node (lf 12282388627) (lf 524304) (lf 12282388627) (lf 12282388627)) (node (lf 16107839688) (lf 12214599734) (lf 16107839688) (lf 16107839688)) (node (lf 1144046262788374758) (lf 792711608869699592) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44531361882121) (lf 1335312) (lf 1098992670099800144) (lf 44531361882121)) (node (lf 35737953542185) (lf 524328) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 13690994764) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 9002839847275296391180) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 157236471513102) (lf 12215148598) (lf 1107999865461997648) (lf 157236471513102)) (node (lf 1614019) (lf 112161729380396) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 140754333794312) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345000124) (lf 6051207677487115059220) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1417261) (lf 963886881576763476) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9372026949020989390894) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960523) (lf 138004279984232) (lf 7449960523) (lf 7449960523)) (node (lf 3440927) (lf 936831191771381782) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1044931881579905060) (lf 1204357)) (node (lf 130303739076749) (lf 100059182333968) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 7896125296833490157620) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1130531062973005892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9740205152082650513412) (lf 3178861) (lf 882796792335859750) (lf 9740205152082650513412)) (node (lf 134702591025317) (lf 14362001424) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1080976068271767616) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074449) (lf 1098975075229401096) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408787) (lf 1335336) (lf 8560172056890246201400) (lf 14295408787)) (node (lf 1564843) (lf 14227767336) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 14227865684) (lf 8389369941) (lf 8389369941)) (node (lf 140204310421719) (lf 6789140487533087719438) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229502117) (lf 13422362691) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 98967723868206) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1130517865209397262) (lf 16443547845) (lf 16443547845)) (node (lf 141304291885296) (lf 140749300727828) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 882795692824231972) (lf 4630585349)) (node (lf 131403519221931) (lf 1144008871808172048) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323533) (lf 8855401024664405458996) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1130533262801600592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 3187075) (lf 8707908129171172032550) (lf 1155085)) (node (lf 65424633159703) (lf 810742494416699432) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1144031961552699456) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107210014896) (lf 1153030365385375752) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256777044238822162438) (lf 963864884029186092) (lf 9003056044246666379320) (lf 10256777044238822162438)) (node (lf 1548461) (lf 95669054717996) (lf 1548461) (lf 1548461)) (node (lf 17047478486) (lf 9298122900026426048596) (lf 17047478486) (lf 17047478486)) (node (lf 7986815065) (lf 1153012773601722382) (lf 7986815065) (lf 7986815065))) (node (node (lf 1035927981531652258) (lf 112156629106755) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466154191170060422) (lf 1080959575597252654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 1130538756333289492) (lf 15638257863) (lf 15638257863)) (node (lf 3449251) (lf 8781388851895389683734) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 1044925280483475492) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 1135006070465789968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 7896107283534492270646) (lf 62127843418129) (lf 62127843418129)) (node (lf 110621361578709332567834670) (lf 1130534364192292972) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1140973575) (lf 131952334995523) (lf 1044942877501489220) (lf 1140973575)) (node (lf 9076653869361651925158) (lf 12080021544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 139651399532616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852679253) (lf 7305649320498383061004) (lf 7852679253) (lf 7852679253))) (node (node (lf 12416360585) (lf 98966985769012) (lf 1153049061109858372) (lf 12416360585)) (node (lf 17114325167) (lf 7822239236948668891180) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1130494775062216712) (lf 1892581) (lf 1892581)) (node (lf 2056435) (lf 1153022669206519822) (lf 2056435) (lf 2056435))) (node (node (lf 10920940896786378424328) (lf 1597536) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333745221) (lf 138550143057966) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047028777) (lf 137999850078246) (lf 7047028777) (lf 7047028777)) (node (lf 3457297) (lf 891809493309505558) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 936845490657034278) (lf 13355786375)) (node (lf 64324987412517) (lf 138546787123216) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 954863183003811894) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788341934) (lf 792723703497785352) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1225023080250834952) (lf 10939531280) (lf 129754184122456) (lf 1225023080250834952)) (node (lf 11511056563710617616424) (lf 139646432968744) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827037) (lf 7896161338824648720460) (lf 1827037) (lf 1827037)) (node (lf 1135041812513849524) (lf 140746884317196) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 352291) (lf 1135007172595253302) (lf 1153049061915164752) (lf 352291)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1130504670935449612) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902398014) (lf 6789140490831622602772) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 33538124849165) (lf 1135023665269669972) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035209) (lf 7527091336166825705524) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 138005219508342) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 1153055655092715542) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 7231952429390097743908) (lf 1204359)) (node (lf 8707709976289488486540) (lf 327696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 9371864822732938641460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 1130538759554515012) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490004101) (lf 3211631) (lf 8560181054193896308774) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 17046683664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 14362001472) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 828737104132898824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1745045) (lf 10939531304) (lf 8560181064089500958776) (lf 1745045)) (node (lf 2056363) (lf 16912449576) (lf 2056363) (lf 2056363)) (node (lf 1810645) (lf 14362083414) (lf 1810645) (lf 1810645)) (node (lf 140204310323383) (lf 738668410120208398) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1026919682161262724) (lf 109957605818435) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 7527091332868290822190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130537656418992142) (lf 1892455) (lf 1892455)) (node (lf 17249059056) (lf 1153035863748902932) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 8560181053094384680996) (lf 2483200005)) (node (lf 105015240155279) (lf 11677319184) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132676) (lf 9298239976024551850036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 140754334384208) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 1153055656166457382) (lf 9887652990688889487364)) (node (lf 101717107957927) (lf 963864884028997672) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1135039055815114816) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445818463007429755056) (lf 1044909887320686600) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14429642887) (lf 810743601377476654) (lf 9076897063737167347768) (lf 14429642887)) (node (lf 4362592311) (lf 8855220876281263800364) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 9298239993616737894484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 7852597305) (lf 936845489046421518) (lf 7852597305) (lf 7852597305))) (node (node (lf 31338833174565) (lf 1080976068271767619) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 9298059828740921819182) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1130512368188047382) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 6789149499130388987926) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1107975676206186532) (lf 1543577607)) (node (lf 131953275027628) (lf 918834384642424848) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192721) (lf 112162400469046) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584176538450182190) (lf 140754334613612) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 95667109314694) (lf 100066497314832) (lf 1044943977013116998) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 900819985864507432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 9298113886230101524552) (lf 6510288983) (lf 6510288983)) (node (lf 7852433461) (lf 9076536751577721241612) (lf 7852433461) (lf 7852433461))) (node (node (lf 1548437) (lf 13087703092) (lf 1153035867104346182) (lf 1548437)) (node (lf 1441187619047702584) (lf 11543248940) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1130512367248523272) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347516) (lf 9076689875064563744782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 90068884478223274941366282) (lf 16107724912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 9371900848231422787630) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 1130537658029604902) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195157) (lf 1071953478404653078) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 1107982276497424422) (lf 11208417415)) (node (lf 64324987297813) (lf 954873077803057168) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1135007169977778230) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 8560027915313891016712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 138549404860432) (lf 1062977067220303976) (lf 12013723795)) (node (lf 499763) (lf 963880277192015912) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 9371900864724097204300) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 6051207674188580175886) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 524323) (lf 140753058463832) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 138550008840236) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 137998105247756) (lf 7315693637) (lf 7315693637)) (node (lf 141304358953151) (lf 738671708655091732) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11068532857727317475340) (lf 1135024762163740739) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044945627757707400) (lf 9371765743541136310324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 1130517868027969592) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 7305658340891777351716) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 9076545771971115532324) (lf 155653)) (node (lf 95119232770189) (lf 138546787385379) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 1080962874132135988) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662989) (lf 1130537659237564472) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 22541129293831) (lf 3228003) (lf 828753596807315494) (lf 22541129293831)) (node (lf 101716973740197) (lf 13690830864) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 954873077803057216) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662138960) (lf 747672310840082440) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1243039678052057092) (lf 98966985670696) (lf 140753327489132) (lf 1243039678052057092)) (node (lf 417835) (lf 13690830888) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1080976068271931468) (lf 2056395) (lf 2056395)) (node (lf 7986798647) (lf 7305586271203111387150) (lf 7986798647) (lf 7986798647))) (node (node (lf 29140078338053) (lf 117653516083264) (lf 9076861061328427384936) (lf 29140078338053)) (node (lf 117111747322053) (lf 963864884700430380) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1130538755796418572) (lf 15906709733) (lf 15906709733)) (node (lf 140204310257855) (lf 792724803814735892) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597579) (lf 3359035) (lf 8707691955289546227748) (lf 1597579)) (node (lf 61026049777679) (lf 94562295316496) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 138550545711156) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 1130533262130511942) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033287691) (lf 3375473) (lf 9002947947960004640806) (lf 5033287691)) (node (lf 9002857885867424645268) (lf 1144030862041055248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 963886874261880896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347121) (lf 7674728314962298044424) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295408773) (lf 139648916504616) (lf 1153035866164822072) (lf 14295408773)) (node (lf 8389140541) (lf 1135023662652096552) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 16912449632) (lf 6510338135) (lf 6510338135)) (node (lf 1144050111280234678) (lf 1153011674090078222) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88859811084653856798556166) (lf 13690830915) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 9371765740242601426990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 1130511268542185492) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 792723704437309462) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 936838888352776228) (lf 11074084997)) (node (lf 105015105872015) (lf 1144009971319816208) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 12214337590) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 138005219033176) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 3359103) (lf 1044936280431722552) (lf 112711552835723)) (node (lf 135802102669479) (lf 963865983540641832) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 8855355999663247949896) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662515) (lf 6051171644292049518604) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659209) (lf 11678277678) (lf 8560181070686570725444) (lf 10134659209)) (node (lf 516151) (lf 7896017206044386557996) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1135039055815114848) (lf 876645) (lf 876645)) (node (lf 1693418338862694456) (lf 1098975075632054286) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 57727112241161) (lf 1144026463994478659) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 8855355985369596788782) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1130517866685792292) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 8560036930209727168534) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 9076843009546522525732) (lf 4764852231)) (node (lf 12282405043) (lf 1144014369366392848) (lf 12282405043) (lf 12282405043)) (node (lf 14027423944) (lf 9371864823832450269238) (lf 14027423944) (lf 14027423944)) (node (lf 140203907735727) (lf 140754334679156) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9346855575561) (lf 112161125400592) (lf 1044949474571255888) (lf 9346855575561)) (node (lf 35737953558569) (lf 1144014369366392872) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 9372081006510169096264) (lf 778333) (lf 778333)) (node (lf 134706483601589) (lf 96766419206156) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 157234323701774) (lf 1144013272338382900) (lf 1062963868517204048) (lf 157234323701774)) (node (lf 581699) (lf 900814489917128748) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1130534357481406472) (lf 1990891) (lf 1990891)) (node (lf 141304224719037) (lf 9076861011850404134926) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15772016811) (lf 17046683715) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1135002771931267118) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033566408) (lf 138001998282822) (lf 131957033566408) (lf 131957033566408)) (node (lf 3277079) (lf 9002839852772854530070) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 891809494249029668) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 139648916504672) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710789) (lf 900818887963639860) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1130517868833275972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9740061023700435124228) (lf 3211625) (lf 9076626837863919976486) (lf 9740061023700435124228)) (node (lf 134702322573461) (lf 1135019264605519888) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 13690830912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 936845488643768328) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220755) (lf 112155286634531) (lf 7305793459875714990136) (lf 1220755)) (node (lf 1548459) (lf 1080976068271767592) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 9372026965513663807564) (lf 6510321741) (lf 6510321741)) (node (lf 65428660084791) (lf 9076473702282449567758) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 88255274414891845003001860) (lf 139648916504640) (lf 1153056760375722092) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 1135001672419639340) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 138000521609230) (lf 16443613413) (lf 16443613413)) (node (lf 9445881521099197104318) (lf 936845489449074708) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 872488965) (lf 3408193) (lf 1153022670682914852) (lf 872488965)) (node (lf 11142328850567594819598) (lf 94564442800144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510062301381) (lf 8855392017465150701620) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091565) (lf 140754334302278) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476787339) (lf 3252619) (lf 1062940778773020710) (lf 11476787339)) (node (lf 65424767508503) (lf 1135039055815114768) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 1144030862041055296) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506789224625) (lf 7674737322161552801800) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5838659603) (lf 11544059948) (lf 1107986671322464312) (lf 5838659603)) (node (lf 12685058221) (lf 1144052852273938472) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 139654889193596) (lf 778327) (lf 778327)) (node (lf 7986913385) (lf 7674593210272011567118) (lf 7986913385) (lf 7986913385))) (node (node (lf 127005875364007) (lf 954875284275494988) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 954858784151830574) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 1130531059751780372) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 7674584207470803320854) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 9002947946860493013028) (lf 13221601413)) (node (lf 8781442908838841073806) (lf 12080021520) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388905489) (lf 1135007169977516086) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574767) (lf 1130537662458789992) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828891447050372) (lf 3506559) (lf 1107986675215024184) (lf 918828891447050372)) (node (lf 135802505322663) (lf 819754091852234792) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 13422559304) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 792716007184711692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416376969) (lf 1135002774548742190) (lf 1153035866970128452) (lf 12416376969)) (node (lf 1040447) (lf 9371756731943835041836) (lf 1040447) (lf 1040447)) (node (lf 843843) (lf 1130480481410842632) (lf 843843) (lf 843843)) (node (lf 1040507) (lf 828740402667782158) (lf 1040507) (lf 1040507))) (node (node (lf 57728185999369) (lf 14362894422) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852101) (lf 117659421818926) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161865) (lf 1130511269750145062) (lf 7584161865) (lf 7584161865)) (node (lf 3162383) (lf 1153012774138593302) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 1153055656032239652) (lf 9597689991)) (node (lf 16308953267) (lf 116553870213136) (lf 16308953267) (lf 16308953267)) (node (lf 131955422757064) (lf 131953610063926) (lf 131955422757064) (lf 131955422757064)) (node (lf 9372026984762366017710) (lf 1152999579059339272) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1224988445433233416) (lf 548880) (lf 1107999869354557520) (lf 1224988445433233416)) (node (lf 4362543157) (lf 116553870213160) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 131955086458956) (lf 778315) (lf 778315)) (node (lf 134705544077493) (lf 1153022669072302092) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1335331) (lf 13087719478) (lf 140751447720016) (lf 1335331)) (node (lf 1630403) (lf 7822338316140471222316) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1130484879725854732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513899808129212) (lf 792716007721582612) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 24741897609229) (lf 116559172075604) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 9372080992216517935150) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 138004548419692) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 1107967979624792086) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 1098975077108449316) (lf 1335429)) (node (lf 6936768500368374268044) (lf 4295294992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 918833286473154612) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 1130533261996294212) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9740205152083120300038) (lf 3244397) (lf 8560172046994641551398) (lf 9740205152083120300038)) (node (lf 134702591025301) (lf 786448) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 1135019264605519936) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 140749300629512) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136283283) (lf 1597480) (lf 9002893914660080746552) (lf 117110136283283)) (node (lf 2056383) (lf 14362001448) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 131955623329876) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421687) (lf 7231862345302922264590) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 810742502000967812) (lf 954873077803057187) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 810743596881182766) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1130531059349127182) (lf 16443547813) (lf 16443547813)) (node (lf 141304291885296) (lf 7674674278363839266836) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8560172045895129923620) (lf 1409392645)) (node (lf 105015240155303) (lf 819750793317302288) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 1080962874132398132) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1130534362313244752) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42332338626571) (lf 3219847) (lf 9076843010646034153510) (lf 42332338626571)) (node (lf 93694038668630720082395158) (lf 819749693805658152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 131948912312384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8892402629997261095088) (lf 936823495189987336) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159251) (lf 94568939520044) (lf 1153049060304551992) (lf 12282159251)) (node (lf 16980091053) (lf 7822203208151649861676) (lf 16980091053) (lf 16980091053)) (node (lf 53332555800657) (lf 9371909876321398472788) (lf 53332555800657) (lf 53332555800657)) (node (lf 7986815033) (lf 828759097989333006) (lf 7986815033) (lf 7986815033))) (node (node (lf 1035923583015338118) (lf 112163273048140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1135002771931004974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 140754333892628) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 9002749780780306956310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 1062939679261392932) (lf 7231862348606289805445)) (node (lf 132503030849709) (lf 1144013269854748688) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 900819987475267638) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 1130537662727225452) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3154255887) (lf 94568939094032) (lf 140750643134532) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 954862082686615592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 7896161336625625464904) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 7674584201973245181964) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1515657) (lf 918833290969448500) (lf 9076861041537218084932) (lf 1515657)) (node (lf 139650796011694) (lf 7896026213243641315372) (lf 139650796011694) (lf 139650796011694)) (node (lf 1925349) (lf 138000521560072) (lf 1925349) (lf 1925349)) (node (lf 2056427) (lf 7674737325460087685134) (lf 2056427) (lf 2056427))) (node (node (lf 1400875) (lf 16107044899) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 954858784957300782) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 1130531060959739942) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490065) (lf 936845489583292438) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 96768164036646) (lf 10134610055)) (node (lf 64324987412501) (lf 139646432968720) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916691) (lf 9371900852629469298742) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 6789140484234552836104) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 131952334995472) (lf 134152230699096) (lf 1543675923)) (node (lf 12416639157) (lf 918844280247222312) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 954875277631717452) (lf 1810643) (lf 1810643)) (node (lf 1103514964915290292) (lf 9076861010750892507148) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 417827) (lf 1144014369366499382) (lf 9076861048134287851600) (lf 417827)) (node (lf 46734412161093) (lf 116559775957036) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1130511268005314572) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544365527102) (lf 7231862348601457147924) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 100067638165556) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 17181925552) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 792724804888477732) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 7305739405685070168100) (lf 1335431)) (node (lf 8707709974640019669132) (lf 6442778640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 116560312827956) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 140754334285892) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 109960357789828) (lf 3244399) (lf 9076689888258703278118) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 963886874261880848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 786496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347177) (lf 8560117987306438590472) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147925125) (lf 13087014952) (lf 936849883469054008) (lf 12147925125)) (node (lf 1126004373065187498) (lf 17046683688) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353229) (lf 131955757547606) (lf 16980353229) (lf 16980353229)) (node (lf 140204310192311) (lf 8560027918612425900046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113556504708) (lf 1080973874818842696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 100067235512366) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1130485979774369812) (lf 7449944167) (lf 7449944167)) (node (lf 17249042672) (lf 140747421188116) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 8781541981979301953572) (lf 4630683653)) (node (lf 131404458762415) (lf 954858784151683088) (lf 131404458762415) (lf 131404458762415)) (node (lf 8117504253868195217548) (lf 9372026952319524274228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 138004279394392) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 882806693846089784) (lf 81000834017446539126980612)) (node (lf 135802102669491) (lf 94564442800168) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 1144052852273938496) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 140746615881736) (lf 1990771) (lf 1990771))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 1153055657374416952) (lf 14429905047)) (node (lf 4362592303) (lf 9297942734051098345516) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 9372026969911710318676) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 7852466233) (lf 96766553423886) (lf 7852466233) (lf 7852466233))) (node (node (lf 22542605918217) (lf 1080976073842098252) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 112161863598126) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 137998776336406) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 7231871356900223533078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 140748494929956) (lf 2617319431)) (node (lf 16107577518) (lf 12214255632) (lf 16107577518) (lf 16107577518)) (node (lf 12396716473473078755400) (lf 7822338321638029361206) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 1130537662861443182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9597698182) (lf 4295254032) (lf 1098987172541661254) (lf 9597698182)) (node (lf 1515577) (lf 918834384642424872) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 9371900862525073948744) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300533) (lf 792724803277864972) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1548429) (lf 954862087988478004) (lf 1044943972181147718) (lf 1548429)) (node (lf 175926223028284) (lf 954857684640202796) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 1130517864806744072) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675216444) (lf 936826793724870670) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745468587) (lf 16912769148) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 963865984212058158) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957033582820) (lf 140754334040102) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227925) (lf 1098975076168925206) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 140749300875302) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 109957605818384) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1144014369366736950) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 8707601867903835865096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 945853788350218387) (lf 139646432731152) (lf 1099005864239333480) (lf 945853788350218387)) (node (lf 499755) (lf 109957605818408) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 963882476886474828) (lf 1827019) (lf 1827019)) (node (lf 8523800691) (lf 6124994650483552600078) (lf 8523800691) (lf 8523800691))) (node (node (lf 1466531) (lf 1335360) (lf 1108015258624950360) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 7896161321232462676012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 1130531059214909452) (lf 7315693605) (lf 7315693605)) (node (lf 141304358887647) (lf 8560027921910960783380) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11068532865973856059404) (lf 1144031964036055126) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747592) (lf 900818886352961588) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722712141) (lf 138001058037816) (lf 62129722712141) (lf 62129722712141)) (node (lf 3211559) (lf 7674593222366639472676) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 1153012775078117412) (lf 90119)) (node (lf 103915728511141) (lf 138549404860512) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772246155) (lf 1135006070465888308) (lf 15772246155) (lf 15772246155)) (node (lf 62129722662957) (lf 1130538758749208632) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 40133315338247) (lf 3309923) (lf 8560118003799113007142) (lf 40133315338247)) (node (lf 134702591025331) (lf 954875276826345488) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 109957605818432) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792527921232) (lf 8560036922513145774088) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1243039680132456466) (lf 100066497314856) (lf 140753461706862) (lf 1243039680132456466)) (node (lf 11585104751533025017898) (lf 954875276826345512) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1126021967398977738) (lf 1135019264605683788) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 7986667575) (lf 7674521152677973508110) (lf 7986667575) (lf 7986667575))) (node (node (lf 55528894341157) (lf 10939531328) (lf 1153055660595642472) (lf 55528894341157)) (node (lf 125907840344261) (lf 8855401020266358947884) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 140754333827084) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099734106334) (lf 6789149498030877360148) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3391803) (lf 8781478931584518651940) (lf 1335443)) (node (lf 11142112669538808283150) (lf 918828887084204048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 139650057355316) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 1130534361642156102) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597722763) (lf 3408241) (lf 9076734924254977064998) (lf 9597722763)) (node (lf 1499191) (lf 131948912312336) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 116554675683392) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507057660081) (lf 882780299661443080) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295670933) (lf 139646432993320) (lf 1044936275599753272) (lf 14295670933)) (node (lf 4094074925) (lf 131948912312360) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 17046683744) (lf 8523620447) (lf 8523620447)) (node (lf 1112522164304265398) (lf 792724803412082702) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88859811120682653817520134) (lf 13691805772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 900815587818078254) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1130512368053829652) (lf 7449927719) (lf 7449927719)) (node (lf 3252619) (lf 6789140491931134230550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 8560226089090658467876) (lf 13221568645)) (node (lf 131403384938639) (lf 819754091852234768) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 954863182198341686) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 17181925464) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11610988677) (lf 3383707) (lf 1062950678941237304) (lf 11610988677)) (node (lf 135802102669463) (lf 95663954444328) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 9298077857433082495048) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 792711609138135052) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416376981) (lf 95663954444323) (lf 1153030369411907652) (lf 12416376981)) (node (lf 8523341879) (lf 810742497369554988) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 1144046255204073568) (lf 827459) (lf 827459)) (node (lf 1693418338057388088) (lf 1107982274886811662) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 31338833158153) (lf 14227767363) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 9298077843139431333934) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161895) (lf 137999715860516) (lf 7584161895) (lf 7584161895)) (node (lf 3195149) (lf 8707610882799672016918) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 1153049058962374692) (lf 2617434119)) (node (lf 12148170899) (lf 109955995140112) (lf 12148170899) (lf 12148170899)) (node (lf 131955422757064) (lf 116560447045686) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203773485231) (lf 140754334695542) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898509) (lf 112155286855696) (lf 1062963873080770640) (lf 44531361898509)) (node (lf 4362543159) (lf 109955995140136) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 116561923440716) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 140749300662284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 157236471185422) (lf 100066497396790) (lf 1071971067906162768) (lf 157236471185422)) (node (lf 614467) (lf 9298059827641410191404) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1130537656016338952) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131228) (lf 1153055654555844622) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15771984011) (lf 17047249022) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 1144009971320225838) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 138002669371472) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 7674737329858134196246) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 936845490522816548) (lf 1106053)) (node (lf 130304007577741) (lf 1144046257687216240) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 112162266251316) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429645) (lf 107760394633284) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9740205138888510980100) (lf 3309929) (lf 1153022670817132582) (lf 9740205138888510980100)) (node (lf 103916265447589) (lf 1144026463994478608) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 954875276826345536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 96766150770696) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147925139) (lf 112161125400616) (lf 7674728341350577111096) (lf 12147925139)) (node (lf 2056381) (lf 1135019264605519912) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 9372081008709192351820) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162455) (lf 6125057700878335901710) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414894044026257412) (lf 918844280247222307) (lf 1153056760912593012) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 1144008871808598060) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 1130511268139532302) (lf 15906676933) (lf 15906676933)) (node (lf 9408965512754617893054) (lf 1044931880506163220) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 7305793448880598712356) (lf 1409359877)) (node (lf 97318524510375) (lf 1080958476085461008) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 9298113875234985246772) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 138002668650576) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624270987) (lf 3424633) (lf 1107976775717814310) (lf 13624270987)) (node (lf 30239992635415) (lf 1144046255204073488) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 1080981565829988416) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419117745) (lf 891787498916200456) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3691175943) (lf 13087637548) (lf 140749837107256) (lf 3691175943)) (node (lf 1548469) (lf 6715398563727063498796) (lf 1548469) (lf 1548469)) (node (lf 1040479) (lf 963886874932985940) (lf 1040479) (lf 1040479)) (node (lf 7986913369) (lf 747675609374965774) (lf 7986913369) (lf 7986913369))) (node (node (lf 127005338427527) (lf 963882476215304259) (lf 127005338427527) (lf 127005338427527)) (node (lf 963880284776317062) (lf 963865983540789294) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 1130533258775068692) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 738672808166719510) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 9076734923155465437220) (lf 11074183301)) (node (lf 8781505959783715651726) (lf 954862082686615568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 1144014369366474806) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324271) (lf 1130538761970434152) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 3539327) (lf 140749837828152) (lf 1171471)) (node (lf 135801968320663) (lf 98960341893160) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 131954818023496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 792723703766220812) (lf 2007157) (lf 2007157))) (node (node (lf 1220745) (lf 1144009973803499566) (lf 1044942872669519940) (lf 1220745)) (node (lf 12819292335) (lf 7379517379178834346028) (lf 12819292335) (lf 12819292335)) (node (lf 876579) (lf 1130481580922486792) (lf 876579) (lf 876579)) (node (lf 2072827) (lf 8560117990604973473806) (lf 2072827) (lf 2072827))) (node (node (lf 10920940896786378440740) (lf 1335392) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874309) (lf 11677728814) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161833) (lf 1130512369261789222) (lf 7584161833) (lf 7584161833)) (node (lf 3244303) (lf 828759098526203926) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 828759099599945766) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 6442975248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 138550679928886) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 8559964864919107715080) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1225023080250851340) (lf 1597456) (lf 140751448440912) (lf 1225023080250851340)) (node (lf 3825639465) (lf 6442975272) (lf 3825639465) (lf 3825639465)) (node (lf 1007711) (lf 138552156323916) (lf 1007711) (lf 1007711)) (node (lf 1135041812513980628) (lf 936825694213242892) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 303139) (lf 954863187500105782) (lf 9003056057440805912656) (lf 303139)) (node (lf 1663171) (lf 7896125292435443646508) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 6125057704176870785044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 59926403964965) (lf 116561319559252) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 819754092523339828) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 138004682637422) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 140747555405846) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1107982276363206692) (lf 1597573)) (node (lf 8707709976289488486564) (lf 109955994943504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 8855355988668131672116) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016382146554406048989228) (lf 1130534361507938372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9740205152083120300036) (lf 3309933) (lf 7674737338654227218470) (lf 9740205152083120300036)) (node (lf 103915996881045) (lf 16107044880) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 1144026463994478656) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363537) (lf 7231952413996934955016) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220741) (lf 116561319460904) (lf 9076680890955053170744) (lf 1220741)) (node (lf 1466539) (lf 786472) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 138552693194836) (lf 14832804045) (lf 14832804045)) (node (lf 135805995245751) (lf 7305649321597894688782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026919682631049378) (lf 954873085252239432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 9297969756748374245422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1130533258372415502) (lf 15369543845) (lf 15369543845)) (node (lf 17249059068) (lf 8560117993903508357140) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 7674737337554715590692) (lf 2483134469)) (node (lf 97318524477583) (lf 95661806960656) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 1135006070466150452) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 1130537660848177232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217674763) (lf 3375485) (lf 1153049059096592422) (lf 42334217674763)) (node (lf 93696104730989123407855654) (lf 94562295316520) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 138546787385408) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445818464107209818288) (lf 8560226073697495678984) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14429642899) (lf 107213927219244) (lf 9076861034940148318264) (lf 14429642899)) (node (lf 2072765) (lf 7895990184446622285868) (lf 2072765) (lf 2072765)) (node (lf 12986944728738600517712) (lf 1080980466318442580) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7986683961) (lf 882802293517877262) (lf 7986683961) (lf 7986683961))) (node (node (lf 1035927981061849222) (lf 1080976068271767587) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 1144009971319963694) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130494776001740822) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 9076536757075279380502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3539277) (lf 1071946878650351652) (lf 1105927)) (node (lf 11879694508) (lf 100059853537296) (lf 11879694508) (lf 11879694508)) (node (lf 53331750363153) (lf 8855337975369133785142) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541573166) (lf 1108015258960576620) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 3154239499) (lf 98966985670672) (lf 936857585956028486) (lf 3154239499)) (node (lf 9076626847213796245654) (lf 98962489376808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 954873078608461896) (lf 5973401685) (lf 5973401685)) (node (lf 8389566549) (lf 738667310608580620) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165137297544) (lf 918833285130903604) (lf 936857580050448454) (lf 101165137297544)) (node (lf 1441187619047702584) (lf 819749696624312364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 1130504670667014152) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 891790797451083790) (lf 2072701) (lf 2072701))) (node (node (lf 3154485291) (lf 16107462768) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 8855392014166615818286) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1130533259983028262) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522833) (lf 96767090294806) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 1044931881714122790) (lf 11208351879)) (node (lf 31339638464533) (lf 918844280247222288) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 8855401025763917086774) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 7674584199774221926408) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 131954482479120) (lf 135251742343256) (lf 3422740499)) (node (lf 12416630964) (lf 13422362664) (lf 12416630964) (lf 12416630964)) (node (lf 1810635) (lf 8855392030659290234956) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 6051198666989325418510) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351843) (lf 112161125400640) (lf 1153051260938453072) (lf 1351843)) (node (lf 55531042086981) (lf 117659287601196) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 1130512367516958732) (lf 7047258149) (lf 7047258149)) (node (lf 141304358953199) (lf 7305649324896429572116) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11068316684945203691532) (lf 1144030864524427348) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 936859236700815496) (lf 819754094670823476) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444023324234301610) (lf 1130511270958104632) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 6789149506826970382372) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 7674674287159932289060) (lf 1597575)) (node (lf 8707709976289488437388) (lf 138546786926608) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 117659824472116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1130517868967493702) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1138699) (lf 3285391) (lf 1153030367398641702) (lf 1138699)) (node (lf 9002857885867424759956) (lf 116554675683344) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990909030104334484) (lf 16107044928) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856721) (lf 9002839845076273135624) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408773) (lf 131954482479144) (lf 8560226100085774745656) (lf 14295408773)) (node (lf 1548349) (lf 963886874261880872) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 138552827412566) (lf 1810637) (lf 1810637)) (node (lf 135805189939383) (lf 8781388847497343172622) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368103) (lf 1135017065582231619) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 7822239238048180518958) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274567) (lf 1130494775867523092) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 9076861015148939018260) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 9002902910864219226148) (lf 4630814725)) (node (lf 131403519221903) (lf 95663954444304) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 9372080995515052818484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 138004547862616) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 891813893100847160) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 1135001672419213352) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 112163608428616) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 1153049057083326472) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 95661806960675) (lf 1153056756886061112) (lf 118209782145171)) (node (lf 532543) (lf 9371729710346070769708) (lf 532543) (lf 532543)) (node (lf 1585320401457315920) (lf 9372081013107238862932) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 7047159865) (lf 1044931880103510030) (lf 7047159865) (lf 7047159865))) (node (node (lf 57727112241189) (lf 1135019267223158860) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 7822338317239982850094) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1130531059885998102) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 8707908128071660404772) (lf 4764803079)) (node (lf 16107577516) (lf 954863182198259728) (lf 16107577516) (lf 16107577516)) (node (lf 12396716465226405969936) (lf 918834385984782390) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192090799) (lf 1130538762373087342) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95667109314694) (lf 10939269136) (lf 1107994371796418630) (lf 95667109314694)) (node (lf 35737953558581) (lf 12214255656) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 1080973869248675912) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 6789149493632830849036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1810573) (lf 963869282075697204) (lf 140750776631366) (lf 1810573)) (node (lf 175926223028280) (lf 94564442964012) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 137997836812296) (lf 1990887) (lf 1990887)) (node (lf 14020088513050138345532) (lf 1153035863346249742) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11611234443) (lf 16912449603) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 8855401021365870575662) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 101166881923128) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277077) (lf 1107982275423682582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 7231952430489609371686) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 1080973869248479248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 9372026953419035902006) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722695761) (lf 1153011673687425032) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 139648916504592) (lf 1108013063494090856) (lf 1220629)) (node (lf 1007677) (lf 1080973869248479272) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 8855401037858544992332) (lf 2056415) (lf 2056415)) (node (lf 8523800679) (lf 792716007318929422) (lf 8523800679) (lf 8523800679))) (node (node (lf 1351717) (lf 548928) (lf 1108019656671527000) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 954857685445673004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1130533258238197772) (lf 7852564549) (lf 7852564549)) (node (lf 141304358887615) (lf 9002749779680795328532) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11068532865973856010252) (lf 1144031961552699459) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249731208) (lf 12080119860) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792478797) (lf 1130531062167699512) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227943) (lf 747687704002871332) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p37654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f60a5836d054e015c06e80af0ff200440108141098612f484983e12432154c1cb842d0a0e372c6e9873f1ba9424e849907f0e7e42528fcc2a723cf015c91451e5916a1f6a44cc8b3113136666cc8506a2330f8490c50ed8b2e014c1cb4fc790e221020dcc6ad04b9001e00382a701d6016c02e805f00ae3f1c0dc8fe724023f020dcc0eb00ba017c02b814b21da425c88c915702f206e42da873f22b143b6075805d00b2015c9008f2d2142420c06d8fdb804205042638737214d3f1e00382a700b6017402f80571f8e3f6c7df90ad82f206c27edc2a7000e3f1c02d805d00b2015c90080e11df93f1e0a58fc701c23f6a3f9c8b50fe53f6e02e805f00b2015c7958f571e9605e40dc8f598b6a1cfc7ac4fc780ae480402e805900ae1fe40708f2f1e523cc639f8f3095d31b0439347f987ce1ec62d99218801315d400580090002121c8f2838088cf1cfc78443af8f621fe2122c235045e0c720add1f90701001e153800701d6016c02e805f00b2056c3d3814b048a0ebc7aa8237212d0ebe02b836d075e486426385c10b66429c8508733214509161b980eb00ba020c02b83ff07ee16cc1b683b5098e483c84190a70e6e42820adc05b00ba017c02b90d71faa41cc1b6814b0b82430487183b5098e1cdc8764007800e0a9c042808700b6017402f805900ae056c1228ae91f0a119c90c86a70b823f1c20c8af49f0b11a43d5c6af0f552ba678282371f7d1eae1b9805b00ba020c02b920f1f9909160ad800702960dcc153808500ba0164041805708ca11a435786a70d5a483c1fd8f33054e03740108141098e091420c90b921661ccc856424595d20b9c847415b800e119402b8059000e0a9c042808700b6017402f87ab1fa63ee477f83e702f2091406e824704823f5c7ec80211fb616740ad4869913e21a20adc5751b72002c00084690cee175444687a510760e0424384851eda3f740ad8119063a1b1413740af815e03723d5c14b0286021c02e805f23ce41c47c2907507ce121c3d59076a3cf0dcc153808300ae483a87bd0c30e6a43da3d5c575001600240008381107e1eac3ef81050e7e3e2287fd0c521e21cdc87f4f8b86da0eba3d3cf07046e3f02003c0eb0166001c0f58373054e021c02e805f00b2015c28f87a71f1648aa7c6c179036d3e2e0428087244a2bda3d3c51f0816016c02e805f00ae3e348fe846b0f92050c0b08309061a3e2c90c86630f4d3e2e005800900023e2c8f390d8a4330db41d851fd8a3e0dcc02d805f00b2015c23191fd1fa63bfc1f380dd1fae3f6405784430e723f847ee87630f3947f628f837300ba017c02c808300ae050c0b08309061a0c3c9079071049616e428f805706da0f9c1da84c3098e12f4283840501ba486a3e4cfd306da48623d3c5c10495001e2058373054e03ac04280870166016c02e805f0106015c00580070002147c05f91fd0f921e9c41e837f0aea160c911833302c2050c90f8255244e11141058faca44f11ac9078fbf07ce3f12907c179241d487e02d805d00be015c7c68fd31f72487c90bc36d242d488e205805b00ba017c02c8057244e3e345b1921f80b6487c91183e702863f62913c51f06e6489c915c43d080a03747aa8f2d245305e48f7522795724896231825ea447487c1f38f8f090e43c2907c1b70b6a17041fd47e7a41e1f9a910c645049d1eee3dd87e6a43f0dcc02e805f0106015c838817907f648762da81b68eb31d2c3ac4f8d801600240008fd502863e348f390e2a4373cf479f87331e8d3c0e11b8f02a4333f4c7dc92178b820ec290ac5bf036d484e0bc81b8a423146c08d8160a41f231c439411f8222047c014520d83ba093a8fec00b000e000405f91fd06f9482e28b849ea41316f4903c36d076948168f4853ca4070db42e083b4a40305e42e081b8a3ff11c425251fd907a47ee45687c8a3f3042441f91f7913e1f7a44ac8ad112947d636086eea3c3478427151f38e9e1db28f8c8b5107547be2e081b6a3db2254456883ca3d721cc430c8c710c1203645d880c8f771eec439853ca3d322e443a486590fa2192431c7b310c5479e243837d23cb20fc3d587df0209478e28e8442a3c320ec45a8866a32b15448ca88388f131d443c451df907622d444651dd8db20ca43ae51db8b9e060480951d98bda18ea452c8a50d05207640e88b11179475e0ee824a8bcb154c39145e38bc6154c2f248a98aa6155433548a5918a231c45247b58f6a22a28ead199116d474e16d91d1862e094a8e7c17b02fa0c728e6c1dd0435472e3a783350c6e1dba8e4c7b50fa603ba8e3d1b506b11f5641980ef0f6f1edc3ea51c5864a0c8c5b351c3905a206e45d881aa3830dbc1b88506a37f135c2378490a37b0a148dc48a7914e1a1a8ddc26523730774196831ca36f1d2c17686d906b21d6c8dac8b9105946ce2c98398a3631fc48d7c8b30ff546b605980ee8ce70d841af46718ce2157433940e181c20064071488190560d6241ac8cf06b21ee63dc88348f431e844408550902f22ac40b4813918e204a8d5c471094146a6341875f114f229c45cc8bb1171469e19f91a586ba468e0b591a19056467e46387e6a33b05ac8cdc8cd0fdf21f43f75199918e23128cbc32d042d46564598880a3270d741b0c8c5118e20aa1afc36105f20d7a8c8c529067e05a22a0c403087514fe2a084e50a7d) (ReplayFast.packedGroup 6 0xaa40d38133241f20048fec89f0fc90a9603c83b085430a9418582a0a3f3466c0b451ef80fe47ba8f3c11b0a3612828d4c32506420c8c5a5517f89f213cc1a8878a8df305dc02581948de70cfc2948f5a8c871be42ab86f28c7f190c2aa863ea2e31d2c28a80b91e1a184c0fe916f917e203e455880ea2cb1b6436d8caa902320dc408513b911622cc422909ca25b165c0ce5123892a141a890c6c10de1447e36085930de1446616082bd063943fe1a782d0a1cf439c88c90ff22c54466873911ea1ff1cf48b750f788b6114c67550eba2ce458c33c9164a1d320a444850978b3e168484b418b82de00dc0fa818aa1cf439c8b4873b2239439e39f873922414396093829ea1bf029c06d50dd814e033286dc7510e9e1e5a394c6c10de91c96392855f0e51436687390e90cf24392458d0eb21ca1ce487141df81be077c053821c904322c441050d78b6e1ddc39150b58e461c8416784caa15f11cc36650a9814e0372853c17b03be00a2852c8c501293f0602f8fc0a1470aac0d3509f803a15b284ec5ad21370d941d05099a1321cec39c912ca13344ec39f917ea12b08fc12e509386ca01ac1d1509184ca0c72841c1790b7615b2840d1af0f7941d683a8a530dae293a83ac6d90db62a8a7f4c8b50f7d3f9e8d7888a9f830d941d08091118b211445987bc90b72314463885a8037006c7e0485f9162217a7ebc04707313f562b687530d8e141a7e9c5af0bb93f4619e8358915f1d143d9c7b3115d3f36192875a9f970d8c1bf4fc9916621127e2c16f03151d6e3a5875a9f871d2c194875a9f7b1d4c7de4fbf86c615d41e7837e9f7b1b0c2834fbb84ee15dc01d818c815b077405680da9f0b1bac3b54f6d88a203ba7adc4e90a753d5e3a885310e3a1e2a7aac789058a09427a5c33d21213cbe37386e10ad93c3619586130ebd3c2e192850f0a4a3c2629e84e986ba108643d887d1065107620e84e908413c1e28a860923513c1625c8f0390c61faa3b6c51d0ed93c063a7876b0eda1b042c6856c9dfb05dc02285950526066a6dbc7bf0f4b00343d287a28f9317cc20447ab8a7a1dd43d3d19910e51d961a9878e81c705e416181b6801315dc0c54007800e016c004805f00ba3efc7e980591e0a08dc0758fe701c63fa2118c3510f11038e357825c8013001c075805b00ba016402b80091faa3c1c3d380e280130174004800700b6015c02c8efd01c60174004800700b6015c02c8efd0ff23f147dc823b04621f243d58fc31b6e1ccc39c8fcb1f9a3f2415e86af0f3a1d9418e47ab800e002402d805d00ae1fe47e287ab243216f47818fca8f57016c02e800700123ee402c8efd00ae1fe47e280b307c23f0c7de87390f563e147e68fc90f3a02bc3b191e28f93017402d80570ff23f147dd873f1f85119e1f0846a801317040bc8057036a0024003805b00b2015c11b9229097e3c2c2338f01058a3c343998f08897f1ab4043c3e70bc50026003805b00ba017c02b87c90ff20f847ec8fd71fa2001c02d80870e7e3f3c00481511ed9001e075805d00be016402b8007097e3d5486b9073212d3cae11f80e0897f001c02e805f00b23cbc795907100ae12fc071834f046242647a58dcf0e6e1cfc84e909b213e0b2c356879d066e0c7224bc493092e141a7a5c14b210112fe003805d00be01647978f2b20e2015c0a590811b9e037405780210282426439b873f213a426c26284bf0d5a41d42834f2f800e017c02c90831e5e0b0c1678f4b1eb61cdc7ab4f2f800e420c0bc8f2ea107015c8399082a11b05e42da81b4a107420c003805f029642fc86c873f0e6e1cf486d90df21ba16d41678ae8a107015c8398179000e017c02b814b027a42fc86c873f243a436a839c23701c50906056824101b53f0601080dc800f3f04075805d029641cc003908321421cdc39f873d214e428c85490a50b7a1aac842c5870bb90ed6136831c800f052c7e0836d000e021402e80570ff2424c1da85bd212a421c84287332119425684a90ab0e6e42d284ac73f0e6a42ba849c13d15bd059e3dd8166a0eb147c234507382963f04075805d00ae41cc83790750ff21cfc83b5091864a0d727edcfdb223a447c39991229fb73f6c8b1873722e13f6e39f873522d53f0602b91e70b820db409e83b49eb3121c3d2883b07011e3e3a8878e904708dc07044bd913e208a0d8d0ff21ee1ccc39f90cc800f0a9c075805b00ba017c02c8057000e06c425e8f051fa610b47df44bd854e016c02e805900ae12f47ea8fc10f4e480225ec2a700b6017402b84bd1f7a0f8490c85bd1f96017402d80570ff23f14781c7331f8512f602d805900ae170490091191e063f420d8c2a701d6017402f805900ae12f40d88f5521ae425c216c237215906c602e805f097a06c4003909100ba017c84c80591e560a9c02b80dd029600848408141085a131439b909c9e6310bc3538468885b0a9c02b805d00be016479580dd004205040a59081002202bc84c8dcf085a1cfc84d442d86d60fb42c4842d07323ca6238850683630a9c02b8179036212f47948179054e3cbe02f805900ae052c7a58f571eb206da794c237097a05e41538057243a017c86c814b217e1cfc86d442d885a119225ed1f9000e03ac02e8059029612f4796908321420a9c02b8fdb01b912f60a5805d00b212f47948f2f00ba016402b87f91e61)) (q (ReplayFast.packedGroup 6 0x403c35085e3208a0fdc91c884d108a21c445988030f7a4af417b808f005600bc91a8f79087204841cd52bd82e20a9c95dc1a92573088412e52b7916a220c2a852b58b0a4a3a951c5850b624a3a071c0e30b664114959903100664ad47fe805d256e17742c392a320994ade918900ea56b038c82285b3255d4ace2d983e3256316242f052af82f206d480782371e32016493785890b0e40c482692a780664a8e9248fe9011d49be93b905081c740dc82492a3203e038c7fe926f0abe154c2d785b1209617a495352ada462178a953d04f0b5a05c402f8365208a48e44238845116a22cc44187bd0aa2023c35f8033005e41348188f792527126c14a86f4a4df4124822900f00be4a9c0718ffd0b5a4aa40b8805f06ca49bc047802f1ef24a4c1d18847109a22d4438888311421af439192ab006617742c49030a5571dc433b8695209617a4328526f86ca1efc3e288b51052220c42786bd24de0e8a954c2a700be4a947d682c7254f413c91c884511661ef404780332062162493352a580be0d9425692a50745499e91885dc8d7b155c35e85dd0aa21a5493352318d564142071c05f06ca05e42da80e3036e3eb415382c5209e48c425992a5908a212c459889f0f7a1f94047800502654a8e81b805f06ca07047fe900f02f216d40da9097046e08848258f190b4a0e844228849116622b43de87cf01b2000c04750a382e2017404bc5ab214502562f6863c800302540008096a5430f8c2ed529f858a06da94ec36300660e0294dc5ed0cdd4a664019274a52712b49495297812a1f14414884f036e48e482783650b0a0b3c7d684ad0746169482586891fa54a3e94785dca497492c31c52958d821d8c377528f8d3a414293cc727059e3eb292cd04724b2411493c8ffd00ba4a3c80f80950a9b1efc45a883b0a9a1ec41f1903106c600cc1c0848725223de482782b32527051c7d6529186c64a422a6c05d02e21efc3e188b510e220ec40181a70a9a16ac82787b107c640c4948c03307024924243927b209a0a547bc528fa08a017404a92858f7e22d441d87c310e2200c02e873720a2413c94682a705524a142638faca51b05c40d381a30b4e088482586910eee19c293cd0450b6605e493c901f01c63eb40db805b054e0b1404a904f0f7a12bc45987e1251704cc07a928982a23de2943c1e506394a162d9836d07661c9c1f186c1206249fc8265283a0624a061f183b09fd33fa441d527f8066492293ec1591da949ee0198381249211f482685870e5149e6822873d20a241342c39277201d496692c9046a4ef16d435585dca4eb05c42d681a6a4e722ec43a8538a4db05c415481a724da1fea934c5b10b5a05c41b287bf0f8a1f0c93488b5105221c434a8883109e200c82592710bd21af42a8527186ca05c42d681a707460a9c937c4a90e4d49a62d6817106ca1efc3e287c3116a20a44388883109e200c1d181a5095208849348726a14b40dc822805f209e429491c526d91661ef404a526b909a495c0d25259a06e496493052698aca1af4337855124cf17a482552619ffa017c04a925b8f8a20a4427909ca4b340dc02f9045012a1f14414884f2472413c2da817924b23eb416781b6a4b30d9425683a30b4a412c84b900ea4730d942d484ab0745425e11c908c8bfb015c2fe8e7700e601bc038806d206e3eb47fe90971e3248e41e39044a4734964822817106ca12b41d1884d10e2200c44781a50baa089433b92388bfb17f4041925b039a071480f900f1ffa01fc2e2801d001e007c6e2904507fa1ccc39c904f209a414436085bf058a164c86b81b324860e5c11784030bed496e92d925f87be411292dd04900ae497c03f807d1ffa3eb42d0925b1ef200bc9305239a09648e4828525fa4be40dc2cf805701261f14414884f213549963de8092a4bf00bc7bc925ba08a054439f901e9eb3050c7d645fd8bfa496c80f90311cee0f5c02b925f00fe3ff40e28f58a4c707142d09261812641443e287c3105221c444888030baa19dc33c923920953d66019836302a2024c8228f791eb21efa101c20d04060c7292fd25b203e052c81b859f0bfa496c80f90311cee0f5c01980571f5a49761b18151208a3de4256848707460e048f88846a4b71cfc82245fda06217f401e923e8bfb40c4039903700e23ff40378fad212e412402b85fd24b3070c0aa901ea4af21c4401513b89fa10ea2fec3bd227605c41de83630baa19dc33c904b20a248e43fe8805116a20a4441883b109e0dfc1d192310bfa12a482785510b6e1ddc35e8720a47305c40d39239034a0a9c82782210b6e1ddc86b85650cd9495610780cd081610e4818803306fd494e00780190ae2494a928c20f24a1494e8248575041e40c4928c4390199493e01781431ef1493631d924b8aca1bba924c3630afe12141c04fd786ca212c1cf44d186da0f947eb44cf899e13ec268524780fe485a922c4710999490e36092418b2615b291fc14f1ef148f62438380a47748cc09951b386d646ca91cc2b3244d48de39f8739203e0a548265235806200b476a5233a3fa212a918c5a909660e8a917c88f012648b643887c285b316f403983b285af0b5c18882d8a457010486e4fbb82de3eea914c6ef04d2190a913c1712439489645687cea44705c40e081a5243f4204049521d8b42019c0d343ad86da0eb290dc17101ea) (q (ReplayFast.packedGroup 6 0x13cc264523fa08a12b41d1884b113e1f9409980f5247d0e661b58398a477495c1d152358aaa19ba918c73d0e6e4144826904f243f1aac2c390a58b6217727acc31704911f861f892b082b700f424380f5070204cc41c80e391661f82044d04701c6056c044900f0b6615bc85247a38552069a2a3c36b009a493a044c7a31eb23ff40e0901f206e4114044805f02b6151c2a1814b1f5a12b41d1884b113e1f9491a82a72515465615381329eb340dc807805f243d1e8e81b900f1eb2407c94b87a29faf08840704f5982b615bc3d18005005e3de4822926f1ffa3f5c7ac47a380be024c3d187c51ffa20a44279280812f48e492b80968f47017c92d8092812f05c404b46bd9e32039476a454d812600bc954415b8a9a021404486bd1daa039495e900f1e323ff40b881c1203e1e8c2d992b3206241141b1815b054e48ec82785ab2462088411f81a920961ff48ca88b50bba20ec350837f08324122918c36304ba1a84824841906fe47b4918523b8382407c0b892a325224124420841910e2225c4019231044208fc0d485a7209548c612e82570cee1a540f5904b0fbf17a430b47a38d7a3b54807854d257a3ff40e0901f02e2022404290370b5a48d415387a3209e1f7c11081a924f220123d1c1c1203e4a8c91887a2a46b0d9417b827102a2052c8228f791f5a12b407a83a3108e22d43ed8102a46308842d6836502e20a9c16381a91f5a2014414884f074612b482247a38b62095c3d182f702b60cb40a89031043a0dac18b817b03c2490c15147a38b5a0d9415382c71f5a05448228f79095a03d491d83a28d7b15340448085246a3ff40e0901f201e1e8c35e9230a32b0d8c2c38585209a412435f92490bd24652918d0451ffa413c2d592b320620d8c0b8815b054e1f7c11081a90ffa22d441d8381090e4a223efd23104b9056e1b182f704e205440a590451ef23eb407a848702b51af62a687a3256640c41b185b3246a3ff480781c1203e02240428dc5254641248229291108220fc438889f110e200c45087df254e3c6432985dd04be161c82684850d7a0bdc138815102963de49418fac8d7b0af416082028ca705c433b86952096169c11285e90d7a06a432982a70ee21c8a953d045256640c40b890df044208fc82585a703520a9c17b827102a2052c7bc8fad01ea121c08447a38a9a48d404480850f4640da92ec4a90e491e8e7fe85ad06ca403c0e0901f02e205440a590451ef23eb407a84ad24ba0e8c8188847109a212c2c4804d116a21c444f888310761e8c45087e5001a04cc04f82a70566495482790490b621af42ee92ab0e454a8607a8132a50703d4084523582f216d40da81b7069e403c11790452506371495082bb246a0c72950d04f0e6e407a941c5b502f206d411781b71b8a498491ac20d2462097a90fd097209616d40bc81b50442020c81b92b52502169495090488a9b153402c80071e3242a476a454d8a9a413c95d8ffd250648d495f8fad243e16ac0b881a70556052c80f5283a5763ff495390370a9a413c94190a91e32403c90f85ab02e20694110822520964b0634a825ca57f16ac0b882b3243e069a95dd2a7206e4aec941c5b306da4a0a95dd2bd25763b5295ec0e5201e4abc78c52bba54e40dc04992b320620d8c3df88b5208a20ec1c0848725514abe11b908ca54f4a9c0179235255305647bc52a78a9a017c9538092a4af495c42652a7a09e1f1493cc829109e49e482252a1909a17a443888a10caa19dc942c5dd0bc616241fb454d8b624ad42a6527b907622d43df8092a49f10e41cb454da4f63ff492790370a9a0db42d88dc5005600cc91a90310b120f8c1d983970976130421bc4370852141a2a6d04500ba4a142a6901ea50b411402e928501254a662c492a0a50700cc94152698976141a2a6c54d0125493e93d8ffd00ba4124822900f24d20174927901f02a2024c0178f78a49f017404980051fae493c7d64fd780ba0aa425681330fca227c7eb52698f8649a443882a725314a5e0179288a51f088406f527b8b6237140bc928f206e41140da81b725660b2416790311f5a0d8c019805b01261efc45a883b24f649241c0904d08fa403c2c386c10dde0cc4122528f82f216c402f81b7054e0b3c7d692970126001482284ad02661f9444f884b251d4a5e02f87c51052213c947d00f2503425c82585498b4a426a071d04701c615bc80785490b66429695985dd20621a842bd90488a934a3c85292811ffa403c0e0901f206e413c02e85490a86411491c884d108a21c445988030f7a4a5c91892baa52f413c02e82b31f5a023c01781471ef14a3e85292811ffa403c0e0901f00ba15bc2a385430b624a8c2f090490af215ec826903107c6411481b92a915d212a41d182f7108a0a544598f790f7a00bc04752818b6a4abc822527980be48e292cc6c50639429685285b324b149c635085dca4c30b24166831ca14b42949305259a4b215bc9475261a06e49649308179208a40dc02f9296a4b341242bd903106d649642d99280a4b340dc92c90a58b62429292cc05f209215e4826904500021f14414884f2472413c36085470a861f143e1882910e2213c40183a324e212a425692791ff9038e82380e324b116a602d92a681c7038c2c285a90b664a3a2d4c0e32546413c2c28083206e017c2d492b50ac216d47fe81c1203e) (ReplayFast.packedGroup 6 0x323d6c7ad00191ebe3d7800ca3df1d8c2c6924c8a9301942a4512d80d649d216cc36d05b10a961b682a4a15f05dc896457d8ea642ba0c5c57d03154276035909c8f930dbc3e4476d8e9e1db27ddc1c91f75090603b82408d9b1d4c36641e982f607a23c3c7510f0d1e2e3a8878a8f1b1d443c641b582f206d20d9c179036510261b78408833b05dc0ce419b82ee066a0cbc177032d06660bb819887370dac1cd45f78eaa17da3b5c74f0ed51da63a787688ecf1d3c3b343b386da0eca137c17d04dd06560bb81948edf1d3c3b7439786d60e5a1cac36b0729051e03d8146a39701dc9574f5786a23d5a8ddc07f240143b61b590eca0a314748e5504f88620e5a826c31706260b4a823c4710991087e0388179046e06d210cc219061a087a822c3e5243140de03381712542483c90e501f87a648f27fec07324313f9e01e923c9f5b16e490c4f7980e6485a2a3c58f0a8d3c6612e91b904bd39de1a791ba908b01c444f4805905220123d1c1c30f4520ee27a924e8f9f0aec18e437f807202e41bf46bd8b6e48fa167cfe70ba90226935815501110b062988764828f05e416792148113022473b82c1039a407c0a3805f208e40da2fec3ff2431051e1608e770112073480f81c51ffa051c03f889f209e1ccc82241478d7a3de404490370b3e0d9473b83cb1f5a12a41d18849115a1f3c42288b30f7a211c45a883b058207147fe81cd203e051c03d80770bfa133c78c808f2092000c825c22101b1051e0448e77058207147fe81cd203e227c0a384ce8d7b022481b859f06ca39dc1e58fad09520e8c42288b30f7a211c45a883b058207147fe81cd203e00bc822808f0bfa227c91d45fd811239dc16081c51ffa003c03b85fd0d793eb60448e770582073480f814b1f5941260bc82c50b7e06ca7d6d0491f5906de0bc81b7036a0aec1225049811239dc81b83cb0b8a41141fe9031895a332a44fc179113d0b0673b808924be0b02448c07f2431217624687db90ea0e8645d885c858339dc3ed8ffd00ba39dc82283a124d6489c3ed8ffd095202243998739209e413482884c70d823eb41608f79246e371481885750066498c824858d0ec61bc23edd22724d647bc82242c18d820224017921b058203d43df87c5054e22d441490d710761f6c448904b0b3a48f48189273209215c433c85d4a4e7164c94a876308fa447c1388108a47b0d8c2ba923ca44f49ac1d084a9208a39dc044903706ca167c02f83a3108a22cc3de8739209a486c7bc80890e66413c6e290310f8700cc04943a1a4d6411473b80890e661ce4827904d24da3ff42d0805d0f863eb41638ae90b7a40dc1b281471ef2486c3e28829109e0e823e1c0890e66413c39c904d24da3ff402e87c32436024c7bc80331b8a40c23e1c08924da3ff42d087c50f8620a4438884f1006489c1538ae90b7a40dc874c36521d149b62df82c515d1448e24c9122a4d7411480f873f0111499e245838186c60e020d3c171034d1e8e0b885a10f454956198831ca4a705c42a4822524d548fe3bb8720a01f039404845fda01e39dc044801924a649542fe42c180b6486c16092a0858705e416151ef811205e48f782c524771ccc827521b805e024a874c4ad0745411e02e904702f23ff2823c05d00b63ff47d682c3858647ba76ad27310b9371636085932525227e2df929e913b1f1487485d49137130493448838bd2210632a8551113622d4441482580ce486a3fec51709411eae29387aa8fcb1a542ef47cd91661f32329c8ad1139022604483b7208e4ab480745a9900a20a4451454d918e209418342c18fca227c3e04089a08e022491d854d00f23c640398e7700fa3eb403f8ffd0b66015c822900f256640c495683a90582413c15984af24ce0d8c2b7815b25110b061b182c10d4241242bd9291108220ec45a88710ffa226c4438652858337142ee85570b521c9c07282bd05823b54101825e8a9b01fc03c8f1900e639dc03e80571ffa407c0e08fad0552403c2a685ab0b4e413c82586950ff640c401980930f8621c4401928d20a11fee2d992988a9b0704154817124da069c07287fb1daa22cc3de854ca4770224823923b02aa48fa93ec0f5090e00f4084523fa08e48fc0445279865a0a8a938c32f063949be3608720a47f48ec0a5923f1ffa48ec02b8fad1cee40dc2d68365208a12b41d1884b113e1f9442388b50fb605447bc802f01ea04cc15382f704e2040a91fd23b00ae01ec03b8f190b6a40dc9428677247e403c34a86a1209641242d285490bd2213443880d524dd48fe7d68e77208a12b4944802f24e2023a91dd037247601c47fe85ad203e01bc7d682a906ca015c91f5231895a48c2938c7c51052213c1cfc365073d48ee81b923b00f604ec09c8ffd203e39dc0e09045012e413c2d887270d821cf4826523b9cee407c81b80571f5a48ec8228157095a48c49388ffca4630d9491852719cee01dc78c80e524f948ee7d6901f00ae007481b8e77208a48ec7fe85b5250a403c33b85a9095a16d41b292710d2a412482585a50bd24a941d182a7109a06cc438822124df228432a525b86620a6a918c1c1246116a62c48587206216a4826523b838216b493652318b5a48ec15492748113022473b904702aa407c8229231201d0ec61b685b307d60ec2253c17923dd128e25184f5094d025e0358096a49f)))) (q (q (ReplayFast.packedGroup 6 0x1cfc7fb5201890e0df2815c1550292053c8158fa91eea47be25692a0a0ab1aac7e5837d0af615fc23e905520b2083c8f7503d86a20c727dacf7d095a3ed2818c0670f4540be01e80a108260d8c07a84870f3e20e41be502b9f520aa480d4cd58cee418433d905f041e335412d46bd8d821af23c2d0230b42408480d8f730f0a20dc2de88390e7246bc81481a70d820a9c3934f8b8e6a416c2d081a70e7646bc82c905d11161b0491186bd0cfa415a08ac11501f93e1601c920e9eef15fc1c04f0f918e40223f2c30905b5124e2d885e085b33e2c24982d9008205243f28efb1e363c5c2568069029e055477b8ec51e263c3c15485ad254248cc1d147e59f0a3e2c24982d9008205240a781551d8a3ddc3f28fa520220194256839f109647f48048ff51ee23ed615492a08fcb05242498f8b1f0a053c16c815500823b147bb806506ca3ed48188f7b20423ffc07a8171055242742d6884f100a06a411280d720ae1ebc3f2803d0b1240ca7dac1490926332c9468ccc9f5716242c38fa91f6a00f49244f779f5640747fd82a9201a3ddc3f2903d044a31445dc8cd5869e33527bbd01d1eee40e42c48587205e128c1509201207d3e167c2807105b2010404e4fb79f5e12ac7db4f8582aa3e2c2498149029e3e1477d8ef71e263c747878f1b25023c5a412c4ad10493e167c28fa7203a40c48104f859f0a332c81592751ff540ae03082a92056498c0e1903b1efa427425690b5909647f4950502b8552485c81d873f20713e167d7873f1f61231e15492168f0b45c4810449381123e14044849324e601cc463921c89270b642a38041029202240a781551f163c1c92b858907320e5c28b84291d8a1e1422b849305423b2e58b8dc398420bac64e449381123e2c16c80411e0e16241cb83990a2e10a42498dc30292151c0aa8ec50f0a116422b925301aa3b2a769cbcd02622e72765cd231a3614cc5e781310cca0d4c6358cd599aa094a762c07101391e16044815524ae053c3c282a115262a5452684d91ef609e482c478589261e146e14dc78b6249ba3c2c8eb1e0e162429987850fca371a3c2cf07248616c443886c10f0a17dc3938cd5862e0b42661ca4d05da29aa4cad0b520110b66926814901123e1416c8ec51e2a3bec78d8413132a3c5c2568cc3029e3bdc243902b19a9265603988c725223c7216cc089249a3e140a482d924d6053c765899525063b5a4cac061011240c48178ed31eee0d8c01c80a1082603d4243837d10721e7c4c789952057145c802c49f0a0210f2765d2831d950b66044924d1f0a052416c92849db74a2481d4ed180e2413a629c85910790b66044924d1f0a052403982d90766053c0aa82d72476314c829905b0e6a4082629c06118a640140738ed10e6a3b6a629d06520020acc6295005a00a406c7b9902b1fee0d8c2ba82b3252540169458ff91ede40141b18575055a4a4e257815aa5170aa452c523b9f623e9c39a8fb69f0b3e1403988c7247640cc1e79052a49b05249458efb249a3c6c9498f1d24d640c478b529382aa1cfc789529185b21ccc791528d89b63eba629c4af18a54a2e7c5924d02924a1404452898e7e4072942cccb250a4a0c76584ad1dad4a16769928381ce29e2940c1c3055212b481b5275895a3ffa931d02120a6070c7ff51b3893646ca7c5c0731f1545c68b8902b0e66408a926c089249a498c93592739e2e0f0478d526b80e6231a931d25f00e201cc92681490112498c073815524861f862d887e0a487495c16b9242a4c73b4c1e08ed6a487494c9219039208212bc549524387823ffc9218a5c9b8f40341e090109b87370c1e08dc70a0d497e023809ca4af40741e09020a4a73ebc1e08faaa49b022492680731e0d493e20280b09b87370c283400da3fa00328e9c34f23a549360448f8b1e0d490e15482ab1f6d48fe2098fcaa47b477c911523b87b20f3481a5237815610a43e45231a44615d401e888d23e20e02913c59f2135488e2ba85d4a43b3c6c1ec8f1ca42f427490ad2572259483e2098fbea403121c13c8c0aa3bb104c1be51718e6e1cfc8324f079e0e40e41e19052a16b404c0e18ff4a09f08e47f3c5bb03693e167c29039077240ca7c2c3cd078240ba7aac1031e1b47dc0064f0787b20f0481d43b38b820eca463c5b3076522ee2df90b4916b017491148b38e963c1a456c3511ea90dfe1b1837e9157169492948898b4a1952443c06b24612216195917090fb0dac827487b80ee02723f2c5af0fc921c61b59242801305bc004486f8e963c32436c74f1f091d863a58760831f05bc0c7418982de06220c6c16f03190dee1b1837a86fb0d8c1be438386c60e0a0d4c1710351068e0b881a287470d941d141a582e206923b9c74d0ee521ae3a591dc8ebb1d2c3ae43a586ca0e923afc74b0ebd1dd63a68774906f0f4c7f347d7906e1f5a414c87d10f51ea641487a88f5f20a43d747c590521f12200c87108011eb643887ac909b21c442647cb90e21f2a42ac8ab10a9201e45588068fa722ac3e9480991762022183c8bb060d214e45d88529017231c405481f918e207a0edc8ad03b5216645688588f8f22d43e3479f91661e7a2a8c8890aa121464438550904f22142a844f190de13c2405c86b09e1202643684f0880321442004307904e0c1a0edc80903b51ea640581da801b1ea4006479f8f3e) (ReplayFast.packedGroup 6 0x46bc0d2822104ad3bee2ea867704bd1fc62d087f10fe646bc44681a50baa0884444c67704b91ebe0228194874b0edc8be83a5230a0f1c1e9916122aa01cc92f43a5a2fa22248ba83b7043e3d940318171029e3e7c35683a522aa0eec8b080730b6602742ef80450082161c8348ef5231609ec0508ef7007a0d8c07a8f0d24f90e9644491750d5a0edc10f8f6500c605c40a78f9f008e162476c887d0bbe01cc0378ef50b3645847f880a1006a0d9407a84ad0f5e213c1d24889876e45f41ec83c1230a4584412c0730f61208e34c918c885b01cc1f5809c843f3c7403688251046455476c9185008e02741f2916122fa087c1db81491fe201a42568545109647f495082a702aa44dc0e1842d2171208e4348825111241a477d91850386208c85c4efb808a3c5c1db91cb07d60fcc2c590b922fa45848ba81990b5a082477a84131df63c760a78f9e9df7194c77d88389e2f2094036809d008a41a40aa9137111307240dd9185239642e2412c06d22fa053c7cf8889230a3b648aa803d104a0114834858302aa44dc13b818d0fea47dc93e8ef6904b01b404e83b710493b6602383f10139222678b8868904b01b44449185239642e404e83eb22c245f42d681550292053c89b8ff1104a3e7a444c21f111245f210fc59b0b42087c85c48899e263b6444491749db33b648b0806d07d2027276cc59f1db13c6e39f88689e2f1cfc8be4f15846e036a789c0a700da037276cced91df73f242a28ef782923fc276cc839106e3e7c39f8153226d3b5e39f913691133bd423086770cfa462484a910290d3055489b46bd8b4207140d2444580ba071490d443f887e13dc2224653807a48022d4d28f0349153e31786b4848f091c7f34461a47a3e121cfc47b0d9203f216cc46100e20e7c16c92031e2d0b661cf846105b20edc78d854f1e3e16940a48efb00d212b42a2884b23fa01c40a781551dee3c4c95082a7055a3e342df8f228a9f3c6c1b28071076e16ec7c682a7029e052477b8efb00d212b495091fd109615142a1859f02b63c741f88f148a8b01a4874439f88c216a403885b51f1a0a9c0da822105b20fc41db814f02aa052476c86bd00ca0e7c32290971e423e947d88f70873f0edc032839f06ca21a42a290571ef63ebc2a4803d01ea211c42486531112153c7da454580ca0edc7b788471092212c8f8865323fa15142568d1d254217647b892771f0515167d98f6b111200f42438545070121a604480e708a621a482b8f7b20223b5c2a4803d108e41748f8905490d319dc7b78847109647c44348f7e9db305240aa8ed91526286c7ba82f114d53dd681084ad1f4d0e7e7d48f75073e40cc2568fa89db3055416c85a90d7b0fac2e286bd203a3b6480645a982aa16a23c2c5f10f093ede29d8edb901221d22d4cedb08c2404c2d490109f6312b41cfd0b5073d3df6132829a9db71184038814f1db60e74827808902f20b641db83f502923df482990211e42167c33e85491092194c39a873b20b641642df81b510e208842f386549efb01947b7884b23fa3edc8118fb11efa12b495082a7055a3e342df90649f6f3dbc42591fd00ca45c439f85bf1ee63e9c7c680f5095a46527d5c26d0af93e8e121831c9f0307942b64edb82aa11840388edb240640e276dc46100e2480c76d4f6f80ca15241cf84ad1f653c86808904f20ad3c3e24d839a99ab17d43c2c0a903d11af681c83eb20a516a639f87332012211480b446188c216a478844618b523fd416c83b702921e140aa85a901123e941b2814f0d7a0fc42d6909d2016211c424884f23e221644028f811ee2409c230478585b202242d481550292053c35e83eb20191af61db89950d7a3e947878ff48d7b3fd41db806319aa1e1480945a98b5205547898f1b0e7e1cf439b8f1d1e423c8c90f8f248b530b641db85a907d60fc435e8ffb1ffe3fe403281491f4612b41cf8847109647948fe8155029e3fdc7b7927d05c64a8235ec2d90b520fc41f583b70d7a40e481983650b5a4274423884f100a3e06031817102aa05240a790211f5e3dec15480f5007a06a406b87a48d7b018c16c83b7206a42744238849109647c442c91fd10d20b641f883b7011205540a4814f205611847bf86770d561a847c086bd08b93e0626e84511f0600f41be4f7f81123eac7c584e3090a121c7b98f7f0e6e161c8528f809f17116c68e446181123e2c230867715263eae2568fb71ed616c47d585dca06b0b641f58ed902aa4072817c03923b9409e1b2806302e203d401e8fb581a21e927c5c4db15253b6639e8737207e410490f90428b530b642d480888d7b104483545a9876e05540a4814f1db216a484e88491096194c8fe86bd24c640844638fae8d7b018c8b886bd1f623ed481146bd8b5a018c39f87391f4e3dcc814902d095a03d435e8133204e0a9c112921c9db340049078ffe8b5305240aa83b700c616a466ad2632042414c7d78f8b247516a60aa917100c605c40a78149076e1e1481d8fb120463df41f285bd0e7a0aa481a906320ce40bc36086bd1db21c9c390906119aa1dc42d382250cb216a40d44785a2e2018c39f87390b4240747b99029205a0f942de86c10d7a406c3c28721204e20dc2e78771044a48ca7dfc4111f7d3e2e1548f8aa487314c22f523ba0720f9481952339072226432c521d8e4a19f43b88658a41f)) (q (ReplayFast.packedGroup 6 0x8940d287ff1006489491680d9000602322d4d1890b4e003476091370372029c7d28fa90b52458403c83e322aa00cc94788b48b5346242d3800d1d8201740dc909b118e213c7f8880500ea16a27d4cfa91f6b01d48544fb180f21ec27d4c19f226e3fc416b82a915b53e960068ec11eff0f6c8be4f75a2ea3dfc8c4800d1d8239647d28209041a41a40188fa9217216d48e581b71eca45840748f749f53003476091751efe3e941049069006207ac0dc918900ba169c049800d1d82017401887bf0f7a1fcc8d78189034e09c47da41b780fe06da7bfc00d1d820f4443487f98b124552103c5a700ba03a41128091210206920dcd189001a3b0472c81b9001e00ac10391851ff21fe477a804d009601248aa90691f3e06f40e385832172440c89b85b5239606dc7b2820d00b23dfc8ba80e9011e1efc8f88ed122f93c568aa800d1d820f548be47f9a206081c8c2802b001e00440068ec11e2a42e40de81c120d244dc029804f22aa3e7c7d88f1521721fe48b085a7001a3b0402e917d1f52023c7b287bf0f7a47c48d7924923160a4c06f822103523ed615382f69f630034760800f0022039406e8f649ef3052c7f847f9801a3b042d987f901d603948ba8f6507ce0a923fcc00d1d82017404787bf23e21fe48ba84130ca645f278ac00d1d82472c8468f650442016405080e5011e1ef43e680d8840f00ac0078011001a3b040e281cb2172440c8348053009e012c8aa8f9f1dea0f5c1039161001a3b047d48f151ec9081e2ba800d1d820f5c0e590692206073489b81c5217239647da85c11eca06dc02c80e5040e0a3c04781970f7e16548f89267231506e68c4800d1d8239647bc8ef503723ec48348ff9230a07140e683cb217244dc881900b22c13fe67d890690b16440c434d17d076e003476083c907b645848ba85b310d13ec60068ec1076e072c0de918521723ec48b0807f0f613ec60068ec1079245f20dcc00d1d8200b472c8fb122c206e47b2805901ca023c3df87bd0f8e1f347fc9185038a07340e590b9226e440c834900b80fe17040db8ffb840e0a3c0ca4ff9801a3b0407280a100b23fe483481bd217201fc825908c9ff316cc0068ec1005a162c0cc81eb017a102c7f39155082645d41f385df0d5a440a7f3c3e3072d06e60068ec1005a3ed48c281b9220645d48e580eb217206f402e81c120d2023c89b858b0f7e066c8f8829323164acc8aa924922f93ed603c800d1d82071485c9103046e3ece2e081b49f6300347608e591f4e45d47d48f65037246140e281cd039642e489b910320d201dc11b90ad036a0aec15f85531f5f066c0cc828f0477080418e41b9801a3b0472c9103239642e40de81c120d244dc2c5819b0332081c1008285063a08ec0dc4fa9805a03947ba4fa78b4a017c01680eb1ee2426a7bcd189001a3b0472c8f7920d2072c0de81c70062461485c9103226e472c2da8f651f4e07ac10681b700fe45843f88549108e1fcc7ba80e922ea1ab412e81ab0bba0bdc2b78271031d1fc60068ec1076e0f141df87f09eeb01647ba4fa7801a3b047bc90692206072c8c28fa584be3e0e355918c9eff1ab412f4f79801a3b047c191371ef242e40e28f7e9f07003476081cd1eff440c8c28f7b84123bda7bcce5922060846108820903321be42a98555050a06dc1228019036607a415f831c9eeb15247b8c8c5011d084614782109edf104c57a4f6b80ce0aa40d34f238b2a066a790c265069e0b5278fc4f309993c762a981989e370cb48e64f17824246aa786c13701f93bde2c581989daf210c1d7818c9da3121c1c0400d801a440a108c21103291fc68ba91550767162443e43b1895a0f041d140639f1a06d40cd8e77033100d62cb819a801b018c85c8071001a00d41d9915522fa0f4c1dd9185043f12fc8b04035a2ea45f40068063217201c41ec83cd230a3b648aa400d80c642e4768918900e2087c7b2800d22c201942a48849244a0ec477a80a1006a45d407380d9044242b415387f0806b45f403190b900e20ecc8aa814f1f3e0ec477a8035043e3d947689189001a45842a4884723e2121c80f8381230a15bc2da83f310d31ab42ef43b3808e0fbc04e43b1843e3d9403190b91da2462400691610a92211c8f88071029e3e7c020809d07620fcc1f7918522fa20dc8aa43b180c642e40388041043e3d947689189001a45842a488470fe6053c7cf917507663b648c2917d0cfa05240aa8ff1099e44dc1d884ad1f760a9c68e9069215a0954425c59703310ece1d987f19dee0ec610f8f6500c642e47689189001a45842a4884b23fa053c7cf80f507610ece03190b900e2010404e800d054e3e342da83f48763019409984ad22f9003603190b900e2003477a8041013a0fac8be8f1b2309003603190b9094e0a9c038814f1f3e087c7b280a1006a0ec41f483b3013a12a40238045027a45548348ff106c605bc03080f5001a04ca1d8c06321723b448c4814f1f3e087c7b2917501ce3de41f283eb22aa45f48c28837082619f492143a584120662031c1490fe246147f8806322c201cc1d84063829e3e7c8be83a5043e3d9403185ad0a8a12b442591fd25420aa443447f1a2fa1fc40e181bf226e3c3483447f1a2fa3b5c10f8f65029e3e7c1d287f120d245f4786cefd1df71ce48c547f18b42018c01d85770fe200240f58efb1116) (q (ReplayFast.packedGroup 6 0x7a20b1c003047216ec91a8003047216ec0da800f036600347608e59016e46140e681cb226e41a415f82bb1f5d02de7e980028057000c11c802b25824612015c0030b763d940068ec1005602dc1db83cb1122458205bc00d1d82016420b8ef5016e41a40188092816f00347608209009606642cb87c322a900ae00182390b7600347608f6500b21ef47e481b500fe45841e59226800f15942aa86f4800702dc0019185231206e4455800720d215dc2ce81630baa00ac77a91030cee0034760802d08fe1efc3f98802816f02dc7f8910302c6084485c807b001a3b0402c90731ec9058e455802b1dea06e40068ec1111e48b4000800d1d8206e40158ef51156058a108c00d1d8246240dc805d115600ac77a8003230a001c8348577005a16742ea867708fe1efc3de87f3235e00240f58210882f00b402c900e800f45f420b88ab00563bd40dc800d1d8211fc000c007000111fe455800d1d8200ac77a802d0372024a05bc8ab001a3b040158ef5005a06e402d8093016e41a48be841788fe105c8aa447f8f7e47c4455800d1d8200ac77a802d000646142ba8ed124923e7c8c58467809e0a647914417800646142cb80530e7e1ce489b918b03e70a4c0cd40f780a60e6205bc00d1d82016c455802b1dea462400191850b3a06e42bb80f722ea02dc8b081f30f7a3f242a2917c83e706e4455800d1d8200ac77a805b005a024a0b1c02d245d03de016859d01d619f444e8090816f000c8c2857702de0034760805b115600ac77a802d231216740dc8e5722fa024c3df87bd245a47c43f9888f001206342ea81ed03e619dc39f8739016e119c8aa40b786c63b447e58381081e105c05b847f0f3e03dc14088191016058c2a648ab80064614427c00d09363b02015c003230a0034760802b09370f7c8be402ba2060034760802b00b23d9402e90b900ae08dc86f402b8006461401590690aee213c8c4859d0372003476080930f7e48b43f9888f001217540f5867704be440a108c003230a003476086bd0442096a015c84f03720034760802b1eca0164049802b1eca0844881402b8056126c8b04211801a3b0402c804b000646148c487bd235e084485c8869844a1af2427c00d10d23b0224dc079215100ae0068ec100be462400191850b3a06e424d802b009a012c024915520d23e7c2ba884f245e1752427c1b9001a3b0402f884f245a486a427c003230a440c33b81b90fee200e00481eb04bd126e0068ec100be46240dc88031eca152442787c50936024a108c003230a396410481990422165489b873b2315126e7b281b9001a3b0424d917501d2286a24dc003230a00347608031006600bc83491551f3e165c218839b093621f677d917c90d300bc0ac8f9e9007029c0068ec100be462400191850b3a06e40ac8f9f24361ef446390b900ee0372001c00322051ffe2c483ed0cb11fc602891b28cb3013443e46578b123f9a2d2c58b0a970a440cd44bf8cae152c32c437f801a0234760420d80fa1ec20efc5831f95000e0dc80031dea003476081df22ea12fc8be83db041a16248c48fa722c216cc7c185de841b45d477a800d1d82455421f83d11edd077e8be800d1d821fc40068ec100063bd401687ff037246240ef91550b1221a42cd85b30b6a458485c88ab1ed63d920efc00d1d82000c77a802d0ffe06e493d820d20d2160c25f86ad001a3b040018ef5005a1ffc0dc924903be462c3df85870fe6177c7e285b306fe200c8b044bf841a41a42d284bf22e916961db800d1d82000c77a802d0ffe06e48c480eb01221efc8f885a5118a45522d2c583247d12fe1db85a4841b003476080031dea00b43ff81b9231212fc106859b0b6616d48b090b911563d943ff800d1ed63b02106c58b041a45d435685df041a45d425f85a5801a3b040018ef5005a1ffc0dc918907ce45842d2880301ca3d948e590b91ed74994463d1af1fae0692401d1890b4a003476080031dea00b40dc8fc0841b200c8aa800d1d82000c77a81b9088e0832401c4bf0b16000c77a81b923120034760880310d245d40758a17118b0f8c8b087cd8b4a1f32434c6ad07da177a401c4bf00063bd40dc800d1d82166c2d991610f9a45d41f685a88f9b00b40758fc08b531ab42f144bf8b1621a212cc4030bed087e13282d4841b10fc07584131431077e0068ec1005a024c04683b7077e03948b08fb11ec9000e0068ec1000600ac0188f7b20d1000e00186ad0ffe06e48c4800d1d82087c85c85a703be1ef404983b70b5245842d982a50bbe3d942c5822520d21f340d241dfa312169c25f913700061ab43ff81b9235e3dac0d28ff10442089412c8f650412083403a81de843f000c35687ff037246240068ec123963d9440180930f7a3f242a4821e90070edc2f147ff801a3b0402e80592172472c7b247f9801a3b043f8c86907aa1fe225fc1511f3e3de40068ec1005e45f40068ec100b6000c35681b9231212fc2f19161076e169404988c50a891f360068ec10062200c9168093076e0ece8be83d522aa01341d945a9801a3b043f883bf009a455206cc2211169000e8ba81b9231200347608f750b5242e42da91cb1eca01640748fa522fa00043df87bd23e23f243e6854922c201fc846822101b2000c3ff918b249245541f18a168fff3e0c84245a9837246240068ec100ba169c2d48f6501d2) (ReplayFast.packedGroup 6 0xe662c987f1073242360648160a10b140427e84cca0e705ac0ffc7e70a7507ee0ff82fd03f541ae8a58eb7077e456204ac68d012941a61e883cf1d7d41968a68eab07ba454a831c07104a5418619b876a9f5f14847d7505ba4520a6a82cc119054109461918fb0849b0944189824ca0af18ac21d50558cca40fa825c0290ace1022813c71d204d2fc617682e717e1410e3219108a083046c24f503f86a61e3281dc6d90db6336a81cc595033140d62df81b2a067143c435502b821a22f623c80fc90bf217c45e5027827a0b5280fc34d0a5e1dd280ec1190535403e863876321950a0e193818105de0a0a805c0b303ed3fee2c881989ff314543af4ff18d9200327f4c0cf24413f9e80c91051faf16440cb4fc1860a09fa29bc50b09ba14da7ddc5950b221dba2efc5270bbd3ec60eb81fc9f5f0cdc8f9486f8a2a21ba247c0ff091d3ea6321913c9f4b163404a485f90be12427cfc1ab21fd3e0e3d688509eff18a430e856c916b14ac45a4f7b86821dca7bcc3290dbe1d7242dc46f09ae1c04248885b0ee53dde17583589eeb19343ba4f7189fa11027b7d1b50eb93db62c783989ed7471c3ae4f658df604a416b4f158a5e17d277dc359236a1d7a3f5c8210fd53bd62c983969d8316ec0d94e598cca0d4c1258077049d395e8cc8774919309ac463c47501f923160de9076918322e43ae48b58e021dca455c591033522962e78686913b17e43af489182320a7a444c7b50d09221e23884ca90fb068415b486580ee00a240cc64d1031213e31691f2904723044148536903322943ba481589b614fa401c34d233a1dca3fcc8c9117221aa3e7c2a3062e085a3e4c5130dae1d723e3d1d50eb91ec63a287b311951e8e38887728beb0d1c2efc7030ee516962da81b28aab219446645438b7a3ff224dc595032d12662048506892b22fc42a841e88ff013c0ca441782521bec16a43ad8b16065a1bfc0b901aa05ac7b687d30fd90afe1a787cf04a5091e2c58211808a0662106c6f50dde099492a400d81f209ba004c57700621efc3de87f3235e00240c686bd064e075c00641a38fee48b4000c001012500362d0805d0d7a069c13183430345000e001800d041a08fc881420d81c200320d1c307102a08aa05dc6930bbd0236017921b1fd2407a043c48b1eed00ae03b8246801b0034760802b2172023404381bd041a013c8344087811a054489b8211001a3b047b2805901764554019808701221ef48d7802b2172000c15f8ff105521e8c0d1918504424b0488142bf82860232043d17d000600347608f65220603a48ba869b011a084405d9155006600ac85c805901261ef48d78151028644dc7f888870f4645840439184842302ec78a420d811a00ac85c800d1d8206f40e081c520d244dc2d29184817702ec77a8159011902ee04680510176461410691b310f9083601590b9001a3b0405d91850b423d940e283b7082e1ef48d78059034e08441069136842300ac85c808d0552050c7f8420d82a2023205dd17d001a3b0405d916107923d94072802d005642e402c8f71213902ee2c4808d000616bc02883e30732125405d84fd0f620eb403e84cc817702342c4805107c60e6424c8fe7000602cc220869308d502de0258198811b3e7c0068ec1016e44dc01590b9038200bc7b28059041a150c108917501d202343df87bd0fe646bc0d2910304420afc12d81eb0176062483442bf9046000a05dc00d1d823e7c017802b217202dc89b81c11eca0164074808d0f7e1f1c0f582091dea028405d4211841a150c7cf800d1d8202dc89b802b217207040178f6500b20afc8818211012622d43df82210f8e1fcc12d81eb03120dfc83443b390560d720c4c2770311084615f820d0ade000c1db884f230a16bc2ef420d9f3e003476080b7226e00ac85c81c1005e3d9402c820d230a084424d8092842300ac85c820d230a08448ba91031f3e0afc0068ec1016e44dc0178f6500b21efc3de87c70fe646bc7dd86bd20d2088412d81eb06ff082477a80a101ca02ea106c21122ea440c7cf82bf001a3b0405b9137005642e40e0802f1eca0dfc3de91af04ba0884106437f801a3b0402c837f012603941db83b31de9083601590b9001a3b040e08f6500b206940d185ad055245847f883e704190afe001869b220508467cf800d1d8202dc89b802b217207040178f6500b2000c074808d245a223c108867722061a548c285a107ba1752108c00d1d823dfc05b9137005642e40068ec103823e7c0178f6500b203a404687bd0f7e08448c280030b5e3f248f8909d22c245f4768929922a908460068ec11f3e00bc01590b9016e44dc0e08f6500b203a404687bd235e1af495c9102816f00347608f9f005e00ac85c8f6500b202dc8c281c50b42440c8be83df088a1efc3de922d23e246bc447901f0d7a4554110821111121752108c56f0aee15cc834918b00a607ca07bc59701ed02de01590b9001a3b0415f9069037a00bc7b28059016e024c1089102816f440c05b82118ff245f205bc0030d2a1efc8f8917d001a3b0401780b70ade162410842bf8006162c88186951fa5084676891548403013c2d241e98d8a09ba015c02b220506e62cb80530735058e05587c88057000c2dd800d1d82396411c802b036a06cc00c800f02c61a548c281cd039644dc83482bf05763fec18e82010bea))))) (q (q (q (ReplayFast.packedGroup 6 0x15f42b64693a37a0384965869321de3d2407481551d294b2e17a81551d823a54880907d038a2c5a8dec32d0ea20d4c12a81dd237a085a964c14907f908ee196828504754b1e026839aa58b10cc23444e389c63272870c0b301e5219e1ff83f500e6481a3fdc071215916963e9880701e6074c059817f0439138e16e83b7064a16942fc879d258a0d7c41688b90eb61d7c289825f02a205540a58f931d2a3f8487c802f021647948fb8867107e138c8db84ad0e72435487087fb22014b162fc832505ba0d7c416883111721ed43af85150bf24b1494c8b0b21ee2292962d2991a094b0e0ee832d237a0852960c46921ee43ba2d2c79d0b494afe1c2843a8b4b169412f91051a463c663058b788b4b0c9416e835f105a20c445c87b51e32169295dc6fb065a146c093816104060304063826104d2099c15c8727005204a41d488868b4b0edc12e82f502aa052c0a88e951fc23e4c87c802f25763fe495885a4a57b16dc95645a59616317c5e185cf034244042d2907ca57703d45f18c79164e1f240d0810920fa1f648dd81b31f9243842cd8544a55b07843374f198ea20d4c0ee92bb1a464ab47fc8751161611a487b87c90b9e33d48b986851e32054432282870f12128c1c590a4a5770cb410b92b9850a0c7295ac12702c14ac6196851f019605841488218a55f19a42b652ad83ba0cb406591b9050a0872955c7150ad94aa60f08258a54f0cec8e352a58a5a05aa951c33f02d54a6628f9298a5430ccc065821aa53f199c12c52998666032c0a88160910b0c94437888511860c0494bc7b906b94a560f085f6a5270b741af43a580960e92948c32524ed4a3e0bf82a2a51b04c42968168914f182422988a71ff14a2e08c8160a513140421d5285865a049c06581609ff318247fc5283824e4a061c284a2a4ff09944485277867e0d7293ac219043a077412e527382b20a6a937c32d04aa064c935c1dd042d499e32f86630ad9425e28f909686ff0d241bf4819869620623d5c74d0f550e8e1de83a2a3bb16848ee4efb864a3bea825c36f2095462602e9188831700dc0c541b78b8206da230c3cf08c10e562c983949eeb0d2c7ba502786a2409a85ac47120813e9e28e90b4900714bc4014891865e2242222c3df0889062601d818887630f147d3406980d20ec2434c05d10d13b4601e8ed0a4a3013492847a982e61ea20edc17303b510061b38400a1af14bc86b47a3868e1e8a0efc03f03bd45862ca91609ef3144c7bc51b787aa49fa043c03d010d426619291b69f87471c7e1428da1321cb439a8733225503e614680f88c93164c324484b80a6212a830c52120c142be02990aea4cb1d3c19b876f0c62187c28384770ad9498e1a6919f233214bc86b81690df604a426652538a1a113c29e4fc19f8207da90dc12502c1448e46187b91e95435e1a68772a05f0cc409086eb053d1e8e29587a287330c8c1ab4395872a147c1cc4f478a5e467c8cc8169055a1dca788c5270a753c3e13388649af735ec2834f059e0a05a26e2c2e506bd362e29d87a70ee52266210853c90cb092c12780a710c9209619287c88fe7114c077472980a2448c7b646bd8c6e1db221ac3530cca1e22213c427086a141a1d1c0330aea167c04987bf0f7a47c47e4838109ae0e8a329c35301c103e607c81e88ca3017435e464980a23c3a2f3c3f1104902368178ec7011a10447a092331e220a5601f858307010236329837b1df2160c2bf8f1108ce3d12004c00902aa39aa004c05d011a3c440188577001209c40c687f7245a486c77c8739052a3d12004c577006201742d08d8b0bce3be422287bf0f7a48b400487f3235e22644479253034a069c39985d51e8a0a9c7a38f490c9216f432845e78e663d1c39c8dc51e89023602e80530b2e02340cd921b05223be2046c05d0f7e47c42f38f37006615d4046927f0e7e1ccc1c08ef91e8a3cd47a3847d0522165439445e78b4201743de91af034e0a9c44c81770e7e1ccc39c8f351e8e3d247a282930b7a21c42f386518d82447c39190d70ec61dc47a18f410cf2194292fce6b1e7e071479352579e223c9c0de8e6aa4ab16e4335524b8b1a492a929c27b03190b3e16781a4a49b01341fd509f803e427a924c5751f95490e1f0923ea40b48143af523f885e43b291ec3a9099548ce0259232a33b16148ce523b80a63fea91ac04d07f148ce2c88213033148be1fa809c9da7089476952258d42161431e52218b6e19ba7fdc20b1ff507ce2ca81f2a36346c47e2521f8966273290ec4cd240d483e0f9819b24070a4425052018a5e05aa8eec571038a17527d9c07f1f6546ce40788309103467c44047cd878a1f328cec69d0bb946562d7866a8acb15943204001805a00021d1c05f074546362f69082a3170dac1b683faa313070404941a3875e15420c5c1a30315461602f80eb011d45f62949072a2eb016c9505171867e0d6a436c519066221b28b0c293032d186e30d86270ad945661b8836d09953bee2878efa9043208441745f38eaa17cc283454188c618ac28e8471070a425424e85411e5d4556238849ea2a7078c127514d86d60dbc21d51378c4a18642b651038dc61ba42b650ff8a4e177c3d3853aa1d3157c2a986f4a1730ffc1fb85b3240d42d631584428bbf0d1c2ef509b8a7e03bc3ebc7d710fd425e0b087f1087d42562eb83a707e9) (ReplayFast.packedGroup 6 0x4a2424e4069844e0abc0b240099a4e3084271800900d217c412b85f10c4e12ec7b1869d0d8d3b2628f8160897717c42fc832505ba0d7c416880d11721d7c41285090a2a12ec5e18b71024e09441978ae981660582313c6a31ec517c62f884630c4e1a8436346278c4e19941a98f250d3a175c81f84351d920a142798531062e0c34574811902c23c9e91982a29e4b118c3634d2f8d9e0a8a3dbc71b25551b1e28f832f023205540b0843907fd17c633285f10d4e1a94350903f086a14c4279832f023205540b083fd07fe49442de8019240d17c636383530ea20cbc8e7866505ba1edc34e85850bae10d43208ec90be20a123dbc32f0bf20c941af882d101a22e43af875b0a12145428986cf136a2dc425d812702c202cc91981fd0546075413282670496093c43284a7245648d2363c66506a6111c351869f207e13cc19282dd065e0bd408c8155067e05841ab8f270f6e20ca25dccf510de2dfa142c24b1e4a093a0dbc32f04ca1a3a034cd271842138c004828504ae1d441a9866500d21abc35582f51e6e0b741af882d117220ac8cf8353064a1d4419781190a3e473c0b08155229a032406183ff07fa0cfc4258385085206dc25d85230a621b1c15186cf0eba144c6398d2f1f0304c40b446c7862e099c1298079005112ee3a887650a0e16f436384bb0e4d3cde16e8f37065e046428d816102aa0ffc1fe838d036e033486e81e304a51a3e1a987510e361c547b440698cca40fc21a84f309fa14c417a806908c610ec358884b0bae2ba43938269065e04641514069864a0b74332833f06ae20c43e9882b103e40fc29884f309f610d41a98751065e04640b0814b02aa01a435885d715d21c9c134868f0546003c77b40698166473c37d84470d5a03bc0678c6b0d660c7407e81e3019a003c90480689ed3473c7c0831c8d67098418b82b7033e094a142cd271842138c00486b305ba3da417a815502a2412435a85d703660a14070847b162e495c197851f211a3bda142c2851e6e146c19780e108f6058492b909f80963bda824c3251cda0d5c41887d3088e118c79b851b065e11ec8d681609ed30bd47608f630d220554070847b24be2c5a7b1c0e108f63d22736c33d1cd93cde79b888506be33d441688b910493cde1928b5716fe0cec8e388248d67349c61084e30cca0d4c192800905ba0bd40aa8151065e1acc79b86b50bb2175c7b1824f049a0c5c0f284a71f1a0fdc84f884b05461b3c372835f105a22e43ae85131a253d8e1a980cf1e4a092c18b81e303ca0374007909f1dee0a8c36087650a463cfe1af882b233e4a8a79bc32f0cca0d4c19282dd088e118c354835f105a20c445c87d31e4e058427985090eca1d743678f37049e093418b84a705463ce642583fa9e6f3cdc125831703c60a8c06e884b00f20fea79bc077113d3c9e05980ef019e454c12680cd094e4932359c32f0cca1acc81f84350bb2175c279853102c22ba43938269016e0a8a792c0771f193b261a988ad058a1c5412581e303ca427c06e468f8d821c4c151884b21710a1655e8885161501a61fd918b109600a4151838d071e47d2004cc9d00d217e4004868f04161a943508255064a0cb416e80e1050a0c4419c8357105a22e40a882a30d9e1d6a736c33b174100262fc832505ba0024344868d08f63cf47a4835f0d3a20b479f88b90e721d6a06fd09f0ada009406f468d86a64832344c75101c20d4c0ee92c31cb242a2004c3b70d121a3433280e108f60bd40aa8ec124be0ffc1fe8f3d1e7e0024793408d84d20c72034c08d00d11a4e06a816a87cf04c40b2410987161bb42cc408da37a023435585d70d5a038423d8f5f02aa0bd47368b17036603ac7998ec9037a0824792408d811a46f4192832d05ba11ec084835f105620b48cf88b9104a0f9c188833902a2055494c83ff0d260a8c77fc6cf0eba3be6272816a8d2708240dc851b02c10f9e196875102a2055417a83ff07fa462c11d83e70f1e13ec279816104060a1c8f38d1287cf0cb48e785bd07ce0c5c0f0887105450f9e2de832d239e0c7410e826904ce031c0608727075200a2084d1bd011a11ec0708325065a0b7422386af050a0c4c19c835710621f4c07780b31ec6087414981091ec10a1619687510f1a1e2427985312092473c0a582f502a205540b0918b0406031c060826904ce00a439385bd010102368de86990d2a1974330869b1e5611ec04687831ec63da43998f60811b11ec795832d0ea20234279815102c2080c1438f611ec6042639c8f66811b0cb43a8878b05ea05440aa929907fe0ff48e7823b10e20a8c18b8269043a1c9c0b1815f24d101a68de828507ce1a4c2eb86a905ba0d7c41688b9076e038423d88251e863cec17a814b02a205540d98eff1df239ac79e8f2701ea00bc2d381090fb247dc7e4883f00d2023479c83e31e6d1a4e35a8447237a0b741af88310fa6038423d8f3f01de02cc79e82190e720a4c7a2447b81aa2f3a1f3d1bd065a1acc35b85d701c20fcc1f382f50366052c0a880810d260c441898217043605dc0c880c113a600a407e847b08f213ec39387868d271d443c68789239e13cc29881610e4e03040638569073e00a2142c7510cba198434986910d2e1ddc3bf877d065a05440aa92b123160ffc8e78285042e086418b923702be0a8c7de9240850b0a4c14281930372)) (q (ReplayFast.packedGroup 6 0x153a8a6d0df001e4372883c38522a940e6196820524e52dfe501833f06a209941928751065e0464448831d05361b3c0ea817f06ba20b440688b90eba14240b0900b16f1280e196835104ca1d4408c8891063a0a6c0c9820502c2146c377855f0e2a0b4c16a8a0180f606d24f6c6ef053d24de8f68616845b033c35940a784aa49bc05341b7836e04246938009184208b45bc833f0cca0d4c192832f023224dc37d888506ba20ac40f8c6b05ce33ac28f8161018622cc13086b305720374094809902ad24de08c8b790cca10d43b284f309fa14c44428ceb08c631ac17389370d4a22cc21d8269070e0e1442586ef054124de86687071a3508b63328353065a09540ee868d045a39643b290a902321de62798160845b09540ee91d70b7e0a120dbc1091a4e0024610822d036e2de444289370ef21c541328751065e224408c829b0b2a1a3c3779207136924de132822d16f22214332876509e633ac459c32f112204640b0829b019240e23c0d19f0765180e150884b094508ce19790e4845b09941a98751237106de19281b711861ee493b41b78ea2199481f8e77086a13cc27d8265064a06dc4428ceb104a08b42fc875b0d9e2242116c463086a1c5438d8665207e13f427983530ea21ac421d914d0bb20e1478c89ed253e1eda0dbc937104a2dfc09084a10dda06da084c3250012308469381090f3a08b4119833f237a0d743c6882d06220c2445c860304ba0c94883811911220a6c36785950eb619e485291008c070c948de878d06a231e4173825d219d08ce8de8786845b1e741928751045a1e0c3c085b70c0639b41ae882d117228047fc823304b622cc90642338ea21e0c3c085b714020974119429d904a33d2119c32d239e0c94736835d105a22e4119831d03c20a7436088908467433c19283b721f208cc39e9108846709a418b832d0b6e08cc14585ed042d28061928e6d06ba20b445c882b103e28045018c79104a0b9c69b90cf2576096a301c22d0f061e743a88d230c06096c8c588c30f723d2c59c88850c1622cc882518ba19e0c947fc88b3220a182c76bc2f1157922ce1db863f23b215bc2c883870b0a3b5a301c265065a4af418e429d8b6e0c941db90cf053a08cc46187b91e960bc4563429d865a0a7414f8193029e15b47e9918a84673fe436788710eb61d743018509238215b40c985871dad08b6322879d064a08cc736835d105620b48cf8813117246f43c58311062608b47fc88b304b648348ec858d112122ce12e83251cda0d7441688b911221b3c3ad85f91d824a84459422d9cda2f8c63c82e701aa059489f82b3045908ce132835105a616ec119920988f6038412d8f48a40f145c8e051bd8a4611ec8d348b398be2f0c4598b0a9f03078418e4f2598d60b9458b48b383420b948374233865a1d441328351255a0c72084c0091842349c1a9810904661e7481f87890a6222cc2ab85530e4e09947c085870b163c927c0c55306a61e2481f85310aae1c9c13288910ade0edc2c685950b26097c8839101220a3b5c33c861317153c96197829c91671e7481f85310a46274c1a9878902120c9479281b7067e0d74415919f1f021c9c2df88b304a6033c0b54f8184d22242792d03f0a62148c4e983530f120c943678f250e360cfc1ae882b105a467c45c8d230eb6182c5ab8f8117093c961a987890d8240fc29881b70e4d3c6618b830d1ed122ce18b88908467349c610800902120edc459840b0f3a3c64119856f070e3c9493f91bd240e097c9064f25870e15bc20583b7241108ce3ce88b30cce19a408483530ea218ec79282690e2a1b048de920d046649c2906d105219e182c1738b56a37b31e4173913d25061b5c69b4f198f3a22cc20586670cd219140848353064a0edc3c584fb09e613f48de86cd1e4a15bc1c3833f06ba20c43da8d231e32481e2c88585240d3c6621d84471e321a0a366c2690d9946f6459840b0cce19a408483b7237a3c942b78387241316542c3920784be3b5a8dec6cf064a1b9419f835d105a22e4691875b0eba182c2898b7ea173013c0cc504986760d7276bd019219e435488081df007e072476b4f379402280c2b64f2593a6273c2b648b38c8a042431f879d08d20c9468290f7116645dc3058b709a0b34144428b8a82130424824879d03ba0d4c1928751207e1e2429189d3067e3c9431186351e6d412608490490f3a42e28d6c75f23474a5c4615153865a049c28d816104260a8285cd03f08d213cc691832d21ee43bc107928aa0930424824879d0aa6155c1a98751207e1e242988e770e4d4126084879d06a61d440ee8325207e1e2427e8523067e17dc4e98f378be216fc129835d019e468a053c1dd065a475c1278f1b042e05e405380770322018c8dc85611113099c01446c78a3e4702271c8891061042608483530ea2138c31a86c689c7199c33484e29e4b0d4c3a886c783ba0cb428f80cb23720874144816089c70d4c3a889d30be1042633384e3021218e4105858d20b104264e981090c4e064c2c390588c4f199c33483530ea217c619691b9239e09a42b6410993a6199c334832d06a60c943a891b9239e0cfc134856d0326042482c86cf06ba20b445c875d0a2a144c67a44e38cce19a41a9875109c618e42c6819320b1138e0ee832d042e05dc0c991b904d2274c2b640098012327225dc517070a) (q (ReplayFast.packedGroup 6 0x344c68d84d708de04c4782439989de3492115c5010995029e05383990455113624390f884570464197852102c202cc73685a50c1e11348de82e717422d5c19181d706ba20ac4168831102620343e9822b1f6219ec077460f86be20ac4098bcf1cda035458b8c6b16f206840eb82268b4b3c9408c832f0a42058476480f186be20c43e98bcf0166035407780b5a1ee348a053c3991cda0464197800904e231ec5028a0917ca35143ce82e706be20ac418919f0fa6169406a8165025604bc05a8d071d92096c05340b588a603bc078802d016a3d522d2c25d1f250e6608c832f0012349429081610b4a0e640e88bcf229a095c06a8f48873339b43c88c7d17ce2e3c17383988b4b34943168faf09df1e4469343998646075c1cc882b233e035403484ef02d506ce3759280814f351459480a70b9e06cc2da9100814f31ec053907c889b0b9c63c43058ea21d3c6a4429d9a922f94813833d1a820d74415919f02110746315876c814f2ca40d08be48013002405382dd064a0d041ad882b23320bd40d1cf1518d5063e8cc8f1480131d5c1388009014e0b740c7879d06be20b445c81a304be4a6445341a38bc644040aa8e9521f20f7c66f85cf15f9063e3ab82710012029c0c782f505ba0d7c41888070fa620b445c882b02320cbc192874b0296055458b8ccd0116174c0d181d1019e349c0cf833f18d60d4c3328eff04a609340ea86ab0a9a0abc737418f814e0b743ab82710012063c1af882b05ea0c943a58e6d16f211ec6358bcf03ae01a20d1c08b01da03c4059844d053a05820c7d299065e0bd416e818f03ba068c6718c7d1656342404585d3089a14542d241a384aa1a220c7c119065e09c41af8831100e20b445c882b1cda07ac192847b18d62c5c43e8ceb179e0c143af875d0c1e17fc0d086bf0e5a1c140e781d102de00c4045818f1336068a344c6650d121a32053c0a710ca04641978325067e0d74416880d11722de44378ceb0a3e058469180b30c1622ca432c0a7065e04644328341110a0994448829b0d9e1654192819906ba012c4168161117214243ae48b38eb6351c0fd488597ba029c4328341064a0d74415919f233231ac5bc87a3110a33ac28f88b306220c5c297920121ae407c0b480cf1a361bec322812904a63dc625384ce9e9f04ec1d484ce90cb029c5ee88651a4e19941328891065e046414d8595036e005c0cc4f0f86ea107277fc33f0cca40fc291853118d63c9468d835702624832432cbdd014e1d5c138800910ca349a085c311062e3c3a083c4a704a500160858005020d351e0bf86cf20b1219619f832506ba20c43e9882b065e0d4c3a891cf0cca04643a58b79110a33ac28f8161116602cc06180c904c20c5c133854d162e274c666808b0052219407680cf1a8e3c948318ea09a8f022c19f835d1062201c79285d303a61a9435581ef2261105e86b841702d1174627a85010885029e05385d106820c941ae832d02323b2441688b9114f0c946758ff91a45227680f8fe9240117465ee8255014e174473b90db1be9174612a87710eae48d2053c32d064a1d5c1388009014e3bfc6718d4702323b2468488a70ba22caa2d2c3251b8a0b9441688310b4a22e444e4eff8eae2f74053832d02323b243a88e7704e20024236879d1e4a449467590f7089a337a77cc4f31ee1029e3ab827100122f740ee8255014e338c19681191d9234242268515064a49dc196882d106222e43e9875f0bf22cac10d808b21c1029e3a883530cca029c2fc833f04aa199434680cf064a0d74415882d233e22e477c875e97bb0c943ab8bdd1dfe1e64934825b219e3d3c5f38be316720d04305835d105620b445c8f470eb62e84367927e9e9f2f74934833d1e9620ac8cf8693067a0c943a58b8f1e9e075c8f652699dfe0c94196926906820d7441688b924e22f8c7fc925f178549c6192925724d30cb477f8bdd064a2f9c6a38f4b105a22e47fc8d0924bf046476452519056467c92852578682402e1ae882b233e1a4a7a7c32517ce2e3c7a5888503ae20b4684880d065e04648054eff9dfe3d3a7b7c5151edd3e063aa8f8080d3467c40980690a99494623d9200853b147c28d829c8d2714bc34952358f2e48d2926c06d01392f765ee8eff88f6099419f832506ba20ac416919f11723bfc4484ec981963b225eecbdd01c211ec635825d162e0b9479a52359e4a433a5eecbcf17ba0994813924ca34b20b41ae4bdd97ba038423d8f251ea61a6479a4bdda46a11ec1329027067e0c949268bdd0a5a4692926c33f064a0d74415919f248148d623d923518d5402e14d851f02fe402c0b052359cda0c9491a835ca46f47243f65235a46a48dc73683251e4a0d5a920c1091a3548de5e78e6d0df620ac1828b16a46b39b4192882b105a467c45c8ef90eba1b3c415919f11220c443c7852302d548ae1ab920da34205a2182c81f102606841728304a40f11c48f351ed84c215328ecc34902d52dfe13391b88ef3064408e82a08247048c84641b784ca0cbc08c88910536165434781990eca012c3bc410981aa0d249524009801230846938109036e2dfc7a751bd85ce03545d04f4f88f63d3c79280e104ae3cd27a7cf25065a038423d811910fa0c947368357105a22e479a8f4d1ea61d7435587391e9d21f6284851502c2032c675430590fa0c14113518b88c6) (ReplayFast.packedGroup 6 0x48a2f2c6c10bca1bba2aac555096926d6191835c936326c44da8028816f350405b44818692120220bc52f069a467c8cc84169a830a6c2ca829e9a0f04a43144761865607f48b78760846709941194cd58a3a18ac3b74c7986820d720fbc1d703ed077e20881de97bb17343434b8f8b7a1c8a25cc70708de135c09884b8971b16fc3914b859b6e024a240c4811a912ce60e4907694173a0c73881c91d0d282628184f9093d2816383846f118b14b478248b39166404c4628e90916722cc0e281cb1fe91a3e06a868f1971280e09c8f9e93370cb414c821302c1251e74a907d037a4062459ce73037e3a0217ec32d03220bf2453c5bb0cd92216380880290fb052426748658a621e7481f4817865a497a3fac3bd1d591e8e1fd8464845b08b474a47859cd63b1c0758f3a8edb35546f081cd1bd51c167358e6901ce3a3237fcfd30bba16c43c7468f8e06200a0c7c18f1d111a2628d92848d03382472881cd1ad5042e0858eec8cb717747e985b10f1118a604181568b8f14b41a687a3026247e22d2c3490731160e1a588b489e30a2418e42d582920b52004c009193913be8478e89038e401a240c3991a8911ee12782490b7611360388f8c875f3b9474780e51e790e6632686932336407a182c62924dd0bf60638214844f146c95a41a3a06a46ec856807b099d063e73f81bf1d7d0626192875c814f1c743c740098012029c16e82f503460d7a053c0a700120d040c4835d06463b5c1af41898312029c08c84ef066214840b080090ee2063c374822704ca02de05b829a844f00240d1c82b2332068a0c7c119066214840b0889120b241843b78311062e012c3cd862b0d4a1a2c86e824e831300241a0818905ba0bd41824189814e00240c7834106ba1a2417e83231672062406a88030fda1bec3808817170a089c09e847a831f00241a0925083131a4c59c40a789de0464198852102c200241a087711d92031c05382dd05ea0d7c4159199031e06243cd886d20c23ebc374820f073643e47c990d5090e3c54639418983ba0cc431682550ede0a4c10b40a7823213bc198852102c2031c76481eb00121dc413880a70d9e1bac374839b07320ebc3cd8faf041e084c7c990cf21aa406417881890fea47dc2268004875f1d3c73b83311d9218b412a8faf1e4a0d7c8078f89217a20ac3dc91991e2a1d346398c5f0a221204206852f09e10e66277800907320eba053c1190662029a1d7c119066214840b087710f363ebc1078213219e0a6c1328f248733046427783310a4205840638ec9001218b47d7876f0d9e1bac374839b0732099414d8209075e0d7c1788b1688f7067c16b43af868220ac8cf9199075e0bc43498ac6875f403c7c490bd06c615ec01e90d70dfe1bf429786932402407c06980d102d2251c2f480f51f050e6600483411e4a0c160c7882b06bd063e8cf818f0d262e82160c6fb10050a7637d90d6845b3b9c0728f48843320ac8cc90d6836f212c150410b81ca3a82053c52120b20584109876e807f18bc10c400980120c141978119007e099417a8891053616540538e770216148405b8160821709941978305069e0c7473b811905ea0a6c44885951a92282c34782d3048606da053c03f04ca0bd408c832f0536002418280a70a420584059833f02163ebc2fc82130f0a0c741a88be7171e06361288323101a4692085c119001200fc053833f065e14840b080b304ca0bd4817829b02fe2244367830502162f9c06a818d171e0c8c0eb835d236607da0c6c32f0a4205840598ec9041234240dc8b2b05e2403c1af90bd106210448e4410b84ca0bd4448876302320cbc290816101660d448138791063a40e466a825b067e038423d8f411e86042c3f6919f0fa620ac077835d0cf60c8c5c5410ba4822f3a053c2f504ca35245018b8d06460a7201fcd2709de00fc83086e90dc63ebc08c832f0a42058400480a707320c141a9810b031a18f42ae8667207e1e242988726831b17e419f80b30c3e1a241a991cf067e20ac416881f101a31ac5bc89d306460b9c88181fd0cd2075481f8789063a148c37d822d234d042e1a990611f5e0cbc29081611d9246e41078469050e02d479290c0807f13bc00480a707320c143cd85a502320cfc197852102c202cc11082710d1220b4418880d10a61ed45bc8d230646042c87b8ceb0c1a10740fd81fd114a1a1c3418583007e07642e3865b031a0ebc451410b82320cfc344832f06a6473c290816101920b043b185f902320cbc2908161016620b4418880d0f6a2de40fd8d2313a6097c0bf8b170546173c08586450d010b0619f82c10d130d7c1ae82e706462d5a160c32f0a421dbc37486e30dd61b3c1a9882d105e20343d98c6b16f20b9c69189d31a260c8c3448287162e3da42e786690e921d0c26b86fb0582346a344c9d3065e14843b7811902c2030c0648353239e02cc38282670d1200a403ac07500da055a344c3170d124a7c33491028e0b0a6c18e817f03aa07da344c353062e099c94f8253005206bc88145a586a646e408c832f0a4205840638ec90b4a17e43b1821320b20b741af88310f6a33ac6918b170c1f114c45245a588d21dbc36786eb0dd20a1c1cd8f2506be20bc3d98ceb1a46344c58b84530b9e3e5488784870e9113be0048d2487330e64692886d1a4e199421a903f0df6148c298833f18d6)))) (q (q (ReplayFast.packedGroup 6 0xdc199825d03ba0c7c3a8831d05760af494c8231016a191464e85cf09c60d7a18fc7510472498411842bb806e423c15d902d0c96173c89a42bb866606f40df8ea1226a053c2f183f31d922e2a0fcc2bb066e0c7c691825f03f2154417b82e104be433a2a8c25f1a460aec18f833703f200dc2a885cf0f96440416290f92216196c2c3872f2211154612f8d2305760c7c19b81f91b86433a0fccaef15ae2af4594833f0e960d740fc882c827304e40d582d68577097c15d8b1705c2154215dc037162e1d4477f9209115a232415d8fa29193097c3e58036915b00dc3a8825f115a08c446487ca9dff2c5c12f8c9d05e2433a776c2eb0c1d3b9e85481609a8b10cc877401b803609d269cc6512102111269bc5950de131ee39f9172958f2b1c69c8c36958f1b6495a491d8a3642d2464c24124c1037e94680de8fbb0ccc29090991f5d0b2e28d849e81f70b2c07d410b82163d4a3e5d07d0f96433c0aa89471d2a192c0e291008f9706ec0e190190c9644023d4c15511651d6e008800f01b91b267c092208c97162c32d46479f0e3e5c0df8f728c1f0604804455185ee433a15cc531207d03ee07d82758d9209ba0edc26303070d1415c40bf83022bba01bc0371a4d028e1998ec8806f0024610827503d61d3401b874f0d7a14848308faf0d9e17e431086330146088464e834106420d74415882d1062467c8cc881b0f6a348c05f852f02d23fd486b901f01a2191c3258b1705d6183c13191bb02561c2c2a6828102de00ec0c187a903b615443ee836706d226cc08285111015183e7d785f90c1e317a05fc34106420d74416881b10560774199834f063a473c130826d246a22740d6820f0ada058448e80ff05d60a02051c7cb0eb634dc1a0832106ba20c43da83990c1e2f0a01bc2750e9a02fc6918c9d06820c841ae882b105a206c45c88c91f8a0c840ee833301963b2494c80ff029e046c63d826305be3e0c13e8eed1d4205fc2a680a301ca00dc7a981bd046e13ba464cac71a4a0d04190835d105a22e4415919f06663de47fc8cf50a5e05a491a811b0a36341409481ab02c2030446489b0958f0d04190835d105a22e41998ec902362f8c69240bf84ba02fc19487cb0eb634dc1a0835d05d620b477f88b925323fe45634d378b4a2ec23e5c7cb1969341628d8333018e486a5c5c0b522492b1e2d28bc28eb71694563469386961a4a13ac00918424ac412f800904ea0cdc9579019162e06045bc4417869e105a13dcb2703022e2a13ac32106820d7441688b904be1d340048d0516f207e4594818120323f9c8e4849b08fe07c48848f9304ea0c1a0fcc8b90c163f9c3ad827b03f23e4c0f681591dcd341612f8009164e2e2c6a281811a0a3de480c8d3709363f5c37c90af08fe3fa2958c0092562300a95ac6d718554ac60048aef04be32d45af81811fce17e43058faf196d4abe24d8fd70ed142661078160a0170c841404fd58c1642627e2cd251ff233aa7c1c33301963b2410a80ff02fe09f25f1cf791a251fde1908323168d1f2e1a08009186a2f8c190900a8b030c841ae4481864a1d7a05fc48117c900de01b833303d6102c76480bf01fe1f2c14087f70b023f1207ec47901fa0c642834c7d8b7a3f52410c345069a31f2139c62f254107e6406830704e607e235ec3350d790ade131833b1f06208415b52ada3423e0a955c33506394a962c986f4a547164431c528d8046007406d528ba23e1282944c5170a0e10a42524d398db634e2943c6c50de14a1638e92448d971b2c23c826e84331c0c10c5283a506300c1738bf6a5070bb41718c4aa4ff09b4169527384c609fa771c3411dc549c674a8ee701d643ba937d1730e7645e244ed19f2332227263dcc7b1ef231ca934c32124bd46ee13182df2375470e8e1882aa4bf0d04176835aa4a319e43a1520da33e46647fa901f019e4832920c7d506bd48d61a0852f234e0d74067882b233e46640b490d7203e04a437d864523a548363228252a4031b0439151f9835a474a053c351014d47b62d9856ca09b162c0cd422f845e41328e4cee70df240628e1d19f1fe9105e8cf9199082e0c5c44ec34d113946f61a2928c8fd7072c89a403580a600d215cc1310a5a0ae43f58168a3770d5c8e1827ea373161c37851a5a19e0b861708bf705d6312a170c2e105ca300a8cdc21b042e45be0258f228093012c024829aa29b199c95747b18e061ec2887c32303f943de854807900da0fe2777cf5d1dde039475a4ecd9dba0aa476650c782b202da856c019001e0332831c52f069a05a281cc3310dd614643b7502f80823b127fac34d24013fa628b84430a0212927e9ce73008a0a6a7d8c07b04a53a260e18e889f3f0e9c1fe4f9583c6030c9274f8386760d5a7aac1ef0eb53ca60598f289e87196c7a0c58b0b0e0a8279ed28d1a353ca607f81609e4b1914067824c9e2b11c4782c38524153bfe3cc90ce8e4f40fc3c485310b7e1c9a771c8350ee93b5e46087e89d8f078c06e4e8da18e40240fa8ee09d0f0cbc1138127016d3a0e127824b00ee42a2739c29b1a82066231dc5910c7539c63aa92869cdf11c428b8385093939b6629807b049139ae1a3852f21ae0ac40b4408d8ea602326dbc04900960a82629c24f049216ec7c647858a2e3ca222ecc5308b91c16382878501ca03a47714d478da21e82091c51f065e) (q (ReplayFast.packedGroup 6 0x4c363a787511ca21abc3ca530b9bb2377634c8ddc8c771d543a7863aa4ab1d543a89254a6130f1c6af53078eaa1d3c33b86791ac618ee105863a8f870f5c3e1530587aa38f2981c3df1c414c0671e83cb1abd4bfe7168e1d077e35aa97ed2fd1abe38841df8e10a5fb4bf46ac83c91c154bf61dd83d51ab54bee6fe83c71bf1399e70487351ccd381e399873f1c0d4be697c83bd078e384297cce2107a6382a97ac7550ea24bd297bcdd100d6387a97ac5b90ce94bce39a87331bf94bc66f0873f1bd14bbe33e8de50b7237ba976c7550ea605dc1b585970ad948162bc848508220dea2d0c59f0b42373a22ec5750ae638620efc1df082211727b1c0711ec52ab6227860924090a261448aad0c262a2a144c60d0c162a32006c28900190d5e14886f8859f168416740f9867e0c84131835701f220aa96fc3410a1e4b7a3d5c4dd0a163c42326c64d0f554bae22d80d5228d45be19f85291e11456e195860b2409451e294850f13d90e06019857b07013ace149916e9d573aac8a38eb2a2a345448ad915f078a45b28adc3c907b6456a8a8cebd1d720f0475944ef89de07040dd8e7ea28f451c1ea915e9d573aac75e83bf22a13aae1dd83c91d552416483890905be2412974c1bb20f94b9e15391af22594b96104884aa5c7082484f50938b5a424a13dc27b18694b86294853d0f4e435a53fd2e114fe112454552e188ae11446624a7788aa116c53b4fc38642182c7e151c3a3860d7a174c5cf05d21d2296fc3251e223f1443a887f11721ee43acc1890e620d6a29bc26505ea4392206c4dd0dae14543a5846f0a4a14dc4398875074222e42468759081a202a96ec4e10a7d4b6e32d8832a5b30d4c3c452d785da4b5292fc53f0842497a15ac32105da0ad212cc61f04b14b568e48814a5a718c4373876ea5a30d3445a52cf8a4a136c29d485f9ef21b7c42f52cd86963f1225cc52d097106ce09081b2a083146c82043a380be0e8a1f3c34507cd4a7e0f2929ea4cb14849324fc1864e3f0242dc52b10b5056e1b1815aa40b143c9024115871a04540145123a24621ba72bc5271cae14ea170c9b505c14b2e75383cf1d754b1e195875c9357143428589aa9e1b043c78652c38b260e6a464c0d51191362e294834d1b15476606a91d89d0b3a1429e52c18b8215b295ec4a1093e1bb495dc04d072d3e0e21c8f82a573051c2644e998a1a142c58341e783ce17da74bce97077a3a6295ac3d72179446e88983bf22354ac68788e8f039a430a957d07320ed48d62938f08a453177c62e50779d4e41dc75d4e579cae21ca90dc5271ef5482629383411e11479e29f91c988420d7a8ddc02100260332843c177210d4696290876ea3470fe41b583870ad94576459828f1bd63554892c1c51b9144261a087aaa1e70c5c1328284844f0cbc11340558322015208ac475022942d61eb9148a15718b481c509991d21124471456986e215a42b08723099141ce839914f077e4572843c17b042d42068398ea720ef0ef4757507387960f5c8a150538a1a142c647503d8a1a142c5df5023a1863a3c0e3901093eb143c28589f498f30c9463c50018b221902786c4791e193ffe286850b150d2866198874f0a420c74143876e942f115c22884dd1981219650c8865142d3fe628590fe9fdb143c2858caa9fd30d045944fe78e0e3fb24d6c50d0a1626b269ac4db09ba34d27ebc33122061dba7e2c5271b153e9628e843a8acb155c2b24fa38f2e436c290850682cf14a40b3411584ce04527cbc349158108462c882109e1b099c7864f878a1e143454642999096127c14c849c81b7004400780da863f0e8424642bd863e0af23e7c32d0f9d3e0e2c792c69ee701cc7b1c04501393a163f3816883ff14a40ff8168851f0a3c95c4e758ea2099481e4a0b9d0a3d4c73a81bf0396282a7a9ce85039a070c5054e759cea07147fb4e859d0a3d4c0dd81c714153d4e84381bd1d393a168119001038239ea50cc4570892286273ccf531cf206fc0e58e849cf339e40e28ffe9ea7414c75d81bd21553d3618b830d05453a067a6906f20ee07347404f4d9e9a3a440e18e8a9e9b07140e090c49e7b05541504ca589b613746524eff8b220a82766cecd1dc124e6191832512713ba68de8b989dcb46f452b4ec98a360cbc113812723ce127c3768658992b143c2868c9491130cbc8e7888906393a6e414853c9b8746d41af4a7b89ba138453d4a9d89b6137454e4c85844a2b025eec55f0aa61bba5c5d22920b12ca619291a303112bc64128325238d07d68798ee503ea404255bc529067e27b629e87e702d523261a4917c915b138426e8c8490cb114457a48358a1e14342858cf88fbb14a419f90728f970a7c3608d4113d9196e414853e8c970c8c1928a30896b149425a45519e9a3a6c0728ee889c72cc41958bb4863f2bc41958ab685c30c9455f42bd95da1f2457840f9869203e215dc44b17b90ad61a088351169088e2b485590de907e68308fa51f5d059628c8f2f0ed503e68cf881f0a9a059411182b4806f002401b80f906a609747b140f981f207e4691831f01f22c5c15e91a481f32c5c69182bd05c207e419980370ea209740ee831d01f2138c432823905ee0aea07cd06101f21f72271cc6b193a0d7c19f882b233e3cf215ecb1703f2348c15e8dc3219e0c7e94c92c0857b2c5c69181f91b86) (ReplayFast.packedGroup 6 0x117620884131b5e48cc6b642c79b56368c0a6839d00160c3c3a7831902ee282416385950b1635046d883a387ea1b7a163c2c70e6e36ca163c2c7073a1d543a984ff0a060e8c26581471b3e117439f8dac88bb16c45fe43a392322bec2b685b107e90b1e3a98751095212b46ce81471b3e485c153872b0e7e16c46d6414d85e622ec9968db50a0613e424e88bb08ba0b1c1ce800b07462c7c6058af907f6054c39c859f1b6220dc41c8fc90a8a05346e04c0b890a121c6b381531b612c7e92188ba95ab1ce48ac48bb88ba36d4163839d001613fc27c85031c260bcc24e8e4d090a2be41fd8d33117605142658dbf095a2c7a45dcdff1c9a0c3c18c8dad053e09e456a445d858e22ec7098db5073a11741fd800b09f21d3c28182f3093a393481d873d090a1cbc6058dff1c9e0a447698dac917711746da839d0ea613fc3a885030e721ccc1798d671cc2071445d8ddaa14716542338ed18526282437b445d88ba0bce2ca82f288bb36d416384f90a06127422e8e131c9a34cc39e8dfe9a6712142bf839d001613fc3a7850302a636b4768883f23ee05342658dbf095a49f436c8d3288bb36d4005859f08ba428c70c92030a8a37040a69243a14645646da52038016211c8f88ed123df36c40a991598e7e3812851c7391b69229e34d88a6a0633f243aa8753121615b42df909d1b99249e28284ff09f2140c31d89269da7384c6de8dd5010e4c4c41c4dbd8ea61d446bdc5bf058a1c8a568c84723e235ea36fcb0115f21b7c5684dbb82a636aa6dad3251bd21abc72349279c7e0e944934d698e5a35a2453c7550ea208e44534d7b9cca38749988db48a97013c2a54ae58e5a0bcc72147219c0207346b143bd9c9218ec6f542c78b160ef416382f31bd21cbc6f842c78b160bcc1de87550ea613fc3a881771be616c439187210ada17748ac86a9058e37a46f8873d219d2b8e0e090a2877b1ffc1de4927883235ea1dec6ad08d10bce3a9874f08ce2824377400b876e002c17983bd21da4bf205dc5af01751ffe25e850509f218ec9718442897b141427c843d246610ea1dec3bd076e178c2d4909f0412249c3ff84bc924f0ef41db85e30b5248cc179800b0a0a13e421d86a925fd16a628284f90b52212c21e869f088516a618d8505061e13e431784410d5a086a1dec3bd05e6002c6b08e2307924c021dec2f300160ef41e59302877b4c246ad42f380160114179904d006a0ef497c8e22877b002c1798035008a41342d483bd265d16a697c8e1285e7002c1db82f30b52249c400d2ef21d916a617984bd897a379c1e08de8897b002c6f242f380160bcc25e8e230b52379225ed30500de002c6dd80711b9e0c5418c91ef05ba070c15482d115bd0bce9828271062a01bc038874f0ea20c6476983c723de0b741688dd31b7a0aa40e1903115c62b944008735069a12f486b82f3119e0c9494b51ef80160edc27c850325f24bec07b8efd24053b4e982806d00de01c402b800b268a16a46ea8dbf1da6088492185ad055206a440091fd029e38f48f78dac9da73b4c34d825c9da736fc6ea8d95062a13fc18c85031c96055416884cb1da516a61db85a8a68b4c1418a806d09fe01bc038800b06360c642818249268a37ac2d885af05b6134c6f78d8d1b923b4c6dc5345a60a007c3aa875302ee4bb42b6858b1c264cbe1dd8e3ca60b01141db809c924f249c9828e21077238ba982c3cd0776387a493ce0b1c1a0f04708400b876e249c7b9800aa48705546ff4927a60a47b41db89271c2643b4983924325dd4c1e8f68deaa5df141427c923b25ca1102921c92723da4c14709859710960edc18d830f24861964986821a924f4c141ef8e11124e1cb49798d699a6e390a493c4ff06da05dc27c87550a0a165c449cc7d1c89185e39a872d1bee34dc70c45cb8bd219e430b400ba3da35842e591ed1ac24cbc97793051ab24bb427f836d02ee13e43aa85050b2e31f46b492c11aa60edc2cd91ed1ac21d449838893235e174c00581a70e06249a977c177260a35642cb92c11aa605c497685b91aca13fc1b684f90eaa141463e8d690b360edc02991ed1ac24bbc6ae9243260e358c44a85e9104e1afc6b381f30e6a355a9a1cd6324763552983d2ed0b723594876840b109607ac2cb91ed1ac20c6c18792430cb2086c6b193070fbd4c1698283d7076e0f4c7b98d5ea60b47b49828d61076e3dca8f6c1770b1647b29a0c69b0cd54cfe34b8e2ca67b378439d8df0a6771d543a886770cf219ac6f7533980663efa960c7550ea60db496053379c0a1cfc7214d6b8cd61a5c6b553358cfa37ba999c73b1bf92e3e3a98751171d4cc61de8086a65f3574977c3d91abd15ce976857325dd4cb670c87391c214cae71487391c414ca6714872d1c5515ce2b98df0a5df379c1ee92ef0ba9497692e8df09a6f1d4c3a78d36a64f1d4c3a7925d1a6e37c292ec7391bd148563de8fc924ba424a69bc2931a6d2ff63a987510e421c8c25482a724291e563a787510f2a39425f8cbf118820b8c5fe53259c8e4c8e3a787510f2525a63818968a42b485484951ed8eaa1d4c1b691eca643102c98fc04b0412437231dc6a70c754c763aa850509fe13e470d8e0b253b0db463e527ba4f64a7298dc7530e9e1bba98cc02d005e35b298bc73f1abd4c5639a8002a6273f2484e53118e7237f2987c4191f95))) (q (ReplayFast.packedGroup 6 0x1d543a886410d320df47248d7f1bae08241d2931f03861be42ca8d971c020a4456880648057053425e8751109239246bf802b11520e92015c02b0eaa0c6c18a87510cd619c42dd8248805700ac6b88dc900960b1c0a6839d038a11746aa437d847216ec33a406b829a12f41be806b1ca619046f7406b8bf61044035839d029a12f400586fd0cee002c3aa875302ee162c2ff406b86fa05342fd84bd0cfa392c6f7858b1092394c208857b00160e946c08039095a20e441e88431f9247ec3e2806b230a3592035c58b074a360428284ff09f2140c12381eb00d6366407380a1017901ae2c5800b239637640358e412472429472f467d8bf60df40a684bd1092394c208839d0016171433f83f519890df60a685fb097a0df4388870d1092392433e8ced029a12f42fd87110e1a21242098d7f1bda082412f48498eaa1d3c9514711829a12f42fd837d0e2217ec919814d097a19043958847882635c2395c14d097a0e7400586fc8e23053425e85fb06fa1d3c3a887970d611bf61fa8cbe8dbf165472a87391c7d0df63aa875302ee162c1be856d134e104420986fd0dbe396c3558dec8dfb1d543a786390e550df62c5800b0eaa1d4c3a785b50dfa18e43868dd7213a211c6f691f1074a35fc01c841306fa3f2c23e857f0dde3952386c4110cf633b237ec58b00161d543a981770cee17fc20884130e561b7e91988ba8bf7053425e87550e9e17ec709858b0dbe385431c869d1c391b7e2fd8e13029a38343aa87510dbe19dc33d91951c2d1b7e2fd8e130b16053470684bd00161d543a9817710b617fe6768cbf134e175c2b645fb829a383416384bd001617ec6c78065109221646f186411c2a19fc30b8e1b08be35d41d285951c321cec6fb85ff1b7a35640e28dcc88bf1054073845e8c831d543a78591041619022ffcefd265917ee2e282c7029a0e742fd8df7039a070c6ac8dcd008a0fd443d45fb8b8a0b1c0a6839d0bf635640e28dcd00ee227c30b8e1a8bf7011422ec06d245d0b1e163845d1b4a17ec0ac8d7480cb019491345fb858e11746d2804f029a383425e8de31ff6385420a8b0488bb053416384bd0eaa1d3c22e8e150b2219041058de288bb03fc0a682c71c1a12f400587550ea61d3c3a881770bf217ec709859f0ae219fc2ea888b08ba242c5808af515fe184c20a8ab91aea082435a86df2062420c70d85ff1b991b7e00584f90e9e140c2ca8193094a1b7c70c445d8bf611722ffcfc9235e0d940b8912d21261c3438887a1165a17fc58845fb858e053425e800b0eaa1d4c3a781770b162bdc37e85fb1c3616c42b689231222182448f45fb829a0b1c2c58e0d097a0e742fd885b882a35d41d28de28dfb1d543a985d7122a15b22fdc6fb09fe1d4428184c916110b1e0a684bd06ca002c3aa87530e9e1d440bb82c7007a216c2bd89190b16245c2088af5161e24444868b111f9615b441c859b0b5e16c42eb8b0d0cf617ec72f86fd0f41245e48c858b10b60b1c07f814d097a002c0bb891714124c6a48bc0ff0eaa1d4c27c874f0a06129471b8afb09162c7c59289170c1215b42eb8b229233216c163803d01fe053425e800b09f21d3c28189190b2a1294574859f15ba38dc2458b25160e18249184add9f7e477c56e4ae99c623934208848b160d246642d857b058e00f40a684bd06ca002c3aa87530e9e1d440bb8ae9123238c42088b0f122224345888fcb161a17ec2b688390cf6166c8d78e4b0f42420c2db8dd51c9e1c2c896491995d2216c0a684bd1232104433f8b0c9233167c42d857b058e00f40a684bd06ca002c3aa87530e9e1d440bb8bfd074a24646bc8679083212b471a8b0f1222243458888390bf615b43d085b70dfa38e25fec14d1bcd2ba642d857b058e00f40a6800b0cee2ba42cf85d52462223424391f11f7e38ba574c67710b615ec163803d029a12f41ce800b1c6239442088af51f960fe441e8045112a06640f587df1c961a646f549198af6167c2ea888d23e23efc2568d7890b70bcc16380ff141205341ce800b10b617141fa8af9090e122c721485b858e03fc504814d097a0e740058ae91232122c57c891707ea216c3aa87530e9e05dc91985911afa15b42eb863895d303fc18784f915d12c26588870116110d1e3a88e491b8e000a163c4f90a060b1c233849d068d2b762cf867f2445246672a92331b050d1e163804f029a12f41ce800b068e246456e8d7917fa0fe457a84191c663fec6f34bfd88ce38dc3a78bfd1c66106458f4bfd8b160e8e3aa874f074618e258fcb0f0dae2c1a56ec14d246638cc56e8de695f72be42428e2e95bb053425e839d00161d3c1d282090b160fe45808af50c262ae248cc347058e054c0a684671c6e37ec39e8e2e895b00e498743a38d3a38ea1a3c2c7068e104420984ad074522ee34e8d8690b7162c395c72b1afd12b6027858b095a48cc395c3a51bd912b66bf8ffb1ae10e8e209841108ce0e8c2568d731b061cec6be44ad88ce48cc7008e490e76395222ec14d073a0fd21d1c467029a0e74005874f0a960a442c883a31ca90d1e163814d097a2c1c0a684bd0e9e2c3c2898751162224440058af5073a1d543a984ff062a0c64281817707ea162c100856d0b6a16c416984c915ba1b5c584834710b50b1e0a684bd073a002c6d4845d15ea28241638b071b560fdc2428efd1b61) (q (ReplayFast.packedGroup 6 0x19402280590cf619142fc8447097a066405d82091bc61ad42088cec817700ac0bb80bb0c2e4c7205dc045033207ac27f836d02ee13e43aa850518fa15c402c84110b96225c7e38f851b0a1ccc5724065808a016433d85e90016384c2bd84111bd601940cc83a503d619c46be40658b2a393402c8e13082215ec1b185e9088e12f400584f90a0638f424e8485240a26a441c80650f42169c2d1873d1baa393c4228dfe80cb12143a786d119f10166015806500b2036405d8e2307d2358205dc58b23da356c1f980bb0a92389a06cc05900ca0e8c015800b01b2382c71183630af6162c16182010702369c71480871072106471686a90bb910662cd85af0b6216d47138e2b1b9e17a435f81710f410b0e0158df91c420b0c2d887371c550b0e0158df90b160e8c3aa875302ee15b41618de50b1600ac70587ff074a244420c8d76858705dc3a987550b1615b40158e0b038237946e787ff23960e946c88d7708320394474414d8d5e4c8a06cc0d900b247b4986806481b347b46f5805980ca00ac02c80d91c16385c92a86971c39036602c806501b200ac161814d1bf21cfc710414d8eaa1d440a642c38eaa1d44161814d87d235942dc8d6a81b301642e280650056002c041814d1c4e036422e83811c5213e42818e2107f61274242933f19b111760158e27010617140058df9039a0fec99f8afe81b300cc015800b0eaa1d4433b8de5114e373c2d082c31bf21cd471585b701b219b2161c02b07024caa0a6c05900ca0e8c2b8814d07020b0c1abce5d0e723902167c1c5059d0b0e3aa87510b7219d4335845d044219dc161912500163724167c05d059d053602c8065029a0d5c22ec7550ea216e49a043579c061cfc720414d86da016403287550ea605dc0a6859b0ada165499e414d8b8a020c3b683a30ae2002c0a691f1111a175499d85bd036105361b687550ea605dc6f78de90b7246dc2b685951be1016603283a30ae2171400586790b3a17042fd814d00b2378c6aa8de10eda00cc32885d523e2223c9168de90e7220dc8c4845d1be10166032814d0bf617042ce83a30cf20d5c32891f10cfa0e8c2b8802b001605dc36981cd0baa222c44791af245a016470c859525824c745718dcc80b315c40058033095a492402c8e430b2a249a02cc00b0066492420581cd106e46243e1805908ba360c98f8d9a88bb05dc2ca846708b91b4e6fb8dfd1c0a20dc2338da28cfb01941d185fb029a17041ab865123e21cec6fb91b71bf919462ce86790ae2002c0bb888d0baa47740e68dcb25821654300d3111c090d5e98b8d56829b17ec2e083a30cf215c40058601111a222c8f891af264e0e04161814d1ab2359c25680871a9a0d5c6a8414d870247c41d18571001605344348dcd1bb612b40438d6f1b3e0d5e1048356829b0e8c32291f10ca216742f48571001619f40b881c500ba069c153814c8cfb37346c484ad00f2437c6b746518ae2002c18d83150442094c3288dcd095a00cc6b7932124910e063a9874f214505368f883a30ae2002c0a68d37171e386c730836307021b4c95b463ba3ba3722300cd370746002c0a686010e7239146de8dd323ba357a300cd671cc247746de8dda8bf717041d186790ae200ac0058e0b1bca356c2fd860123e222348ee8dcf1b7a34dc9944601801612b46bb82091d661be47148291010e369a2fdc59d0cf215c4005830f063237e40e69223111a47c42568d770412431c37c45c180560fa471085c10e7e37e22e0c02b1dfa1ce47144549808a1914005831b062a3d8c9268dcf1b22094c1128bb8858713fc28185c1094e01fc16182c5243911769608d9e874700ac1d18e250c7637921ded1951c4d0e8e8f683bd074618ec71f873905e639521f4c3e91ee50e8e1b687550a0a13fc27c81771bda164463e82c79be64bcc0a6c7331ad101960158e1f23da38c4032802b1c3e47b4718836d0eaa14143a984ff09f21d3c0bb859508ce31f47688e390e6a37ea035c7550e9e4002032ce370e7238ba015c14d097a0b1c2fd802b00ca38c40358e3708ba0e8c3008d7900961be40cc867d052236a499888391f92379c0058751263e364c2a48e3511521a6471d467d8096066437c830f063204646a04601829a12f416385fb00560194718806b1c6e11741d18e330b3e0d94005860108fe0a4439d8dfa8c0315d42568fc7083238dc27c874f0a0636a4252848b16da26a467c86010da2214222ec6411bcd0e8e0f585fb029a00ac0328e310aea002c71983a31c6a17a433c845d1af21064338c93709591176015814d08b90e8e015814d074611746bc43a3805605340328e31058e1d5418d830f0ea202cc10d837d1ba207140e18d5d02aa37ea035c57500161d543a885951bce19041d28e331af21064256883d112a0e8c0f585cb1c6a0df46e881c5038601aa1d1c595033245840228dfb039a3572035cd5d1dfa37ea032c14d005612f42c583a30b1600ac2fd814d073a002c3aa875302ee38cc032856d0b6216d471c92f700d635e484f845d8412379a035c57b095a20e47e492391c5d0196015814d1c6617ec2c584bd00ca0e946bc8419134d01965fe802b8eaa1d44035802b0b5e19ac34a86911be900ae03585fb0e561044209802b00ca48cc3458d8680cb01942fd872b082237b2032c06b0bf61cac208841300560b1c0a684bd0016) (ReplayFast.packedGroup 6 0x111c01592ed0b2e0dac3aa850509fe13e40bb808300d6036440092e525de175c0dc83fd017631f4073841501d62a12073cd7d1b0a1cd46b940d9888e00ac97680d923da16e435a40d980564bb400584ff0ea2140c06c85b10bae13246658cd30e0237ca06cc02b10960c6c041844707fa4a84876406b810617e4223802b25da01ac073930702a608041fe80d8840313fc28185b1099205c66f48de51be612ac68e41538cf637ac2d78dee81cf020c223802b25da200497781b90176039c33d815307fa16e402c41538b5e16c472f8e410e6e380a073c02b088e4bbc972803880d7020c2fc84470b8a19fc03580d98056165c005850509f2140c87680f710022bfc220876d1d6602f62a587fc80d719fc2e28083088e00ac01a859702ee0ff4960806b25ca019458c406b805613e42828083088e171433f85f90e9e1d4422081b901761e4c340806a817700ac2cb805309f2140c90740878a961282036c67f1ca101ae58684151b0d0196041831b062a45743b640598cfe19ec72540398ea21d3c3c98d87082a33b2015c02b00ca47b401c808300b2111c1ff924680cb01ac6f1805900ca002c01c802b23da01ac6f5867f267247c4446863a80d7019401591ed0072020c02c8447097a002c0bb806b1c263754019857b082205c402e8fcb1072210c3e2806d012207046ff83811c9a02f472580bb0b4e021a05ec36d0eaa1d4c3a885b90ada22a434c8e50817736546ea831b062a392c12982251779021e709857b06c6111c03c80871c9617a43d086bf1c9e16f42fe4087847e4bd2036c02b23da00e402c8447097a03a40758d95263e35f2035c0650072016422384bd00161d543a8867f0ae201ac6e681c523ba0b3c4458221235e01b420a8d75074a4c7c2a98d8f10d219d470b406d805647b401c808300b2111c25e800b01b101ae02c80650cfe00e4005933923e222348ee806b039a372c1c08ddb0e72374a035c00b0072019402c867f267247c444691dd0822111c25e8b0d244616749854065805647b41b6803900b2111c25e800b0eaa1d4c0bb806500d638547248033082635fc025806d1ca616e42b685951caa02ec6eb81c500ba37b498f82091b2e065407480910f7e47c4043873b1b5e0a4470040bb80d600ac0368e5300fe413c6f6406d80d600ac8f68e4902ee01b46eb86df258101b6035805900ca38542098d7f005647b472480390066111c25e800b038a081c6cb931f1bd901ae0328059088e12f49198641108e016422384bd0401019601c8083005647b402c844707fe00ac8f6803900b2111c25e800b15ea01943208e49038a491c6eb4065805647b401c81771bd637b40e2859125823722015c059088e12f4015806500d63892032c02b1c160194711857500b2111c01c808307f20d8c25e800b0eaa1d3c3a884112672331c4c78af5107207340e28de51bf2373c1c0837d1c52389c2f4859d1a8d019601c802b1c1600cc0418059088e12f400587550ea605dc2c580651c4a15ec2088fcb107a225403681eb0142389c2d7856d07ee2642050c67b0fbd01b60158e0b00b201947128411007200cc005857b1f9620e48d7858b06c61d543a98177075a3bdc00b856d0b6216d420c8e2b1b9e38a457182931bf1019601591ed00b2111c25e88490d3a38b201cc02b007247b46f28039005647b46ad824703d6382c2c58059088e12f400587550ea205dc32083a51c4a35dc2bd8411095a20f444a80650cee19ec1de40658eaa1d4c3ef8e270b5e1a544de856c80730164223802b00ca356c711804504f202846bb922f005602ec712804500da00e46c840a184f2011402c8447097a0824856922e807301640158e0b0822002c3a880391f0a039c050883d23f6216405e815303d6389c0cc88a90d3238b213cc02b1bc902ee0158059088e12f4035c6411bc90196032806b017508063208de280d70db402c8447097a1d4c0bb82f304021ce43998e551cc2212403585bd1efd08061b687550a0a13fc27c81771c7e390c2c8872d112502ee0328059088e12f472486411bd501961b6805900161d543a9817700ca02ec1008e131c9616e42b685951c9a38f4902883f23ee05240a781551b7e36b46ff827924f908061008e1102aa1cfc6fb420180e605dc10092c10b2a0b0c8278356858705dc10082c3258108061b687550ea605dc1008def0b7215b4161c59524b908061008e4102aa1cfc701420180b2104433f836d088e12f43aa875302ee16e42b685950402376c27c8503093a374c2428ddd19ed08060bb87530eaa0db42dc856d0b2a016422384bd09f21d3c281820103862c3c24e8b0716161b5c26e8e42840305dc3a9875506da16e42b6859500b2111c25e84f90a061274100837b1c86122c1618e4686f71ce42438e6505871a6467b420184021ce48f742019b7637f205dc06506da1d543a981771ac235942dc80bb0ad903661ff8af480cb016400585e90cf601946b08d590ae216742088d5501b235342308f85107220f444a88590c2a054c6a782011aa608dc7d942019ab20d8c0b881c30f42355c36883811acd054e33d845e81b30e9405dc5951ace1ce46af406580ca02ec2ca932d0176165403280d902aa2b5206cc50309f2127402c841106c616742b885e9088e12f4005874f1c8603641bd89a919f2351c41c40d9891636ac0a993328177)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213a111d0610446046c148406b8a3a01aa16ac2d522363a721bed1a106bd0dee08d80a286df199412743578c5a49aa1a3d1b522e10b2e1b5837105950c5619b816085e7066415042d59d2e0f2c1eb910c85a31e6c01b42cf84c60b8c3838182835316ac0d442c7864a3daa161c329238e3de2148c36b06e2146424f42798e9e14848e0424786823f12112c9ef06da0dc40368569027a132a0b8c87511723de20a6c4510a790366094919080d70dbc1b59056803f005c00f83b7013a0dac1b680d901ce01ac0a6836b06da036407385590ac20edc2ed414d8d523aaa073d07307920f7c1ea914481b301ac07381710d5203640a6417186d60db475541538a62141a06cc36d06d6036405dc3bb078e3aa2035c06b017505361b6836b20ed039e1b5836d076e15842ac80e72102176c75d40e78ab215841db836d01ce0eec1e985db1d6103ae0a184ca81cf0edc1b58ea708d601aa06ccea3017b0f4c75840bb86da0dac05d8ea71d5e0ee475a40bb86da0dac05d83c507a2450a05dc36d06d645241df9156812314a41a28e8480d701ac1b6836b0121025e1eb87f48123024475183c11d4902461e683bb1d5901ae1ea806a810f0d24975406f84aa3c6a036c4db13d501ae1b6836b07b60f248a0406589160e0a02fc5530aba18f202cc5770ba900e682e86af202100b63758536805700ac59385cd15f900ae2e785d319bd002e2de88708007000c0058e2f00564bb401a80391bf60a4c71b87390e5e00b201cc7370e7e00b671c85b11c61002e01580350b2e212c18d830f005a0a4c01c800b21da48fc32c821b029a017c2d485e2801700ac0168039006a0a4c23392ed00160fbc1f683e100ca00ac1f6803900b21cfc0a68dea80cb1d446d18dff1aae37e470385bf1b9611140e2806c80bf382402cc73f1ca100e6015884b007200b42338dab005600d41498dfd25da166c00590ed07de0fb41f08d5f1c7a388401781cd00be024c916888f08d219dc2ea85711c7e1a8c723403986360c3c218842f04360534723402d8056212c01685970a9613e428184a1014606e2016c02b005a03dc0dc83ed08c61e54300873b266d00b60158035061e0c6487240038056000c016803925e248ec71f873f1c01000e02c80030056165c27c85031dfa021a02cc02d0056165c00184d1088e06e497792ed00b216fc3aa836b0ea6420c27f850309924cd442580f70b8a462c0b84059888e00ac0dc92ef0b2e000c07b802d0b8a212c02c933523162c646e48de90386378468a8efd0a9637c42448da080b3111c01581b925de37a401585970006134497685b7088e06e4977802d0016016477e8de51bc2372404b8df280b31ce46f8402d800600e4015802d07e2392491d8dea805b000c0378039088e00ac9768035109643b407b8801005a048418784ff0632140c14f8deb0b62178c264862f068e380439b8e3e805b00ac07b90ed0006165c2818efd0179000e01c802b005a000c02c91ed260e48ec724405980b200aa001c02b005a00e400180599c4a48ec6f2400380d6111c015805902ee00ac2cb92c11b9200ac9768035017605dc2cb92c10b8a019407384ff06d613e43aa850518fa01ac149802d0072111c2cd800b00ba000c048922d111e15ca05dc02b00724d0a035c06b005a02ec9838de4817701ac0168de50056165c1b587550a0a13fc27c817718fa378439a8df280d700b401c802b0b2e0dac3aa850509fe13e40bb923b1c4a38048f68c7d262a3922016c039088e00ac976839d005a2004972923b1ac635fc0358e010176394c3e68721038239242da8dd6817716bc1fe406b8056111c02cd2ef017606e2016c39d088e00ac97680350b2e0dac3aa875309f2140c01685b5210601641fe80f700d61db4149808680d700ac425844721da153c005806b266a2bfa035c0391c92392c91987cd1af901661ce84470eaa00ac1b587530b2e00b484192ed0b6a00e4425800b1ac6358499a80590c5e0ff4876405987fa333a016c03900564bb40168d551bda37ac91985af1ae20ec46f7402d80b235542e2839d00564bb42e18039006a002c3a8805f00ca01ac03680e7012200b406c40e7807203ac06ccded246635c2036c7bd25ce4852035c0391bae376491987cd1add016601592ed0b6e0b1a001c5c50056165c01780592466000c6d787350a96380202cc02b0b2e00b498c854b01cd00e601c806b1aaa00e40378de500564bb402c85b70b7600e4037814909fe140c269831506320b6c6f48dc91be636e425582b318d10166015884b0bf20c6c1878039043601b4223831500b21ad4789824f17a22a5c06a8d8c80df00ac1f28f7280db00ac01c806b25da014c00584ff062a1d4418c85b10b6a35541f880f7013a01bc92282db1996334c2e38c50807301ac223802b25da165c00587550ea605dc40092e525de00e41f885af1a9a359420a867b0bfd00e6015844725de4b9406c874f0ea21e4c036803881b300ac425825501b2111c97781b910024bb418a831901760ff40a985bf05aa1fea0a9c4470056200406c83fd25de06e405d815309fe0c543a883190a060524168820189961c920a9c02b088e4bbc0dc80bb01b24bb42e1869902a5025e0e1809682a7399c72840d98056111c97781b9100201ac2cb836b0eaa141427f84f902ee31f41f28d5f0176381c6b0406b8bf2) (ReplayFast.packedGroup 6 0xc841de4849909214a442a884f11bd2156228845b137121264248941108e237a424c529109e211c4a58943109224f2427c8f511b62394424c2e72392494a423c5fd01aa48da422c0d51e7d210e28785fa907b13540ff424b86a6092a407c17d02ee0cb414d480185d6241206cc0d909991ffe0be817724f11ff6415919f23321ef23fdc2df0feb0c94953875c8fbf143c1a3c32505da0d1c43547db8a1e1f143e6d1e9259d1f1628781888f8714a43db4651826219423decff51e4a407a3dbc4dd0bdd092e332824a8f43143c29d479586420c8c49447938a4e1dd23c0c50f16511b462b1856b123a11c41c284370da214c4391476d81aa3d123aac1ed0a990aae290831485531d5415482ab1f9d0aa615982a920dd1d5686682a91fbd1cfe0bc817720324ba4867473b88c64afa395c7750cf614f2390c17902ee3b7473481bd1d9d1c3638689630db627ca388c17720451c3636c86d712b91bf680a9079037a3a4a37cd0091d1606f483746f791f61b6446b46df917e230c40787b9221e0c041ac435784aa0d5a369c74f066e473a368c563003a486426746c78f3647ca340c5290a5e349a33fc6190cfe1e3427984fd23e60c342fb467f86120c4c8f984f70bed08c62c882308cfb1c640d3406b869e07741278333063a09ac136806b0182031c01446798cca1e3a33ac6eb1e2d15de53c845588ae115454b42898512289c5178609146109261278577049119c605181610a4218e2336c0bb1d45194626b8a048c9b099417a829e8c830cfc3c091d884b3079412c463d8a4204340b0463b8dd6454c81c462789b2115c29f43bd8a1a0ef230dc83106bd185e286833f0c2617ea30ac58723e9180629285ee8bff1c6438984aa8bfb14a48ec45fb864a46b2092c3370a42049484644918fb61242035c1dd049247340358214834f14c43c3405d806206f402e91b1034d0aa615682a920f50aae7ef82ab1f7117c601b88f28bdb026c04c80288b6f16dc8f985ed09f117be285853a861f0c643a7830f00060a6c37b45cb809a3e0c1cd85930edd04562f780ab0811005e00b81148b87005c7eb45c1802e22220b2c01702c916be00b914c8b53005c31345a1802e17c22cdc0171ed1165e00b8f188b23005c3db4577802e46322bac0171efd15ce00b92648adb005c9334569802e44da2a0c0170a81158600b861a8abb005c881411f802e047a2a4c017214d13fe00b8f2e89f3005c78044ab802e15b2014c017005112860399044885311bc289885e840313fc3a88503171e08021f6c75309f21d3c28186f10c86164c24f43718c86447c24f436d8b6a11320ecc1d90a990dae56682e7159d0b2e0b0849f094201342c98429072d09e622d8f08844b06040fd406d9f064a943b7406b802e16448c6401f9922342460a82b519f9005e4c089d3003e01ac00b853f10fe1ee42ae406b93a601ac165806c80d7274c4c0837106da007c29884cb025246448cf88730a520dac48e827913ea0fb429e401f93a60dac11284ab00d6007c26e891d132d01ae035822513ce1bec2a4801f12d11526255836d027a133a217c32124bd0f0617a8f2080d7279c4e989810a523dec4668829044a0d047e2853f0a1e111c21783c100d62782112c2250957279c4e98529130227342b083610a91089611289d31302279c294836d06d60fdc2558f7b119e1ee42b0c9810abb24542a5c2f106bd12ae1b686fb10f9089611289d31302279c294836d088e118c2b0853d10e6466424e89cd1302274c4f383e98a521522112c9d306d60dc4255850f0a1a142c2a5919f10e60fa42ae84470a6614fc82082248a97274c255898123221584287879b13ce14a41b683e9088e152c415883323321274414921b0a7e12bc4e6456193a60dac1b890411359152e4f086bd0a9624ba2aec79b1302279c4e9852906da127441589a7083224bc35e89e08957274c4c089e70a520fa4223853d10e6467c8cc84ab13a60dac1b8855d208201b22aec98113ce274c29483e9088e14f4439919f2332486c8c8879b06da487c8af455986423d6a2a7c3211eed152e4c08341136915263808f7a8a0b116c8f344d388b64b6a1e5c50f0795134643690ab0f3512f622d853e893b467c8cc849c895b0c9437944ab86da12767bd86fb01b2133a1a5c34b0c99122e293814c8913143c9634461831e06f40e590b688bf07340e48e7e888b265422281bb16711176067909a888b41bc0df90c4885f426422884571321106619f89b4882b41a483243f989ba14fa036c4dd00d90fce91b816a87db005c4e943e98ac215641b6836b0bba0fd21e5c3251eb50f1e16f8321255a46f200bc01713b6116c47743bb8a1e0eea1e2c46922d90f061e088f708ae26721e0c45b08aa238a1d1ca7f089e29da119c3cb1d49088e29c802590aa21e200bc2330f223ebc316833703a2148400b8025019a058408c8222846708cc28789e084670e8c3a886c70a6208ca1dfc4db0de50e8e4d383a3077d08ce4c089e1139a0cfc11992ce877f26044f08325077d08ce192887510fe22e43dc8825031221ac824835b13921b3c4ad896d05ba08ca1dfc98111de0ef6228916e86df0d4c1b743bb864a45ba1dcc42106b50ec6173835e874b18ac7d743a38a1e14344e0439da33e4762031c00300c50b2e08d82ca87074184352876e87031b6c8df4291866a)) (q (ReplayFast.packedGroup 6 0x23ac13e8a0711c626fc286848b10e6467c45d427d864a09f447548e3819618bc44b48db92fa222c49c89cf11d614a4320894484fb09f419f835d1056467c7fa89e2919714a43204069867e01a245fc6d9165101a649c835d105609f44ee894512d624b43a581d700d122368cc919f0a5e22340b448bb91f61a4c4a648a988b6456a453c45725b922661968e74912f05ec0bb83330439224e42188f2911b3d9486b488b804e23aa37cc17902ee1be2444c84b009e128a43ec4a725711e1e28e876e80c73b0481a8786808b01c4022859500c5219e07a80610f3d218e13588bc90bf14c423884371239216612a91cc90ab0cdc8d24033806649ea426c5d30116137c75d48498a52472429d481985da0ee239dc531103119460928a1a856f0c8415b43cf8a2e1cea187c753061d0f261a2865080cb00f403240bb879202ea04bc3cf012d206609e92848cff1e4433f467986a619e2016c3310059200628e92d28857161c890431b86260c6a08ac42b02290d0e31192a880d30d0c03446b386221aca15bc2df056d1c9e19790c68bab0d4c393418d867a06322cbc31121e508ee001823a851f000c147457185ba3d4a18dc31b0b2d1506298876504b217fa217c5310bfe1e2a092c50d160a15c43fe80270baa18ac81c81250a820cdc16c8aeb15ee2b4c58e845709c210ba092c125162917560928b1516321ff42b885090baa2004059880f82360aaa400c45b108e2b0a2eac02702360aac2ea891d08721e9e3cd8fae8bab0aac19b92d308e21d3c29883530a0e4a2420186e10bfe16bc3c7459f866e414431b80cb0146119c93a41258a1a2c1409285718a162c4a1e1c8150f4e4b4216cc79103a104963fe88010c5640e419b81251f5e335479187910d9e1ff431586770952139c26d8b1d0e024b4440188cb119a033c06988630f6620a425a8741102a0f0c913859f088e03a4426888f00b2175416c85711cf920061bd87fd066e200422d8b189003200440a8873233e46f4575833f08320d7455a8321005a2aca400c833105220523fec50f163509ce0ee827287730ee429d47d5867e3e5a335c3350cd51e563a792aa8e7f0d4c18e47118ffa45c2369c5630ab61772339c2df04c6402a335c62d210d0e6633985de849705e40bd824a86af0cd41ab427d81aa2512013c0270da507b62938818804f0ce41cc834f139e25f40f6827d02ee0cd41ab8855004e14a4388853d0cd621fc08c880f0f724a4a388c50d03da09f44d1466b8a5214f443f87b910e63c241af832112ca3d1c4a8439983da09f419c8027066a05ec0bb8355073218b410e80b302b219ac38889491282250c427893a8e231c4439f89770eab1144423467188a219c239fc529108e190419088008e2325844c3885f14190e6601385670ac6156c2b588590e22252450683991e6d1c460f6827d10aa1cfc155811b023226ac38880d5156d1cfe42a80b302b219ac42387119286252c49d85290a1a1b4619082788cd70bd4407402783da0cd43a7827d004e41847d7862d0cd617c2338c3211e1119ae0bd817d063a0d4c1a885670ab615ac33886f5023619aa338c5670ab60464335c67101662122013c1ed066a09f40bd874f02fa0c741a9835102ee1e4433580b302b2009c151876304ba465a013c5670ac6156c00a801d004e15ac0118849136225844c389491e6e4a0c229832101aa1f547e8466b83da05ec19a81770c1f097410a427d866a05ec0bb8637019608720f6c5630ab605e40bb827d03da244c3d483150f22177218ac17902ee251c0aa873e83db0c5413e8015004607b4066815d0ace158c0bc801d02ee0374489824d0f5219ac34881d0862b273c4be89e30a4e25143208323125909f612b825f002a008c0f686d306a60d3c066815902be05743a7856302f200740bb81d10c561abc355831504fa0bdc4898a0b02920274368838510cd0c56004860f05ba25f41af882b2332278c2ef896a860f0c8c32042a982a2127a13ec55b0ad61bd419b876e83db0c542ad856b066e0aac08d811903da1bd466a41ed939e1c4415581190236050c0a880ff0da60ce40bc817710fa09f40f6892b1306254c4c48529131a142c193826308b61d3497080910a7a0acc15688731dbe1d547fb427d86a61dec12d82a883db0ce43ca835d105a20ac0f68529067209e44eb41ed903646648cf879502f213ac285893113ee25747a391911cd6435c13e8307056607b476f487d8da60ce443e879506ba20cc414888906a21e6a444cc6d12de116c1fc487d8672259c1a7835110b11c46155811902360cdc18a851d0e221daa43dc529234d1c462ad856b0de90e0e19b852107050c5618a825710fa1c840bc81770da60aac19c83530232054408d887b1416243c228871090fb1c8418a817902ee00241558151023621ec505891a90f70cdc29085670ab615ac91286f50edd21a644c835e90032584228895486ff14a41bf4315862a1c860a782aa8c1f05f40bb925a862b148418a88690c1d1c4648d89091206243c49283230a1a48d2307c17902a2050c30789071206243c05c8ecc8c1f05dc39087110232046c43d80b912ee2554400860e90f724d426e893090d31b4c1a78351251a1c1408c811b066e156c2b586f520c21dbc351879a90bf0c8492b485b86820cf44a747a98f52111242cc94111be26241cc898c909f) (q (ReplayFast.packedGroup 6 0xd8c1b482dd05ce25c4132802d02320a7c4f486cf0a5212d229cc50d0a1626bc4f482d913f2141417382ed12e200b44af436586ca2742295c2ff0de512de1b483670a523eda1b2c529096d088e4e88365134a0d9447685250a5611442868223023619ec1b1836906ce14e47078eda844714341b1836704460aaa295c9df0cd62744292852a8cd7143c28a89b28a571d2c335436586ca274429289df096f0d9c1b4874b0a1e202443a87a086cb27441b2897e896b217429d43658a560d944f2833705b227621b2c525066e147c1b48365096a046c0b080b311da116c282853f05ba21cc43c88610fa612dc68380f2896b271c292836306d2142c3db84b5063f0c0c43a8731063d0c0e1b483670a760c0c43982ff10151a8628787cd10d50c0e1b4836707720c0c7db467b866e14842e582ab00a219241cd858f10a919ae1b483671f6d088e0598223083512d61b48365096a47ac30046398dd6414230dc4af21ad0b1e36c82ed0a2a0b1a308c82b24d115561c691548a570d041b483650a561c042aa88b48c17099417a90268bff0c948b845fb8e3a133a2f6c7b9252117a63838345026223122e1c325067e1d622dec0d517a10a3e2de84a0840b081414745c1801229ba093c227024e0cbc7438205053516de10280cc8b5f1f4c30d45ad8d9e1d222c8c009155115e681c86eb1e4d15d689a8ebf038242da2b9c1dd061609ac10b88590096009a2b6c7e7102915ae31687911f5d0f3e1c28517023641041e7900508ea11cc0ae80c309f2175c1ff45698a1e1fe42ef456786820c9496f850f06b61cdc39e87c72435158e294853c8ac31434245455d864648222adce95038241f22a2c31123a115064198829105646641a085270a1e1cac421418f8c12063a217c5b10bb5005600a842e89ff00542a04231802a08c227cc0150bd912ae00a85fe890b00542db406b802a01aa005c0150015005e00a8016862b00542e142eb802a468a0b2c01502c90a5600a929c849700542d741f3802a16420bec0150ae905ee00a857282f300542b64177802a15a20aec0150ac1051600a855c823f005408f40df802a21c2034c01509fd014e00a84f8805300542554027802a00a2011d2590ed5007602981f2802b037c0bc891302ee008c2228015003a15ac0bd802700d246e40ae86f9201241bc865842d1db202742fd90bd076e430c2d68485052a20e47e485451f9e0514251870c82bb0574178891280d30cbc034417b80d20cbc44588fb02ba037c0bc891302ee008c222856b11ae46e417586d9219501a60be802701be05dc0bd81791226008c22283150ac6156c2ee869d042e436c8e7879706a2037c2b18179122605dc01184450ab61774125802700d205720bec17702f6037c0bc89130046111418a85630ab6177434e821702fa057446b8eed11a905f60bb802302fa40720aec0df02f2244c0bb8023088a15ac46f802713160574199832f0ace24aa0aec023002a05f40ae857901be05e448981770046111446f802713160574495856b0acf254c8dc81810bd240520aec8df004e037c0bc891302ee008c22283150ace156c0bd9087042a1a740658638804705ec0ae8023003a005418a90db0b8205f408c8177065e0a8c06f85630c1646748cb855b0bc21b4c17a82dd02f215ac30886ef004e1e4446f88d511fe0d5419187108c2305dc06f817b232e00540118227079e0332305c0df122605e40bb87a882bb156c2b5860b0de2057448980df02f205dc4c585e902aa1bf2305c15d004e237a0aec15102b90f3e1e785011e09057616e831506be20b440d880d122605dc0bc80df02aa22cc36986a90ac646740ae80270cd6215415588d711aa1b3c059815f83023f020aec91305ee05e40bb80df062a156c2b586f10f2e1bf4125815f0dee4a340ae8704862b244c06f83148bf7244c06f817902ee403483881bb217d17c62868321241117a636c89528af3046473944ef8d561a847d744618a1a024220ad065082a45cc1eb8eb885cb13bc847902d037a3a8213ec1bb216d076689a908f037e40b20d0d0b120ba06f475e418f8a2a17ea0b6c461031e401c0e2906681bf09f44be83250af21d2c06f81a104aa19dc110817902da05ec19f835d1056467c8cc89e311a2244c496920d21ae407c1a785a312d60b94735870b139e3bec0ec8611108115e60bd817901be0684332835304a6007401180dc8343068413ec88b13b906864be827d01be08842bc875106a6216c4eb85e911aa182c0d045e988b60eea2bcc3250a1e0cfc2bc88ff141e14a413c4579864a0d7441591990a1e17ec594857902da149c9048775243617a433d85a30d7e234c420427d8be2222c3ce41a191be0cfc44940df81be09720afc75106a2473a06fc8db04fa24244a088df02be1d442b385630ab615ac06f80d50ffe06844b3835110b70ccc8e747ff91be05e479986af1e5a261c22888e312ed09f6475888b11b6057c1998751239e0d4413e87510666473c19c832506ba20ac8cf88e3139e17f41de894284fb23ec4a6892112e603541728f3f0a52281a0afc8db111609f44c6894f11fe284442d8f4b105a22e447189c30a2a2ca42fd86cf0bf2225c0ac815f0ffe25947bc89f7235627f450684511e1509f644588db04fa262c47189770a2a238c4bb894111be1a4c8cf88730916261a13ec88b11b6) (ReplayFast.packedGroup 6 0x181a302c6050c0f2dbc31d8bc08c0b143423a45f1897615ac69045338a16143467944fb96de17c45a24423833e0c0617781ce852b031c01341ed9a36347454981ed09760a5422d8c9b0f363ebc2fc833f1a422ddc4da882b106220cc8cc87b51052486c34387330979061e303818703f507b60f6829509761d3c549859f0602350c67f856110e6466486b84231cee2142211c84f195d0c0625d81ed0b3e0cdc14a8c9b0f363ebc31083010a1614346818cf3023621b40b282ab1826083c19082ed0e22433c0d682f686032a4c25d829503da326c7c5879b1f5e0cfc294874f0a7a0c04439887f023239dc8cf87b905561c940b4835f041e442c1568c6886032a4c19f852904f20c8460f41ed852a12ec54981ed0c0a096c3d3852108b613ec180879b20c23ebc877858d084610cc155811b02321bd42998fbc8c0b347454984bb1f160a540f684fb0602205c3028bcc89f714a40f6850d24a621e443f8ab70f361ed43dc80d51f5e0d7c5f085f925c21cd434343019a0616945e0429595263e2c64d84bb15260c044088d1d0a420cdc19f852910ae2ddc191841922de469c41588330a16033c8cf88291a2205a425e811b100204a427082ab1996044c9408f0506ca032437084fb0a02055c125876524da096414a808090af215c67448678b620fea42bc52903fa494c43f87b906be0bc455d481195260c0464d8b770f920c8c43d47a7970e2f7c31dc323119511d655b916f01aa0c8c59b441f96de0c1c5e0430189760c042cf8c9b152634743a78ce90a520ef4929832110fe307c3dc8e7706be0b9c6344301993612ec54987c906022f7c2948ab70c823cfc285832105ba34c431d8c3286032a4c3e4852906022adc8d38ce90a160c841bd881718510c06294850d24a62adc43f80d50f720d7c1788ac4822711d408941fd8646116c28680b90c1a0c0492984ed083e215c3dc881103f90c06191887510fe20343dc81fd83fa0c044da41ed995e32cc22d8baf03da17e43d341fd817218340fe486185ba3c82427ccff109e30ca396c6330c4200a2302cd21183e149c190872c8b931724302868690b732cc3818c4890a3350c3818c769017202c5c448438b9a1fe20a6c5fd233e21cc294850d029912ee25d8d1e9083164c82d47cd85de057a25dcd1b19362a4c19f832510861e042fc86cf0f9a0eec2238457199612ec36b8d1090731f7c609482782fa3a0c42c47a986821ea23e6c3bd19d11eb63d687cc80df19941a9825503ba3a0c037480f8a1e14f48f4886e90171c0c5aa47ff8b9e0bbc3a44443806a110a3ddc1cd1d110ed629487bb0bf9066e8cc901f1a4102363a983b4801b0d4c3a881dd0146032c199800d043a155c046804f0335003619980cb01460c74006821c8fcf22543f34017802e219a3fcc01717091e7e00b879e8fcf005c41347cd802e21423d6c0170f591e9600b87a48f9303545e647c78c5e032c77c427384aa09ca3d4c33d17c100fe065803e8ecf114467447598a7a149c690473d864a232a398d1d509110a768cc829c8ae705f42b9472d8682464c7ba46d58f9247a43db45f5905621cc45b835b0f421cf43e24541832a126c4444283864a17d41b09048839f06040e7872d05063ca47e0452f802e14bc1a6832106ba20ac8cc87750ee6168c3c088430a821b5436e88828227044c782472f8a8231e22f9c7910521005629883090f1a17cc00a472b8a3201a43b3472184da092a2bec5190ed61d9c18586310c3e07cc118857d04951c3623b86cc8cff197433f470b80d239ba37ec71d0cf11be6397875c802f005c4e846bf8156009a295c79d006d088e06484b4802f088c00b852a8ceb16c4308c0250bb914ae26e89c6896b0cdc155863d022e009a028c33700a20e5429582aa883704ec064836982860aaa1b3c2ab02321bd431885930ba10d9604c87210193030c064802686c71ddc24240258b0e161442a401786ca277c111836506c614e400b84e10236247415580b3004a26941c28992804b149c3a6836906ce1434012880b11c2184446c4017802e0d8e26d89ca804b0d8c1b3850d08a2106c012853c802f19d448e838d0a36046c8838017025204ec09b813d004e1afc4e289750a1a12d404846bf88e2046c28d87510a62141c05582ab13bd19d6270891d240e164c08d899f13420aac33592ba802f279448e811b240e164c3a8873b0a62125c9228887051e12ac1d48157080e005c17b44b78db21fd21e7c2e70fe90d96294874b0a1e0d9c1b4880b10564a444bf431f88c60f3a111c36513a2088c96f897e8607146c8d5405180a21fc47b68854844725fc4e883650e9a088c1a0831f096e0c0c08d89c6896f23c44f484b70a1a26bc1bd893306460d7441988290a7e12f4223845713f20f3c4cc430393be271c29085390cea149c181850d12b20c848b88833105214fc4d288ed220e115c4c94675938e14e41768958863f149c1b183690a1617bc18f82468a573e0c42a436586ca274225ac45112010d96295850b138e12d429585090a1a0d944ef86bf12f2271437b89bb0cea239c4ab82ed0a091bde3c88faf20c2186403486d38cc219f235fc4b506ca277c4f2866b8e9e217c407452b8a5625fa29cc5210ce914ae1b483670a5214ac7db44b584460d944ff89fb066e261447885390cd60bb425a895e8cd714a418144b5866e)))) (q (q (ReplayFast.packedGroup 6 0x142c55140f781ee222c2cf40f781ee01e405188170196147c03583330f2e02b494c8117029e04340138405058222ac22142c181c2085411b82e5143503de0518143019e01ac42b837b029e133c37d888b0f320b0407b8eab10062a0a445c27301c10b0616080e091131e5c53d88838c8621ee83a918090af028c40b8117029e038413987990f760b060ee80a3029e050c06780cb06660b0410a47bba09a00d41fd42c1846e01ac94c82e5099e0b0451047298f7615d221ec46b087a1ca4220484f88b6114467644f189ba2f5a119c00309e1025e835809704664502405c45719a51f5e2288cf08f9311dc26647558a7e1f5c07947119d723d7c0728ef08ce3152492745ed88ae114465f449980860aaa0d7c84f193100860108479093101ae0358817035e17b4287850d0e6a14e468745ed80d6205c0d78f0d023217b4238891d0a3634149038539044e4af43728797018213e4013863b07523d3c0ab82f5003a1c8c5c685b101020ff40b680cf088e2adc57945ed835e328c0358817035e17b232bc4dd19f517b658e871105e247220d7c06b102e06bc287850d0bda14e467745ed80d6205c0d783c18a1a0ab62858ce6835f01ac7868119102e06bc238851b1a0a481c11392bd0dca030427c80270c763d3c1d481570df60bd45c68081019e200a0d7c06b035e0d3429388610a7645f40ff8fc510e6035409486fb23322eac1e0820f8bbe31120d7c1af0a4e01ac40b87c910e621fc8cf87b90bfa152c56141af8a4e01ac40b81af0f9221cc43a887f233e466445c87b92322435c09486fb0b860f042ef8c6e835f149c0358817035e21cc3e441af82320aac0608f0d018e009c3a78e770f4e06bc7d782ad0f3506be8cc919f0c42083c0a281af0f790ab68cc919f0a4e09543de84a7093901ae03582ad0a1a17b41bd8cf08bdb142c28784e50e6a34fc6568c31064219045ed84c184e6167a156c06b055a0dec6518529067e33c43388c26855b01ac1564373987a0dcc61f44758bda230a156cca30a520cfc405406b8666149c03582ad0a12143423a837b0236481c0b083ed0982303c19086411779130648e837b1a0a481c2c98397018218ec08d833303ba303c293832105da49a4771882b0c8a467c8cc849d1fea177c1f280cf18b60afc0ab4475855a142c287806b08ea149c4418c1d0642122e3208bca88eb14342858527182220d419092690c8220ac5df919910ae48a2156c06b066611d448e851b06f6046c903816107da02cc156848b17261d54607448b8a4e0c84934864110662ef4414848a855b34142c9839708e2149c19981dd055a303c228848b22122adc439887f0c8a033c8cc9263093a1ee426083e10cae222415f8fda855b077423883410a4e0c8417692690fbe09e4771882b10660ab43229263093a20a437084fd074e15840148ced0c3217da23ac06b0682149c445887b112a2e4c23a8c1c912b0c8417686410772224e26e8bca91170d0429387c910e621d443f919f233222e43dc85fd21ae170c444888b10ae49a45c9488b8b023092444c3410b02177c5fa463b827618ea441c2730b3e345a43dc22104e6167c1a0852710f630943688d2890f70d04293832504f2308c4ea852e90e3116c60b42ad8682149c13c81dd19de34a4245825510e621fc44e919f23321ee41a7919121ae0d6c1568c6e86e70c9413c406b866621c448e851b06f6046c682920706e6164c0b086cf07da0e5c059806b10231434646406b8eb2149c408853d191a21cc43a919f2332214c2fe8ff521ae177c20e8bab019e1bec62285f91e9e01ac7d782550f3521c6438850b193121c61a6852710c214ec8be8fc510ea035445c8bff17561c0c4358c4510ae3282433c161052b030414a486189ba326242bc33303ba0d3c04688570f3641847d786330de9215e316835710aa165437a48518c5a2162408c5270a7a2ffc4088ca0909f3de46504827816212d2408c8750652230239ac50b0e69202e68c8c2709ba15623e4c5610a761ea626e8ce68f4f418442a862d0f351d9e0ee825504291d662288c8c8e6b143467d471199e2346422883f88d0f09540ee853106a6199433c87130e32209a31dc137004d181e22383a309f20ea41fb45f190ce1c8a2b4caa51546293c2b48a5e89f71b3c66a447581aa13748be441f83e610d20f6c1ab23a5066e0cd8d1a839f067c0e7419b88ea107c64d81ed097613ec2f88341066e0b64315885516ee26d44158833233e46640cd88292436177c32287ab0df609647fa919118d23444067812923f201a22f8c33705b2348227dc4bb083e07b419b82d908ea18ac64d8a930f5213ec29385f10f9240e479f82ed183d181626e8b7c8be317c42858d108be3149c5bb8d11064613747ad44fb866e0b643d48be1171226d4415919f0bf911d60f6841f19362a4c139837b0f92344428584dd0fb9107e64d85f10c0a2a4c20f863b0ece149c3b8853d0aba21cc43f84fb233e46643dc919124360d7c09486fb10c2202a20fc527083e143422884748c0b326c2f881ed097618b419a8a930c0a095442c8a930ece18ec0ee87710eb24424439864523323a0c1a785df18d1181629387670f922adc2868533178242ac3208321182517c664d81ed0be212ec54986051a421d9c3c890550a46181c31dc50d19d1181e19f8f0906462dda302c60508a2) (ReplayFast.packedGroup 6 0x14c43a8833310c2003441a846901ee07741a9831d0f16080432180fb04ea3fc4009847909960bdc0ab81b1085a08149374201803a14c43ce80351eae003407b83530f1640fc33384ab08d220d4430811903620b741028f4118f506c61af88331052213c2b140f788d221843ce81b104ba43ba006cf570a620ccc28f80cb0146205c08b810d028603dc1a9903f0cce00343c58635095503de7ab85310ea2038411a80f7062608043c18f4f210a10f2100c1a70cfa1c4c10a825d043503de3c5878d1fe21b22035c10b0ca60384867823f0f1900d600e833301ee1a1c01a806b106a080411dc87310ea082e8cf88b90bfa2f4c4128bca840b11441738c5a81cb0c443e5406b906a0804439919f0bfa2eaa01ac333003a03dc343806b0a62032c051862f102e222c072814f075e1a6435786ab014e10fc0d180350a5215c43fe836b0faa225457540f7803a1e7407280f68363116c228820481ef213c1e240e58a62032c051814f1de63af40728f6121f23cac81f80e080d7082c199801d00d603dc34380e10362032c051814f0aa1082e0359299036320d442440f78f3a03dc94c912e80d706c4321806b0476082c3ac918121ea1abc8b4423ba53244aa105c79d01ee4a6489e42059a161cf45e241b1902e20d400e820110fe1ee41af860b03610806294853a8363007440b80f70eb214fc43b87b304020814897911d0d5e1aa40d842059e1a046419986fb0e261c643e587450e8e05f418b86cf0b8a41643bc8193037212ac32e85f7080e13dc825816104121ad4232809907520fea100c8170eb20ccc00e86870402081408c8333029605540d180af02c2031c7a784651fd642848b590e305661aac1048e7915b108160a580af22da031c7a784648403205c3ac853f10ee1ecc199801d0d0e038408c86fb0e261c6481a87450e8e05f436785c504021dec3bb8155040a08ec3578e791eba459c64290a0840b1f3c10283ae84031d6407081551d7a3d8485880e5038a211c56040f7909e11a43ce916c80d7459460386d7180100fe22d84511925007600e806b15350076035803f003a03dc10087a70dc214e468283410a4e046c03b82ab018218ec105921b0eea1bec3229085099e0e9c034872d2529082e10588ce840301ac16682008673137452f42cd89ba2a42123c4dd150d0806035803f01ee08047ff8f1110fe082e3dc92691499080607b806b007e3ffc123801d0a42031c09d81190df61c0c10082f505ae01c40ab420180d6297207bc06b14d503ae14a821a808b29b45398f791491007601f801d0402011203bc0f71239011600e879700d600fc7c38a7b0a5214ec439887510fe467c8cc88b90f7202b486b90630df604a403b88830666046417a864d04ca0b5c0ab829b17ba011200ec01d066603ac28d8d05123a046c903859302c2030431d820b223e4a1c7a788bd0529082e68283330a36046c0b080c10c76481c78680c70dca13e41d48f4f010235ec0ab40eb80d603ac166820b060713745368aa30fbe293a166c4dd1549082e03580eb059a0ea406384f509e6498c415887304150b36075806b059a1bec7a7883b018d0b3686b88cd119e20a43dc820b859a13742b38a6c81d701ac01f85290f2e3e1c29d887310ea467c8cc88b9015a435c83186fb02523d3c0578883018f0ccc08c8f0d10cd02be27a8f1e815b29d45588825154901de87f8a570ace298a00ec333003a01e403b851b02363b9a03bc0cf00d600fc7c380eb019e01ac01f8f87015a01dc0638a9b1fea1fa48cf88b9105621cc16684dd0b8629b2056c01d074e01e4067806b007e3e1c19981191e1a0a540b08077015a038405784f509e62a6c4018ff524c61bec3f78873116e1334466814b203e191410586cf059a1f1426e8a6c859b1eac551420b8e1a0a7c15085970326082c2fb80288593455488f8302803b033c035803f1f0e00740758201923a341407bcef5240d03ae53d80778a5214ec439919f0fba3fd453a401d819e0ccc00e8077123a146c08d8d05240e058488f80c10c76133a03bc06b00ee031c37d84cf027a13742b440c7900629d455887df14a901de321879710f500760678797007e01ac19980eb0182031c0ac8f0d0c7613e401384cf02ae01dc17a80f7123a481c00e92010b620ff40b68447142a1ff455b40f78a52031c1998fff0bca03dc391855704d20e6c15183f7040a111c19c89ec81ef154c2d8839b07f503ae113811902c213d427984cb099204f40a4814b0bca1f2c1508269037217c201fc0f720a218dc35e80a301960ccc3cd80eb212e1abc233803e81d703ac35e879b20a218dc065851f07520e9c2318441087e1014201838901be009c09b908481d71af43cd90510c6e028c06582010fe23e9c2e884fd01d5080631b80a30196147c23187c70882140407540f781ee028c065806b102e0dec08b810d046a08041d48888842b18d43118028840301ac1bd88170f2e190c1008a7b10f5080640b837b0c86028c0a184cf01ee053c0658117021a08d404085bf04021c5c10a42358ce2009a10ac0cb0666020416482cd0f763e040148635070e16642ec92748403028c0a184cf021a053c08b881701ee032c1998ff104020d540ee8f95063a009c04082350f7608521aac8170146050c26782011fe203dc086814f022e0ccc1aa831d0a92068c04042c18a1e)) (q (ReplayFast.packedGroup 6 0x13c02582aa8083010424c426d83ba09b2216c55b219d100e0e590188607143418143c5804a176a1e0caaf089e2a3a1d1c74f1f5e14841d14047808e133a1d7c3890bb90eae22f8ebe8747008c396439ba3e61da428c90e884db06ac136831c868706b41a1426d84da06b42b941a39f66068c09e85fa82a71d440a94389874e16c4267437589e644ea053c531014d0dae2c490a486d3115c57b43438e3e0b5a023c4770e45010e0238043093d02061d48080827f04fc4314275863a0d0c13a84cc84fb0fd41fe8047258507660ec827d0386072480343678aea1ca475081c5211d09f613e906686ab3ecc1fd43438a061b2c18e431387be0f4c7524303889e0d2a17ec45719050ace22d8c9e84df14c482a423f82423c5211acd190bbe319a10dc5b3099d085628e831484171b5c5944205849613fa101c4dd0771080606f908483c3138453c41b98a621bf20d8c0d51755064e26684c902763eb207dc5011f4903ae22a845b199d03968778f4901d23a52065c4e114cd031e22883b4818b0cf42c040af88ae116c62b401d846a0314013400d86660074298800d08e2146c682837b123a046c39d807702c2030431d924509960a3c1d48157018e0bda00cca97089e2a12006c01d001a14c41998019014e1c747ab813d0c1614a4065856b0d321a2c16082030a7629ec05784cd1e9e11e40dc80ea8197007400c860b027a0d447ab871d0a62029c00683330f3a018c1008a7b0aee14fc43f87b9019619bc0ee808d00521cb401288550b2a466c11c82d705ba0d7c0aa8e791429032e09e80b18b72133a00cc01d001a032c40b8fff003215ac166852914ba14ec43f87b914d60b9c2ff8a9880ab40d404040198196007402a80b100320802058c01d0196205c78680550a42031c08c82ab018219ec3038469001a29ec33d807f0032452410a81b080ab0074065881708d21e7407d80550162031c00783a901320ff41fb8589073502c607287191e1a14c419984f509ee132c1d482950162077481f85a903260874925858f0b0a41640aa83fe81630a5419980e104ba07843c6831301620bf401341e1a4424a6c0f0821a81cb3d3c05780c680ab3c3408c83330276031c14a84f7029605240728055098e1e0c7a183fc80ab14c43c5831306a6015207dc0fb0197007400680cb0ad60812065c01d0a621d44105823f00c60804389871909561cb4012885501be1654065859f08d1032e290833301960ffc0108099052a49d2100c07f0a4214c41998f4f099a421423b8479052a06e41008826847f0034102c3030409082e00e800d14f615dc102853f10ee21fc3d987b9041608fc37d87130e321cb442a86cf0e821d145f882e70b9a29c211fc00d14f6081423585770a7e21fc3dc820b00fe085211dc75103ba1cfa065c0cb0c6e10fa10acfeb099e45ac15992472141082e52b8a4704130cfc2c04205858214a429d8203858221d443f88b90f72011419f82030b02294a101d075031106e619982950a92045c0b040fb902e003453d80fa80ab03840dc80b100aa18ea0dcc1b90c1d06c652d8a5f06ea296207dc79d08da0e8c8b6405d8a5227b2006c01d0a62003403f805d08e2341429c837b123a046c39d84cb00ee0f9417b815680bb0034102806300fe007429085310ea201740d880cb00420a5410184cf1e9e01cc45680fb02b2055a07dc2dd06be20cc41483c101f5080e3a885310a42018c06080cb0812141c23b80210ad6213c23483330e3a1c641b184ab04ea1cb402980250ef6080c3ca81dd01c243642de8f3a8363018c03f856b0a620ccc155863d022e06c42669085099e11dc10082090a92209a104c33307561cb401488550b2a49d2100c65301c21e3c3348f2b0e5a473203fc13b026e0a541b4405d801a0814031801d0ad61484298875103d6082406080cb08d2213c0108409052a141c23b8feb22da082c267916b00e60eac03f8eb500524284871856f0b560acc02e820084171d4429885210a0e11dc38e877b04de080c87142098ad614c4155814f041206c42668477041611a44278eee84170d9c82841b180c61c4c38c84ab0e5a21542ca81b084130aac2b585310ca603840ee859f0f2a11a442790e31e56029c7f8878e840b003429080c70276046400e85310032133484284cf08ee0eac039872d062a055c7d781e114321dfc2fb40198a42031c09d80191e1a046429883330e261c641b1872d062a3ebc0f0877b0bee28642808157099613e42a14201841202220d8c56b06661c4c38c872d24e9018e310800710a900d626e8cf6801b00742988333001a146c682837b123a046c903807707160584060863b248a221c89083a9018d003600e8333006a00340318687106a218411d80fb8a5214f4035c4510f51018e0068035003a147c06580a30c5e050c08c8117021a053c445823500c601ac270853101f61c1422086990a02029c26583a917e103ee29884630d2e029c5f8406b84e621841af882b041620b2031c00d003a222c05181170196043411a814f0232050c94c862f0a3e00d42988f5700d6018c223845708822fc4280923c80c7032c03187110d3608b2031c8611eae18bc13980cb0a620ccc1a181a70f1a12ac189821d00c6162c07d8729024903ee55b83bb22de03541908b9681cb14c40d380e50f1903de26e8bac801b00743ce8f57006a) (q (ReplayFast.packedGroup 6 0x141c1c686be83631b7c0fe411d823a06c45e9821309e213ec285850d09ce066c2f4859925a2233c3dc86c9207a205c2db46c98ce200b45cd45b788322cd22cccba5005a2f6a27dc3310d160b6481e44f1842613c4294853b10fe1ee419f819b0cc2152c56544f184260cfc0ff868b03ce15ac0cd813109e1084e5d7821310e64b3c2ab850d175a2ea4269c68b0ce1084e8cf9199237a4b445cc81e7176d06c608e8bd30362132429c833102320aac006821309a613c413282f5016d13c659786cb173d134e87f857309f640f2109cb3f0d962f6a0d8c4c90a722eb45db850b069a04ae0d8917c823b047409581fd89b6066a0fdc4db175d04ae08e8bd30a52066c0958bb303f614ec43f87b90a962b220fdc4e70a1617a45eb802d18d904ae0fd81fd033604ac2cc81190556148419882f51efa012410984a4825704ac01684d3147228d4286844f0d99134e28284bd05ce21fc3dc86c882570cfc81e812b0de619841e48323165e012459f41fd83fa00b42cc41fd902e07f42858a3d166a108625e829b884210620fec6f306462cca024c2f504ca0cc408c82ab1cea0a6c02480a90b6d07ee0cd8a3708b6205443c87d3146e046415580b3036203ba08ec4a90a5204745f481fb09c213745dd8bd9047e2f1c929887f0f72152436941fb97d2003452184d30da5047636f811d0f36003412d90f8823b14e436b811d09e2003426e812b975a28f45df81fd1669047629c860b0dae14a481e853b10fe1ee400686c9068a45f40ff8061025604745d989b51675047643f87b9076221e43da87d310ea214c406893f175a28dc5988ba9007e02e4068860d023a07ec07988a500621fe236bc6d70dbf14e444946d78c1614e429486d717662f5c5d1833f0a160b9c1dc8323102e2cea36bc60b0b332eac5ce859914751b4e5da841916791b263648b988d9b04c404844e38a52138a365c3230a161bca364c419165d074619881d0895b143c25644e3975a2ed427186d4836306c451b46c788a221c235ec45b1845111622287af1d011a2e3c8886c8d0f29ac64f8ca111522d6a33ec70110b5198626d8660881b11442064671866219c22b9c2e70ae5147628e8637094907de19181f68ce31bac4368cd50f3519b626d84dd033614e454846618e023f1232ec4e109ba3372329c829259d119e411846687b7098c193882d07b6206c93943db8e9620ac416854d11723d52082c01701ea1f6408243cd8626194a185c30b0fc9004e009800f0281070e1e681c3039206ec85941c3a0be070c80143cda26240940df908886270f341898608879b0f341ec83db1d51194e9658eb4868f14541a3463d9e0e0222154c15125160aa231acac7227918c631986e710a9062e0e5818a8c4318ec842461f814e182c39d90e9000e19ba2f2c4f30b7e09322bec62b0f2219fc16c872b061219843c485b10d6104461358111118d13f626f8c8689731e4431044af8f2219fc2f284fc88e743141d69008846311cc2be861f0c621b841258230894b0cc43634473a53e15f439586e70cd208c2213c25923a606b4385924686c7200428e874f0cce19a4125816500d211cc3be8787084e12920f9c51d06c609640f942fb85da12ba10ac3530a620bec3c786690cce08540a286310e1a081217dc3370a421c4c38c8363040a0964318821483070bec0c1404f866e14847dd804e87cf12e478183e68c5f05dc0ce4621a0c243a4279c67f086a4154279805289fb19fc3c8872b00d21894310817689931e4436984fc83cf19fc3c884c922fe1c6c0f3457f99ea18bc60a429d853a15fa225cac7208504762258f0e821f043c08e80268c5f1b6c339462384c2060a310c1f31f5512be1788ad682eb1d24257874282e705cc0ba854c83230644013460f85e22bc210cc21924d118268a5916307aa3ada303d0a90499180695780e70cd917ee74890d307aa43c22d9d2470499162e1ff85b307ed104e85e90c108263b82151c58b054517d6199823a8be3296c22d8c608903143c24044c98f2219fc26485e58aa617920f3c71503e605dc0f345e58cc208c22bbc5c50d3a15da2edc1e3004d16f62de8a40883f19fc3c8841f0c4a47ca2e8c4f30cf117360f185788b870c8c1908b4c891f1b3c3e2430d862e0c3414f440f8166103c24745b9887a2cc22b3c3250682149c96f85670bea20b48cc88b90df2486a0dccf5703721e721b0c36120910e3e1c783fe8b5b1a2c18a45ab828a0a8a2d4c3251559166617385048b0b0c8c1de457fa332467c83187bd02523dc22bcc34f2121123e24782aa8aef16b442a426d800609b22bac44f0c1a22922b9c7b10bbd1126224845114f115562288a9886570cac36a443d8a1a10f228cc5190aa915c6191832516e515a63ac8a6a8ab70cc42bc42cb8ea2217a14bc501059503ae07585768033213c00c4233852e08ca2abc4d50c01106e09b841a824f0c5c0934551866a21422a4c00d033501962bf806481f30b7c07c454386461b7a27bc33f24550b2e27b82ca893b149c24e4503866a18b43b7436186c2177a27ec7910cfe0cc4264814509ea1da4312817709561b32276c7d71535132619881450ed5126664f844f19191256286850b19ed119e304848086ef0de41bb87ac88871ee4203443d901e21bc30984ed0929101e19e89b483cf0cc43748768833b101c0f3404f833a) (ReplayFast.packedGroup 6 0xc5c1348267053e051412f83f50992050203ac013028239cc03a807b1eb100a6014831506a61e7412f811902ae3d0c04b80dd06ce051c03d8f8d0b764b6206ec79d0bda175204bc227024e3ed473640298cca0d4c18a832f02320c340ab82f302520c5c134826707ea0504298826f0cf21aac35786a50e32131c0a392c909f6033c06e90a9033a058411380290a3e06dc0b38a0b0b2a025c53d8a1721cd059e3fe836902cd0fd603a8fb0862b0cbc3a882651406173408780b705560994501832f0ea217340878315016e39cc3ce836d82460db218ac26503ce0bce743843e853f3a0c0a2c6690cce092c0a28eff0629003e739829f17ba003c7c6424f850a093c2a98bdd0eb60bca0e6c87310fe46643dc81cd0bbe2d3c20c8c40839b073462c410787ea43dc08345ad9d06198c32f85ac85c314a43fe853b10ea21fc45c87b9057a0cfc170835c8ba339cc0cc8b8a872b14a456d8b0115ce0a0c58141b7872a06da21fc32f0e4e1f2c1b7c5d102c10cae1958a72812f10fc224887f0f72025c16a835f1905025e04b852905e20ac2186c66506a60cbc186836f0e4e3504743816123ea17421b7c3170b2e3a0c1138bdc861b19941a9864d05420c341b782850eb63c72305c25f18a517b626e8b1289f739b4129866504bd112629f85ed08922a1204bc3690a7e025c43a88b909f5180634a825286db18fc00c846904be45dc9388288839b371464541c995462a947f48a6c837744bc82e81c9037645ec1b690b083833af40e081cd1f1a16d48bd45db85262baa2eac25f21f116e6285855708de217228bc76b0d461dba0e2d0791d26071487e43918cca145c29887650e261c640ae929f09561bb41c891fe8b6f142c330459988b62a622b8c5bf099d039e1a987770e2615c205ec2390ba902ee957860101ce02ec05e457186360a12201d10108063a520e0d0b103823af229ac5db18a513ee5738b01104a2be2233c2fd14cd0fde1b38ef705c90da61b48a1a808f011c265437f889e119a114c1311fcd031e286866080ab0d9c0ec90b91fa500f60cd803d03f6015406382288527137468b8567079d031e28680c702321524149837f08e2146c11392bd04262a642b38a9a86ff1434063864b0de6103426e912315450a4e29c8292845300f40fd805504510dde26e84e1198108a629481190a9208a423885390a36089c2b892bd0c82084c7c38a8d0ace2a3a114c529052615c432081d7951a1b54543403d80aa00f40fd8539192a481c2a482270d9e02cc11480c714e628940eb86130ec108a65348569076900f602a81fb007a414c1bb8229018e1524294832b944a0cac5364377a0a608a41bb8cab09ba23245394377899200341bb84dd14da0dfc5ae437782320aac4648a7521fe295c1a5c26505ea1c9a114d053191e13744648a6880ab066c114803d03f60d2c02a87970a9203841fb8471047e3b241bb850f09f63d8429a8f5e89f7035454c437786ee078439e84e287ef0fdc1e7805709ba159c68b405583f600f402a822889d313845b144e389c23342246c4dd1705103626e8a2a80ab182c786834b0a520cbc28f812305f204642a480e102c2030c064863b07ee015453d873d0c820c8c5bd40559e1a01521fbc0570a5223243258a910daa2a621a5c4c90ce20a4e006834b0a521374149866c879f137468c434b8a520d2c1bbc8c914520dae19186f28697142c54882938c820c8c5ba422983f60a4c1bb836b047e0d2411480cb0696035417e9146845308a41d8c50f19410dae64c8fed06d50dde3388c990a160dae26e8228852700f40fd82f905250d2e2708c8885f30b2c113429389923fb414942b1994232641958b5a8527048c28f832f01c208a44568f0d0232182c0b080c3019218ec02ac4f9075201547a74229919229aa099c2931cf1038e287850b1a75036e22d83b480cb14e443040578a1e142c68b403d83f6066c006825b007a015c31f879d220a0a2406a8f4901b64374113883505620ed202bc1190a720aac0598019069214a400688471ffe14f443f87b914d60ddc4da860b145e0d2c519403d82320cbc0cd8f0d0a3e048c0b080c3019218ec114879d007a247478a843101d643ba01ec79d1fc23e4c02b819b001a00f422382b114d60b0432586f314f63d3c04c83a907fa0dac1fb403d81ea02cc2058349108e43bc160843100ba435406b803d02061f648fb80e30f3e20fc09988dd11f201941e74229801a14e411482b114d62a441a4850b09ba14a40068f5b064628a2158c52923b2116c8cf882b10e60abc20c87b717010abe3db8ca8845314e419781190a3e058405983490a52003442382f90c1629ac1bb84eb0a1628ac52f81d7080e0c8c0c682e7105620bc2a685f909ee204c3d982af0562215411486cf24a22a821bbc53d1e1221fc19187b90762288a17cc79b1a8a12920fdc0f7172504ae36783770919047619f84e881ef047407b812b09b60cfc449819b240e1b3c3c0412b895a047207bc11d0256136c27080f703f62e9c11f8ba9044e28dc2a480b308a216e2095c11d0a521d5c287853b10ea22e4439919f081a138c367875d05f204aa271c32f240e14dc77484ba881b04643ab84e3175a028c2a48a37081a2ea2278c4710596084c95e41b188b60f0a08ec11d03622f4a109c5310ea211c411f8f0d0a36089c820800d215a))))) (q (q (q (ReplayFast.packedGroup 6 0xbd40a58151065e00140148f0d009614e416e807b07320f3a03dc00f05ea001401480750a7213746334075801e0bd40a58151065e00140148f0d009614e403a8c4519463fe464c4075801e0bd40a58151065e00140148f0d009614a429c82dd06be20ac41988290a7617bc3288d19053a127412f84ef0706129c099404b8556085426490ad00fa42a412f83530c1614d4126831703ca012c33485aa8053003c002852102a20aac0a582f505ba066c014872500ea136c03d8229188e313c285867d1b1501ee03d835f105620cc8cc88290aae4b4463a407590da40e42ad879b0d4a0c4418b85ac8053066c15582f50052136c0cd8075188a024e1a281310bd2139c0ff407585ba066c03a807b86fa46f203ac35f106620a42ab8c6680530d4c34590390dd6156c12f84a3062e09a402684390b1e43741244005801e0bd40148075000a136c25d92070d9e01ec650808199462d6c398820e80f70b7417a84db0976481c367833f06be1e044158833233220a42948c6f00171384005853d0a1a177c672823f1a1d002e63785990bbe352c672831f09d90016138800f00ea11f4014879700160cbc0a8814b05ea08847238ebd1f3a3fbc02d80050fb246bc03d891d240e212c14390f9048a068203dc7250976460c09884b322be129c0d490b080eb00a403a80570a520a4c158407580ea003a014c00f02a200a403d82270a3613c203dc0570a520ac400782dd00ea01ec3ce825f059a14a41af8f3f1d2a20cc0748e9a80f7003c16e8029001601d419f85290a620d4c3a8832f02a20bd433286790df61c4c38c807b067229ec325916f06b63cfc223882b019e207c359831d1ce2166c2ec83ff1096037c7a6407b867e14a41af8f3f105620b44188833019e207c45c8807105214f4074807b0312137468b407b8d9e137439c8c6703a61acc947407585ba015c2948849056100a6005800f05ea12ec26d802880ab04c427b40298a4a00a429d84e70a1e17a4637402990e621fc8cf87b9237a152c622400b801e05440a582f505ba01d4005802900aa136c25d92070d9e2bac3fe8adf0fea2c6a02ac7fd0bb500a629480dd0ffa09c475e8f9d1fde14ec02d80f5005e21cc43f8103233e1ee48f280290f7e12ec04983b708ae45b417084711d91002e0a5835300aa01e429882b90f1617b43338887123a002c9034075801e05443cb879d00aa01d41138079072224749038213009a3bd203cc4db097501d6007879706a61e7402a86650ffa0cbc0a8814b05ea0b7426d84bb0a623c3433c87130e3201d408780790d5618542cb82a301cd01e629480ad00f202041b4886880f3033c03c807b156d02b605686af020d043e26e8aec820f14a41af8f3f1066033c41482530a7a078c18d8369071e009a056c0ad050901d626d84bb0f2e1e7429886790e321c4c253889f099613d42808161215a057494f84ab00ea1aa42c4843a80eb01d41758369115a0eec271407588c610c405d8af680ab0cbc0a882f505ba015403a851b042611c414b815280eb1ff4294853b10ea21fc45c87b9057a45c42ff805f86462afa02ac7fd097614a429d887310fe467c3dc802986be46f456c4013894e3e342da83fc801f046402f8119001e01d4155872704d2004c8308faf051605dc02a82e48027003c1558727062e0c440ab80130a72106c33d81410a4201d401485ad1f6a1aac3578699020e094c92380bb039a112453d865d0ac20dda03ac119021e017e014800f02ae051403a82ab0a42106c3cd825f0e4e12940fc8311062e017c1424075865e097c03a4145865e099405b82aa821f046400781570252050400985390276043c0e8867b1d320aac8308faf0e4e1ba4371817706220c5c0bc81452152094a0a2c4a70b6a3aac1fd8adb10ca0242087c157002614e40a0832f0556148420d87270b963ed418883171cda1aac357869907fe094c1b481471fb5004e0a0832f00ea004c739831104d2099c1c1810f0dd205e20a0c74f065e099450185cd016e12d2087c013028239cc18b83f48217212c42082a0815b3b1c126407d894e15c47c6407b888e0ff41b4400f815a0cbc01487970232055c007825f00ea04ec087842d1f1a154c2da84030332012c1b64075802639cc188826700e9003e087811902ae01ec09d80290f2e02b400782271d0e146c09384711f6a0c4414c8e6d02ce3e3402ac5b500aa0eac750405580aa1fac8164055838e117c833400f815a00a43cb811902ae01ec09d810f028a0cbc03e800f06220c5c02a8167094e3e340858bdd0b6a29ec79c82a082cf18041b3410b8232129c7c6855317ba16d42e882a11b6e048c42587a30215015611b875b07ed003e08c8797065e22443938d411ce6003c367816102461d6c02a85090d5a042c26e81c8828b0704897410b82161c44178875880fb10b4007831100f9043e05680290a522b7c5758b1d05062c6a06eca13142a28841418a1e80fb003c7c683170cc6093a03dc11902ae00a43cb80ad065e004c7398311062e099c03a814100f601f41fa83f70d2a1a6c9649151072902b6132834f065e00a43cb811911221c9c7438d411ce60c3c37781610f96048c2bc927f0aca08bc1218241045a02b41449104815b14243cb86b7088e158c43988751172105c056409784ca280c2e6810e80530c54014835302320aac29081570e4e) (ReplayFast.packedGroup 6 0xffc2c585dc83530a6c0d441bb866e0b620cec33f033a143c20c88330f0220a436781bb020f481c08341bb8a52106441988290a1e159c0dd41a189b61e820cec33f0a520c8c0ce84190c8220ac419919f233220a48c8816b0252033c0d081c102363c540d981c724361e4c24e86fb0c8a491c1b084e118a2474c5dc41c789c2334a0d9c11b1e2a14a419f919f02d6033c8c881292332190425e853f08ae06cc6688bb924361e4c24e83610df619142138c508383067420c882b233e46440948005233214a41918641106620a419f816b019e06ec90d86fb105a203440d8831100e1e4c32281c70a3e137439b8d17183a2f2c11a83370381071e0dd921b0df6147c2f78d17183a2f2c11a833705da07068e981cf162506ee1e785ef1a31068620c882b106620a48cc819b034206de96884db097a14fc0d9c80b063e34aa0d0c419106620a4415919925a2155c68c419d867e0c8c00281a1033a247485783b302363c5414d8a9b067e0c8c28f849d248e0d846618a9914ba078453c9171066e0664446853f08aa20bc8f981550f6615dc73c8a1a833b00140ce819a83430c8c00281a103531f0c54841a190fe1ee46619170833b2a6c15a8a4c82e305c42ab410b8676042a0ccc11b123a10e41554135869a0d245db4111826a04420c6c2ed0405062678a819a82bb1f7c5b34141825213da08ec3210239048e17681228267467c8cc861b20c5048616f805482170bb419082630a9a075408586450d061a140f881ef0e723f02085c3530eca094c37d819f056d04061a882da81f7370c3ae40dd81f6482a057c6bd149902b636d826305c60a043a48101108501e665e8cb309aa10a202fccbd0b8e3132025c0dd188d00161388005007a136c02f827100960484002803d0a4a03dc0a0850f0a1a0cbc11380b300f202b417a8f7d02fe059c5398c95108e115c22d8c89063e32ea056c5250952042c19180930c82298a03cca3116c22dcc320884708ae116c8e2831f1721017e02590390bf209c40168005007a03dc11380b300f2143426d805e80f3012c11380b3207217e41388005007a03dc03c818d012600b452b8c43108e06cc22b8c4080f3012c11380b304e2001401e80f7012600b45118b51108e06cc26980ae80bf0d2429288c90a7607fc43a8131101a295c1288a228097012c1388005007a149425480f700be01e4056405f80be3fb418382c0815b09c400280f7007a04cc17a82650096149429d88c910fe0cac3dc8891080e1b3c3ed8a30809709c4002803d0a4a12a407b80ad00962a741838ca4815b0cc41388005007a03dc09982f50282142c056811905563df4059817f02ce29b40ae884708b6079c6544167880e46cc0fb415d94da32b40a2c0d5110902b6056814184e2001407b803d0a4a14ec464887f0f7228a42038a6a82671494099850b0282024c52f8307188d05060498b5282670d2429281ff0a762324099813110fe110c52b4133869212a402588c903fe04c45114123a3924b3a087c4db1a01042e65880931899041e967819a81cf000c7be409389b6024a06ec3450b8e04c441e8cac8197136c1b540b7864607f4379400f8556003c85690a8815b142c5ba40818a521a1a01ac323067e14a413c83bd006901ee439919f237a311203ac0c902c101c6287850b1a7d017e287850b1705015e00c853c8097136c3024029869a1982007c6650f22179496c400b8a6219e413786650d6a17640734005800a002c007812120721bac1088f3c801f0014005874f0662003c08c82ab02aa02dc7898311062e09a4133847b04be13bc1c186e902f2094c2538071205e032413e86a70d5e3eba007c26505ea00a2005c005001e017c00581190096015c53980cb02aa136c30184bb0d9e084c040400b80be003c002808300ae012c11380b30a5207f403a80f30fa21f4c8cc88790a7a143c64a8c4d05f2002a03ac45708ce08fc3ac40658a520ac202fc00f000a015c09081550c061b3c65085290a1e14ec43a88b9258e2d6a02bc529001e0ac2025c119065e099417a8fd28053025c7e9400f800a0464007864b00520cfc025822702aa1c9c30182650d9e0d743c0882b14c6466426d84e10bbe12ec54082131561012e0078029067e14a43258005081a29ec1ae882b233e05ac0678a9d1e1a13e47ca81d70c2e2a62014c00f0c9604640028529067e00a411381550e4e180c132828b095a3d6c50f8a6309ce3e1c0dd85e90f2e0be425d40298c960b04379400f82320014007833f0052089c0a481550e4e180c13286cf0516012c48e878109c62c6c04c821307e201f43cb81d8809707f40074029801e0464197800509b612ec78680290a12143c285883502c20324270809919b500a67868529067e00a42468323083245bc4158457233e05ac067806b1f2a13e466840299e1a14a419f8119065e0eec19284750902111c1ae85f91056467c8c8816b0252033c035851f02463e540aa8027021601cc21d83750455003e08c832f000a020c00784bb00522474903822702aa212c36780b31efa12b43aa8c6f0b3211442b98d2919de0e44696402980ae12b442486f305e2017a007c119065e001400785090a1e19440b0814902aa1c9c13282f11fc604c4637400f867e14a4424853b03fe0b7443f81311fa61ee41328419095a2d62002c005005201d40328075001e)) (q (ReplayFast.packedGroup 6 0x3e01a85850a1a0c8c0078065000a00ec02b806b0dee027c548406b8a5200d42868065001e1614002803b06460dac02b8419106620a429e882b198613b4771849d0c8a078404f83a71522046c90382ab0a321b84034862f0199015e19f85290b0220cc4148056807716145264035801e00ec90386cf00ca00d419f878119dd00ee0028065006a14a4191883500760dac26e806a813f0cfc294818c80d71f7c67c403b98321b546084035801e0c8c03280050a42013c294833f006a11f408d920708e2247415586e1009a033486e8077013e02ac0548153181e00ec1768581105633c4771849d0c8a0e9c03481770bed00ee294879b003211a47af8f9b011205bc13b803b020a13da01ac00f00ca00d41568005067e0c8c1b5806b0cae14c433f87911f5e4184312835d0dea12ac41586c3233e0362035c4dd150e01ac2ae403580ca0ab41b58035048d020629280ac801f003c28680b6801f0194002800f0102032a05eca8d0c822f1a040c00f00ca001404087df19dd02061918c190a1e0efa007c08101d60c8c032800503361494007833f06ba20ac8cf91bd025e12bc089400f8102019408d819b066e0014027851b01d60c8c19f81850f22107c279800f086a157c2d880bd05ee0d740ec88330ca2194a0c2c00500ca066c097c12f02d7006496b412f982e292c26d842082272e6c3208a5a810302040cd40cb90723402040c065010220d406540818336020428683230a52044c1b584d509162a72089c081066e03ac03280050972143408980351539044e286836a81030cfc29480eb0646019400281130a66304c04088188227019419f85290646001426d81131eb640f43208ffe8227136c19b852106d6142c608809305da317420f8cf70a0a3ffa075c0eb03360cfc20c882b233222d40328323077a33c2075c065000a066c14d80eb01ba041e15a8a4a81d72a3c06ec50d259d02b626d881881031374679406580ca03745ad4065820e03740028081037601940838081037602b406e819b01d60c7c08986271905044e2928a7314ce143c26c853a81d7064c0cd408181ba020406e80ad01d6041c335811305660fe464c41138f8629b2075c0dd015a066c0898a6a815b041c06e8005015a06ec075806580ca042e29881bb0ea2481c48e87850726447c202862081d7066c06e8107015a06ec07586a1194103ae0028bfe815b037404080eb0216041c06e80050a52327c159866b10f21ed405680a70c8a1a142e78aea815b2ffc64c832710ee1ecc43c87d310ea206c439919f0a16137436d897b188a0d1413182e301220ba40b59273050204bc068818501fe02b487082aa821703740cd852502161a1a0aec1711975042e0cd8873233e46f4075852523b221e43e9810701ba0acc085811b055602cc19b80ef1756311406783630222097c06481ab0499042e06e8c9f01ba32940028bff10ee1ecc64c8aeb0db61ffa083c0dd16b603742948005020e29ac085815d03320c7c17e83b10a79066606e810b00c9064e2ab8c9882bb29ac33b8529081621cc43a919f233222e40ae91d91fea435c80f80d10b4606240c98199240e1b3c2448ca0833346648cf906321ae1d340cd84b1076220220c9c8b9035e2ffa0c4c5eb0caa1004450415d90ea22e460490331979042e06e810714d614a408587b719320c7c64182fd25b9042e19b800501ba29ac294851f10e621d443c919f2332203440d880723b2042c7fa906321ae407c06781290df619145ff820f1756474c2118aea82170374651410781ba14a4343879b01d603742948faf020e042c15781990336044e15988148217116c29f853d0a16136c0cd81991931041e06e8c9f01d603743cd8faf0bf2116c43c87b5114a2baa075ca6b01bb03ac08981890216041c06e831f033a06ec0ae40dd81d6062419f852901ba06a400291a916922d2c287827881bb03ac08981890216041c19f8529000a1d5c335819b03260c84320835d1056467c06e41939692136c25e410b8312044c075810b0326068418f819d02bb229c0ae41a1800a06840d4c7df16f506865a48b4b0e5e2d320c9c0eb02260624085875703260c7c0ce832124ee20ac0d082b5033613a40d941a1914e2da20cec005114e2d020c9c0eb02260624085833f000a1e6c7d781990336064c1ae882b233206da0c9c3210b8606c45a4418981d628a2089c0eb020e14a40894107800a21fc3dc833f020d044e3db8b74821721fc3dc833f01d60014083c581168503ae00283230a520cfc0ce8113083219044158833233e20a408580dd0a1e1e04367810681bb046c294833f02d6037407584e309b60622075c66b03f9037625e853f088e115c075866b0afa03740cd83c7184503ae668831f1a510376223811b0afa16f40758c6d070a4a04118876301b9042e20c88331052001408585290fbe1edc60e410b8a52067408983230c82106441988291056467c19f816b019e064c8c8812910621ed4416881b101a001408587b71a2d042e26d819b0a620c8c19b82d90f6e138460e8bcb1a2a33247ca845b04f213ac0858c670e3a13347a784790445064e25e85ef1a2a06ec68b4113833a147c00281a90236044c298866b0596481c78a8471123a058488f830903261e3a089c1a9033a14a40cd829b0342066c26d853f088e2a6419b857d100203ac089838506ca) (q (ReplayFast.packedGroup 6 0x606050818100f607442fe85a5233e21cc00785490aae34520c0c181007e34aa0c0c0a100f6036c285810783a203be01f8d18814328ec0e380a100f62a5c2948f75119a20a42ab800f06f62a42050c03f153501ee03d80a101de2ef40e68107033505ae286834d0a521562083c50d005103be01f8bc917d61434075c1fb0a5200fc08986d1176d03160fd803f04122eda050c1cd007e17f40a680d50fd21fbc45c88cd018a1d5c287808709760ed46868c17136e200c80f832901d61c24387864f0eba1d7c36e87e70141031606a814d016e1694401870119fd02de2fe87ed0fa603540a6803f1a1e343406d845b001e1cd4077833503c102be287803f0d42198452a407b839a2a4c01f811300de025c286866100f6291204bc107151d01ee0e68a93007e4b3c330887f14aa1ee4062406f807e29d45388a69060628da01fc097000a0cb403d8751007e0d4c332806f060a077412a81a90c3a3a0c2d087670b7e08cc1b7403f812e001440b803f03f602bc19e8097000a152429284db0796025c0028549007e07ec05b816b029a024c62d416b815e025c0028549007e07ec26d80b700f6079c06a81a125aa0bc43fe87dc816f025c002854902d602dc04b807b0ad600120b5c09700f6079c54c40af812e001440b816b0a1e02bc01f81fb012e00142a484db1192024c52b416b807e07ec04b80050a9201ec2b58198815f00fc0fd8097000a01ec0f381c90ad20ed4535409782d602bc007807b04aa199434680cf012e152413983330246484441a84db0fb9043e1998295239902be0078097007e07ec0b581d3007e1cf461240978ad601ee057800500f61d44087835316fe025c0028549102e006440a80050a9221cc8cf91bd10fe1ee42a58ade812f0cb417a85cd012e09947be8a03032101ee0578005021e1d4473b88170a9201ec2868093188501ee03d92ce815f06040b5803f015e0eec6124181821e06040078337036e18c408781cd0336006401f8a4d0126136c0ea8bf4836f07340cd816b007e06dc967887f0f7200fc2a58ad283031304007416b807e2ffa087c03f03f605ac007854903ae043c40b818109b607020c0c18114a5043e0078549001a0794967850d0a1e3e1c08784bd1a1507960fd800f0a9221cc43f919f0f7204247a5835f05e2287a0ebc00f03ae00fc0fd81e50a1606ec0f5837b185907ae2a481ef149907962a4803f03f6079426d88c9152d079601f80db037629320ebc16b007e003c2a481d70a1a079460b8495005a024c63641e583f6003c19a8549067a07940f581ef8bfa116c2b641eb8a1a3ffc016809314b507962868529149606dc06a845b07e60786059921083af003c2a4816b259e00fc0fd8873233e003c2a4810903a621fc3dc8873233e15248de81090092152c50941d3807e29320b5c1c702d629ac01f81fb0bfa467c43985570376074460041bb902e00120ccc1c914e6136c464416b807e07ec007854909322054439919f021229aa080c50b017b155c23784d5092102b60f981ab23a61c84080403f817a00fc0dd859f001d00fe00780bd0a4217cc01f81cd02d6066a035c4db0a4a0bb41908fff067e0ee201fc00f03a602f40568a6b04e207340cd85210be600fc40a8873233e01ac8ec8bab0c62136c19b819903ab4844059823b03ba0d4c088808d052a092c0d5845d0a89074e00780ad017a14842f98c9f039a066c82981d30db632620e9d2cf10ee1ecc26d87ff15d502b605e81bb14d6074400784c1001a1524051806b194a03fc159853f015a21cc1ce8bac83a30dec00741cf867e143404041cd801a003a05ec00f001a066c35080bc824707741a9866504aa3a0a05ec00f194200340cd82ed09b602f4091850d19de09cc94c879d225d048e0068123033502f61908525024614340e6837b017907362858bd90c820b020e4cc9506f63fb20e3c549001d07062fe88c9233e143c43984bd187506de286850b182106ce23483fe835f055c147849e835309548eb41a18aaa33ba0cec63b2056009a0cccc45059e2ffa01dc03b0de5064e19e8080831b1ddc266411d866a18b43c8839b0239061618992b08303136c256409785ea025a0aec4d50b7104d628a837e825f0ccc1d1411d8f2213ca089c33f026904160fd8b9481d707ac007403d84e200f206cc51b0591032e289820a80471d4c01140b78126298a056c50b0a4a3b541c0408983020bbc8164065a5a22952007c065001e2d6a032c00f000a01940448529015a143406c80b908a214f443a880d1036136c05b819a811301940078005015a036405c84510a7e21d4406881b011202de90386cf01962ffa044c0b7015a0364228853f10ea206c4068873233202e421e8065001e00140cd809325a2328422880b9011212bc6224089866e013c28d8c0915e6060404487cc816f019400780ad01b211f464f84510a7e21e43da887510a602e43068575083a426c3aa85c9057602da06cc00f14d501960078861001e32640568005001e0194829852914d602e429d8875103620345ff86db01971f3457540b781a600ca056c065001e3232044c0890d9e145a035c5251935015e0ae8ca8806b0544155400f80d614a4007850d006a047402b4035801e00d2035c00f00ca2daa02bc53d08a228a201dc133076500d60028b42801f00d42c2800f083220b445c886f1531) (ReplayFast.packedGroup 6 0xd7200cc1c703a2005c007881704e6130405180ff001a171c086811725320064636872f005a2fe200cc40b038e005c1108019031230b469d89f10a5d00760e385c7001e00fc0e4801d00322fbc025817100bd007602b8c0480330d34007801708b64b8402e86fb019e04e400e400d801e00340e3803f00320cfc0388525007e0dcc292803f0da2352c0b88d3c803300fc6568079181100160e3800f00760014286850b0a1e00a42e3801918ba318c621803d21560ad45f9403d838e00a42e380050a1a17c41e14019807600a40028017001e07741a78125007a006412a889d1056152a00cc0050052143c28681c7003206c46854019800a00a4092834d0a1a071c050801900ca153c6074065905620cc099865a807b00ec408800480530014286803f19e100160e38029007a001401f84ed077634b2002c005038e024c00b800f0666154406083570a42140c2ca8065007e31c2032c1dd069e02340bc8044800b00f419f81c70a4a019403d806b00de020409881ff0122135422d84510009020601f8c8118ca16a463f407b80ca00f419f8017001e0ccc01f807b0102046473b82f501cd020661e8c1b031e30fa03dc03f067e071c29283210da20ef46864065807a0cfc0e38525007e01940498c7080df00fc36386cd17f501ae19f8525007e0c84368812118fd019601f80a1184e1b44695404584aa07741a7808d035206b4136817d042d00f601f8ca2807700f402281c700ca00ec0e88f87005100ee01f8797038e149400784db058214ec4398e470075019600b800f03ba0ccc0e3803f14aa2ac453a806f02321f6c18c80031a5d011601e81c7008a0d3403281d11f0e1982032c2c10cc101160358044807b00f419b874f002e00fc00781c703ba1304037803b10e6019426880dd1495019626d8fff1e2100ee00b803f233e466401d8e7700c901be00b803f14aa15e40498a64807b071c01e806b04e20cdc2908017001e0744037808080d709c401f8a7500f6071a01ec03d04e20cdc290801700de003a01ec03f0f3601ac01e81c680d700fc3cd8faf14ea003c0e3863700d5020615a8a7114d2113c1e1407b83a20c840e7809680df18b428181dd00c309548cd4045807e2a9453a850b0642027a01ed06104e243a401f803d0aae21cc8cf9199001e005c0ee812f069e00ee1f48ee4805b149c1a086d0802f005c01d81c7001e005c016837b008a17f43f788cd25a2053401f8d0f0e7a325a022c33306923e1c330803f156229d405787db01261b3c29b8a64805b005c016803b83f600fc00781d10a92044c01d8045056a00fc0898045175211441e1404583f600fc5e48bb70a1a0c84040403b948a0ad451b402d807600b42fe87ef119a003c2c18548805b00ec2fe919f1056053400b802d007e003c0e890ab1836082464b403b802e00b401d803f001e07442a490ab008a143404b8a68808b003c2a483490cc100ee00b802d007e003c0e8854921562a3c53a8a550a1a0c840c94017802e00b401d806f00c219dc0078549008a2f2a037c017007617f48cf8873001e15242ab8d170e7a3262030c03f00c207ec5f68bdb02e2071a030c5fd233e21cc415803f001e15242ab8cad1e96345a022c1fb031213540b8816b176900ee00780170076152440b8a99149a05c4548403b839a12ec037803b03f628f40b88a428077073425d834d058201145368aa3064a00ea022c00f0666073425d85c7069a1d3416085290aae11bc26a88751f6e45f40ff92cd1cae0e8445c80a50bd60184096870f0e12011408c8087095a2a3447c807b14c5021e5348a5711ba01ee095864c808b0b0402284ad0de60c84529406f839a12ec160803f154a2914558800f02e2155c26a83490666295443a81ff023222e40988a650c9a123c53a4017802e00b431581bb10aa1b3c007803f0a92028c07f8101007a03bc0a281fb056a2eb201eca4f154a0ad45364017839a066c290802d007e003c28181130d9e005c01e8145207a198201ec03f02263ffc3304017839a14a401f87351a6a14ec43f87b9002e232406240178a5200fc39a81cd1a6a14ec43f87b90336044c0ff812d22fa2a945478a7511fa29140ae80bd0412035c1bc80170fb2040a016c07b01ee00f41a4802d00de17f40a6919f0fde21cc4668557116a0016002803f1a1a1a2469e406f805a01ec07b803d000a01bc04386891541021e01f8aaf069216da037c03d007e2abc07b8349018e2a2a016c07b01ee00b42d280db010e142c08380b6805b03dc01e80050a5203ac03785c706063dd446688290d1200140168f87259d00b6016863914b501be075803d000a14a401f813515621a2401f8a8f155a0c940374135800a00fc016863914ca2a3c1e0813108c103ae01e80f70a5203ac1818f75119a20a42ab8a87026a2a8c3978a6c81d703dc01e803f154a155c43f87b901d604d45588f4b14e904d6002803f0a3903ae01f803d09aa14a454780eb156204d403740eb807e00f428580f7069213540ff813114ca028613282f5000a0cb401f81190a4222447be899b094901ee03d80a1030203ac0c881c7081606240e88bd683130d343a685290a1613542378fc522fa395c7db870f01a206220c8c07b03a203ac05081810322142c5e54191869a07ec29486d1175503ae0c0803f00f602845f580eb03a22f6a075c50b01d5)))) (q (q (ReplayFast.packedGroup 6 0x92a00fc00505f6007a010c003033614c403f8521023611c439d9245110e0bdc0d7401f800a0ccc11d86c50a4200a43b186cf0a6215ac3a781dd00c61bd4010859503d2087438e829506be3d3c417802b0f661d2468984df19990046362819c8013000c0cd801d0012015401e929906f6222c002800f002204145f2801f04110046002800f067e190c563800500aa004406a803b25063d4201ec01d001200f4008804480bb00142254057800a470c79f8c391a92139445f4045800a2ec46018cb7192232e419486d90a2a3b5c349403d801200b600e800303360384007833f000a015401d9283005a03541af8f3f105a139445c8c2110d6349201dc0051eae029c39d8699158e190c3b6810517ca00f45ea402d800a04145e18ba117ca145425b4009803a000c0cd80090146414407f802d0022003a016c0050d9e15ac30f9283001e00141af882d103630843398c6a8053001401d4009800a0074004928300520114340884500ad00a60048003033601fc00e83330ad6003c0029283005203c401a4029800a11a494180290556484407f867b005900a600280b302b22f3c2d7802880af00140828be704322e82022c00517621a3c625402d86be20b440d802d000a15fc62f402d84ba104a014c0d50c5203b2004c01d001e0024008c6810032467c4158010803300148ec8bce802300142a5820915ad0026001819b00fe1cec2b580a70e3a018c058866e800700140088009000a00440168029000629bc022833f04ca0bd47438a1d0c1e2a7a001c005005a0044197801903ba000c02e802880ab00142954045800a01bc537402d8022046413887570e9e0aac035802d06960014008875700ca1d3c0168a2d06460152016c01100ca09c400c8e7700be015a008c011000a308200fc005105a22e45f14011800a003c0168019008a0044941801f04e60cfc03880750db201ee19483db06b101d60028c6a803f00b436c8005005a003c008928300f6007c0028329067e020403a835907b6317a040c00516ae1c1c0ed401f800a00449418045001e00b4194801909520cfc040801f1ede0d6a040c333065217d413081230ece21640bf85f904fe20747e6407b800a2a2453086d900f314543fd4011805a1b6400c80450022003c01682ed04e601c400283290a5a0cfc20c82c309ee20bc3d98175162e344c2e9831f199901c60028b78802300b436c801d001e00b4008807105da01d40028cea80eb184c05c854310dd01c6002832916e20bb428a80fa80230014022800f005a0ca4008833f05da3dac28a82b51a110116022802c809300143ab879d006e0bb436c8aa7067e3f54516929906f63ea2022c0050eae1e7401fc0371529004600c8665066607742fa8255008a048c1358e59021e0044455876680770a4401b402d805a0ad400740338a4241847d790e9022a00fa016c005003a01246938071000a3494007800500320cdc290841f1a46001419f852d06420cdc8d3835d019e034c415882d106220bc5bc919f101a214c3e987b50f6605a4094803b1a26484408880b3005a00cc675403b800a00ea024c005003a006419981dd00923524030c2d10f4e18b40304049809201c60078005064214b40908c6a809300146928005003217d4135833306a60774046811d0982003c02492110c6202cc14a824b0356094c17680cf016a4902024c11d000a0c841769171105e1ecc6918d1300771b6c26b87ff162d00ce0648801015900a60028590803300140148019020a002451f401980520064002834900d600cc0328aab116a233c3dc854b143900ce0028a51028a30e200cc02900320124002803b0066017602e800900df0014192805594c214b41738054807701ac01d805700cb00140044057800a04645548a61153e0aac17387070c46156a01dc00514a22fdc9418707030600ea024c00500920064014805700660cbc08c82f51efa05fc02e8009000a0cbc5168a9f00f2484202ec0050b8100ce00280331805015e024875706a200a4035803311320bd4093807080670014192803314a1012600c802900ea01ac02b88170091015e002833d066630dc615856b06f648440598056803300a402e8065000a294400c8bf680bb0174014807500de01aa03ac02900d601d4002811905ea0cbc7be817f0b2200241558a2d00f302cc0b34075800a2d1c528832300650176014805d00be00143ab847d06a201c40378c0280e30ccc08c826505ea19343e582d317ba280410f406f867a032a035c00514de0024601405d8052017402fc05f00cb001400483c914c1017e00283c917ed01760028029001e017440b8c2080bb0014024805d0ad630da02ec00508de01245288c35186e305426b80d50a5a1904084851105fe1fa43f683a110121f4c20787f280930014024859080af00145288c35182a0354229852d07e5012e7bc8a9e807f3ef40bb403d85da0b0a01dc33d11020422019c52d0c8100a60148005179d00b60c3860d08a60aec112841d006603ca014c00f064214b4320801d800a2a5200cc0d507cd005e002803714dd003e0028c9c801b46648cf851f1fea418c80f90d7019e04a432286fb1f2a07b408f813f00e9000e08c82f51efa000c2bc4005802e003c0e3803b000a4a640e88817014609cc26080ff022e0434006834d003a0064285850f01c630bc22d832100ca) (q (ReplayFast.packedGroup 6 0x7a409d8009009e0cdc3a780550d4e0084122921280ab002402780030336015403c82d480673ebc30c83a520c21634004804f066e1484001819b02ae046c3f890e900a6133c92384650bc20082011c027007a008c014c4ef219d008e0138faf007a18641d283370006066c01186a71f3e0ffc0b2867a8047000c0cd8027007a008c0a182ab008a04f4004804f0a421d3c01984710a3218ec0558507098a00a2019c0030336009c01e802302860aac1d2867b07f6130c01940458a621bdc0194023804e3ebc01e8619074a41842c68009009e0cdc29080030336055c08b811b0c9243a437a83ff07f6014c36286a7012a0ea40ce81a7008a078c011834f005101160da82d7005100f60138005006e00240278a51145a022450e402780be009c0128003033600f43c8869d10aa01140a48047009224742f387e1099d012687486f50d8201fa023c5d707d60fc4267891d24021c5c37a4045804e00f434e8855004a0cdc001819b008a011c02887f12422055c026841b072d0116013803d0d3a215435586910d52000c0cd85d7008a011c1f18049027604f40a180130c0e0aaa024c157099e046c00380de808f002401e80270d521aac34e88550d9e19dc0278048808b3a2c86080e1003a03a479a403d8012097c001819b0f3614c401385e3007a0f8c0128675075e411c20d867a807b000c0cd879b0a62009c012803d06a61bfa01ec0030336009c0128041123a00f485e404182920eba01ec025007a050c1d7403d800a377c86181571f1204a409e848718e630ac65380f917a9009e02f8005004e00f40a782ab02920104004804f066e1d3c001819b008a1e440238051240e1b9c03b8297092e1964291806b0d32017400c8259013a01a40398343099e18f437d8821010602360028b5f017e300a00cc00f06be20ac8cf8019003901ae86190c500ba0f648604047808a1e44013803d029e0aac0a480410012000c0cd891d00d61a6435786a507063b14874809d249a095c85680730a8a0dd4501804680ff3ff4267401f801e007c00e4045804e00f4020800303361e6c02280510cd601da022c03d029e0024027804480df46ec06680a904e901ae86190c5217a0f4c0374027800a00f40a782ab0292010419b85210012000c0cd809900be01ac3c8807f07ca133c37d8027018619ec4438523001e0cfc041c35f105646643b98d26804f03340138385073e01b203fc03d0292053c03587910cee017c1db82ab0166020c004804f0006066c48e80710d321abc12b86a507064254367807f011a113490090851f4a003c1af882d106202043e980f3010e191c0e180912036444c0df907e81230014243841119e90236002814f0556026485486cf0006066c48e805f076e02cc04183370a421d3c00482a7027e0d3c27c80a9063a094c0469261041a09840cf856f001e0cfc1af8075105a20c4406881b0fa6201c04080ed010e02446108b790602445a048c00506be20b440d882b233e1a0406981691842056c1404087800a2c5a040c005103620345288a2d02be287203fc0052042444489481df223901c600183b700df001486190c5217a3e2441b848723c101ae02f82ab0012013c19b85210006066c3cd8531008a0f94265888708ee01b2022c0050012097c001819b123a430c80490c5217a3e2413d85cf090e2c8201ec0050012013c19b85210006066c01e811b08e2484448e8157009a04f420d863b250601dc05581531f461e6c26184c507fa1abc014d0091d16431486681cb005100f602f8009009e0cdc29080030336011433d805108360edc1c3815702b200f4315846319aa3e7c2208007040100f63cd803d04b601aa01ec20509fe11dc01e406ba186431439c8070808b01ac03780450d5e01fc02e404580d601bc004804f066e148402a80450a2e01fe1e68313224e0f5c8884045800a0024035804f00aa02ec0378003033643a43b1804500f2055c0ac807f062606140fa8abc80ff1a5c15285b280f304ec90c4045800a01147d98159088a3a3455e406f8012013c12f8005005601548938e9d07aa444a035c009066e1484001819b076e0ffc1fd83a9074e01ac3c885170d2e1abc367806f00f204f40a18f8d05563ed412640798012013c0ab815900e101d600287f680e3403c8048e8b218a062c770406f800a0d540078445003e2872035c00303361e6c23485310836055c08b8159021a009c20291e30ec605ea031c05f00c1011602f8257008a3a2c95a805480c3095c865405f800a3b2a02ec005199901560028c8716ca30347768afc80972b1c8654049800a403c80490c1217a3a2c1e881de808b001486290131f1e0bec13b8c02807b14c40c6403b89be2c82014c00516561c0c5704021800a10540b68afc803f1a041af882b233e006200dc00514a2012c55440098006066c004801f00361e5c010805504e6095401483330c863414908891d00ee030488f85931e9e4a1c0ce4029a40e0172010c005003e00245288a6f15520084139834715110086002801f15522944537833f00920b1c544401b803e00241998003033608ec29881b900360154010401b84aa199433c801b0d1900860028aa914a21b64001819b03722984537804900f22a2200fc00500120774199801d00c2007400780090982000c0cd807f0a620084031801f10aa18cc25587650f92) (ReplayFast.packedGroup 6 0x1ea006c00d0f2e1e7400080030336004434880a705ed0046002800d0006066c000815102961e5c2988027158e190c0aa800905ee000c0cd82a70372068c12b90fd1f223f7483c81c5206d003686d800102960024001819b066e013c01a80150022481c238891d0dce01340108077086e148c0068019a566124c267400d80020bdc0028003033600040aa82dd0012009403a833f06b620ac00c800d1a4d00960028a6f190e2bbc046808b0ba639ea010c001006a000c0cd8011123a013490386e10dce00543cd833721b60b74004831f003e033486e817901520afc17b4011802a1e6c000803505ba0024008869d10aa1b3c00280b3001e01d419f835b105a203440d808718421f345bc4011800a00543cd8001006a0cdc290815505ba004442a83830a2e3e0c01883ff190e303453e8cd719c622c436d91c301d23a4a008c015000200d4059800902aa0b74367801100a21e6c00b8075067e0d6c4168831101a206c3e98021010200c422386af0bf603cc1ef83d721a100860028b65181a057c57e4017800a29bc6538c87109a2bba008c00721d200543cd8001006a0cdc29090db02aa000c0cd80112402446406f80a907f60ffc44d8463081100460008035066e1484001819b1e9e005c33d806d009a030c008401780020edc0aa83ff05ee002400082dd002a00d43cd86af088e000c0a587630d9e02cc027815502a20a9c0078075067e0d6c41688310fa600840408017010e03cc01290d30af643ea010c33f00ea0d6c41887d3105a111c0408017010e03cc0428021004b072c39990168043434c7ec815b1f1d005e8788e8f0072072c0434015800200d419b90db02960024001819b0a62005448e866b0e764914026877b00dd00563c880010296000c0cd8017002a00941e2842f043500560028017000200d400a88551f061e44001819b0a620024027815502960bdc01580a70e3a008433484cf210a00a2018c3cd062600c430483d1229d00c61ee90b4805348640bd90ac802f000401a801510aa3e0c3c881550296000c0cd801700474b141ff4021800a097c0d188b30bf62bf200ad0e90f2200040a8814b02aa436c01a8015078a01443b186cf0006066c004852105ba008437d87770046226c02e8029084a11b2014c313005201d419f835b115e20ba014c00514de32d422c90ea8047001405d8ccc8043133c842846b24323e9485640158006066c00a8017804a0eba00ac00721d2000c0cd85310a42005406f83fb07fe226c2128468802b0cdc2908003033642147a78fbd01fa01b406481b28003017c00b800102920084001819b0046481c48e8593223e1bc4267855f0941004e009801480470014014401780be00843cb879d0002000c0cd80170046146c2388043021601da011c00500421e743218ac70046001400080210c862b1c89580170006066c3cb800922660a3438c871d089a1ebc8459029037e00ec57e40178006066c01087970a6200040a781490012026404d8195002e009e06c9244802f00143cb85310ee21e7433b8643158e40a40308fe5011a08840dc86650cf246a403e91390df645c4845882f0b4e019c3d984bf114620140d281bf0e85000602f80050042000c0cd8001002e000401080030336009c01891b90b0e157c2f04031800a000c0cd8009004200040058027075a00c4816808d2352005c321811b02ae1a040a04031800a0024001819b04de004c9038ac700c5005629887510c86146c08d8471123a125c2c98015052d009e002912f004e00a63218634804f44d408d80d90e6644fa00bd2070c69004e29887510c86146c08d8471123a03641c5831f092e00540d3816302c1002e0028017006e29445168aa715520cfc36c8fc28003001401080030336436c3ce87970016000434886ab0026481c02540138a62190c215811b123a125c3c78309052d0006002800b0006066c01087970a621e7433b80090002055c09e80130c86146c238891d021615041b8887d0b2601dc33c8a0b0de2013412b8abd0aca3a32009c00502ae04f49038ac722563a7c8998f9907be321c6068cd719c2315424187fa800300140ac811b0c862b1c775912b1d3e44cc1ef8000801700843cb879d0012000c0cd83b7004e04ec09e80290b8a1a7435486910d56175c009800b08e641bc74590c12192038401881bd040e3cd2014c00500060024010879d0f2e009c0a1819b0a6200a49038ac722563a7c89980631f32088433c8d39028e422a014c0050006066c09b8143027a04ec01087970a621e7486d80090c86126c0f48471123a03641c68497033a21f4823867901c202ac50583e104ae1c1450e4027800a0edc33b815702b2046c3218ac71dd63a7c000913300471aac86540018002072c23f902880030004916888f051a1ddc89c859d00b2488c81490af2229008602f802720c23ebc2c68003033600840a4814f0556008c02485471239008e010814f0556052401390611f5e1634004804f066e000c0cd809900460114023802904ae00f40bb834300fa00ca01ec74f0d8a0914019c1d9010d00a6001819b0012013c01390611f5e163401080230292053c1558045008e0cdc290807107ca0fbc26784850d71008e00280370082097c5288a2d154e476c50e4021804e00f40118033028600a4830800303363ebc1558547123a43a40198137027a))) (q (ReplayFast.packedGroup 4 0x3c8548075067e03941ad808110590056308801080273d5c17b4011800a0034000815505ba005400880130c862b1c8c38ec323020f7c00b8c0d19ae338419f82c28027004400a8009001a00040aa814b0006066c28d8471123a0aa485784cf248e05b40434011800a00540088013001a000c0cd9207158e460400081551d86461c0a88fa105ba007c1108d3921760bdc1628733231d004e00a80110012003400082dd0016052c0a880030336190c1f6891d0716036418f838d250e1bc42678f4f003e06742b283e103c61aec3588239047a0bdc185831c80230014004800d00020b7400a800b02aa000c0cd8f570026481c5638021230e3b0c8c083df00210086001819b001a0054004800105ba002c009920702aa0084002826f01c22b1c7618f6722f203a400e4021801a002400082dd002a002c231800303360004004800d05ba002c137802c802b0014006800102aa0024001819b009e00d48308faf004224743708547002a3e7c0bb803e802b3cc400a4021800a00348308faf000200d419b852102aa052c0048003033643a40038f8300a6133c0109219215a0e942198037082a29f2010c521001a41848748337000e014c0008faf006a3e0c0aa802307fe1a9c87c910b0e66440200ac403010d00460028c8716ca30346708c55067e) (q (ReplayFast.packedGroup 3 0x22e400d82f723520cfc73182dd06b620ac0b9805b01ea00bc15391750fc61e940688056802f000c0cd8009000205440a58155001a004400382dd0016004c00a86430b0e006448e4015800a0b741db85d9032e0bdc1538015240e2b1c7d08ff31d8641b401780f500b645d40b7808d0fc647f419f87a50f82015c068808e802b190c215891d07c6133a009c00d0002000c009819a801f001427e8ca6800f00440068001029600d40078faf20c20cdc29080090006066c2a3891d21d2001c1e28053074a133c8569218801f000c0cd80090002052c0aa800d002200d483086cf01663ebc16e8389002a0e94277869f215a) (ReplayFast.packedGroup 1 0x80650039000600280090006066c00082dd02a2052c0aa800d0022001c0058013002a005c9038ac71f423fcc7619181001e46a419f835b105a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37654 : (runProg 6 (evenMask 217) (s37654,get4 s37654 0) p37654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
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
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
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
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7495,(R u1 Z3 1)⟩,⟨Z1122,(R Z4694 u112 112),Z1122,Z1122⟩,⟨(R Z1894 u39 39),(R Z5601 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2743,Z6516,Z2743,Z2743⟩⟩,⟨⟨Z139,Z3765,Z7579,Z139⟩,⟨Z1330,(R Z4866 u72 72),Z1330,Z1330⟩,⟨Z2145,Z5707,Z2145,Z2145⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6806 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z469,(R Z4047 u72 72),(R (R Z7677 u24 24) u64 64),Z469⟩,⟨(R u29 Z1474 29),(R Z5380 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z5805,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3005 60),Z7057,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z894,(R (R (R Z4524 u39 39) u96 96) u103 103),(R (R Z7831 u64 64) u108 108),Z894⟩,⟨Z1736,Z5490,Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z6088,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3254,Z7213,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7515 u108 108),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z4798 u72 72) u84 84),Z1148,Z1148⟩,⟨Z1950,(R (R (R Z5627 u39 39) u103 103) u112 112),Z1950,Z1950⟩,⟨Z2769,(R Z6576 u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),Z3824,(R Z7605 u108 108),(R u1 Z195 1)⟩,⟨Z1357,(R Z4885 u72 72),Z1357,Z1357⟩,⟨(R Z2185 u108 108),(R (R (R Z5730 u39 39) u96 96) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2879,(R Z6838 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u76 Z501 76),(R Z4306 u84 84),Z7709,(R u76 Z501 76)⟩,⟨(R u29 Z1501 29),(R (R Z5398 u84 84) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z5827 u39 39) u103 103),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3046 u124 124),Z7092,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z941,Z4587,Z941,Z941⟩,⟨(R Z1788 u39 39),(R Z5527 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6188 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3318,(R Z7291 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,Z7537,(R u65 Z62 65)⟩,⟨Z1186,(R Z4822 u72 72),Z1186,Z1186⟩,⟨Z1974,(R Z5653 u96 96),Z1974,Z1974⟩,⟨Z2785,(R Z6640 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z281 78),Z3878,(R Z7635 u24 24),(R u78 Z281 78)⟩,⟨Z1393,(R (R Z5329 u84 84) u96 96),Z1393,Z1393⟩,⟨Z2232,Z5754,Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z6876,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4378 u96 96),Z7733,(R Z564 u79 79)⟩,⟨(R u29 Z1557 29),Z5433,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5855 u112 112),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7113 u24 24),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z997,Z4616,Z997,Z997⟩,⟨Z1823,Z5553,Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z6284,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3355,Z7324,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,Z7553,(R u1 Z99 1)⟩,⟨Z1254,(R (R Z4844 u72 72) u112 112),Z1254,Z1254⟩,⟨(R Z2055 u39 39),Z5676,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2818,Z6704,Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4007 u72 72) u96 96),(R (R Z7659 u24 24) u64 64),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1415,(R (R Z5358 u84 84) u112 112),Z1415,Z1415⟩,⟨(R u60 Z2259 60),(R Z5781 u112 112),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2978,(R Z6971 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4450 u112 112),Z7789,(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5462 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z6008,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3183,(R (R Z7157 u64 64) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4644 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z5576,Z1845,Z1845⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6452 u24 24),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3422,(R (R Z7342 u24 24) u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R Z7501 u24 24),(R u1 Z9 1)⟩,⟨Z1133,(R Z4703 u112 112),Z1133,Z1133⟩,⟨(R Z1920 u103 103),(R Z5607 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,(R Z6532 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z153,Z3774,Z7583,Z153⟩,⟨Z1341,(R (R Z4871 u72 72) u112 112),Z1341,Z1341⟩,⟨Z2152,(R Z5715 u96 96),Z2152,Z2152⟩,⟨Z2867,(R Z6817 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4270 u84 84) u96 96),(R (R Z7686 u24 24) u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),(R Z5384 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R Z5810 u112 112),Z2329,Z2329⟩,⟨Z3011,(R Z7061 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z904,(R Z4538 u96 96),Z7844,Z904⟩,⟨Z1751,Z5498,Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z6120,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3259,(R Z7227 u24 24),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7519,(R u65 Z34 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z4805 u39 39) u72 72) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1957,Z5632,Z1957,Z1957⟩,⟨Z2773,Z6592,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R Z7611 u64 64),(R u65 Z226 65)⟩,⟨Z1368,(R (R Z4896 u72 72) u112 112),Z1368,Z1368⟩,⟨Z2189,(R Z5734 u96 96),Z2189,Z2189⟩,⟨Z2883,Z6842,Z2883,Z2883⟩⟩,⟨⟨Z512,Z4318,(R Z7713 u108 108),Z512⟩,⟨(R u29 Z1507 29),(R (R Z5410 u84 84) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z5833 u39 39) u103 103),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3050 u124 124),Z7096,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z962,Z4593,Z962,Z962⟩,⟨Z1800,(R Z5533 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6204,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3323,Z7310,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7541,(R u65 Z66 65)⟩,⟨Z1195,(R (R Z4827 u72 72) u96 96),Z1195,Z1195⟩,⟨Z2041,(R Z5657 u96 96),Z2041,Z2041⟩,⟨Z2791,Z6656,Z2791,Z2791⟩⟩,⟨⟨(R u78 Z291 78),Z3882,(R Z7639 u24 24),(R u78 Z291 78)⟩,⟨Z1401,(R Z5336 u84 84),Z1401,Z1401⟩,⟨(R Z2236 u108 108),(R (R Z5761 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2934 113),(R Z6900 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4402 u112 112),(R Z7741 u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5439,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2494 49),(R Z5868 u112 112),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7117 u24 24) u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z1004,(R (R Z4624 u39 39) u103 103),Z1004,Z1004⟩,⟨Z1827,Z5558,Z1827,Z1827⟩,⟨(R u60 Z2639 60),(R Z6404 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3375,Z7329,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,Z7559,(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R (R Z4850 u72 72) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z5681 u39 39) u103 103),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2831,(R Z6719 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z360,(R Z4016 u72 72),(R Z7663 u24 24),Z360⟩,⟨(R u60 Z1422 60),(R (R Z5364 u84 84) u96 96),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2299 45),(R (R Z5790 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R Z6985 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4476,(R Z7800 u108 108),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5472,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3206,(R Z7172 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z1091,Z4651,Z1091,Z1091⟩,⟨Z1851,Z5582,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z6468 u24 24) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3462,(R Z7369 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,(R (R Z7505 u24 24) u108 108),(R u65 Z20 65)⟩,⟨Z1138,Z4730,Z1138,Z1138⟩,⟨Z1936,Z5618,Z1936,Z1936⟩,⟨Z2752,(R Z6544 u108 108),Z2752,Z2752⟩⟩,⟨⟨Z164,Z3800,Z7588,Z164⟩,⟨Z1347,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1347,Z1347⟩,⟨Z2159,(R (R Z5720 u96 96) u112 112),Z2159,Z2159⟩,⟨Z2871,(R Z6823 u24 24),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z489 76),(R Z4280 u84 84),(R Z7690 u108 108),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),(R Z5389 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),(R (R Z5817 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3018,(R Z7083 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z926,Z4556,Z926,Z926⟩,⟨Z1755,Z5504,Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6136,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3292,(R Z7235 u24 24),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,Z7523,(R u1 Z38 1)⟩,⟨Z1177,(R Z4811 u72 72),Z1177,Z1177⟩,⟨Z1963,Z5637,Z1963,Z1963⟩,⟨Z2777,Z6608,Z2777,Z2777⟩⟩,⟨⟨(R Z244 u77 77),Z3861,(R (R Z7617 u64 64) u108 108),(R Z244 u77 77)⟩,⟨Z1376,(R Z4903 u72 72),Z1376,Z1376⟩,⟨Z2205,(R Z5741 u96 96),Z2205,Z2205⟩,⟨Z2887,Z6850,Z2887,Z2887⟩⟩,⟨⟨(R u15 Z531 15),Z4342,Z7718,(R u15 Z531 15)⟩,⟨(R u93 Z1533 93),(R Z5420 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z5839,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u60 Z3056 60),Z7101,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4602 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1814 u103 103),(R (R Z5537 u96 96) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z6224,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3328,Z7314,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R Z7545 u64 64),(R u65 Z70 65)⟩,⟨Z1199,(R (R Z4833 u72 72) u112 112),Z1199,Z1199⟩,⟨Z2045,(R (R Z5664 u39 39) u103 103),Z2045,Z2045⟩,⟨(R Z2808 u39 39),(R Z6672 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z3943 u39 39) u103 103),(R (R Z7645 u24 24) u108 108),(R u15 Z302 15)⟩,⟨Z1407,(R Z5342 u84 84),Z1407,Z1407⟩,⟨(R Z2240 u108 108),(R (R Z5766 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z2947 60),Z6948,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4422,(R (R Z7753 u64 64) u108 108),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1592 93),Z5445,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z5964,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7125,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z4631 u39 39) u103 103) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1831,(R (R Z5562 u39 39) u103 103),Z1831,Z1831⟩,⟨Z2647,Z6420,Z2647,Z2647⟩,⟨Z3392,(R Z7333 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R Z7569 u24 24),(R u65 Z117 65)⟩,⟨Z1307,(R (R Z4855 u72 72) u96 96),Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2837 u103 103),Z6793,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4027 u72 72),(R (R Z7667 u24 24) u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 Z1431 60),(R (R Z5371 u84 84) u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5795 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2994 u124 124),(R Z7015 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4491,Z7806,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5476 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6056 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R Z7203 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z1105,Z4657,Z1105,Z1105⟩,⟨Z1860,Z5588,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R Z6484 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3488,Z7390,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R (R Z7511 u24 24) u64 64),(R u65 Z24 65)⟩,⟨Z1144,(R (R Z4790 u72 72) u84 84),Z1144,Z1144⟩,⟨Z1943,Z5623,Z1943,Z1943⟩,⟨Z2762,Z6560,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z176 76),Z3818,(R Z7598 u108 108),(R u76 Z176 76)⟩,⟨Z1353,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1353,Z1353⟩,⟨Z2180,(R (R (R Z5725 u39 39) u96 96) u103 103),Z2180,Z2180⟩,⟨Z2875,Z6830,Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4292 u84 84),Z7697,(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 Z1495 93),(R (R (R Z5393 u39 39) u84 84) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3042,Z7087,Z3042,Z3042⟩⟩,⟨⟨(R Z932 u84 84),Z4567,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1762,(R Z5521 u96 96),Z1762,Z1762⟩,⟨Z2574,Z6156,Z2574,Z2574⟩,⟨(R (R Z3314 u96 96) u112 112),Z7245,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7532 u108 108),(R u1 Z42 1)⟩,⟨Z1181,(R Z4817 u72 72),Z1181,Z1181⟩,⟨Z1969,(R Z5646 u112 112),Z1969,Z1969⟩,⟨Z2781,Z6624,Z2781,Z2781⟩⟩,⟨⟨Z263,Z3874,Z7625,Z263⟩,⟨Z1383,(R Z5317 u84 84),Z1383,Z1383⟩,⟨Z2212,(R (R Z5746 u96 96) u112 112),Z2212,Z2212⟩,⟨Z2891,(R Z6862 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u76 Z546 76),Z4362,Z7727,(R u76 Z546 76)⟩,⟨Z1553,(R Z5426 u112 112),Z1553,Z1553⟩,⟨(R Z2457 u16 16),(R Z5845 u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u60 Z3066 60),(R Z7109 u24 24),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z988,Z4606,Z988,Z988⟩,⟨Z1819,(R (R Z5543 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R Z6248 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3339,(R Z7320 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R Z7549 u108 108),(R u1 Z89 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4839 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2049,Z5671,Z2049,Z2049⟩,⟨(R Z2812 u39 39),Z6684,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3999 u72 72),(R (R Z7653 u24 24) u108 108),(R Z323 u39 39)⟩,⟨Z1411,(R (R Z5352 u84 84) u96 96),Z1411,Z1411⟩,⟨Z2247,Z5770,Z2247,Z2247⟩,⟨(R u60 Z2959 60),Z6953,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4439 u39 39) u103 103),Z7770,(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5452,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z5992,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3179 u64 64),Z7139,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4635 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1835,Z5570,Z1835,Z1835⟩,⟨Z2666,Z6436,Z2666,Z2666⟩,⟨Z3412,(R Z7337 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R Z7575 u24 24),(R u65 Z127 65)⟩,⟨Z1323,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R Z5698 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R Z6799 u108 108),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R Z4041 u72 72),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R Z5375 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z5800,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2998 u124 124),(R Z7041 u24 24),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4519 u96 96),(R Z7816 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,(R (R (R Z5483 u39 39) u103 103) u112 112),Z1730,Z1730⟩,⟨(R u49 Z2527 49),Z6072,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3243,Z7207,Z3243,Z3243⟩⟩,⟨⟨(R Z1117 u24 24),Z4679,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1867,Z5596,Z1867,Z1867⟩,⟨Z2734,Z6500,Z2734,Z2734⟩,⟨Z3496,Z7491,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7496,(R u1 Z4 1)⟩,⟨Z1124,(R Z4696 u112 112),Z1124,Z1124⟩,⟨(R u109 Z1905 109),(R (R Z5603 u96 96) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2745,Z6520,Z2745,Z2745⟩⟩,⟨⟨Z141,Z3767,Z7580,Z141⟩,⟨Z1333,(R Z4867 u72 72),Z1333,Z1333⟩,⟨Z2149,(R (R (R Z5709 u39 39) u96 96) u103 103),Z2149,Z2149⟩,⟨(R (R Z2864 u24 24) u64 64),Z6807,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4254 u84 84),(R Z7680 u24 24),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1476 29),(R Z5381 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),Z5806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3006 60),Z7058,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z898,(R Z4526 u96 96),(R (R Z7832 u64 64) u108 108),Z898⟩,⟨Z1737,Z5492,Z1737,Z1737⟩,⟨(R u49 Z2532 49),Z6092,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3255,(R Z7214 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,Z7516,(R u65 Z29 65)⟩,⟨Z1160,(R Z4801 u72 72),Z1160,Z1160⟩,⟨Z1953,(R (R Z5628 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2770,Z6580,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),Z3825,Z7606,(R u1 Z200 1)⟩,⟨Z1358,(R Z4887 u72 72),Z1358,Z1358⟩,⟨(R Z2186 u108 108),(R (R (R Z5731 u39 39) u96 96) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2880,Z6839,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z502 78),(R Z4308 u84 84),Z7710,(R u78 Z502 78)⟩,⟨(R u29 Z1502 29),(R Z5399 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R (R (R Z5828 u39 39) u103 103) u112 112),Z2382,Z2382⟩,⟨(R Z3047 u124 124),Z7093,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z957,(R (R Z4590 u39 39) u103 103),Z957,Z957⟩,⟨Z1789,Z5528,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6192,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3319,Z7307,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7538 u64 64),(R u65 Z63 65)⟩,⟨Z1187,(R Z4824 u72 72),Z1187,Z1187⟩,⟨Z1975,(R Z5654 u96 96),Z1975,Z1975⟩,⟨Z2786,(R Z6644 u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u78 Z282 78),Z3879,(R (R Z7636 u24 24) u108 108),(R u78 Z282 78)⟩,⟨Z1394,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1394,Z1394⟩,⟨Z2233,Z5755,Z2233,Z2233⟩,⟨(R u113 Z2927 113),(R Z6882 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4386,(R Z7734 u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z5859,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7114 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z998,Z4618,Z998,Z998⟩,⟨Z1824,(R Z5554 u112 112),Z1824,Z1824⟩,⟨Z2626,Z6368,Z2626,Z2626⟩,⟨Z3357,(R Z7325 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,Z7554,(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R Z4847 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,Z5678,Z2068,Z2068⟩,⟨Z2820,(R Z6707 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4012 u72 72),(R (R Z7660 u24 24) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u60 Z1417 60),(R Z5361 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2264 u12 12),(R Z5782 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2979,(R Z6974 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z743 15),Z4462,(R Z7797 u108 108),(R u15 Z743 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5465 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6012,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3195,(R Z7162 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4646 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R Z5577 u112 112),Z1847,Z1847⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6456 u24 24),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3424,(R Z7346 u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3525,(R Z7502 u24 24),(R u1 Z11 1)⟩,⟨Z1134,(R Z4704 u112 112),Z1134,Z1134⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨Z2749,Z6536,Z2749,Z2749⟩⟩,⟨⟨Z160,Z3793,Z7585,Z160⟩,⟨Z1342,(R Z4872 u72 72),Z1342,Z1342⟩,⟨Z2156,(R Z5716 u96 96),Z2156,Z2156⟩,⟨Z2868,(R Z6818 u24 24),Z2868,Z2868⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4276 u84 84),(R (R Z7687 u24 24) u64 64),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1485 93),(R (R Z5385 u84 84) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z5812,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3012,Z7062,Z3012,Z3012⟩⟩,⟨⟨Z906,(R Z4546 u96 96),Z7846,Z906⟩,⟨Z1752,(R Z5499 u112 112),Z1752,Z1752⟩,⟨(R u113 Z2552 113),(R Z6123 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3260,(R Z7229 u24 24),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7520,Z35⟩,⟨(R Z1172 u24 24),(R Z4806 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1960,(R Z5633 u112 112),Z1960,Z1960⟩,⟨Z2774,Z6596,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R Z7612 u108 108),(R u65 Z227 65)⟩,⟨Z1369,(R (R Z4897 u72 72) u112 112),Z1369,Z1369⟩,⟨Z2197,(R Z5736 u96 96),Z2197,Z2197⟩,⟨Z2884,(R Z6847 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z524 15),(R Z4326 u96 96),(R Z7715 u108 108),(R u15 Z524 15)⟩,⟨(R u29 Z1509 29),(R (R Z5411 u84 84) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R (R Z5834 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3051,Z7098,Z3051,Z3051⟩⟩,⟨⟨Z979,Z4594,Z979,Z979⟩,⟨Z1811,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R Z6208 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3324,Z7311,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7542,(R u65 Z67 65)⟩,⟨Z1196,(R Z4829 u72 72),Z1196,Z1196⟩,⟨Z2042,(R (R Z5658 u96 96) u112 112),Z2042,Z2042⟩,⟨Z2792,Z6660,Z2792,Z2792⟩⟩,⟨⟨(R u78 Z293 78),Z3883,(R Z7640 u24 24),(R u78 Z293 78)⟩,⟨Z1402,(R Z5339 u84 84),Z1402,Z1402⟩,⟨(R Z2237 u108 108),(R (R Z5762 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2939 113),Z6918,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4406,Z7742,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1568 29),Z5441,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),Z5871,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7119,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1005,(R (R Z4627 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1828,(R (R Z5559 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u60 Z2642 60),Z6408,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3378,Z7330,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R Z7560 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z5682 u39 39) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R Z2834 u103 103),(R Z6736 u24 24),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z366,(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z7664 u24 24),Z366⟩,⟨Z1424,(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),Z1424,Z1424⟩,⟨(R u45 Z2300 45),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,Z6989,Z2991,Z2991⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4482 u39 39) u103 103),(R Z7801 u108 108),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5473 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6028 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3207,Z7174,Z3207,Z3207⟩⟩,⟨⟨Z1095,Z4652,Z1095,Z1095⟩,⟨Z1854,Z5583,Z1854,Z1854⟩,⟨(R u49 Z2693 49),(R Z6472 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3463,(R Z7370 u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z7506 u24 24),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z4787 u72 72) u84 84),Z1140,Z1140⟩,⟨Z1937,Z5619,Z1937,Z1937⟩,⟨Z2754,Z6548,Z2754,Z2754⟩⟩,⟨⟨(R Z165 u12 12),Z3810,(R Z7590 u108 108),(R Z165 u12 12)⟩,⟨Z1348,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1348,Z1348⟩,⟨Z2170,(R Z5721 u96 96),Z2170,Z2170⟩,⟨Z2872,(R Z6826 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4282 u39 39) u84 84) u103 103),Z7691,(R u78 Z492 78)⟩,⟨(R u93 Z1490 93),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z5818 u39 39) u103 103) u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3037,Z7084,Z3037,Z3037⟩⟩,⟨⟨Z927,(R (R Z4559 u39 39) u103 103),Z927,Z927⟩,⟨Z1756,(R (R Z5513 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6140,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3311 u112 112) u124 124),(R (R Z7237 u24 24) u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z7524 u108 108),(R u1 Z39 1)⟩,⟨Z1178,(R Z4812 u72 72),Z1178,Z1178⟩,⟨Z1966,Z5639,Z1966,Z1966⟩,⟨Z2778,Z6612,Z2778,Z2778⟩⟩,⟨⟨Z247,Z3866,Z7618,Z247⟩,⟨Z1380,(R Z5314 u84 84),Z1380,Z1380⟩,⟨Z2209,(R Z5742 u96 96),Z2209,Z2209⟩,⟨Z2888,(R Z6855 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R Z536 u12 12),Z4347,Z7720,(R Z536 u12 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5423 u39 39) u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5841,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R u60 Z3060 60),(R Z7106 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4603 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1815,(R Z5538 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z6228,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3333,Z7316,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R Z7546 u108 108),(R u65 Z71 65)⟩,⟨Z1200,(R Z4836 u72 72),Z1200,Z1200⟩,⟨Z2046,Z5666,Z2046,Z2046⟩,⟨Z2809,Z6676,Z2809,Z2809⟩⟩,⟨⟨(R u15 Z305 15),Z3959,(R Z7646 u24 24),(R u15 Z305 15)⟩,⟨Z1408,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1408,Z1408⟩,⟨Z2241,(R (R Z5767 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u60 Z2949 60),Z6950,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4426 u96 96),(R Z7758 u64 64),(R u76 Z605 76)⟩,⟨(R u93 Z1594 93),Z5447,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z5980,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7127 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1015 u24 24),(R (R (R Z4632 u39 39) u103 103) u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1832,(R (R Z5564 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u60 Z2648 60),(R Z6424 u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3395,(R Z7334 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R Z7570 u24 24),(R u65 Z118 65)⟩,⟨Z1316,(R (R Z4857 u72 72) u96 96),Z1316,Z1316⟩,⟨(R u109 Z2115 109),(R Z5688 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2838 u103 103),(R Z6794 u24 24),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4030 u72 72) u112 112),(R (R Z7668 u24 24) u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1434 u12 12),(R (R Z5372 u84 84) u96 96),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2313 109),Z5796,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2995 u124 124),(R (R Z7021 u64 64) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4506,(R Z7807 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6060,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3234 u64 64),Z7204,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1112,Z4666,Z1112,Z1112⟩,⟨Z1863,Z5589,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z6488 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3489,(R Z7396 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7512,(R u65 Z25 65)⟩,⟨Z1145,(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),Z1145,Z1145⟩,⟨Z1946,Z5624,Z1946,Z1946⟩,⟨Z2763,Z6564,Z2763,Z2763⟩⟩,⟨⟨(R u76 Z182 76),Z3820,Z7599,(R u76 Z182 76)⟩,⟨Z1354,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1354,Z1354⟩,⟨Z2182,(R (R (R Z5726 u39 39) u96 96) u103 103),Z2182,Z2182⟩,⟨Z2876,(R Z6832 u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R Z4294 u84 84) u112 112),Z7699,(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 Z1497 93),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3043,(R Z7088 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z933 u84 84),(R Z4571 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1763,Z5523,Z1763,Z1763⟩,⟨Z2575,Z6160,Z2575,Z2575⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7271 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7533,(R u1 Z43 1)⟩,⟨Z1182,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1182,Z1182⟩,⟨Z1971,Z5648,Z1971,Z1971⟩,⟨Z2782,(R Z6628 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z268 u14 14),Z3875,(R Z7631 u64 64),(R Z268 u14 14)⟩,⟨Z1388,(R Z5321 u84 84),Z1388,Z1388⟩,⟨Z2229,(R Z5748 u96 96),Z2229,Z2229⟩,⟨Z2892,(R Z6863 u108 108),Z2892,Z2892⟩⟩,⟨⟨(R u76 Z547 76),Z4370,Z7730,(R u76 Z547 76)⟩,⟨(R u29 Z1554 29),Z5427,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5848,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u60 Z3067 60),(R Z7110 u24 24),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z991,Z4607,Z991,Z991⟩,⟨Z1820,Z5549,Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6260,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3341,Z7321,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R Z7550 u108 108),(R u1 Z90 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4840 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2050,(R (R Z5672 u39 39) u103 103),Z2050,Z2050⟩,⟨(R Z2813 u39 39),(R Z6688 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4002 u72 72),(R Z7654 u24 24),(R (R Z347 u72 72) u79 79)⟩,⟨Z1412,(R Z5353 u84 84),Z1412,Z1412⟩,⟨(R u60 Z2248 60),Z5772,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2962 60),Z6957,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4440 u39 39) u103 103),(R Z7775 u64 64),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5456 u39 39) u96 96) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z5996,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3180 u64 64),Z7143,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1065,(R (R Z4636 u39 39) u103 103),Z1065,Z1065⟩,⟨Z1836,Z5571,Z1836,Z1836⟩,⟨(R Z2675 u124 124),Z6440,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3413,(R Z7339 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R Z7576 u24 24),(R u65 Z128 65)⟩,⟨Z1327,(R Z4861 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R Z5700 u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,Z6800,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),(R Z4042 u72 72),(R Z7673 u24 24),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),(R Z5376 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z5801,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,Z7054,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4521 u39 39) u96 96) u103 103),(R (R Z7822 u64 64) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,(R (R Z5486 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2528 49),(R Z6076 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3244,(R Z7208 u108 108),Z3244,Z3244⟩⟩,⟨⟨(R Z1118 u24 24),Z4687,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1868 u108 108),Z5597,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2736,Z6504,Z2736,Z2736⟩,⟨Z3498,Z7492,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,Z7499,(R u1 Z5 1)⟩,⟨Z1127,(R Z4701 u112 112),Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R Z5604 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2746,Z6524,Z2746,Z2746⟩⟩,⟨⟨Z147,Z3769,(R Z7581 u108 108),Z147⟩,⟨Z1335,(R (R (R Z4868 u39 39) u72 72) u103 103),Z1335,Z1335⟩,⟨Z2150,(R Z5710 u96 96),Z2150,Z2150⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6811 u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4262 u84 84),(R (R Z7681 u24 24) u64 64),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1477 29),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),(R Z5807 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3008 60),Z7059,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z900,(R Z4531 u96 96),Z7835,Z900⟩,⟨Z1749,(R Z5494 u112 112),Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6096,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3256,(R Z7215 u24 24),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7517,(R u65 Z30 65)⟩,⟨Z1167,(R (R Z4802 u72 72) u96 96),Z1167,Z1167⟩,⟨Z1954,(R (R Z5630 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2771,Z6584,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z207 1),Z3826,Z7609,(R u1 Z207 1)⟩,⟨Z1359,(R Z4888 u72 72),Z1359,Z1359⟩,⟨Z2187,(R Z5732 u96 96),Z2187,Z2187⟩,⟨Z2881,Z6840,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z503 78),(R Z4310 u84 84),(R Z7711 u64 64),(R u78 Z503 78)⟩,⟨(R u29 Z1504 29),(R Z5401 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z5830 u39 39) u103 103) u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3048 u124 124),(R Z7094 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z959,(R (R Z4591 u39 39) u103 103),Z959,Z959⟩,⟨(R Z1791 u39 39),Z5531,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),Z6196,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3320,(R Z7308 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R Z7539 u108 108),(R u65 Z64 65)⟩,⟨Z1191,(R Z4825 u72 72),Z1191,Z1191⟩,⟨Z1976,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1976,Z1976⟩,⟨Z2787,(R Z6648 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z283,Z3880,(R Z7637 u24 24),Z283⟩,⟨Z1395,(R Z5334 u84 84),Z1395,Z1395⟩,⟨Z2234,Z5757,Z2234,Z2234⟩,⟨(R u113 Z2928 113),Z6887,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4390 u39 39) u103 103),Z7735,(R u76 Z593 76)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5437,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2491 49),(R Z5864 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7115 u24 24),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z999,Z4619,Z999,Z999⟩,⟨Z1825,Z5555,Z1825,Z1825⟩,⟨Z2628,Z6372,Z2628,Z2628⟩,⟨Z3359,Z7326,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,Z7555,(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R Z4848 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5679,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2822,(R Z6708 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z354,(R Z4014 u72 72),(R Z7661 u24 24),Z354⟩,⟨Z1418,(R Z5362 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2297 45),Z5788,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2982,(R (R Z6975 u24 24) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4466,(R Z7798 u108 108),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5468 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6016,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3197,Z7165,Z3197,Z3197⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4647 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R Z5579 u112 112),Z1848,Z1848⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6460 u24 24),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3427,Z7350,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7503 u24 24),(R u1 Z18 1)⟩,⟨Z1135,(R Z4706 u112 112),Z1135,Z1135⟩,⟨Z1930,(R Z5612 u112 112),Z1930,Z1930⟩,⟨Z2750,Z6540,Z2750,Z2750⟩⟩,⟨⟨(R Z162 u12 12),Z3794,Z7586,(R Z162 u12 12)⟩,⟨Z1343,(R Z4874 u72 72),Z1343,Z1343⟩,⟨Z2157,(R (R (R Z5717 u39 39) u96 96) u103 103),Z2157,Z2157⟩,⟨Z2869,(R Z6821 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4277 u84 84),Z7688,(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1486 93),(R Z5386 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z5813,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3015,Z7066,Z3015,Z3015⟩⟩,⟨⟨Z907,(R Z4550 u96 96),(R Z7848 u64 64),Z907⟩,⟨Z1753,(R Z5501 u112 112),Z1753,Z1753⟩,⟨(R u113 Z2553 113),(R Z6124 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3261,(R Z7230 u24 24),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7521 u64 64),(R u1 Z36 1)⟩,⟨(R Z1173 u24 24),(R (R Z4808 u72 72) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1961,Z5634,Z1961,Z1961⟩,⟨Z2775,(R Z6600 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7613 u108 108),(R u65 Z232 65)⟩,⟨Z1370,(R Z4899 u72 72),Z1370,Z1370⟩,⟨Z2198,(R Z5737 u96 96),Z2198,Z2198⟩,⟨Z2885,Z6848,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4338 u39 39) u103 103),(R Z7716 u108 108),(R u15 Z525 15)⟩,⟨(R u93 Z1531 93),(R Z5417 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z5837 u39 39) u103 103),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R u60 Z3054 60),Z7099,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z980,Z4596,Z980,Z980⟩,⟨(R Z1812 u103 103),(R Z5535 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),Z6212,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3325,Z7312,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7543,(R u65 Z68 65)⟩,⟨Z1197,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1197,Z1197⟩,⟨Z2043,(R Z5661 u96 96),Z2043,Z2043⟩,⟨Z2796,Z6664,Z2796,Z2796⟩⟩,⟨⟨(R Z296 u72 72),Z3885,(R Z7641 u24 24),(R Z296 u72 72)⟩,⟨Z1404,(R Z5340 u84 84),Z1404,Z1404⟩,⟨(R Z2238 u108 108),(R (R (R Z5763 u39 39) u103 103) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2942,(R Z6920 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z599 76),Z4414,(R Z7747 u64 64),(R u76 Z599 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5442,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2497 49),Z5956,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7121 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1009,(R (R Z4628 u39 39) u103 103),Z1009,Z1009⟩,⟨Z1829,(R (R Z5560 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u60 Z2645 60),Z6412,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3382,(R Z7331 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7565 u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R (R Z4852 u72 72) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5683 u39 39) u103 103),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2835,(R Z6747 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4019 u39 39) u72 72) u103 103),(R Z7665 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u60 Z1426 60),(R (R Z5366 u84 84) u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),(R (R Z5792 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2992,(R Z6991 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z830,(R (R Z4484 u39 39) u103 103),(R (R Z7802 u64 64) u108 108),Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5474,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6036,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3208,(R Z7176 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z1101,(R Z4654 u112 112),Z1101,Z1101⟩,⟨Z1856,Z5586,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z6476 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3464,(R Z7381 u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R Z7509 u24 24),(R u65 Z22 65)⟩,⟨Z1142,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1142,Z1142⟩,⟨Z1940,(R Z5620 u112 112),Z1940,Z1940⟩,⟨Z2755,Z6552,Z2755,Z2755⟩⟩,⟨⟨(R Z166 u12 12),Z3813,Z7591,(R Z166 u12 12)⟩,⟨Z1349,(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),Z1349,Z1349⟩,⟨Z2171,(R Z5723 u96 96),Z2171,Z2171⟩,⟨Z2873,(R (R Z6828 u24 24) u64 64),Z2873,Z2873⟩⟩,⟨⟨Z495,(R (R (R Z4284 u39 39) u84 84) u103 103),Z7694,Z495⟩,⟨(R u93 Z1492 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3038,Z7085,Z3038,Z3038⟩⟩,⟨⟨(R Z930 u84 84),Z4561,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1759,(R Z5516 u112 112),Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z6148,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7240,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7525,(R u1 Z40 1)⟩,⟨Z1179,(R Z4814 u72 72),Z1179,Z1179⟩,⟨Z1967,(R Z5643 u112 112),Z1967,Z1967⟩,⟨Z2779,Z6616,Z2779,Z2779⟩⟩,⟨⟨Z251,Z3868,Z7621,Z251⟩,⟨Z1381,(R Z5315 u84 84),Z1381,Z1381⟩,⟨Z2210,(R (R Z5743 u96 96) u112 112),Z2210,Z2210⟩,⟨Z2889,(R Z6856 u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u76 Z541 76),(R Z4350 u112 112),(R Z7722 u64 64),(R u76 Z541 76)⟩,⟨(R u93 Z1535 93),Z5424,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2446,Z5842,Z2446,Z2446⟩,⟨(R u60 Z3061 60),(R Z7107 u24 24),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4604 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5540 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6232 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3335,Z7317,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3675,(R Z7547 u108 108),Z87⟩,⟨Z1231,(R Z4837 u72 72),Z1231,Z1231⟩,⟨Z2047,(R Z5667 u112 112),Z2047,Z2047⟩,⟨(R Z2810 u39 39),Z6680,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3990 u72 72),(R (R Z7651 u24 24) u64 64),(R u15 Z308 15)⟩,⟨Z1409,(R Z5345 u84 84),Z1409,Z1409⟩,⟨Z2243,Z5768,Z2243,Z2243⟩,⟨Z2953,Z6951,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4434,Z7761,(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5448,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2507 113),(R Z5984 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7137,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1042,(R (R Z4633 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1833,(R Z5567 u112 112),Z1833,Z1833⟩,⟨Z2651,Z6428,Z2651,Z2651⟩,⟨Z3397,(R Z7335 u24 24),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R (R Z7571 u24 24) u108 108),(R u65 Z125 65)⟩,⟨Z1317,(R (R Z4858 u72 72) u96 96),Z1317,Z1317⟩,⟨(R u109 Z2116 109),Z5692,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2839 u103 103),Z6795,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4034 u72 72),(R (R Z7670 u24 24) u108 108),(R u1 Z408 1)⟩,⟨(R u76 Z1442 76),(R Z5373 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2314 109),(R Z5797 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2996 u124 124),Z7029,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4511,Z7810,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R (R Z5481 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6064,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3235 u64 64),Z7205,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1114,Z4668,Z1114,Z1114⟩,⟨(R Z1865 u108 108),(R (R Z5590 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3493,(R Z7489 u24 24),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7513,(R u65 Z26 65)⟩,⟨Z1146,(R (R (R Z4794 u72 72) u84 84) u112 112),Z1146,Z1146⟩,⟨Z1947,(R (R Z5625 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2764,(R Z6568 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3821,Z7603,(R (R Z190 u72 72) u84 84)⟩,⟨Z1355,(R Z4883 u72 72),Z1355,Z1355⟩,⟨(R Z2183 u108 108),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2877,Z6833,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4296 u84 84) u112 112),(R Z7705 u108 108),(R u76 Z499 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2363 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3044,Z7089,Z3044,Z3044⟩⟩,⟨⟨Z934,Z4576,Z934,Z934⟩,⟨Z1765,(R (R Z5524 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6172,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7277 u64 64) u108 108),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7535,(R u1 Z44 1)⟩,⟨Z1183,(R Z4819 u72 72),Z1183,Z1183⟩,⟨Z1972,Z5649,Z1972,Z1972⟩,⟨Z2783,(R Z6632 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z270,Z3876,(R Z7633 u24 24),Z270⟩,⟨Z1390,(R (R Z5322 u84 84) u112 112),Z1390,Z1390⟩,⟨Z2230,(R Z5752 u96 96),Z2230,Z2230⟩,⟨Z2893,(R (R Z6868 u64 64) u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z548 76),Z4374,(R Z7731 u64 64),(R u76 Z548 76)⟩,⟨(R u29 Z1555 29),Z5429,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5849,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u60 Z3068 60),(R (R Z7111 u24 24) u108 108),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z992,Z4608,Z992,Z992⟩,⟨Z1821,(R (R Z5551 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R Z6268 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3351,Z7322,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R (R Z7551 u64 64) u108 108),(R u1 Z91 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z4841 u39 39) u72 72) u103 103),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R Z2051 u39 39),Z5673,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2815,Z6692,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4005 u72 72) u96 96),(R Z7657 u24 24),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1413,(R Z5354 u84 84),Z1413,Z1413⟩,⟨(R u60 Z2254 60),Z5773,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2964,(R Z6959 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4442,(R Z7776 u108 108),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5457 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z6000,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3181 u64 64),(R Z7145 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4642 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R Z5572 u112 112),Z1837,Z1837⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6448 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3415,(R Z7340 u24 24),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R (R Z7577 u24 24) u64 64),(R u65 Z129 65)⟩,⟨Z1328,(R (R Z4863 u72 72) u112 112),Z1328,Z1328⟩,⟨Z2136,(R Z5701 u112 112),Z2136,Z2136⟩,⟨Z2846,Z6801,Z2846,Z2846⟩⟩,⟨⟨(R Z455 u77 77),(R Z4045 u72 72),(R Z7675 u24 24),(R Z455 u77 77)⟩,⟨(R u29 Z1470 29),(R (R Z5377 u84 84) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z5802 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3000 60),Z7055,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4522 u39 39) u96 96) u103 103),(R Z7825 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5488,Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z6080,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3245,Z7209,Z3245,Z3245⟩⟩,⟨⟨(R Z1119 u24 24),Z4690,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1869 u108 108),(R Z5598 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2737,(R Z6508 u108 108),Z2737,Z2737⟩,⟨Z3500,Z7493,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,(R Z7500 u64 64),(R u1 Z8 1)⟩,⟨Z1132,(R Z4702 u112 112),Z1132,Z1132⟩,⟨(R u109 Z1917 109),(R Z5606 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2747,Z6528,Z2747,Z2747⟩⟩,⟨⟨Z148,Z3773,Z7582,Z148⟩,⟨Z1337,(R Z4869 u72 72),Z1337,Z1337⟩,⟨Z2151,(R (R Z5712 u96 96) u112 112),Z2151,Z2151⟩,⟨(R (R Z2866 u24 24) u64 64),Z6812,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4266 u84 84),(R (R Z7684 u24 24) u64 64),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5383 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5809 u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u60 Z3009 60),Z7060,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z901,(R (R Z4534 u96 96) u112 112),(R Z7841 u64 64),Z901⟩,⟨Z1750,Z5495,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R Z6100 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3258,Z7216,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7518,(R u65 Z31 65)⟩,⟨(R Z1169 u24 24),(R Z4804 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,(R (R Z5631 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2772,Z6588,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z221 65),Z3827,Z7610,(R u65 Z221 65)⟩,⟨Z1360,(R (R Z4894 u72 72) u112 112),Z1360,Z1360⟩,⟨(R Z2188 u108 108),(R (R Z5733 u96 96) u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2882,(R Z6841 u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z504 78),(R Z4311 u84 84),(R Z7712 u108 108),(R u78 Z504 78)⟩,⟨(R u29 Z1505 29),(R (R Z5408 u84 84) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z5831 u39 39) u103 103) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3049 u124 124),(R Z7095 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z960,(R (R Z4592 u39 39) u103 103),Z960,Z960⟩,⟨Z1799,(R Z5532 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6200,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3322,Z7309,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7540,(R u65 Z65 65)⟩,⟨Z1193,(R Z4826 u72 72),Z1193,Z1193⟩,⟨Z2030,(R Z5656 u96 96),Z2030,Z2030⟩,⟨Z2789,(R (R Z6652 u64 64) u108 108),Z2789,Z2789⟩⟩,⟨⟨(R u78 Z290 78),Z3881,(R Z7638 u24 24),(R u78 Z290 78)⟩,⟨Z1396,(R (R Z5335 u84 84) u112 112),Z1396,Z1396⟩,⟨Z2235,Z5759,Z2235,Z2235⟩,⟨(R u113 Z2933 113),(R Z6889 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4401 u112 112),(R Z7740 u64 64),(R u76 Z594 76)⟩,⟨(R u29 Z1566 29),(R Z5438 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),(R Z5865 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7116 u24 24),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z1003,(R (R Z4623 u39 39) u103 103),Z1003,Z1003⟩,⟨Z1826,Z5557,Z1826,Z1826⟩,⟨(R u60 Z2633 60),(R Z6376 u108 108),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3373,Z7327,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R Z7556 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R (R Z4849 u72 72) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5680 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2828,(R Z6712 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z357,(R Z4015 u72 72),(R Z7662 u24 24),Z357⟩,⟨(R u60 Z1420 60),(R (R Z5363 u84 84) u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),(R (R Z5789 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,(R (R Z6981 u24 24) u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4470 u96 96),(R Z7799 u108 108),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6020,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3205,(R Z7171 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4648 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,(R Z5580 u112 112),Z1850,Z1850⟩,⟨Z2681,(R Z6464 u24 24),Z2681,Z2681⟩,⟨Z3460,Z7362,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R Z7504 u24 24),(R u65 Z19 65)⟩,⟨Z1137,Z4718,Z1137,Z1137⟩,⟨Z1931,(R (R Z5617 u39 39) u103 103),Z1931,Z1931⟩,⟨Z2751,(R Z6543 u108 108),Z2751,Z2751⟩⟩,⟨⟨(R Z163 u12 12),Z3799,(R Z7587 u64 64),(R Z163 u12 12)⟩,⟨Z1344,(R Z4875 u72 72),Z1344,Z1344⟩,⟨Z2158,(R Z5718 u96 96),Z2158,Z2158⟩,⟨Z2870,(R (R Z6822 u24 24) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u76 Z488 76),(R Z4278 u84 84),Z7689,(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),(R Z5388 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5816,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3016,Z7082,Z3016,Z3016⟩⟩,⟨⟨Z908,Z4553,(R Z7852 u64 64),Z908⟩,⟨Z1754,(R Z5502 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6132,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3263,(R Z7232 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7522,(R u1 Z37 1)⟩,⟨Z1175,(R Z4809 u72 72),Z1175,Z1175⟩,⟨Z1962,Z5636,Z1962,Z1962⟩,⟨Z2776,(R Z6604 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7616 u108 108),(R u65 Z233 65)⟩,⟨Z1374,(R Z4900 u72 72),Z1374,Z1374⟩,⟨Z2199,(R Z5739 u96 96),Z2199,Z2199⟩,⟨Z2886,(R Z6849 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4340 u39 39) u103 103),(R (R Z7717 u64 64) u108 108),(R u15 Z529 15)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5419,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5838 u112 112),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u60 Z3055 60),(R Z7100 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z981,Z4599,Z981,Z981⟩,⟨(R Z1813 u103 103),(R Z5536 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z6216,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3327,(R Z7313 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7544,(R u65 Z69 65)⟩,⟨Z1198,(R Z4831 u72 72),Z1198,Z1198⟩,⟨Z2044,(R Z5662 u96 96),Z2044,Z2044⟩,⟨Z2802,Z6668,Z2802,Z2802⟩⟩,⟨⟨Z300,Z3886,(R (R Z7642 u24 24) u64 64),Z300⟩,⟨Z1406,(R (R Z5341 u84 84) u96 96),Z1406,Z1406⟩,⟨(R Z2239 u108 108),(R (R Z5764 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2946,(R Z6947 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4418,(R Z7748 u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1590 93),Z5444,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2501 49),Z5960,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7122,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z4630 u39 39) u103 103) u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1830,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1830,Z1830⟩,⟨(R u60 Z2646 60),Z6416,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3385,(R Z7332 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R Z7567 u24 24),(R u65 Z116 65)⟩,⟨Z1304,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z5685 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),Z6773,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7666 u24 24) u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u60 Z1428 60),(R (R (R Z5368 u84 84) u96 96) u112 112),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2304 45),(R (R Z5794 u39 39) u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2993 u124 124),(R Z7009 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4486,Z7805,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5475,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6052,Z2522,Z2522⟩,⟨Z3209,Z7202,Z3209,Z3209⟩⟩,⟨⟨Z1102,(R Z4656 u112 112),Z1102,Z1102⟩,⟨Z1857,(R Z5587 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2713 113),(R Z6480 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3465,(R (R Z7382 u64 64) u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R Z7510 u24 24),(R u65 Z23 65)⟩,⟨Z1143,(R (R Z4789 u72 72) u84 84),Z1143,Z1143⟩,⟨Z1942,Z5621,Z1942,Z1942⟩,⟨Z2757,Z6556,Z2757,Z2757⟩⟩,⟨⟨(R Z167 u12 12),Z3816,Z7597,(R Z167 u12 12)⟩,⟨Z1350,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1350,Z1350⟩,⟨Z2179,(R Z5724 u96 96),Z2179,Z2179⟩,⟨Z2874,Z6829,Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4288 u84 84),Z7695,(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3041,Z7086,Z3041,Z3041⟩⟩,⟨⟨(R Z931 u84 84),Z4564,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1761,Z5519,Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6152,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7242,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7531,(R u1 Z41 1)⟩,⟨Z1180,(R (R Z4815 u72 72) u96 96),Z1180,Z1180⟩,⟨Z1968,(R Z5645 u112 112),Z1968,Z1968⟩,⟨Z2780,Z6620,Z2780,Z2780⟩⟩,⟨⟨Z257,Z3873,(R Z7622 u64 64),Z257⟩,⟨Z1382,(R (R Z5316 u84 84) u96 96),Z1382,Z1382⟩,⟨Z2211,(R (R Z5745 u96 96) u112 112),Z2211,Z2211⟩,⟨Z2890,Z6857,Z2890,Z2890⟩⟩,⟨⟨(R u76 Z542 76),(R Z4352 u112 112),Z7725,(R u76 Z542 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5425,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R Z2456 u64 64),(R Z5843 u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u60 Z3062 60),(R Z7108 u24 24),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z986 u84 84),Z4605,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1818,(R Z5541 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6244,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3337,Z7318,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3679,(R Z7548 u108 108),Z88⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R Z4838 u72 72) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2048,Z5668,Z2048,Z2048⟩,⟨(R Z2811 u39 39),Z6683,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3998 u72 72),(R Z7652 u24 24),(R u15 Z314 15)⟩,⟨Z1410,(R (R Z5347 u84 84) u112 112),Z1410,Z1410⟩,⟨(R u60 Z2245 60),(R Z5769 u112 112),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2958 60),(R Z6952 u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4435,(R Z7769 u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5449 u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),Z5988,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,(R Z7138 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4634 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z5568,Z1834,Z1834⟩,⟨Z2660,Z6432,Z2660,Z2660⟩,⟨Z3399,(R (R Z7336 u24 24) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R Z7572 u24 24),(R u65 Z126 65)⟩,⟨Z1321,(R Z4859 u72 72),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z5694,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6798,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z420 1),(R Z4036 u72 72),(R (R Z7671 u24 24) u108 108),(R u1 Z420 1)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z5374 u39 39) u84 84) u103 103),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2315 109),Z5798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,Z7039,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4518 u96 96),(R Z7811 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,(R (R Z5482 u39 39) u103 103),Z1729,Z1729⟩,⟨(R u49 Z2526 49),Z6068,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3242,Z7206,Z3242,Z3242⟩⟩,⟨⟨(R Z1116 u24 24),Z4670,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u108 108),(R Z5593 u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2731,Z6496,Z2731,Z2731⟩,⟨Z3495,Z7490,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7514,(R u65 Z27 65)⟩,⟨Z1147,(R (R Z4797 u72 72) u84 84),Z1147,Z1147⟩,⟨Z1948,(R (R Z5626 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2768,Z6572,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3823,(R Z7604 u64 64),Z194⟩,⟨Z1356,(R (R Z4884 u72 72) u112 112),Z1356,Z1356⟩,⟨(R Z2184 u108 108),(R (R (R Z5728 u39 39) u96 96) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2878,Z6836,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z500 76),(R Z4300 u84 84),Z7706,(R u76 Z500 76)⟩,⟨Z1500,(R Z5397 u84 84),Z1500,Z1500⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5826 u39 39) u103 103),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3045,Z7091,Z3045,Z3045⟩⟩,⟨⟨Z936,Z4583,Z936,Z936⟩,⟨(R Z1787 u39 39),Z5525,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2578 49),Z6184,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3317,Z7285,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7536,(R u1 Z45 1)⟩,⟨Z1184,(R (R Z4821 u72 72) u112 112),Z1184,Z1184⟩,⟨Z1973,Z5652,Z1973,Z1973⟩,⟨Z2784,(R Z6636 u108 108),Z2784,Z2784⟩⟩,⟨⟨(R Z272 u14 14),Z3877,(R Z7634 u24 24),(R Z272 u14 14)⟩,⟨Z1391,(R Z5325 u84 84),Z1391,Z1391⟩,⟨Z2231,(R (R Z5753 u39 39) u103 103),Z2231,Z2231⟩,⟨(R u49 Z2895 49),(R Z6873 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R Z4377 u96 96),(R Z7732 u64 64),Z554⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5430,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5852,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u60 Z3072 60),(R Z7112 u24 24),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z993,Z4614,Z993,Z993⟩,⟨Z1822,Z5552,Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6272,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3352,Z7323,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7552,(R u1 Z92 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z4842 u72 72),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R Z2053 u39 39),(R Z5675 u112 112),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2817,Z6696,Z2817,Z2817⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4006 u72 72) u96 96),(R Z7658 u24 24),(R (R Z349 u72 72) u103 103)⟩,⟨Z1414,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1414,Z1414⟩,⟨(R u60 Z2256 60),(R Z5779 u112 112),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2965,Z6960,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4447,(R (R Z7781 u64 64) u108 108),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5459 u96 96) u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6004 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3182 u64 64),(R Z7151 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4643 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z5573,Z1838,Z1838⟩,⟨(R Z2677 u84 84),(R Z6451 u24 24),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3417,(R Z7341 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,Z7578,(R u65 Z130 65)⟩,⟨Z1329,(R Z4864 u72 72),Z1329,Z1329⟩,⟨Z2138,Z5704,Z2138,Z2138⟩,⟨Z2852,(R Z6805 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z459,(R Z4046 u72 72),(R Z7676 u24 24),Z459⟩,⟨(R u29 Z1472 29),(R Z5378 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),Z5803,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3004 60),(R Z7056 u24 24),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z883,(R (R (R Z4523 u39 39) u96 96) u103 103),(R Z7830 u108 108),Z883⟩,⟨Z1735,(R Z5489 u112 112),Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6084,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3246,Z7212,Z3246,Z3246⟩⟩,⟨⟨(R Z1121 u24 24),Z4691,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1870 u108 108),(R (R (R Z5600 u39 39) u96 96) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2742,Z6512,Z2742,Z2742⟩,⟨Z3501,(R Z7494 u108 108),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37654 ok37654)
