import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s24079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864777994370547742) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 8855247890182446678046) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 8855446078252865290324) (lf 4362543153) (lf 4362543153)) (node (lf 110016382146554406048989228) (lf 7231862344203410636812) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 79174032212100) (lf 1135019267223158860) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125925) (lf 9371810775139363586092) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 882790748645785614) (lf 59928820162573) (lf 59928820162573)) (node (lf 2072827) (lf 7305793441184017317910) (lf 2072827) (lf 2072827))) (node (node (lf 3288473615) (lf 6641611572038928285712) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849681) (lf 8264961099116549947444) (lf 132503030849681) (lf 132503030849681)) (node (lf 65426780905495) (lf 882802294390292528) (lf 65426780905495) (lf 65426780905495)) (node (lf 3359031) (lf 936845484885475376) (lf 3359031) (lf 3359031))) (node (node (lf 963870386419851410) (lf 7527055294175667142684) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 532537) (lf 117660629778496) (lf 532537) (lf 532537)) (node (lf 1843421) (lf 639585920856735752) (lf 1843421) (lf 1843421)) (lf 3309941))) (node (node (node (lf 1204363) (lf 864785690951942188) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 9371810767442782191646) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 738675560167014408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507192090799) (lf 7674584203072756809742) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 80999653353768227677749252) (lf 17046683715) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 7896161321232462676012) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 137998641856532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 14093884496544902529086) (lf 747687705076613156) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 97316511015049) (lf 7379562399781945344016) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282405043) (lf 9371864822732938641460) (lf 12282405043) (lf 12282405043)) (node (lf 778333) (lf 114359611818040) (lf 778333) (lf 778333)) (node (lf 3162439) (lf 1071953475720249392) (lf 3162439) (lf 3162439))) (node (node (lf 1286299) (lf 7822284264148849655836) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 9372081002112122585152) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 8781325793804024987656) (lf 1990891) (lf 1990891)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 1008901984982138926) (lf 10000375941) (lf 10000375941)) (node (lf 3825606693) (lf 8265096195010743402526) (lf 3825606693) (lf 3825606693)) (node (lf 1035937878814244998) (lf 1062934733338279944) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856913457) (lf 81370840236052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479093893) (lf 6420169578360718196752) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971431) (lf 8264961095818015064110) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078722576) (lf 90170355810340) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2072769) (lf 1071946878650089508) (lf 2072769) (lf 2072769))) (node (node (lf 14161191059) (lf 116557896908816) (lf 14161191059) (lf 14161191059)) (node (lf 846776247694688404) (lf 9298023804341949300790) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1663131) (lf 1062957274601717828) (lf 1663131) (lf 1663131)) (node (lf 3490135) (lf 7674737355146901635140) (lf 3490135) (lf 3490135))) (node (node (lf 105014031999119) (lf 131951865233436) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107741) (lf 116561923440716) (lf 8389107741) (lf 8389107741)) (node (lf 15369543845) (lf 7231916385199915925512) (lf 15369543845) (lf 15369543845)) (lf 9663963152))) (node (node (node (lf 10134560903) (lf 1080969471201927232) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 7084360466799689891884) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1130511268005314572) (lf 14027399367) (lf 14027399367)) (node (lf 16174948529) (lf 7231862349700968775702) (lf 16174948529) (lf 16174948529))) (node (node (lf 96216999387275) (lf 7379409277394614468624) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703087) (lf 117659421818926) (lf 7583703087) (lf 7583703087)) (node (lf 7718232147) (lf 91269867438118) (lf 7718232147) (lf 7718232147)) (node (lf 3244301) (lf 90167873175588) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248530) (lf 6641539521041959993372) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642742935) (lf 8265105215404137693238) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353181) (lf 129752774836328) (lf 16980353181) (lf 16980353181)) (lf 3211625)) (node (node (lf 237585) (lf 9297933719155262193694) (lf 237585) (lf 237585)) (node (lf 8523341879) (lf 9372081008709192351820) (lf 8523341879) (lf 8523341879)) (node (lf 7449976939) (lf 8781532959386884407304) (lf 7449976939) (lf 7449976939)) (lf 10940022812)))) (node (node (node (node (lf 286727) (lf 10940039198) (lf 286727) (lf 286727)) (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304816) (lf 9371954913417183887446) (lf 106115624304816) (lf 106115624304816)) (node (lf 9298240007368016167116) (lf 8781388846397831544844) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 109960827576454) (lf 14227767363) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304007577765) (lf 8855337969871575646252) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 85221681463310) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2072701) (lf 8781532967083465801750) (lf 2072701) (lf 2072701))) (node (node (lf 26939175837705) (lf 95667175669776) (lf 26939175837705) (lf 26939175837705)) (node (lf 132504104607889) (lf 8265006135112823734324) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430036119) (lf 936845489918836784) (lf 14430036119) (lf 14430036119)) (node (lf 3522875) (lf 96764942549040) (lf 3522875) (lf 3522875))) (node (node (lf 1543675913) (lf 9371729701549977747484) (lf 1543675913) (lf 1543675913)) (node (lf 516139) (lf 139650862661696) (lf 516139) (lf 516139)) (node (lf 876647) (lf 7305577260705321746440) (lf 876647) (lf 876647)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 918828887084392492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 7822338308443889827870) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 792718755695558664) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203773452463) (lf 738668412133474318) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95117487743115) (lf 1135024762163740739) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 9298122878036193493036) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 1130533258775068692) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718431) (lf 7231916400593078714404) (lf 17114718431) (lf 17114718431))) (node (node (lf 114908697043081) (lf 8265006115321614434320) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308953267) (lf 139650057355316) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608356753915930) (lf 129752774836280) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3342663) (lf 107759119401016) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 117661166649416) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 918834384642531382) (lf 13221666949) (lf 13221666949)) (node (lf 7046897701) (lf 8265105202209998159902) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453701) (lf 137997837058056) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722499121) (lf 7674728321559367811092) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7527046280383705464964) (lf 7379400270195359711248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 105564793733166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 891802896575283236) (lf 123709085556881) (lf 123709085556881)) (node (lf 1843393) (lf 8707745998485074772004) (lf 1843393) (lf 1843393))) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (node (lf 103366241058964) (lf 7896107283534492270646) (lf 103366241058964) (lf 103366241058964)) (node (lf 6510321741) (lf 138001863573572) (lf 6510321741) (lf 6510321741)) (node (lf 3375457) (lf 8707800059272789360708) (lf 3375457) (lf 3375457))) (node (node (lf 999903581552459918) (lf 8855392004271011168284) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980123837) (lf 138552156323916) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 8707655911099364409352) (lf 7986815079) (lf 7986815079)) (lf 1008895936393117712))) (node (node (node (lf 11208351879) (lf 13422362691) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 9297969755648862617644) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 85221547245580) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727329300565) (lf 8707601875600417259542) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 96217938911371) (lf 8855148803294062952464) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288702993) (lf 139649654702126) (lf 3288702993) (lf 3288702993)) (node (lf 8929188018558074372242) (lf 1130512369261789222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3359007) (lf 792724801801551910) (lf 3359007) (lf 3359007))) (node (node (lf 3691241495) (lf 7526983236581629083676) (lf 3691241495) (lf 3691241495)) (node (lf 100617260679318) (lf 109964048269376) (lf 100617260679318) (lf 100617260679318)) (node (lf 6510338079) (lf 16845275240) (lf 6510338079) (lf 6510338079)) (lf 3195245)) (node (node (lf 6509797393) (lf 7527055295275178770462) (lf 6509797393) (lf 6509797393)) (node (lf 12953575607) (lf 139652204838996) (lf 12953575607) (lf 12953575607)) (node (lf 15906726059) (lf 8781541966586139164680) (lf 15906726059) (lf 15906726059)) (lf 1008913529384468508)))) (node (node (node (node (lf 1138821) (lf 954870333990141982) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049378) (lf 7379562407478526738462) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 16845176859) (lf 680003) (lf 680003)) (node (lf 9298226494919463764140) (lf 1062926485121597452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476770955) (lf 15033983072) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 7822338316140471222316) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1071941932995690510) (lf 130305886871693) (lf 130305886871693)) (node (lf 14020088513050675216444) (lf 8707800033984021921814) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 44533509398541) (lf 9371729694952907980816) (lf 44533509398541) (lf 44533509398541)) (node (lf 8855301943827497320592) (lf 7822320306140008218676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255881) (lf 1062946279485440048) (lf 15101255881) (lf 15101255881)) (node (lf 3473729) (lf 8707746005082144538672) (lf 3473729) (lf 3473729))) (node (node (lf 3825393673) (lf 8264952078723155656732) (lf 3825393673) (lf 3825393673)) (node (lf 1548467) (lf 8265105220901695832128) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 8781316786604770230280) (lf 1925349) (lf 1925349)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 1080958479508570156) (lf 2483134469) (lf 2483134469)) (node (lf 2617548809) (lf 9298077834343338311710) (lf 2617548809) (lf 2617548809)) (node (lf 8412670170696942895236) (lf 882780298318929928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144046262788374702) (lf 6493992585651732906004) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112711552835723) (lf 1135039055815114787) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 7527082325669036064814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 137998776467478) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114833089) (lf 8707655926492527198244) (lf 17114833089) (lf 17114833089))) (node (node (lf 936828446616682632) (lf 109960827043856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638464533) (lf 9298167918430513791028) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 16845275192) (lf 2056413) (lf 2056413)) (node (lf 3178833) (lf 108858631045176) (lf 3178833) (lf 3178833))) (node (node (lf 846763051944411276) (lf 9298059818845317169180) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 8855392028460266979400) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 8781388844198808289288) (lf 7047258181) (lf 7047258181)) (lf 878288798419763216))) (node (node (node (lf 4764803079) (lf 918841539252813888) (lf 4764803079) (lf 4764803079)) (node (lf 7046832137) (lf 9298167906335885885470) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453641) (lf 1130493675819008012) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194349) (lf 891794097059708948) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 8264843985735028801552) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7527172397661583638574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178546321) (lf 137999715991588) (lf 132505178546321) (lf 132505178546321)) (node (lf 3318163) (lf 8781541981979301953572) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 8855446040869469945872) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 8265060179407863906358) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369933) (lf 1062958374113345606) (lf 8389369933) (lf 8389369933)) (node (lf 3490145) (lf 8781587036667273412678) (lf 3490145) (lf 3490145))) (node (node (lf 4362330141) (lf 9371954881531346681884) (lf 4362330141) (lf 4362330141)) (node (lf 12684992669) (lf 8855392030659290234956) (lf 12684992669) (lf 12684992669)) (node (lf 7986798663) (lf 936823494652919816) (lf 7986798663) (lf 7986798663)) (lf 878288799225069596))) (node (node (node (lf 13356032135) (lf 1135017070347386952) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 100067101294636) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 1130534357749841932) (lf 7181279307) (lf 7181279307)) (node (lf 69826975260759) (lf 8707655918795945803798) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 783705509597364358) (lf 7084324422609508073488) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362477585) (lf 8265105211006091182126) (lf 4362477585) (lf 4362477585)) (node (lf 12544200348022960848916) (lf 137999850209318) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3375405) (lf 1071947978161717286) (lf 3375405) (lf 3375405))) (node (node (lf 118208171532435) (lf 9297870667660967264284) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 9371846814931498893376) (lf 3825655861) (lf 3825655861)) (node (lf 17114603743) (lf 138004547928172) (lf 17114603743) (lf 17114603743)) (lf 3285391)) (node (node (lf 794689) (lf 8855220868584682405918) (lf 794689) (lf 794689)) (node (lf 12819292335) (lf 139652339056726) (lf 12819292335) (lf 12819292335)) (node (lf 62129722712141) (lf 1062924286098735112) (lf 62129722712141) (lf 62129722712141)) (lf 1134992876326379548)))) (node (node (node (node (lf 1138823) (lf 1134996726899245086) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 7896071241543333707806) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1130481580922486792) (lf 1728707) (lf 1728707)) (node (lf 62129856897071) (lf 6493992582353198022670) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 738675560972320788) (lf 130305886822541) (lf 130305886822541)) (node (lf 1139548160517701820) (lf 747687701855387684) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5436219409) (lf 8264952072126085890064) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 1843413) (lf 107762541953080) (lf 1843413) (lf 1843413)) (node (lf 3195205) (lf 936845486496284720) (lf 3195205) (lf 3195205))) (node (node (lf 466953) (lf 8264961085922410414108) (lf 466953) (lf 466953)) (node (lf 1564851) (lf 9298167925027583557696) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 7305586267904576503816) (lf 1925351) (lf 1925351)) (lf 3506557))) (node (node (node (lf 9463472261) (lf 1135014320024813612) (lf 9463472261) (lf 9463472261)) (node (lf 7046832167) (lf 123155906297886) (lf 7046832167) (lf 7046832167)) (node (lf 12027736542807803314182) (lf 1130512367248523272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129856946281) (lf 747678905762365460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293082253) (lf 1144046255204073507) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221931) (lf 9371756733043346669614) (lf 131403519221931) (lf 131403519221931)) (node (lf 12396716473473078755400) (lf 747687708499165220) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114734785) (lf 891802890870915108) (lf 17114734785) (lf 17114734785))) (node (node (lf 936845489248239752) (lf 8265060158517142978576) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93089501971846011145191444) (lf 7527136373262611120182) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728715) (lf 1130512371275055172) (lf 1728715) (lf 1728715)) (node (lf 3391829) (lf 129749620686904) (lf 3391829) (lf 3391829))) (node (node (lf 8117414155484147122316) (lf 9371864809538799108124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 9371954905720602493000) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 747672311913824264) (lf 7852564549) (lf 7852564549)) (lf 878307490117713936))) (node (node (node (lf 2617434119) (lf 954868679756505152) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 9372080983420424912926) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1130500272888872972) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507191877809) (lf 1071938082557460500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961376916589078724614) (lf 6346391609265000529936) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189365777) (lf 7822338317239982850094) (lf 26941189365777) (lf 26941189365777)) (node (lf 1080987069898653840) (lf 1130534359360454692) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3514795) (lf 936838890231824420) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670533) (lf 9372026932528314974224) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 131953610063926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 138002668781648) (lf 15101304989) (lf 15101304989)) (node (lf 3228003) (lf 1071971067906293840) (lf 3228003) (lf 3228003))) (node (node (lf 794655) (lf 7527046288075924013086) (lf 794655) (lf 794655)) (node (lf 4362592303) (lf 8855401037858544992332) (lf 4362592303) (lf 4362592303)) (node (lf 15503777959) (lf 74774709993480) (lf 15503777959) (lf 15503777959)) (lf 864776894858919964))) (node (node (node (lf 4899086345) (lf 963882476215304259) (lf 4899086345) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 105564659515436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 792718756098211854) (lf 1679437) (lf 1679437)) (node (lf 2056315) (lf 936831191234314262) (lf 2056315) (lf 2056315))) (node (node (lf 1140973581) (lf 8264916043329066860560) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 9298239972726016966702) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832803989) (lf 1130534359494672422) (lf 14832803989) (lf 14832803989)) (node (lf 3359023) (lf 1062940778773151782) (lf 3359023) (lf 3359023))) (node (node (lf 118209782210711) (lf 94568469331996) (lf 118209782210711) (lf 118209782210711)) (node (lf 466999) (lf 8265060184905422045248) (lf 466999) (lf 466999)) (node (lf 17114587295) (lf 7674476113383164837896) (lf 17114587295) (lf 17114587295)) (lf 3482023)) (node (node (lf 417827) (lf 7527082316872943042590) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 138554572243056) (lf 17114325167) (lf 17114325167)) (node (lf 62129722466349) (lf 6051207673089068548108) (lf 62129722466349) (lf 62129722466349)) (lf 774706001822973982))))) (node (node (node (node (node (lf 90117) (lf 878307491057238046) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 9371756724247253647390) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 9298167936022699835476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 132507057823917) (lf 7305649320498383061004) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900799099506311300) (lf 1135019264605519939) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 109962706092076) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 1130511268139532302) (lf 59928551661581) (lf 59928551661581)) (node (lf 2089211) (lf 7674728322658879438870) (lf 2089211) (lf 2089211))) (node (node (lf 5435957263) (lf 6715398548333900709904) (lf 5435957263) (lf 5435957263)) (node (lf 106114751766673) (lf 7379562419573154644020) (lf 106114751766673) (lf 106114751766673)) (node (lf 12617996332616565440534) (lf 1130511270421233712) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3424567) (lf 96764003024944) (lf 3424567) (lf 3424567))) (node (node (lf 963870385950048390) (lf 95667980976156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516157) (lf 123158187999296) (lf 516157) (lf 516157)) (node (lf 1843409) (lf 6051198663690790535176) (lf 1843409) (lf 1843409)) (lf 3162487))) (node (node (node (lf 1335435) (lf 878307491996762156) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 109961766567966) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 1130493675550572552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507192058031) (lf 738668411193950222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000833945388945089052676) (lf 17047249022) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 8265096202707324796972) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 85222084116500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 14093884496544902398014) (lf 8707610890496253411364) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 114908697059465) (lf 7527136352371890192400) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 761883) (lf 138002668585016) (lf 761883) (lf 761883)) (node (lf 3211591) (lf 8781713125362212110384) (lf 3211591) (lf 3211591))) (node (node (lf 1302683) (lf 8265006121918684200988) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 112163608428616) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 864790088998453300) (lf 11074117765) (lf 11074117765)) (node (lf 3288637449) (lf 8855392005370522796062) (lf 3288637449) (lf 3288637449)) (node (lf 8486466154191170060422) (lf 1130533257969762312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856716849) (lf 1062930883168108564) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552966797) (lf 6641530507245635469328) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971407) (lf 8855256906177794457646) (lf 131403384971407) (lf 131403384971407)) (node (lf 101553901350691461164236816) (lf 137999715598372) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980517057) (lf 7305793448880598712356) (lf 16980517057) (lf 16980517057))) (node (node (lf 12013723795) (lf 117657408552976) (lf 12013723795) (lf 12013723795)) (node (lf 103366241173668) (lf 9371810780636921724982) (lf 103366241173668) (lf 103366241173668)) (node (lf 9224371956932425629850) (lf 1130533261996294212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359067) (lf 891820485338775620) (lf 3359067) (lf 3359067))) (node (node (lf 855771350710796430) (lf 138548935098396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 117661435084876) (lf 12953559221) (lf 12953559221)) (node (lf 129757741613220) (lf 7305703361494888349704) (lf 129757741613220) (lf 129757741613220)) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 1135012667535679552) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 7527082324569524437036) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 1130512367516958732) (lf 114912455614601) (lf 114912455614601)) (node (lf 1085498367919390896) (lf 7305649325995941199894) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87420906365063) (lf 7526983229984559317008) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446959) (lf 123156980039726) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 137999849816102) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 792724797640802342) (lf 3162383) (lf 3162383))) (node (node (lf 954862087049461892) (lf 6715326497336932417564) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855784546461073558) (lf 8855446061760190873654) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 138004547862632) (lf 1826911) (lf 1826911)) (lf 3228009)) (node (node (lf 532509) (lf 9371720695450234617886) (lf 532509) (lf 532509)) (node (lf 4228243487) (lf 117661971955796) (lf 4228243487) (lf 4228243487)) (node (lf 109412288176133265261412394) (lf 7674737322161552801800) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 10469531676)))) (node (node (node (node (lf 548875) (lf 10603749406) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 8264961087021922041886) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 9298240000213807661152) (lf 565315) (lf 565315)) (node (lf 9298240007368016167084) (lf 792710503989641228) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 109960827576452) (lf 14362001475) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304812916909) (lf 9298059827641410191404) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939107644646129676) (lf 137998239596558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727329366109) (lf 7674737329858134196246) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44531361882121) (lf 8264925050528321617936) (lf 44531361882121) (lf 44531361882121)) (node (lf 864788446912544912) (lf 8855301945472603127860) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999917328870719638) (lf 1130517867491098672) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935))) (node (node (lf 3825393685) (lf 7084360458003596869660) (lf 3825393685) (lf 3825393685)) (node (lf 417835) (lf 8265096213702441074752) (lf 417835) (lf 417835)) (node (lf 942187) (lf 7674512142180183867400) (lf 942187) (lf 942187)) (lf 3187075))) (node (node (node (lf 872488965) (lf 918841537910636588) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 7896125284738862252062) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 1130500272620437512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1144046262788374758) (lf 78072305352718) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112709673787531) (lf 1080987063388209187) (lf 112709673787531) (lf 112709673787531)) (node (lf 91276186993368266130636814) (lf 8855446056262632734764) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843418185) (lf 137998642348052) (lf 62127843418185) (lf 62127843418185)) (node (lf 1148555359906676926) (lf 7305703376888051138596) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 114910844559501) (lf 8855301925681393827856) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929043885775664726162) (lf 8265096207105371308084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827037) (lf 138004547862584) (lf 1827037) (lf 1827037)) (node (lf 3391821) (lf 1062957271447273528) (lf 3391821) (lf 3391821))) (node (node (lf 1946329101) (lf 7822320292945868685340) (lf 1946329101) (lf 1946329101)) (node (lf 9224227824150015983770) (lf 123158724870216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069)) (lf 131954482479139))) (node (node (node (lf 13221798021) (lf 954863182198366262) (lf 13221798021) (lf 13221798021)) (node (lf 7046733833) (lf 8855401012569777553438) (lf 7046733833) (lf 7046733833)) (node (lf 57729259987013) (lf 698136016963354636) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454063665) (lf 882786897804951572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980976582794) (lf 7526974222785304559632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781442908838841073806) (lf 8265006131814288850990) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579089) (lf 1130512369127571492) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144052859925168320) (lf 8781532974780047196196) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 3557007381) (lf 139647641436176) (lf 3557007381) (lf 3557007381)) (node (lf 1499191) (lf 9298059833138968330294) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1130517868967493702) (lf 8389402717) (lf 8389402717)) (node (lf 3408225) (lf 1071964470836527172) (lf 3408225) (lf 3408225))) (node (node (lf 8191210140077751713934) (lf 8265105201110486532124) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 139651667968076) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 8781442887394336833544) (lf 7047274567) (lf 7047274567)) (lf 1080971122617221136))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 7084369473998944649260) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 137998105378828) (lf 13490495625) (lf 13490495625)) (node (lf 68727329169461) (lf 6494001593950499291158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911367) (lf 9297870661063897497616) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583703085) (lf 8265096203806836424750) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 936839992360697894) (lf 1744981) (lf 1744981)) (node (lf 3408159) (lf 936839987327336486) (lf 3408159) (lf 3408159))) (node (node (lf 5838725143) (lf 86871887822876) (lf 5838725143) (lf 5838725143)) (node (lf 104465886920854) (lf 7822320312737077985344) (lf 104465886920854) (lf 104465886920854)) (node (lf 8523604055) (lf 16845291624) (lf 8523604055) (lf 8523604055)) (lf 3244397)) (node (node (lf 6510092317) (lf 95668115193886) (lf 6510092317) (lf 6510092317)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (node (lf 16040943819) (lf 936823496263729160) (lf 16040943819) (lf 16040943819)) (lf 1080953531236483100)))) (node (node (node (node (lf 1204357) (lf 1008895937332641822) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 7527136360068471586846) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 698134917183275016) (lf 1614019) (lf 1614019)) (node (lf 9298240007367613317292) (lf 8707800028486463782924) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624254603) (lf 16107462768) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 7896125292435443646508) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 1130534357884059662) (lf 130306155323589) (lf 130306155323589)) (node (lf 14020088513050138345532) (lf 8781587010278994346006) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3288473609) (lf 7084360451406527102992) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880016) (lf 8265042163909842763828) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1843415) (lf 1130533260654116912) (lf 1843415) (lf 1843415)) (node (lf 3522881) (lf 8781532981377116962864) (lf 3522881) (lf 3522881))) (node (node (lf 172041) (lf 7084369465202851627036) (lf 172041) (lf 172041)) (node (lf 1548459) (lf 8855401031261475225664) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 6124994647185017716744) (lf 1990885) (lf 1990885)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 1080958476085649452) (lf 4630618117) (lf 4630618117)) (node (lf 7046750245) (lf 9371864810638310735902) (lf 7046750245) (lf 7046750245)) (node (lf 8412670172895966150788) (lf 882790748243132424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144046262788341934) (lf 738671706507608084) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 86321394720901) (lf 1135039058432458864) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 98967723868206) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192777) (lf 1062934734277804054) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089201) (lf 8781442902787499622436) (lf 2089201) (lf 2089201))) (node (node (lf 7674638247921714299016) (lf 8265042144118633463824) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325255864357) (lf 9371954894725486215220) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 16845291576) (lf 1810587) (lf 1810587)) (node (lf 3211601) (lf 114356189265976) (lf 3211601) (lf 3211601))) (node (node (lf 990878240020267148) (lf 9371846795140289593372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 8855401035659521736776) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 6494001586253917896712) (lf 7047258149) (lf 7047258149)) (lf 878296495001272336))) (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (node (lf 7046897673) (lf 9371954882630858309662) (lf 7046897673) (lf 7046897673)) (node (lf 57729259986953) (lf 747682759690207244) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192107217) (lf 936830093333495828) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 25840603766799) (lf 8855139796094808195088) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 109962840309806) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 1062939682415673380) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326211) (lf 936838889426518052) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670547) (lf 9298167898639304491024) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258023) (lf 8855355989767643299894) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369885) (lf 1130533262130511942) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 1062958370959196230) (lf 3514795) (lf 3514795))) (node (node (lf 6509813789) (lf 6420241643651337650206) (lf 6509813789) (lf 6509813789)) (node (lf 16980091053) (lf 9298113888429124780108) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 74773770469384) (lf 6912794663) (lf 6912794663)) (lf 774708756574732316))) (node (node (node (lf 7305658333200028598407) (lf 13690830883) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 8264961094718503436332) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 137998105477132) (lf 13758980235) (lf 13758980235)) (node (lf 69826975031351) (lf 8781442895090918227990) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206178758790) (lf 7527046280379342618640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583834161) (lf 8855446057362144362542) (lf 7583834161) (lf 7583834161)) (node (lf 12544308438262509879316) (lf 1062940781927301158) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3391789) (lf 91267250192422) (lf 3391789) (lf 3391789))) (node (node (lf 118209782145171) (lf 9371657643955939688476) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 112163071557696) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 138004682162286) (lf 15101321375) (lf 15101321375)) (lf 3375473)) (node (node (lf 6510092305) (lf 9297942726354516951070) (lf 6510092305) (lf 6510092305)) (node (lf 12819292319) (lf 131956428636256) (lf 12819292319) (lf 12819292319)) (node (lf 68726792478765) (lf 1071931485487693832) (lf 68726792478765) (lf 68726792478765)) (lf 1144003926019784732)))) (node (node (node (node (lf 1204359) (lf 1134993975838007326) (lf 1204359) (lf 1204359)) (node (lf 3691372583) (lf 8265006123018195828766) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 698139315229851656) (lf 1613893) (lf 1613893)) (node (lf 69826572574767) (lf 738668407972724750) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1155085) (lf 16912449603) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 1130493676355878932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2089087) (lf 7231871364596804927524) (lf 2089087) (lf 2089087))) (node (node (lf 79724190736521) (lf 7084369458605781860368) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717953587) (lf 8265060178308352278580) (lf 7717953587) (lf 7717953587)) (node (lf 1745097) (lf 138001863180344) (lf 1745097) (lf 1745097)) (node (lf 3227973) (lf 8707800048277673082928) (lf 3227973) (lf 3227973))) (node (node (lf 237595) (lf 7379562406379015110684) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 9371954901322555981888) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 7674521149379438624776) (lf 1990887) (lf 1990887)) (lf 3539325))) (node (node (node (lf 10000343173) (lf 900827139535339566) (lf 10000343173) (lf 10000343173)) (node (lf 3825524745) (lf 131951999451166) (lf 3825524745) (lf 3825524745)) (node (lf 98531217821732469624815622) (lf 1130517864806744072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856946257) (lf 792714902036152340) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112710479126669) (lf 1144046259834699888) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 7084369475098456277038) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632368042000) (lf 1130494776941264932) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114603713) (lf 936838887815708708) (lf 17114603713) (lf 17114603713))) (node (node (lf 1204243) (lf 8855355968876922372112) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 105565330604086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056403) (lf 1130517868833275972) (lf 2056403) (lf 2056403)) (node (lf 3424597) (lf 130849266532408) (lf 3424597) (lf 3424597))) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 9298239987019668127816) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 8707610875103090622472) (lf 6778560549) (lf 6778560549)) (lf 900809545336029200))) (node (node (node (lf 4764917767) (lf 954870336271843392) (lf 4764917767) (lf 4764917767)) (node (lf 3154485291) (lf 7084333445201925619756) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 85221546852364) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177937) (lf 6125057705276382412822) (lf 16175177937) (lf 16175177937))) (node (node (lf 9961448974183116652550) (lf 6420178585559972954128) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 8265060175009817395246) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898621072) (lf 137999716089892) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3547567) (lf 1062939679261524004) (lf 3547567) (lf 3547567))) (node (node (lf 117110136348821) (lf 9372080975723843518480) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 138550679928886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804045) (lf 1062963871671484496) (lf 14832804045) (lf 14832804045)) (node (lf 3309923) (lf 8781713142954398154832) (lf 3309923) (lf 3309923))) (node (node (lf 4362330129) (lf 94568603549726) (lf 4362330129) (lf 4362330129)) (node (lf 4362592287) (lf 8855446073854818779212) (lf 4362592287) (lf 4362592287)) (node (lf 130857387475110) (lf 7305793433487435923464) (lf 130857387475110) (lf 130857387475110)) (lf 878307490923020316))) (node (node (node (lf 598025) (lf 1080976071694614604) (lf 598025) (lf 598025)) (node (lf 90673421238059478307602444) (lf 7822284272944942678060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 1130500273023090702) (lf 42336231399437) (lf 42336231399437)) (node (lf 1024123) (lf 82470351863830) (lf 1024123) (lf 1024123))) (node (node (lf 26939175854093) (lf 8855211853688846254096) (lf 26939175854093) (lf 26939175854093)) (node (lf 132503030849709) (lf 9372080992216517935150) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295802005) (lf 137999850307622) (lf 14295802005) (lf 14295802005)) (node (lf 3457327) (lf 91267250585638) (lf 3457327) (lf 3457327))) (node (node (lf 118209782145159) (lf 7822194192156302082076) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 8855355995265201438784) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 8707493781512778776584) (lf 1843297) (lf 1843297)) (lf 3178869)) (node (node (lf 1351843) (lf 98966650126366) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 139654083887216) (lf 17114325151) (lf 17114325151)) (node (lf 68726792429613) (lf 6125057699778824273932) (lf 68726792429613) (lf 68726792429613)) (lf 878296495940796446))))) (node (node (node (node (node (lf 286725) (lf 918821190502998046) (lf 286725) (lf 286725)) (node (lf 3557138469) (lf 7084369466302363254814) (lf 3557138469) (lf 3557138469)) (node (lf 12953575601) (lf 9371954912317672259668) (lf 12953575601) (lf 12953575601)) (node (lf 132507057627309) (lf 7674584201973245181964) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 900799099506311300) (lf 1135019269370642508) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511141) (lf 7896107278036934131756) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 1130512367651176462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056435) (lf 882787997316579350) (lf 2056435) (lf 2056435))) (node (node (lf 44533509398543) (lf 7084333429808762830864) (lf 44533509398543) (lf 44533509398543)) (node (lf 132504104607917) (lf 7527136372163099492404) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672278) (lf 891809493645049904) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3359035) (lf 1062946276330897456) (lf 3359035) (lf 3359035))) (node (node (lf 963870386419851398) (lf 8264925057125391384604) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499755) (lf 131954281152576) (lf 499755) (lf 499755)) (node (lf 843877) (lf 6493920521460625080328) (lf 843877) (lf 843877)) (lf 3211639))) (node (node (node (lf 1597579) (lf 900827139401121836) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652258) (lf 8855337962174994251806) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747322053) (lf 747682759421771784) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203907735727) (lf 8707601871202370748430) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81000834017446539126980612) (lf 1135023667417153620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 8265105209906579554348) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 137998642249748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 14093884496544365527102) (lf 8781397866791225835556) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 114910844559503) (lf 105562780467216) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308936883) (lf 123157382692916) (lf 16308936883) (lf 16308936883)) (node (lf 778315) (lf 10402725944) (lf 778315) (lf 778315)) (node (lf 3227975) (lf 891820483057057848) (lf 3227975) (lf 3227975))) (node (node (lf 1269907) (lf 8855301932278463594524) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 8855355999663247949896) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 6493992579054663139336) (lf 1925283) (lf 1925283)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (node (lf 7046832165) (lf 9298113863140357341214) (lf 7046832165) (lf 7046832165)) (node (lf 1035945575395639430) (lf 1130534357481406472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695761) (lf 1071938082557067284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6346382602072256233604) (lf 6715317483540607893520) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 9371765740242601426990) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579145) (lf 882795697320525860) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974497) (lf 7674728330355460833316) (lf 1974497) (lf 1974497))) (node (node (lf 14161207443) (lf 123154966773776) (lf 14161207443) (lf 14161207443)) (node (lf 103366241173652) (lf 109963377180726) (lf 103366241173652) (lf 103366241173652)) (node (lf 1810525) (lf 1071964473856475204) (lf 1810525) (lf 1810525)) (node (lf 3391835) (lf 8781541999571487998020) (lf 3391835) (lf 3391835))) (node (node (lf 999886538786652302) (lf 139648446742556) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 123158993305676) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 7674638242969750470664) (lf 1892455) (lf 1892455)) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 1135014321366990912) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 8264952087519248678956) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 936833944040112140) (lf 13490512009) (lf 13490512009)) (node (lf 7986913395) (lf 7674584207470803320854) (lf 7986913395) (lf 7986913395))) (node (node (lf 96216999387271) (lf 86871082516496) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695688721) (lf 131953073193006) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916691) (lf 882796796832153638) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 792724800862027814) (lf 3244303) (lf 3244303))) (node (node (lf 954862087519248516) (lf 7084261378811794538524) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 104465887019174) (lf 9298167919530025418806) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510338135) (lf 130852286480488) (lf 6510338135) (lf 6510338135)) (lf 3309929)) (node (node (lf 794653) (lf 6715398556030482104350) (lf 794653) (lf 794653)) (node (lf 8523341871) (lf 123159530176596) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 891787499989942280) (lf 16040960235) (lf 16040960235)) (lf 13087506460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087522846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 9297978755151535980574) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 9372026976508780085344) (lf 581699) (lf 581699)) (node (lf 8855504637150434525356) (lf 7674638245168773726220) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1006739467) (lf 15033720928) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 9371846803936382615596) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1062934733740933134) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727329366077) (lf 891795196571336726) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3288473613) (lf 8855220860888101011472) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880044) (lf 9371810779537410097204) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101255893) (lf 96767425970224) (lf 15101255893) (lf 15101255893)) (node (lf 3375425) (lf 7674728336952530599984) (lf 3375425) (lf 3375425))) (node (node (lf 188425) (lf 7379508363183486566428) (lf 188425) (lf 188425)) (node (lf 94905178124558540946620442) (lf 8855392024062220468288) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 106994141370981130044981282) (lf 666607518621007880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 11544059948) (lf 4630585349) (lf 4630585349)) (node (lf 3288653861) (lf 8265060166213724373022) (lf 3288653861) (lf 3288653861)) (node (lf 7822338331541218279556) (lf 85221278416904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9372026984762366017710) (lf 6051207677487115059220) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95118293049483) (lf 1144037459110920227) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169894) (lf 9298167914032467279916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 1130512368188047382) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089213) (lf 7674638258362913259556) (lf 2089213) (lf 2089213))) (node (node (lf 114910844559497) (lf 9298023783451228373008) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 8265105214304626065460) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 130852286480440) (lf 1810643) (lf 1810643)) (node (lf 3457357) (lf 1071964470836232248) (lf 3457357) (lf 3457357))) (node (node (lf 85837127663780156267462668) (lf 7896107269240841109532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 131954818023496) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 738665112659066888) (lf 7315726437) (lf 7315726437)) (lf 878287698908119056))) (node (node (node (lf 1105927) (lf 900827140743299136) (lf 1105927) (lf 1105927)) (node (lf 3825606665) (lf 9371909846634584522782) (lf 3825606665) (lf 3825606665)) (node (lf 40136939708425) (lf 1130481581190922252) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577312605488510992432) (lf 8781532965983954173972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7527046286980775231620) (lf 85771570872336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 8855301942174068244526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353737) (lf 936838892849070116) (lf 132506252353737) (lf 132506252353737)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075))) (node (node (lf 5704491029) (lf 8265096187314162008080) (lf 5704491029) (lf 5704491029)) (node (lf 31339772698647) (lf 9371846809433940754486) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 108862053875782) (lf 6241820749) (lf 6241820749)) (node (lf 3440993) (lf 936857581124190278) (lf 3440993) (lf 3440993))) (node (node (lf 253981) (lf 8855446047466539712540) (lf 253981) (lf 253981)) (node (lf 12685058205) (lf 7896161338824648720460) (lf 12685058205) (lf 12685058205)) (node (lf 7047274535) (lf 882780298319167496) (lf 7047274535) (lf 7047274535)) (lf 1134986279256612880))) (node (node (node (lf 11208417415) (lf 1080973869248479267) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 7379517379178834346028) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399305) (lf 1062934733606715404) (lf 14027399305) (lf 14027399305)) (node (lf 13724936101522781798452) (lf 747680005273993238) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6420178585566483398790) (lf 6420241635954756255760) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62126769446957) (lf 8855392014166615818286) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 1130517866820010022) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326247) (lf 91266444886054) (lf 3326247) (lf 3326247))) (node (node (lf 5838921751) (lf 8264852999531353325596) (lf 5838921751) (lf 5838921751)) (node (lf 855784546461073558) (lf 8265042170506912530496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376054815) (lf 1071986464089030764) (lf 6376054815) (lf 6376054815)) (lf 3309933)) (node (node (lf 532497) (lf 7895990176750040891422) (lf 532497) (lf 532497)) (node (lf 12953575583) (lf 131955757547606) (lf 12953575583) (lf 12953575583)) (node (lf 16040943787) (lf 8707800026287440527368) (lf 16040943787) (lf 16040943787)) (lf 1080971123422527516)))) (node (node (node (node (lf 1335429) (lf 1008913529518686238) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 105563719991326) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 1130480481410842632) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 6051207674188580175886) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 16107044931) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 8265060173910305767468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 137998239694862) (lf 114912724033677) (lf 114912724033677)) (node (lf 114852565098911132447113276) (lf 1071939182069088278) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5435957257) (lf 7527082309176361648144) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564863632) (lf 8855337974269622157364) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1761481) (lf 96767426068528) (lf 1761481) (lf 1761481)) (node (lf 3547567) (lf 891809490222497840) (lf 3547567) (lf 3547567))) (node (node (lf 466965) (lf 7379517370382741323804) (lf 466965) (lf 466965)) (node (lf 1548443) (lf 9371909865326282195008) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 6493929528659879837704) (lf 1876163) (lf 1876163)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 1080971124496269356) (lf 4630683653) (lf 4630683653)) (node (lf 3825606695) (lf 116558836432926) (lf 3825606695) (lf 3825606695)) (node (lf 1630279) (lf 1130511267736879112) (lf 1630279) (lf 1630279)) (node (lf 1144045712696983726) (lf 7674584206371291693076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95117487743109) (lf 1135039055815114819) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510375) (lf 8264952088618760306734) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750363153) (lf 1130533258909286422) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089185) (lf 792723702155706404) (lf 2089185) (lf 2089185))) (node (node (lf 936845489248256140) (lf 112159850332176) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325255864341) (lf 9298239976024551850036) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 891820483057057819) (lf 1827019) (lf 1827019)) (node (lf 3244369) (lf 1062963868517138488) (lf 3244369) (lf 3244369))) (node (node (lf 990895282651873428) (lf 112160655638556) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389140541) (lf 8855446071655795523656) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 747672308692598792) (lf 7852630117) (lf 7852630117)) (lf 783715955024183312))) (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606016802824) (lf 9298239963929923944478) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194321) (lf 8707800032884510294036) (lf 16175194321) (lf 16175194321))) (node (node (lf 25840603750411) (lf 9297861653864642740240) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288719405) (lf 8265042160611307880494) (lf 3288719405) (lf 3288719405)) (node (lf 1080987069898653896) (lf 1130533259848810532) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 3449251) (lf 8707800041680603316260) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283283) (lf 9371954874934276915216) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 9371864823832450269238) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 1130534361642156102) (lf 15101305037) (lf 15101305037)) (node (lf 3162467) (lf 1071965570348154950) (lf 3162467) (lf 3162467))) (node (node (lf 253969) (lf 6715389548831227346974) (lf 253969) (lf 253969)) (node (lf 16980091037) (lf 9371900864724097204300) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 1062924286098341896) (lf 16040911047) (lf 16040911047)) (lf 783715955829489692))) (node (node (node (lf 1122313) (lf 13691543628) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 9297978762848117375020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772246155) (lf 738675560569667598) (lf 15772246155) (lf 15772246155)) (node (lf 13798732086116386390070) (lf 792716005708529686) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1187857) (lf 94567664025616) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 9298167915131978907694) (lf 7583703057) (lf 7583703057)) (node (lf 14295916693) (lf 1130533259983028262) (lf 14295916693) (lf 14295916693)) (node (lf 3440941) (lf 936839988938145830) (lf 3440941) (lf 3440941))) (node (node (lf 100615985488007) (lf 6641602571436743295004) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 7822338327135587500096) (lf 4362543159) (lf 4362543159)) (node (lf 17114587351) (lf 6493884492663606050824) (lf 17114587351) (lf 17114587351)) (lf 3408241)) (node (node (lf 319523) (lf 9371729702649489375262) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 138553498501216) (lf 17114325175) (lf 17114325175)) (node (lf 68727060930637) (lf 8781713103371979554824) (lf 68727060930637) (lf 68727060930637)) (lf 1144000075715338268)))) (node (node (node (node (lf 1335431) (lf 1135014319085289502) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 8855301933377975222302) (lf 6912598055) (lf 6912598055)) (node (lf 46734412161093) (lf 698140414741495816) (lf 46734412161093) (lf 46734412161093)) (node (lf 110621361578709332567834670) (lf 7231862345302922264590) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 42334217707533) (lf 16913031292) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 131952938975276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 792718756500865044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826975227999) (lf 7305658340891777351716) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 97316511015053) (lf 7527091316375616405520) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691405331) (lf 8855355988668131672116) (lf 3691405331) (lf 3691405331)) (node (lf 1843401) (lf 108862053597240) (lf 1843401) (lf 1843401)) (node (lf 3260741) (lf 8781587024572645507120) (lf 3260741) (lf 3260741))) (node (node (lf 253979) (lf 7527136358968959959068) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 9298239982621621616704) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 675614717875765256) (lf 1892547) (lf 1892547)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 918829986596020270) (lf 11074084997) (lf 11074084997)) (node (lf 7046897703) (lf 138549069316126) (lf 7046897703) (lf 7046897703)) (node (lf 1035945575462789314) (lf 85221278810120) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129856946225) (lf 8707655917696434176020) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112711552868493) (lf 5829873768000938803216) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 7527091332868290822190) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396716465226405969936) (lf 792723704772952100) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2072817) (lf 90166933258276) (lf 2072817) (lf 2072817))) (node (node (lf 10134659219) (lf 9298077826646756917264) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 8265006136212335362102) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 107762542248004) (lf 1728667) (lf 1728667)) (node (lf 3408215) (lf 7785480248) (lf 3408215) (lf 3408215))) (node (node (lf 2080563215) (lf 117658213859356) (lf 2080563215) (lf 2080563215)) (node (lf 4094009373) (lf 9372026963314640552008) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 8781397851398063046664) (lf 15906676933) (lf 15906676933)) (lf 900827137522073616))) (node (node (node (lf 4765048839) (lf 963877535526600768) (lf 4765048839) (lf 4765048839)) (node (lf 7181033515) (lf 95669054717996) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614661) (lf 137998104985612) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175177905) (lf 6493992586751244533782) (lf 16175177905) (lf 16175177905))) (node (node (lf 9961448981879765196806) (lf 6641539514444890226704) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362477615) (lf 9298077843139431333934) (lf 4362477615) (lf 4362477615)) (node (lf 8855446076609772716176) (lf 792724804284579878) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178765) (lf 1071946878650482724) (lf 3178765) (lf 3178765))) (node (node (lf 810733704834072708) (lf 6346391615862070296604) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 139650191573046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832803997) (lf 1130533262801600592) (lf 14832803997) (lf 14832803997)) (node (lf 3342691) (lf 1071986461069115496) (lf 3342691) (lf 3342691))) (node (node (lf 6509813777) (lf 8264916051025648255006) (lf 6509813777) (lf 6509813777)) (node (lf 8523358271) (lf 9298167931624653324364) (lf 8523358271) (lf 8523358271)) (node (lf 7584161865) (lf 7674728314962298044424) (lf 7584161865) (lf 7584161865)) (lf 900827138327379996))) (node (node (node (lf 110510650499207) (lf 1080976068271767619) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292645) (lf 8265006130714777223212) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 85221681070094) (lf 59928820162629) (lf 59928820162629)) (node (lf 1040507) (lf 1062931982679736342) (lf 1040507) (lf 1040507))) (node (node (lf 44531361898509) (lf 9297933711458680799248) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783057) (lf 7084369478396991160372) (lf 106114751783057) (lf 106114751783057)) (node (lf 990909030104334484) (lf 96767425577008) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3391797) (lf 8781713119864653971494) (lf 3391797) (lf 3391797))) (node (node (lf 819742003734659206) (lf 8264916049926136627228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 9298077853035035983936) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457348688) (lf 6051171642093026263048) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3228021)) (node (node (lf 1368227) (lf 7896017198347805163550) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 139654889193596) (lf 1581121) (lf 1581121)) (node (lf 68726792233005) (lf 6493992581253686394892) (lf 68726792233005) (lf 68726792233005)) (lf 783715955963707422))))) (node (node (node (node (node (lf 90119) (lf 918841536971112478) (lf 90119) (lf 90119)) (node (lf 6778363941) (lf 7527091324072197799966) (lf 6778363941) (lf 6778363941)) (node (lf 12953559217) (lf 8855446079352376918102) (lf 12953559217) (lf 12953559217)) (node (lf 139104127590573) (lf 738667311682322444) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 109960357789828) (lf 1144026463994478659) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390243469) (lf 8265042159511796252716) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 1130517865209397262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056427) (lf 8707745990788493377558) (lf 2056427) (lf 2056427))) (node (node (lf 1140957193) (lf 7527055287578597376016) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 105565196386356) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134423) (lf 1130512369932877872) (lf 14430134423) (lf 14430134423)) (node (lf 3391803) (lf 1071953475719856176) (lf 3391803) (lf 3391803))) (node (node (lf 188437) (lf 8855220867485170778140) (lf 188437) (lf 188437)) (node (lf 516147) (lf 138551351017536) (lf 516147) (lf 516147)) (node (lf 827427) (lf 666607515399782408) (lf 827427) (lf 827427)) (lf 3252619))) (node (node (node (lf 1597587) (lf 918828892922937388) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 112160789856286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 1130494775062216712) (lf 112713432342661) (lf 112713432342661)) (node (lf 140203773485231) (lf 8781388847497343172622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321394720907) (lf 1080981571400237142) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060943) (lf 8855401020266358947884) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 1062934734143586324) (lf 1712209) (lf 1712209)) (node (lf 115457101795695841518534718) (lf 792723698129174564) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 97316510998665) (lf 7822284257551779889168) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (node (lf 778267) (lf 16845176888) (lf 778267) (lf 778267)) (node (lf 3293511) (lf 936856480001851448) (lf 3293511) (lf 3293511))) (node (node (lf 1269899) (lf 9298023790048298139676) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9371864833728054919240) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 738665109437841416) (lf 1990819) (lf 1990819)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 963869282075697204) (lf 11074183301) (lf 11074183301)) (node (lf 3825508361) (lf 9371900839435329765406) (lf 3825508361) (lf 3825508361)) (node (lf 1646665) (lf 137997837041672) (lf 1646665) (lf 1646665)) (node (lf 62129722695729) (lf 7305793440084505690132) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7526974222789667537028) (lf 7084252365015470014480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010555477762724118670) (lf 7527136368864564609070) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724066449) (lf 1130511269615927332) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974465) (lf 882795693897973796) (lf 1974465) (lf 1974465))) (node (node (lf 7748434236364146507923) (lf 131951059927056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 7822320307239519846454) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510321749) (lf 1130534361507938372) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 936856481612562500) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459926) (lf 8265096193911231774748) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559197) (lf 131955086458956) (lf 12953559197) (lf 12953559197)) (node (lf 7449944167) (lf 792708308187611144) (lf 7449944167) (lf 7449944167)) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 918844288233209928) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 8855247897879028072492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 1130517865075179532) (lf 14027399365) (lf 14027399365)) (node (lf 68727329415253) (lf 738672809240461334) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 96217938927759) (lf 8264852992934283558928) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477613) (lf 138550143057966) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 1130511269750145062) (lf 14430134419) (lf 14430134419)) (node (lf 3490077) (lf 8781442903887011250214) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 7379409283991684235292) (lf 1237015) (lf 1237015)) (node (lf 104465887019158) (lf 9371954895824997842998) (lf 104465887019158) (lf 104465887019158)) (node (lf 8523620447) (lf 138004682096744) (lf 8523620447) (lf 8523620447)) (lf 3359083)) (node (node (lf 4362313745) (lf 7084333437505344225310) (lf 4362313745) (lf 4362313745)) (node (lf 8523341855) (lf 131955623329876) (lf 8523341855) (lf 8523341855)) (node (lf 15906726091) (lf 8707754990291166740488) (lf 15906726091) (lf 15906726091)) (lf 1008895937198424092)))) (node (node (node (node (lf 1106053) (lf 954849988058832926) (lf 1106053) (lf 1106053)) (node (lf 810742502000967812) (lf 9371765731446508404766) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 9372081019704308629600) (lf 614467) (lf 614467)) (node (lf 9298240007368015970476) (lf 936825693676175372) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9597722763) (lf 15033172035) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 112161729380396) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1130533258372415502) (lf 112713566560397) (lf 112713566560397)) (node (lf 14020088513050675347516) (lf 936831192845123606) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5435957261) (lf 9297942718657935556624) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 109963242962996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761493) (lf 138000521297968) (lf 1761493) (lf 1761493)) (node (lf 3408193) (lf 882802290967740464) (lf 3408193) (lf 3408193))) (node (node (lf 466967) (lf 98966515908636) (lf 466967) (lf 466967)) (node (lf 1564861) (lf 9371900858127027437632) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 8707529810309797806088) (lf 1892581) (lf 1892581)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 13087637548) (lf 1409392645) (lf 1409392645)) (node (lf 3825524773) (lf 8855355976573503766558) (lf 3825524773) (lf 3825524773)) (node (lf 8412634141899923931268) (lf 137997836550152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080995317913796782) (lf 7674521155976508391444) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479093899) (lf 1144037461594194016) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957880799342247591950) (lf 9371954890327439704108) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750395921) (lf 85222218334230) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114833121) (lf 792723701350400036) (lf 17114833121) (lf 17114833121))) (node (node (lf 792713258540826760) (lf 9371810759746200797200) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412517) (lf 8855446060660679245876) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 138004682096696) (lf 1810635) (lf 1810635)) (node (lf 3490125) (lf 936857579513495608) (lf 3490125) (lf 3490125))) (node (node (lf 103914386137229) (lf 8855337961075482624028) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575925) (lf 139651399532616) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 8707601867903835865096) (lf 7852597349) (lf 7852597349)) (lf 711647910458277904))) (node (node (node (lf 1006706695) (lf 918839882200670272) (lf 1006706695) (lf 1006706695)) (node (lf 7046897713) (lf 8855446048566051340318) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874311) (lf 738675560435449868) (lf 57729796874311) (lf 57729796874311)) (node (lf 13577312605488510795824) (lf 7674737328758622568468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7527046286980976582788) (lf 7822122127965194256400) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715618958) (lf 9371810776238875213870) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085524113) (lf 90170356203556) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 891802893152731172) (lf 3293443) (lf 3293443))) (node (node (lf 5704687637) (lf 8855391997673941401616) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 138001997692998) (lf 8389369941) (lf 8389369941)) (node (lf 3473761) (lf 8707800060372300988486) (lf 3473761) (lf 3473761))) (node (node (lf 2080612369) (lf 9298167905236374257692) (lf 2080612369) (lf 2080612369)) (node (lf 16980091061) (lf 8265096220299510841420) (lf 16980091061) (lf 16980091061)) (node (lf 7449927751) (lf 891787497708126216) (lf 7449927751) (lf 7449927751)) (lf 1135014318145765392))) (node (node (node (lf 13355901063) (lf 1080973874818842696) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 7527091331768779194412) (lf 59926672416781) (lf 59926672416781)) (node (lf 936859236700815496) (lf 1130533258238197772) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13724904574675183108148) (lf 792716001547780118) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 711647915559436422) (lf 6715389541134645952528) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62125695672337) (lf 9371900848231422787630) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308438262509879364) (lf 91269867831334) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3457321) (lf 1062940778772758566) (lf 3457321) (lf 3457321))) (node (node (lf 100615985488019) (lf 8855148809891132719132) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 8855337980866691924032) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523603999) (lf 1130534364192292972) (lf 8523603999) (lf 8523603999)) (lf 3162479)) (node (node (lf 794641) (lf 8264925058224903012382) (lf 794641) (lf 794641)) (node (lf 17114341567) (lf 138552827412566) (lf 17114341567) (lf 17114341567)) (node (lf 1941613) (lf 8781587002582412951560) (lf 1941613) (lf 1941613)) (lf 1134996726765027356)))) (node (node (node (node (lf 1597573) (lf 1080950779504255006) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 7822284265248361283614) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 698136016694919176) (lf 1663171) (lf 1663171)) (node (lf 62129856929839) (lf 6125057700878335901710) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13624270987) (lf 16107724912) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 8855355984270085161004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 698140415546802196) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484285) (lf 6494001601647080685604) (lf 16980484285) (lf 16980484285))) (node (node (lf 44533509398537) (lf 98965710602256) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 9371846808334429126708) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 96767426084912) (lf 15101239497) (lf 15101239497)) (node (lf 3178821) (lf 8781541988576371720240) (lf 3178821) (lf 3178821))) (node (node (lf 3825377289) (lf 100066027552796) (lf 3825377289) (lf 3825377289)) (node (lf 2056381) (lf 8855446067257749012544) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 7231799291609604079624) (lf 1876131) (lf 1876131)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 1135001675037114412) (lf 4630814725) (lf 4630814725)) (node (lf 3288653833) (lf 117658348077086) (lf 3288653833) (lf 3288653833)) (node (lf 12027736550504451858498) (lf 891787497707888648) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1974385) (lf 738671709728833556) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 1135039060579942512) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524510351) (lf 8855247898978539700270) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 137998776565782) (lf 62128917192721) (lf 62128917192721)) (node (lf 2089153) (lf 882795691481956388) (lf 2089153) (lf 2089153))) (node (node (lf 936845489248256136) (lf 7822338300747308433424) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 7379562420672666271798) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 891820488761327684) (lf 2056415) (lf 2056415)) (node (lf 3375445) (lf 1071971067906097208) (lf 3375445) (lf 3375445))) (node (node (lf 990895282651873420) (lf 8265060165114212745244) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 9298167929425630068808) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 7231871349203642138632) (lf 7315693637) (lf 7315693637)) (lf 864770297789153296))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786848202788) (lf 9372026940224896368670) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 44535120437257) (lf 792718755963994124) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194289) (lf 8781587009179482718228) (lf 16175194289) (lf 16175194289))) (node (node (lf 25840603750407) (lf 9371648630159615164432) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416622125) (lf 112161863598126) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229187940496) (lf 1071946881670430756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3482023) (lf 8781587017975575740452) (lf 3482023) (lf 3482023))) (node (node (lf 99516339626117) (lf 9298239956233342550032) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 123157516910646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980386013) (lf 114359612014672) (lf 16980386013) (lf 16980386013)) (node (lf 3195235) (lf 1062963868517335120) (lf 3195235) (lf 3195235))) (node (node (lf 532511) (lf 7084324430306089467934) (lf 532511) (lf 532511)) (node (lf 4362592311) (lf 8265105227498765598796) (lf 4362592311) (lf 4362592311)) (node (lf 16040911015) (lf 1071931485487300616) (lf 16040911015) (lf 16040911015)) (lf 878297595318222876))) (node (node (node (lf 139273) (lf 13691805772) (lf 139273) (lf 139273)) (node (lf 90673421184014633310388236) (lf 7527136367765052981292) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1053954476615417994) (lf 1130494775464869902) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13798700558169410289718) (lf 891795194289520662) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 9346855575561) (lf 7822194185559232315408) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751783085) (lf 9371954891426951331886) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1071947981182058534) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457325) (lf 8707800042780114944038) (lf 3457325) (lf 3457325))) (node (node (lf 118208171532423) (lf 7527046286976412385308) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 7896125303430559924288) (lf 4362543159) (lf 4362543159)) (node (lf 14967038111) (lf 630578718380752904) (lf 14967038111) (lf 14967038111)) (lf 3457393)) (node (node (lf 352291) (lf 7084360459103108497438) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 139653010145376) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930605) (lf 6051171644292049518604) (lf 68727060930605) (lf 68727060930605)) (lf 774708756708950046)))) (node (node (node (node (lf 1597575) (lf 1144003926154002462) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 9298023791147809767454) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 1130485978969063432) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13503521126143666995246) (lf 7305649321597894688782) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 42334217805837) (lf 17046986878) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 139649520484396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 85222083723284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826975227967) (lf 7674593222366639472676) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 114908697059469) (lf 100065222246416) (lf 114908697059469) (lf 114908697059469)) (node (lf 7717969971) (lf 9298077846437966217268) (lf 7717969971) (lf 7717969971)) (node (lf 123159665344712) (lf 138001997414456) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293509) (lf 1062946276331290672) (lf 3293509) (lf 3293509))) (node (node (lf 221195) (lf 105563585773596) (lf 221195) (lf 221195)) (node (lf 2056383) (lf 9372026958916594040896) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 8707538817509052563464) (lf 1892515) (lf 1892515)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 13087653934) (lf 13221568645) (lf 13221568645)) (node (lf 7046750217) (lf 139648580960286) (lf 7046750217) (lf 7046750217)) (node (lf 963880284776317062) (lf 137997836943368) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129856913489) (lf 936830091722686484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293049477) (lf 6346382602065745772560) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458762415) (lf 100067235512366) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716473473078755344) (lf 1130500274499485732) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2072801) (lf 1062939679261130788) (lf 2072801) (lf 2072801))) (node (node (lf 12013707411) (lf 9371864802941729341456) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 8855301946572114755638) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056395) (lf 138001863475268) (lf 2056395) (lf 2056395)) (node (lf 3424599) (lf 1071986461069115448) (lf 3424599) (lf 3424599))) (node (node (lf 86441664369572064459407374) (lf 123155772080156) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 9372081006510169096264) (lf 8389107757) (lf 8389107757)) (node (lf 15906676901) (lf 792708304966385672) (lf 15906676901) (lf 15906676901)) (lf 918841536031588368))) (node (node (node (lf 9597689991) (lf 1008913531800387648) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 8264925065921484406828) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 882790748511567884) (lf 13490512069) (lf 13490512069)) (node (lf 132507057660081) (lf 738672806019235862) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87420906365067) (lf 7084261372214724771856) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 116559910174766) (lf 3288719377) (lf 3288719377)) (node (lf 5839167571) (lf 1130500274633703462) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 90167738957860) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 6420178592157042720796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 8265096208204882935862) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 1130534362313244752) (lf 14832738461) (lf 14832738461)) (lf 3178857)) (node (node (lf 6510092319) (lf 8855211861385427648542) (lf 6510092319) (lf 6510092319)) (node (lf 4228309039) (lf 9371954907919625748556) (lf 4228309039) (lf 4228309039)) (node (lf 13282160193960349040712) (lf 882780300735184904) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 918841536836894748))) (node (node (node (lf 110510650499205) (lf 1080976073842098252) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577771) (lf 8855301941074556616748) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 137998239203342) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007723) (lf 1071939182068695062) (lf 1007723) (lf 1007723))) (node (node (lf 1140973577) (lf 9371720687753653223440) (lf 1140973577) (lf 1140973577)) (node (lf 132504104607919) (lf 7379517383576880857140) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 138000520904752) (lf 1761367) (lf 1761367)) (node (lf 3424565) (lf 891809487940681776) (lf 3424565) (lf 3424565))) (node (node (lf 963857191810515078) (lf 9297933718055750565916) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 466997) (lf 116561118134336) (lf 466997) (lf 466997)) (node (lf 1843423) (lf 639585917635510280) (lf 1843423) (lf 1843423)) (lf 3277173)) (node (node (lf 1400995) (lf 8264952079822667284510) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 8265105231896812109908) (lf 4362592313) (lf 4362592313)) (node (lf 110016824881924623630630988) (lf 738667308461096972) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 810734798842003486))))))
set_option maxRecDepth 524288 in
private def p24079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16403181a9207b176474fc4651f69016673280591d3d40b609080809daf18e42ef40599b5601640d4806508ca36ac82590489d8b17547da4e058bca1822666d02d08711d5e2de903c835306a48318eba83533b4c7668dab1d3e018c82b8e9f206a3aec6d58e350076018c7698ecd0b961034666875720d63ab4825808108d603d409381211d8a38147108033011a063c76b81a91cc940d60ca8eba8ddb1c2c3764ed5811a036238cc03b2075108623984a083531c8c393878d0e8e1c6436f8765206a10842ef80cf202e11e424186370352158476a80a104d2183a372c7250f0e1b9406c506b849e3b4a3abcdab1da616ac2d88756a0d306ac0515067824203ba832c03f08d60daa82bc4470896415a81dc063010d3b5e0fe903b2072089c2eb8ed6a0c708f4769506186a214045a44dab9da636ac1298eba8c27157c30947398f261ce282fc0711f49108e20584229db317a476c505d8b9610e281dc2bd2075416e0498542a0b301ac22244f589ea150a3b4c78d0ed1415e7629055807e021a3c5c5b909da19ba371c78b0dc5414e13785b709064102382c79f0e0a0e323abc7571fba3b12828c03b01053e860fe8fa0a09f00ec040504d81c200a2825c03b010d41260c38e348863104c21850478872036c8118724a08b15740d950438b2218ba81ec413008a40f23abc4fb0eae3b12820c5e10c0140fe2ce859f005140f624c842e892f125c2478542a0773b5c81cc5cf08713b6615b827f012a099a3abc5b91db11c7e3c687570b191b46368871e8f071e2c3c150378bca18ba81ac4eb09f6108c762422983fa08a2819c3fb206315e40e3502f89f6057a816cfa30e4540ae39385df0e8e1d92814c0711f59409e2e8850108750dae030808686d30da41cc836aa04b00e408d9000a0471e1c37250218026003c0be4441801e05fa21ec41508790d260358440868f0d241c883469f4301c47d0501f876a0ebc1d88a68830b00e40408019019106060c2801b030140760fd8043041d406e09e815c8c27008405786328c1f184c2c8860e813b19ec2a8809d1eca17f413c90198f2e1bde3bc86f6a02f06cc09e8632a02b096c15842178b82085a0e4c395071e15cc0e45013813a384a808c1d503da2872807c3f106c5403609e817ea017163c2c8862ca0133ccc79b86391e693ff60f78ffca00f12dc2588bc49ffb075451c4f6f856219f47b746f39ffa1bca802c13d02c5400e04780f0a003023c0644fff83de07b45c14f199e363c7431c8f189fb70e347ed878e9ffb1e4c3d04f7d83463df42a14ff982a63fe27fdc1d503de293a38ac1ef1ff51c263d4838d0e2a1c221acc3590f461c0e3c487029ff707540f0896c9ff315740da4ff783aa07bc0f68a1a836f06840db416183de05827fac1ed03aa07844b24ff3811e031a7f8c1a70342031a7f7c08f01dd3fb60ff826100513fae1f584089fd300742d4477f8ba610e620684388ee31dc43bf4fe786420eaa7f2c04902bd141e0fe85d70b5105160a2850709d13f8e15189089fc31c843984cab88b6113c61c43319a620cc465544ef89de3f7e3ca873b8f121cea7eec41308d600fc2184fdb8f3e1c12706c3d908051a3e1da868e9337102c2104437881a10da390c78b0e41259e4cd81d712cd1a3e33d868e992f041c08a81131c19306e64b8c1d030e306a64bc193031a325a7ecc40b0b6211542104fd78c5e097c1d540cf827a057a065c0cb0022033a7eac55b084a12727b2c3bf0bfa1a4a0e3c1a3038d05962a885f51ec905860f081ed1345022e0b0801302c90226045800f01113f4e03080889fa301242164fcf812612340644fcd9ec61d227c5c2f71f153f2e0fe82269f9307f42ec82269f8f0c841b24fc58092058a7e1c13d03051aae34186aa844707f41114fbb882a3eea3c0c41303f6012c014476f8f161dba368c6d10f013f066498c910a853efe2e0804b085d3ef63a3871e9f771424230843e9f7304fc1d54099834e02627dbc415087d3ed620a84409f6717542ec82c89f5b10547d64fb18b7e18327d7c5e50c5508ae341822b0bae1aaa7d6c5d908813eae0fe822a9f5304f40be46e78ab21b9a7d3c15902a600a2222c41508893e9620a85d908893e760d08f9c8dc31e1c3704f9b83423e6a3b5c7870ed53e8e3c687189f4317641144f9f8ed61e1c38d47418f261bca39fc7530e811b5636a873e9f2b06847ca4f9d8abe3e6e1e381b69ebf157c7af4f958ac23e527ccc7190f1a1d827cbc1a3034e03ba7cac3d5036d3e4e3bb8f918bca182a3b9c7730c9d3e3e37f87890f291e762cd85a10c551dde2c785910c551dce3ce879f0ee51b5e36b87769eeb0ef47ba4f8d9ec61e3a7c5c3c508113e2606081b69f0f07fc10083aa9f0b097c14d4f839ee2100a7c0c3b507622a2a7bfc0eb03913df60a281c68dfb1e4c37e4f7b882e10642a147bb8f7a1eec0144f7989be14127bbc5f704f13dd62a985f70d2526c61da83b313613dce12f83cb07553dc63c8870e8eab07b44984633836e06cc1e681628c6318c42cc86328e271ea420186db8db61c4a366c6cd0eaa16327b7c6a51edb1e9437dc7790df53dae15887730df31e7c37c4f69827a00a27b3c1a303913d9632786930eea1e463c987908dd31e7c3744f638f3e1e727b0c3c308113d7e0d080c30dcf0f440db46d98db21b9a0dac1a10369) (q (ReplayFast.packedGroup 6 0x3b1c3cf805700b2103402a8063088e1e3476e877f0e461c943948fa3204600bc3e08ee0805f111c09386d31c0e00bc019847f0b0d1f0602b840d12861f04280802f1ccd1d9e3cf805700b2015403186dd088e172c21c87230e4a1c847d190230ebe38042d88e630bbe192c31f87671d66175c7e58e37054238c402980dd1cba06ec8064e0180b2015c22385cb08721c9439a80631c021304325863f08d63aa43c68eca9c0311ac02c84470b96015c21c87210ebe3b0c392902300c63adc7648e5f1c2a049c70081d91da9397e1278ea89c2b01643c6865d1d9618fc4a34e098b3218223b3c0630f1a1d9c704479f8f3e39a41698f889c070244133405380a638523cfc6dd00b2380c081879e9c071194767479f8dba1e7c02a8063088e01642328eab0f1a1d9c7688e030c7e3336731847f1999396e7cc85de80ab01543c94e37806a108c2768eb49c4b41b47314e15837a03726fdc47f1bee049c23c847d030a0a347124df988fa3f62666d06d09791e7e2328e148da740e476a8e06857f00d4081808d08fe41a202ac0551bf10ae61fa83aa80ab39a436e844700b211ac02a8cb919763a8474e8e9b00ae172c2d8810308721c8c39287211f46408c3af8e631d86177c6fd8ea30c6e18fc093828d061e0c5475282a105720afc20380dd075606ec81a8143027701840bf4055888e04ec369810300aa3af42e9c18f1ccd015602e87210ebe1c9481180550ba63b0c11e8eb7199a397c75f85b101ba0a342ef82a10c6e049c18746d380ba1c948118729081a01540fa80610ece1e7c666823d005d04ee72d8ece805f01843b38e07011a03640dd817f201a04ec71b802f0da53efe1c981b69d8716b432285de9cd3119436e4e178baa111270ac46b1d8537fe1fd86e58af23d9a36ec6dd205a3efc70a46dd8dca018c8168fbf0112021c01f8039007603d422180591c2e1b72666cebd1bfe333475b415582aa051a731c0331fa1385670b8e148b7316e42114e17975205b40b58b4520ea288a372c6e51bf3385c711823d1c351b963c98089024e03d482b902d1f7e37e40298e631cd23a8481a8dfb0b9602343724e699f7e40b482b808901ea37e40938e6300ba1c948118053208a0364046818f1bfd398e7678e9d1cb708f475c4df98112049c07a9057205a3efc02c8e631cce396c8378df900ae017401f808d0e4a408c39a80d903b2130425d864508f23eec7345045a072397c11e9034a05b415c02c8fbf205a063c82245d38b9a174c767507b849e386283cc3c7036941de1f681c2a0eb0fcc0e150738646051a730c06301091e4e3c98ebd1d3208e47534e2d8abe06ca2c3c58713351b9637284388dbb37e47318e611c5a0234019847f00ae028c36e86e10e421c6c2c24ccd80663f442e58ccca0e3018c3c6506f9bf2399c7318e610b96015c0198ccd1fa141b639a871a9c5b38b46fc506b8ae60712716c1ab1c59418e3af85dea0af01947db50538af2072a824c47301314116733844f1cc540e60de8e66a06b06f472d4e5f837a397a2c2c99b0b0a10e27dfc06106d6004c0c1817f07e6016401f80391f7e00ec7b3852b0ae606cc5d581e513513e267c48eb89f7f01847db8fbf1d9e1154761502d9d7a113c75c50279fc2130280bc64b0c863b727e8c47f1fb13efe22784491d8d3eee2de842e9f17192c3248eda9f133aac1278ece9eff029c0144f77832a38da7bac3f31ecb15cc7b34ed996d2078c0f8837d13522eac5878ed38ab20f340db4e658ab206ca3cfc103021e37da3c9c7931d5e08d47504793847a093c74b478d857a1e262eb8fca8887176422147878342405a0b2c67b02c918ce0d08632813b0efc04e422b83fa08aa3bcc3bf1eed10fe209843e8ecf00e4732475d80be40b23adc63d20a51d6620690268ea719ec7b247518abe3e2234ac67b0d2906b60cd81ac883f102c20f41bf833a06fa10fc1f5043d10ee206843a8e8f0fdc7bf46a18cfa1a82353c67d0d4d1a8e33e86a28e8b19ec7ba46918cf61a42349c67b0d251a9633e86a48e5f1d4c3a8470b8ea61cba369c70b0da500363a3800c8e4f1d1c393472d8ef21cb2377c7790ddd1bfe3c486fe8d9f1e4c367438d8f260e32395c7930e55178e3cf85e28a531e7c29447018f3e1c0239ac7870e691b7e3c686de8bc71d9c2f1458d8eba16323a1c75b0b191c1e3ac858c8a531d0c29446cf8e8a14a21c6c70707190036367800c8da71b4c0064ecd834241123bfc05720710d2620a8348842f07ec10b41458832051202ec05d0efd3aee2098fd09d5b0fac7c54e3580de3eea373c1a10dcd051e0d2814684cf07fc133422583fa089223bc41708ed06c60d081b0836706840d941b9834206e210ac1fb042908460fd8210842707ec109442d882610b2219c4130865110e20a84428657080419544e9883213a2107c1fb041d07160d181c48397068c0e541c38346070a34cc6810d3110be209842e8857104c2154e2183fe3b626d5c4131f7d10fe24a842e83530e841cd836480b310fc76681a900ae38846d58ed300b20484756824f1d7501666d5805900c2020401d90351c69089e014859d044d3f4e0908fd29ccb049c040443f9cca10546d5805900c2142421f503d81be00a2732c4651b550a7e03181fd0576089a14cc29907260a7a02cd0491b5601640318e6500b640f476650499b56) (ReplayFast.packedGroup 6 0x106c2518c3318ae344424190a7072a0e9c14d8977217330a465e824719f925de0d08977007606ac64e50b783461492619cc33214e42dc620803d215a334a85bcc331f7b09446b040fb811a03ec0524a91834242e2276c4ed15211db63b68fbd133530ce61990b7217630841288ccea17742dc1218245187942de61990b7215f42bc62750b78a661504853803f09460e541d3829b186642a401f90bb216e331285dc03f048a2a3c2418d3ca17306ac4bb4c338a6615040d381a50f02128c853803d072a0e9c14d8c33182609446344c3384de30cc85bc483151d30ce61982511a7942ce1218c40a15342cc8548c6ca16709ac1378cd2a14f0e541d3829b0a82069429981a7214e344462b90b9197a09c485b90b3094542de65e8271034a069c85b8481090634246808413005207f42cb8cdd085e11a41188c28a1730e541d3829b216b06940d390b8a14f429c1ca83a7053606940d390b504da09bc62790b9842607ec2ca8028a16b0e541d3829b216942de0d281a7104e20ac01450b5834a069c416882f005142ce209882d005142c68588245047232e2858cccf045a33ba855c1231f2d429e1ca83a7053606940d38c6d214e00a40fd8cd304d620b2853c395074e0a6c8558cf3214e08b466950ab834a069c0fe80290b2a42ac856821319a542b61228d60a15714cc2a08413094642ac136882b215a42be1228c68a15b104c24182451a7942ae2ca8413215609bc415848304263312855c213189d42a61368c4ea14f165410950a58aba025c0478543072e06da851cf9500820b3a84ec17102ee00a27efc3f30aee05e40e34f478aca159c5ca4deb87e605d40e1427b818206e213bc27b070a09da511cf471bd611347a645259446075c29244f38a9e19ac34a8fdf09be13ca292c52516d10b3e2b0909c85970b3c1cd82ca8ea715244b38752a1430b5412d8278a13f02ec7ca509d87aa06d216cc0bb0365027612d82d90139426e0348222a1330b6c12d85f9013e09e2847c25b201f086c1564bb9a01e1e525dbc61b15ab0f9c2b786a48ee717d42568772950f16fc10949338aa617dc36b86928c9b1544349452594461494363908f0d821b2435b864d03b22ed2326c1d503b224cc5438bb717720bac1df85f707ce15bc84b8ad504b6186c35287a10f4a1d0437d864ca12f0f1c84ac3eb05fa1022849c06d044542462df8210a11f288c0e689a8a11b086c15546d784b61e3c3cb86f90dee193636b82ad04ea08cc326508b8db206b2844c0bb1f39421e12d82db04f142162a88752a1070524278500f8e7613ca470c221201d1dd61dd866b0d2114964708a228a0b1cfc28244898ee6193c29284890ee941f605a907ca1030bcc201507f8c361a9283ec0a9005141ee1908344a0eb14d4250506f8b7a10c2834cf830d2141162018f710d250cee1dd833b0d2140f631283f9059201a4166502787a2409a81cc4e5028d40d61188ee4a05b088407282c6a04f156476e502381723e5280bc0b9036126b628989ac9fb305241a34fd180d200a27dac61b0ee53b462c98ed096db017c07949678f321cbc2be48e183ae07644b388e08c0b181405e829a92cf1b245d548e192ce23842ac8b6c8ee71dcc35244898e561222508c3e9081123867da89671dba238450881d5124123860eb81ed11c13ed61e283d112cf259c0f181cd14213e3e80c82749f130fdc7c4433b9f1e0cea7d6c15b03693eae2fe8a9c9f330fac1664f8b8ce61a8a7c4c0e71ec93dde07382cc9ed300f4043473f8e7e1e9a385c70b0f313b8623b85429dbb02e40db4ed5852a098c3044ed18b421822767c3e91ec13b2e023820e9d930844107858f001e3f2a763c559036d3ade0378fb69d6b019c7b44ea5827e0caa74ec577038d1b4e36982c502f203ca74dc06b1d8939a628a84448b7313b42dc44f980d213e2733c4050755387e2e08e1e9cbf15dc7b34133808604ca72dc045085938de2e0804b086538a613383aa8bdb17b41334e27828213a270fc04b086138762308fac9c331704233843f808a10fa2ddc5bb1335385619083669c0f163c7da4e038b820852700c3c5081237ee1cd829a9bef04b423680888f831704109479f850e084a3c4c06101011d9e01e820e8e5304b404446dd80ca119404344a580be020224fc49f0a5e1292369c2c50bae3eaa2e9c13d207a403227cc2c50f1113d61f9836680ab13e427a402f80aa018c01785d31f4a387a2e9c5d301ea00bc02a80630dba111c02c8081007e00e470e8df7022238643c68e271c46173c31f86978b62396c73145d3805e015471185d320e238641278e1a8ba700bc36e80591cd2387c711846b1c3a38a42238e270c7e386c2d885d10bbe1d8c39a84bd1bf641ea141c2830bd2380a2c3c03308fe161625e87330e623e8c3908584898304f47e244bb8c9618fc75942c186420d02149c147005103763b085de80a740ac21c402f80b2040c3cf805700b2015403186dd088e1d9c6688ccf1d7a014c0178eaf01ba020409a85870bae3f2c11483f10582174c1af8ee10756174421c87250e6a130425d86371f1611e414986970c1d161e76e9017204e1dfa06ec03b1eed014e3cf80570dba111c0178eaf00a610e42e88ee080a7015c02a80630e4a408c02985d71f960a840ec80dc80a7015c76e82a700a6037473381bb201a3dda017c6dd08d6))) (q (ReplayFast.packedGroup 6 0x129c2a081a10a66069c24d80cd050e344469e8d15196534f64068cf300c234de11b8c409a2b19b463681a70086068425385330a82126c06682871a223fc443a8ca7101a33cc0b38d05191a046c3ef8c409a0b0e9c1ce80d1054601cc163807d15a521d60328c41101a33cc3368c6d094e21d414382371a21329e6538c4108b63582653cca700ca34546a84ca78cda31b402181fb034a069c3c08029082a35042248d50901b19b463684a7101a018c43a82871a223ef46204875808615040d08533034e03343e0849a901b069c0d281fb0cda31b402180290a82129c0d1880d03421f9429987810936033414385951866085411481d11d9e215a336c09b10ea32343368d0519e519b6653866d188134861258d609a0b01a42768ca38576328a653c875191a026c0d381a300be419c27648759a0a310407e84a70a8214cc04d84a1074e0e540d0887500ca35446538d411a42313c14e846b1b5534860328d51034601f42928d15889e3582653c47f089224d403e8ba290eb341462084a70a8214cc04d84a1034a06840d38d151a8211fc43a8ca69a2b026c1d381a5072a06840d38d170f021f8443a829d013e20b2653c877136a00a401d81ab194d341669482531ac134060d081a319cb33744cf81d712d533760f181cd1429333600780f2999341b44cd4ca3834e068c64cc06901e53206109805898f308cc02c4c6991ce07344684c658aa60f043494c5f80e23f2262bc6f70e21313e46688f5013e24d2612c8e5119a07444924c1d834a068481747df99e619b611d8d28857f0afc3368c1700d230946148239187919b615f87df00da30740688c290cda0e541ce81a3025e06f42048c2d0802237a3f6c7050e911f7e0688c29074e0e7461282c7054619b40d081a3025e23040e688da8cdb0afc3368c57020e03e4614805f18f119b6089810d0202304c02f8c4a857f13b466e82bf085e19b23ebc64110dd11a62ca8597005110be2de803f08d210ba336c66d0fbe337462f803b007a1f5c15f866d048a313c64c87ed19ba19b40d1810d0356149403f8c648fdb42c470e87ec98cb0afc276865b1901317e15f8a9119b91fb61228c65089633223ebc7d70cda1f7e0fd81fd21611f5e63482bf19ba19b427687df0ca642ac62f8ca3074e06940d0839d034e16fc01e8215186600a43f682e105e61f5c3ed82c71d9e08a2651cccf04823492640ccdd0cda0e9c0d283950342069c46987ad05d600a445f803d0529317e0d58ca300762a4623680868fbf19b43ef8c5f1aca19b41d3839d059a32241538a9098bf0afc8558cdc952331a466e866d074e0e547e58c33007a0a54667826b14b91f7e67782351a490afe6728cdd0fbe07f468b8a91057e317c63ac44f08aa34da62fc2bf15221f7c62f85d71f960a843368d010222185466e81fd1a2e086463a8d371902172c02b8d0498eb069c0d287df03fa31d4014866d18be13e468081110a8214cc66e8d17093a11fc09a87be98eb19b4548864b0fbe33740fe8d171a0204446668d14857f19b454887df19ba07f468b8c5f09f234040d281a7082a00a401e803b1a2a398c38d86e1048a31d415f8c989a2b00f46324a918fbe15042998cdd03fa345c24e866d1a0204441d381a5072a069c69e847f1a2a1054014803d00760a546678ca304d62a4268acd171a7a06940d38d4d089221dc5d1893500fe00a2680cc690cda1f7c62f84f91896041466e81fd034a069c680803d005204d43e34d01848a313a62fcc5f19cb355c336824f1a41317e66e87df03fa13b40d281a718be16fc01e8215186600a41148ecf1a8933163f2880d03a2215a62fc66d19ba1f7c62f81fd1a2e0e9c1ca82950a8214cc24e8a8f18ca11fc8574c659a7a09146624c5f84d2345463281fd1a2e317c672845518d209ac6674ce583fa345c62f90af022209ac23f8ccf19ae38946804c6598ca09ac02c4c5f99ca317a6a2cd45207f078c42b400788fe001a6a2c1a10fc913ce0a784f29a2f06940d38413007e00a2675c4491a7933961358cc48fbf1f7c858866c98a70a8c41f47df99d6069c0d287810a8214cc24e8cdd0cda1f7c629823918d11f7e0d381a503f600f401487810fbe339411a8d188fbf06840d1847f0fbe07344034ceb99d619b411c8d569a2b00f485a4007889200cc25e85870e66001c36f80a49903351464084f919c9340632184bc99bb33743368d011a1309346924d05811a411a680cc3d19bb19b4128866d049e30b265ec24518410146028843a993b1794283466d9a1a19b466e8c29007a32f41248cfc8e3b082414a466d8cda343427687711a02069c0d2871d00521054682844b193a30a466ec25319f91c7638e8d0c993b068c23685248ee316f4233842f892610ba336cd0d034a069c33680290e3b07ec0fe8cbd04663372336cd091a1a315c2768541074e0e540d085330346104c2ca85a31a021274731847f0e3a1f7c4038771193a18dc3068609052a1a2468a84131a0216c42ca8215065a19b43328d16993b398c38d873508fe115408781d3098530ce0d281a7207d25de1548ad68a7b166430844eda14e30cc2768d01009600fc85c44ed9866315c68890a709da09c465e8047193a00f40c98c2889db14cc2a0841b094630cc62b8d110906429c1ca83a7053625dc0238c9d083614cc29e8d1509fa13b24bbc5330a82) (q (ReplayFast.packedGroup 6 0x32e62fb8a94996715442a989b6995f0c8c0144ca787963dcc7c383250b512a1e2af83cd150e1d440da87470c26328e0a88028991b06d464681b6993f0f6c1eb8a0a98fb0f6463e4c8d80820322644c1b7036a01048004c7d87ae2b0263cc325075531d60e38f6700ce03c2636cc791ded316e3af87210efd314e0228432989f00840c14c4b80c6088a212c425093531062bc83fb0d5530f60ad81b88d4315743504c3387e60eaa616c3f705a11e7e021879e98530f345434c218796056c06181b88c9b17d432646678cce1c7a27ac32109e930761e681b48c470f2c17d820b04be0a5a310c6210c4616a22c3c4490b0d1fa60d090a48da701b436946138022184a3efc3e520fd1dd62b28f788cff171c3f4460583aa1f7a279c3bb09e5178e18386048b7719fc2f1452787c2149a01bc0370b7516e62a78774806b00d42dc4c1387a23b72543c55d1f591d6602d875890eb0fb47b2475183421d423a3c1a30e8d1f0602587c0888701c422142178096085a3abcdab0eae0a52350c1b5036e023c7d345278ad63e2a1a9cf630d4a1a8429383530e091a8e28286a290bf3d9c292481585920b340478fd09027157c0db435d87f6414a1adc35d070e0d6a30ec5e10c391fa62d68ed68fcf01847e147df839a076446847b59f460a4222ec2a908b91b7e03380f289270a9c572445d86aa2afa15fc01f1fd10a462d8899a819711742498daa814301cc065829101420afc6148c3d051a32f2148c29104a6094467e42919a123432146c043052103de02580f68197032c03941bd81f2304a0d5c6df0355032e1ca83a3037a028406581ab985a06ac61e40cb851a0284065478b81e604c23c0c04918391b7e065828c8da31b443c5451183b207344df428d9a4a092c66040cb84a6032a07fc0ff020e312a0dec5bf01ee0a240238345042106ae12482531841032e61e8247199d02860d1881309da02840d58525037a07f40318d170196176414640cb902613b40de80630356068c29281fd1a2e028411480cb051b1ca4146824918ea0162146c7811aad032e031839d0746032a0dec0a1102613b40de41ab8142204c27681ab037b1f7c3f341ab9026028427680630342068c6518d0110be1ed423681a5034614440bf802f049232246ab81bd195d028640981a3102a06ac29280a11a0106ae03181fd1a2e0e741d187e91f42032e7d2850906cd0286232885f088e19742768cc100c607f468b8d19006e41c469681a11a3a028415d8ead18fa1dfc3918fa30b7611e40658c5b01f2313a050c4ed1982018c0fe8d171a3200dc8388d2d034e068c7e580ed061e30cc63e8269051a00ec3bf8c5b193e1c8c04680f903561b7c050485f80c60e5484a807f18663f2a40ac81309da1f7c6924813873a0e542048d008fd3349468e844b1a310a462df829104251f6e3ed81d103be1fa23edc7db03a6217a3e4c1a103461f22406c8030fa207ac40a47e7999e08bc67747df8fbe092411e8cb88fbf33041198ce08f931f2440181e70fa11f260e781db0fb51eee0d081a30f921f9c0e788128f6b1c540d081a3119a0734472478199d63532276c03d01ed11a60d281a708d106f60de810311c903de1448a8680e7358407b80731ab613b42368c4089db094c69440f781ee42dc2768c8d00d6017c3c044eda16e03dc2768cb300c201bc3c044ed81a21ed467984ed1a8203dc00780731ab60e9c1ca839d03461eec6208089025204b468882c705360a8c3e081bd2152274a3ddc7df0f6b42dc07b807100c61e066a88c4108a63582276c1a30a4a13b462084591ac113b607b80651aa2112c6b040f79ac213b407b8d41216e11640448c4081ef03dc62084ed0f02021207bc4ed01ee3e5c64640f7834e06942098781005207f467984ed101a31b46b083a7073a034407b87bb08a635447628d6d05a20aa43da4781834e06943c08cd31ac200fc1258c4089db20342768d6100e6356c0d281a7034604b4620852508b235043c0824b19a520366b080731ab60e9c0d283950342069c0d1880d025204ac620852508b235043c08045092a21d2406cd6100e6356c0d1880d1a82314c01c8c4108b21492629cd61194e354420a81a5034e314c0148cf303f63482653cd610346329c292480d808a2032653c0731ab6114c2258c411a8200e4406c4951fe119b60948039010901ce3368c6d101a01146538d05024e34540428d61194e018c67980731a4308cc6694d15994e11ac4064d0580e6334c8568d1098a706940d381fd00e200a2406c07319a619b463684a70a820e9c1ca85330936341414b8d11101a314c8594d05894e14cc2a0849b0cda31b40d081a7194e00e409380c6994f01cc6698d211881314e1d383950342069c01c812710eb0a5c066480d8a82068429981a701960314022849a80e719b463684a70a8206940d08533034e010c4068cf300e61e0424d8ff1019a0a1c6888875023634da43ac66d18da069c02181a1094e14cc2a081a500e61e0424d80cd050e34440fd8029101a33cc1d3839d191a0b1c62940738cda31b40218d150b8201cc6598d3d0f3e3442039c875194e2034679866d18da0e9c1ce81671a8a32340398d651a220b1c0828d051fc5359602181a1034e0a1c09380c49a8b19b463680430342069c6a28d11023a0a1c0624d4580be3104406823719e534563368c6d0086) (ReplayFast.packedGroup 6 0x34161f68d0497730c6485947098cfa096c38487de87cf16e43358bb8837f0f9c0df4d659aca386a730cf0f08b2114c78546138342184a659c1271cc10e9e2a58cb2872b0e9c05085ef072a0a6a36bc2e10dad205683188148b0b11242c245d380ce174a1f0c3e1157543d60f28972a1e70f741ec83d715891a461df8690a1e30e3c1b34d1d876a3472113c1fd044d29362b385690aca29324bfc5d90b51126624c897e9e2b37342258dce9e1f3c3c2268f14a1df3ca42268f30a1db1a4c3c883dd21d71c3c20150e99b8e37042258dc281b30e641c78342809f013c06c4feb8042004c0644d818ac21a6267fcd8119fd30f61e18fea8c0b0f3461e44e58af618120aac4e502a930ce0d18c329b03360412682511a4d439e68681b49b6736d46d950e58a92151c5ba48a58a96151c4524f9f8b7e18426bcc5670ea522f66bc842c8c0b18142bd871503ca22f26dccd771b7e04446e843cf879e1a626bcc3cd02ae01140d84c979af2325c08781191ae936d67cf8db90472093c6da4db99f3e36e411a8dd2a1c7057c1a250db879a35141a2834303f63432191c0b70051055619181548a7b163c29e4ee583b207c40f2896498a716f4215497f8b7a314a1d9c3b307620ed44bf4ea180ca36b601e808485731a0c19082b89b4736b475e8ea10466092c6d14ebd9b5a094c11e8da29d43369c11f8e989b5b36b4750822f048e368a750ceed0462374a6d6cebd1d4208ec6d648c78af607c40b081e5118d36ce86d8ee31dca094c6d950dba1b6371c11e8dbea1b708fc11d8f029f17019c0348f8a94b7436c52d50e18a9615245be50d9879a0684657cf87195e0eaa52dd0d914b60ba448250db85e2436a409c0bb1025437e40387fb210a20725e9c54b0a92151c5e950dd8af63fdc0ec81f111bd436e16e82e711d9313e00c8c4ea1b30b7c16a88f0a1af157460950d587ba0f6c529508f85d6186c84749338c360ef449950d3839a2772868c7df1f1a1932867cf8d0d25433618c90c2a17f08145845067a03a3b2c0d84b61a0ce2d82817c55d036d03b685f80ed0b5138ee6df81931c7535e664b8d79021a371208ad02f021e04546bb502f9c1e041c6e84e2b802240ba711c03d010103b615f802501d935966b282531c45386e70d8e2b0496359271cce391c8208cc71950cb833606744b647138e26149a7b8cf711c1943267628744a1231e3c3a24d058aee3412353c3e10d4d13f6848901d042e3b2c27e50c7876a1a4a862c04520011b9629a86e4a187096c1db838c99730044010816297bb0b3c8518162865f1d041c6832f04e92f6e5ed8bdd155a17e46054bdb97b617d465c4bdb97b62aaa860c5bf0c1142fe011801d01d942f6010801b01e142ee2cf85a50c550cee335854f029e0cea353c56b0d4d42e61dd864ca16f2fdc571861b17e542d62c7862ca16705b41594327864e0d9a2f6c3d707ba2d9a1acc56d18110b0e1fa86aa856b0b0c2f642b387c219cc1ac852683530ad40d442af85660e241574e23848e388a701c04b1c050dc61b88b0106f62cf21b8c37106ea2c22858c04300820d02857c3b104e9355e83f8d57019142b60ba835ca157175c31550a9801e057a853c0cf068942961a28047068541fe00c800f019141d601280170189398601c8e608a730fdc83a44fd8ab6128c29c84fca0eb3b5c075806103851c2e385908499d733ac1bc8b3c97b717f45ed506d84ca02bc824506782da05a452448e182ea2382831c1ff03fa0b22829c5bf0c151a9e33986a6a08f1664305504382ea05bc0145035a06a01b41634c798d0a31e281ac2cd058e175c114502f801e03c22f6c0950bd909ee2af83cd04f5328e61483cd0342157c3a88613194630727f8c56b1fd319cc29384df02da141234ad0190d2930ce1908c3284b30d0c1d5820304b209d21a9c3e50df20d4a139c25b04e50ac61f2861b05613f8e1f68f669fa309247724fbd87c60f945294da39b6a368c1248db89d2f15e47bd448989620b941f2861b09111dae3b58eaf206a371a3b5cfbd047e092c74b47638ed61d8a7e4c2f105be2b2a7decda5046636ca7d6c59d0b4618aa7d2c5d70c593e7e1268251046e3bb26f1c44b1bc53e2e19083629def071c0338f669dbb0f2c0ab80bf03613b5e0408e1d007606c2762c78f1ec6149a712d0030385387601c80809b0333fc617824f187d33fe6158cff04a6343a6bec21b06f23b8a6b6c3a1052930862ae8c209acb35f46bf82491b01358602f9002867b0cf41d54d5b84360de46da470380c2060a1adc70306b5355e00981829aa3018c114462987f218a2311c56b0fbd180e3018622987b157461e4ca78d9a418a0bbc177038918a63148627194d08ae1fd8579045535361cd829c9a8b08046574d418a5641d2131c68704c60eaa69ec3cb04160d0a1a9c353055934de02f80849a5317dc12d82749a4b082c1a34d2188a63cca68ec7910d2534660d283231ee5333e0758cce84f7055c13d4d179ece023c63a4d15812a31d2688cf9f0c0134360a88157005110962ad84249a130f641ed89ee9a0b42740e34d0187960e8419e82948dcb11cc63a422b845601a43724cfd8b1e410a679c5d719df01b47e54ceb86ea2d5a670c21b06ea3b8a669c3a107260d0a667c0e9005133060e38f7d03052d865b0816b14151b463688034997b0d0c1a280470425)))) (q (q (ReplayFast.packedGroup 6 0x85603a8cff20a6094c695420d802e08541968213001634fc6b486650da232945488c3f041a358c211d05319fd0836013801700160e5c2988075041a21bc28d8cff02be0a1c0db420d8bde14fc29886810d0618f468785830d960c0c1438c6b0946041c2f140358b7e00d402886390c7a343c067cd271bee066461f40519ac619046898d2b04a637dc88c40358b7e16542d585d100160e5c29881fb00a2358c6a18d710bbe1d843af8fa30e4200d43ac877f195232d46478047027a019c014808f18de00cc21184eb036e033a028c5e10b2a16ac2e884a7086a103400583970a6e1a0434183a50a7607ec02884ff0a16160c28a850f10da2ef45dd8bb1176a1a742a7857d0e961e442dc8b15041a082c1a290a7151217f43488ba50bfe184c3918d0d009a10ea028c5e10b2a16ac2e884a7081a002c33c868103f601446088d690cca187434e869f0b06349c88280470cea1c8c38f81f703f222c4455868b0d1a1fb42be4675873e0e943ac877f1962322c033813d201a060c6678fcb06c91876332868311721c7c3c2867506f2349a028c5e10ba2103434185df0ebe1c843b787590efe00243668665196e325403380510ce22ef430e846d0542311c7e5823f19f501465d9805108da311a004c5d10bbe1d7c390800920b919be31c85e10f5622ec4538671194d178e3e785f50f7d17365d7861b17591716091885e846b08d4228844d1a7508d661d84491869029629f8531093a0a3424d400b846a029400584471a9230fc70f84fb0326329211ac00b014a0db42238dab1c3e146411a436da22e30e42258c34846b08d400580a50546111c1b686c709b513b6829840889271c542728c68887f08fc703436d872e14dc1cf853103f605840da8f5f036e1d440579067042605442ca80291dee0d2686e8ff71252075c473416182c2231c49481e311a10a8e6558c3b08a6352a11ac00b014a32ac2238537073e0a8c229844b186a08d461d42a38016029465584470a6e0e7c61c8d4b08b234e411ac7c11c0636ac70f843f09923084092830301ef3d9c77240a58016111c1a480f7046a02940158daa846b0d2400582a30b8208d2151c00b01ee13b41a4803d088e14fc2988213050e12846d58235a226353a07bc00b069203dc8898d4f00160d2407b80a5a226029207bc34901ee002c22387c11b5602241cf83a900be018c16383970d06178c31882351a9632146748d070546355211ac36d04690a8e32182a315c908d61cf83a9058e343c3418631046a33b463b8cf90c86124a11ac6830c6208d46438c930b6b190c1528ae4846b1a0c3188d6705462b9411a86431a450db6227858c869303dc03080630016111c1d48397011204a4096834906da112c2da87c1085e0a6a2dacce70472340a21fc7710f810db607b8063088e022409681f51a1d0d26656818f1a3d07d667882351a4d03de01e8447010d032e6a780a59a7e11246ac400b888e002c7b4836c80170d2422385cd1a7e36ac05280f70056358c00585b51ad102960fd85c10cce4494678402b8a7e14c407b876d0941002e2e683491a7e1704223843f18d600ac88885d51ace032c6b185e10f8207ec3338cf103ea35ac70f84eb1b5611e42e28e03065a09a46b486650cde01e43bd877d0d9a1b8400580a48b9b0d242238253047e17348148ce68b9b07ec2e0866719c511762f086390c010db61a48c3503f617043338c271c0e30fa1a4c4150d0e0ea4342839f074a07ec89084590692199c2d485d50b9a01bc0358065183e0db41688c19184e312422e8c448b9b448422c81fb0692199c22384550b9a44a66138e07847a30ba376cc27047230aa2e6c1fb082a199c1d4853f074a14ec01e8ea104260dac8258147005241f404c812102461636685823919d90d26890845508b2111c10f8f691875087e2df858f0b62102c1a48e07009a01bc0388065183e309c6218c471832173470c8c450bc20aa462481f50cca0d542c686ed043d44868908c3f088e3da60328f68a24f0ea429f83a50a76048c09480990052412c1b58146a243115c8908d58a24b08dc6874e198d0e1a0c2ea8e190cb218aa890ce351a4e0e7c1d29121224708ec678512186ce3e82882cd691a7e35ac6528665220925fe0168df88ccf1a1c342841512fd17fe3b486670bfd3a6e70f84fb068900d622580348ee3012c1d483970ee1386634383a9073e1a0c2ea8e9b058e18d23b8ce190ee20a6a88fc043050e447608e9000a0a7197c829511b8906266a829c6870d02414a88cc6870d0218dc31c8c4320a70a24829511788a6116469c4ee59dca445688a81d7039a268a88aca1b03c625b2284c5091d6d444e889844f08aa34e2889cd4b089634ea888c6870d0a07ec20985c10b51443e2e585cd19d135266a78d3f089a30fa664c5b10b5e3522261c47d0b6e3324261510d80ae41726d6c0631b59442e88589570bfa24ea885c5f90bee24f2884c3c70361441e224847d0b6e10e4000899aa20b0cd436846298d0618a2881c1c70a4944062b983ed038d43fe236866ca1fb010c14382130b1e33ba87dc3cb1ee6098c31750f980c2412a87bc0bb093d1db614387c08eb7120c019876d0eb542ce102837f1d4d42a61e3902ea0c70dfc5974f0f9e1e36bc6ea822f1b753c3e787824704763a8a787cebf04623bba785c24d048e3ac270dc01b2151) (q (ReplayFast.packedGroup 6 0x318c11c825119d230e403190fe80a3000c0288d5320a603f66838d4f049e347a06dc23919d1033e1288d0680a307ec20a80511ac616fc82986671a1e33c411b8c3f007a019423191271d410176230805ba0523862028c05120a60afc231812d1d4101460fd80510cce16fc8148463084501460058537073e016c66f823f00ae014202dc00b0a6e0e7c11c8251184e015e23185c51d41001e00181fb014a352c6ac80071aba16fc2f186670b19001e0038d3b1ab216c40058d2300ae357c33f87611f4610ec6338287049e342a02bcd2300b63562003cd59014a002c0038c670012357469d85b100ad016e1278253047a342c61d907119d9002634386811f3d001e6ac80a500b5000e00480a5000635640038c6700b7348c129824f187606146854007801202942e880031ab2001c6ae85b10016015e343868308763e8c3b08d23047a093c6768d0b0cfe04446af40078bc6001a026cd110875001e685824f1a45000e2e8800308fa11fc00384ed1ac5001e00385d1000611f423f81030012029434180431ac631bc02687770f3d013614f804c8007001c2e88009014a000c02b805b009a03f4687405b8086358c0678cf10b6e002c341877700ba1e7c3918c6b1f4610ea02bc009000602945e380070006015c0678009014a010c3228cf5047a34aa02bc009014a000c0218007086a002c1d483970d06013414f809b0536015c01e87770425015e211846f0c8a2e92026c68707520e7c341862b0c62175c1634003800e174400480a5001618dc0268003051a178c63581f5053e3132001c04d0c6e001c2e8800b0cae10dc6b18d0f18d6000c64584f919e208dc02d8c3e800716dc02b8105097a1614399873100061da47d187210dc6441c06d858905aa180221bc0070207195c02686370ba2002c2e585b1053e040c63d824f18fd0a7e27c829f086e337c128805b184d10de11f823900b630aa14fcc59047231520fac5b10b96040e815910c809b001c2e8804d0205044615e85d70c69040e31b800b0cae0444687404d8ba218dc003800b009a044464580fd89f207d2026c05701fa161a003c5d10016001c0268637020635bc1468c711ace04462e586968207001c2e8800b0b6e11f40818c45005a266c7d187611ace172c76141038ba211f42f7804d0c6e001c004800b0a7e14dc298853b1ace198c2d58fc1221a1c9439a81030979016e02f85da809b001c6b385d1000e002405280431ade11f43228bc6800f00242e880a5000e18740218d630c7e2f1c00480a50ba210d4003800b0c3a010c6b1863f175a11bc23f8c6f009a163c0c283a9073e16d40318fcb059a014e08d8e1c809b174423f8009014a010c637879f1a26093c69540438d0e1a0486040078c6e010c2e8828d001202942f186870d0216fc3088269000e013423f8052809b17441468009014a178c34386810b7e184413480070b6210d40058ba308de016c4cd8fa30099001e6358d0f0222001a02dc5e3051a00cc276805398b2093c62e404d807a173c00587230e6610e425e804d01ea0202021c637001217442e7800b0cc6010c2c7879f00a6358c34b8c6e80a7174400480a5086a002c34185b708fa2f2c5d1887308de00f402d82130e4609a43b49040808718dc2e785d10012029421a840d00161a0c02185b708fa17845e58ba310e611bc029805b0e461c943b48fa30e6a180420f84bd04d217fc07a8c7320fe388a02dc5e10b6e173c2069107087210dc38b805b0ad61dbc366861f0ce213841f286a280a711f42db843b0e361cd408784bc8087174400480a5086a002c6b1804318de11fc7318ba30e2e11bc390910d00ba323c14f8cf4808718dc2e78009014a002c0218287223a014a32cc47f10ed16d61d4839f059216d230ec47d0c762f1a2daccf50b6a344a2e8c5d11a7d176e08d8e228ba3002469d80a50016172c2e88c83221a1c9c3b285db1a06178c7618d428bc71a1c34085bf051218422e8c5d11a06176e1278d1a8ba3346c1298c350b5700f43ae44ed851a31aa0c2c287024e061221dc0332235108e62182511a25002621180091a66094c01a8c48884700246b5420d8cb2033a004c009006a198467f4035801614dc1cf846d00690026106843b00120e5c1cf86810d0613b426e85830d961024067842289db002c29b839f006b00d4881420d8876002421a800b0a6e0e7c1d2853b1ace349c10680351962142c1b3906088770024236843b1ace083661f8d27041a448a21dc46d001210ec343868321561376622843f84a634ba21dc46d084710fc613821584a6338a106c6870d0642aa029cc8f1a86015c2d88052819f1a1c34182bd1f4901466219053185500d601e846d06d500260678615086a00d42ed85d1094e002c29f8537073e14c434086830b061b2c664820d00a208542ef875f0e421d643bf8009176a2ef45dd854b0d3a15f43a486e9037e28947f181c7024a0aec26e90fd094500262e88cc90bbe1d7c206846d057e17842118253001234c2211c5e10ba233242ef875f081a311c004c66500121b3215fcd2b04a6310a10ac397073e1022028c63900a1033e34186810b061b2c1cb839f019e1022106c397073e13b201ac03503f61a1434385a9002e0afc2e8840d00161a0c1068cc908760854548842318850856341800b081a17446648215087718e4337851510dd) (ReplayFast.packedGroup 6 0x1a042d185950a62104c20b84370936182c364889101fe0aa407e44378d02168c2ca8017082600943088437019212f46a18d5d0cb231ba25ec681098510de3648891086e168c34085950c220c2425e44c3913a21dc2fe882e897b002433144378b461a042ca86110a6210dc06e8d5c88bb113c22d8dda846b08d46a58c3908ae34e2088c1110c11002622e88910d8a0022240c54f09be053c1f3447d81060db211bce991d4e08dc6d344679dc608cc781446387da1182067c0cf1099117600481f10d8e215a16cc877095221aa0f4c4af10ed061620a801f002e104c040846e81ff07bc3e340fd83ca1f92051c0e7014500d68678ad4801303fc07e80351f5a1aa4004858108b9002634182d91ef60684039818501ba1abc0044185882e104c24d858308b903fe7d680350b461654356860a81fb1adc7d640dd81fa22dc41c85f9110900d67d68035030a117201acfad08ba00d47d685a30b3a1aec3178f89198900d63f28fad08ba00d47d68683009900d601a85a31f5a16743178025002e031c0f480dd003e020407f41e984be168c2ca83c505ee0a6c358860881bb078c3dc40359f5a00d423187b903d60374448855505b100d67d681e91122155401a86bb0f91118e35d845c86db0db46a44461878e102222ec891087f1adc21dc1f110ad10e60738dfe886f105c20984a70936010a211c1d903de1ec220cc41508261064511844b083f114c6ee4419882a104c7a0805b1e990e36396874e86c7081401742a587f20a9216cc1a305b10d2e0d0855f1ef50b663418e96859308141738ea6843f087c8778dd28553105c209855f099602ec24e42a58c4a0b320dcc3d503710a7e6e28dc108fa3722148c3c320f508e62af82d8843f3c5422984591e4908561da9068841b0eec7c185b883eb0c841f4836283cf0fd47e341db9f9a15f206dc5570d02105c20c80da837b07540f6880281ff3e5c07f81bd182d06160d08559006904467af860a820b40fc3f24103800633546b182451a25036e0d180da81fb03f443f85fd106903f62fa85f7105503ee1f68e5e81bb03740f381d10f6103763d681db0fa1036e2b98542819f214420e885a814b1f2c3e785f70f65028e1fb8f66811b15643f240718bc2344202ec01f002e021a02dc4591bc5015e0fb81f90719014617e8ece809b16042bf8f7a808721dc2568896806b1a0c2b88f7a806706c4772402d9cc243a2015c3bf0bee152c349400b878e1a82004c7db1019001e2f290b50c1100161708fb48007000c7018397074a00142338e9a800b000c70185c1072e0e941a284fb1c6e3f740158cfe8007000c00285d900e239a48144005800a001c678823b1a4d001e002823f0429000e0028007094e02940018d4f0012354c2f180ce8013000c69c8d4f000e001400586870d0625fc7d18251047e1d846838ce9022219fc6aa4005800e000c00580051a7230e46a7803d0012354c322802d0086318c731871b0dc200cc00180091aa6018c88780348067318c019847d021e130c0408121190a02340f280a2808700b400384a7014a061201ac007000634e4005804c805b000c07e4009800634e42d88007094e0294005828d0bc6010c0048c631a0e18dc134803308fe398c38d8fa30dc21d8407d8c8501b613e46aa85c70bbd001600384a7014a07ec002802d006a310c2df85e30cce1bb201ac03d001614dc1cf846506d6440a016c005082a001c25380a500161a1c1d48685073e07ec6b18d3f187e0a342df85e318d6199c2d48d0f08fe33c42ea8d6705920a942328ad0800b001401e86dc800b00b4003800b187e311461a85ad0c8a102c23e8c47006a3b0c3b0875f1f461e0c6fc841f000a17fc2c591290baa3e84038834b088a13fc33b8c48806b30fc2e48c48805b001c005802d187e30d42e380351856014460a804d809a398a028c007186a11f430a84a7014a002c1d4839f0f3e447c2c78c19174614542228071184e0b444bb4035820a00b6003863b0c2a17bc25380a5001600f401a805105a6198c01682d300ca18ec30a83a9073e015c02d82cd18be08e4673405b8236020202bc2d30bde0ea41cb829b18c212041378a9680a3014402b404d9f460132016c47d0059015e01a803d000e18ec30a85ef094e02941098057050e340c331847d178d015e01e821304d216b4003800b00ae3184240867f0ec6117202bc03d042609a42e385ad000e002c23e845d0ed201363b08ec2806b00f4003863b0bc217bc0058d3f0b6e11f401a8d0f00a2084c3cf8269009a31aa028c0650b1e3a7a01ac615000e129c052800b05a6198c016c4651749001e01680031a9e001c0058537073e118471a9102805b00b400380510006015c01a8c3880af015c02e8c4480a300b4003800300a23554128823f1a0e08346744051805a001c230805b087d00b60038103043e33fc0038103053e087c2e380510c7207d406e8fa308c2094c02885ad001614dc1cf8d1b005a10ec1488c5d08f2447c42f40dd8b8e18e42d6800b01b907d602885ad0016037461a80510b5a002c7d1843b182a07d43cf429f843e000c61c82531a3d087e00180571a0e04b4236803d0c2a002c1d4839f1b5a34dc6748c8505a20aa45694057801614dc1cf80568207001c0818105007a0194231808683eb118410f410585a633fa081c00300a2002c2d68d390eb6))) (q (ReplayFast.packedGroup 6 0x51c67f42a79ece0a8c292427189be09be2a783e6828f00241cf83970812000c1d2902903fa1a1c1d486850a6e1a04341853b00c6412c13782cd04e21b141539065007e051c8268080854f0ea41cf82cd072e14c4031904b036a08a42048003074a0d0c81482a70cb6032c5898b0303d62632153c66302460222138c6810d061b2c2c18087011200fc07380cb0a4909be00485070bae13e46a88f6706ce41941b585c3004e194428986ca84db13ec7e2851f027a142a135c03f0859099e2e485c71ae509460018d1f0492332a126c3670445090e001824d0486330a126c003049208f465d4243849208cc6714235846a090c53185f514cd090e2fe85f7163908d658f8a690bf22cd2116c03b00c204f40c1850d02c508a600182291986336c19a8c9a84530cc41998337194104160018105197e31641388d12837b06f40018cd11a4e090468741bd8006334469381bd048e30fa113c04909f6058a0dec537073e06f41138fd320761ca4814803f0196217a113c00319a2349c1178cf083d3032c58741bd9962063c69341a9803e434c4be4185800616cc2d78cda8197444c0654105800606140828cd4830b09b41358c6e820b09bc62841038b9a2b4a07fc1411efa03f61c781b481e7081413b40dd801202ac1914071801202cc7bf405d9b9e374c2278dd0806f00242df8c9c804f004c220401f83b207944ae401784be033a004c037112201c42ac81a1004e002400f801701ba1ee40eb87b10ae63dec28e808300ba1ef206ec037112201c42ac81a1001207b40de85731ef6147401b8891004e002400f80170106213402ec58300b9036e12f82f90599033e1fb8f76804f009c06d40a5896602360ed87de809b15dc051402780e201342b981a3011a146401380170ab218cc7bd839f1eca047c08d805c809b00246628009009a0234289885d100605ac013801f02fe146422385a30b2a005c2098559204e18cc41180bb10a2033c05286111d0e17f4432404d811a146400485a30b2a009c00b8413198a06842ac90270c6602ec052861101ba075c40888070ff610742fe8d43009903760eb881c814b009c60980a517b9023604680db806e2242052c5a30b2a0f3c35e860c811b00242d18595004e005c28e8519109a14940f181a31f1215cc06d87dd011a20ec81386331ef6209405d839f05ae130c3088f65223a344a038c0090209017620a8413046900de21d80098d92224407e8009006e0c0c36385a30b2a02e484490230c12380201bc7c70d9207bc44840258ace1f7a004c0090d9203f444840098d821b1c00490890d922244211801f0012422400b802500ba009c1e3855f036a058c61e80810b2a084c2d1860b006e1b24448859d00e208a40528f0e80e306a4619402580124224364805d006e0d2c2af83c70b46009c00f8017004a099c07881b502c601c42bb90771866060a038c4231121010e0218eb11d7e09346d74043808637541218f0480873c2c1208dc8801303743648009008613642d185950c160024013801f002e009409682fd0426089c78740438d92002426a83c714221b24448843f00ba229400484a7004e007c0388515008615f40c1874b20ee1e440ec90de80e301741e38009004e007c00b8025097a44240b18c3d00e2102202ec0f30d8e146c02e40f38d8e422400486c90a36136a064c79301920904122822d1dd90326233822f1fa102161f2870880bb002436484d480131b2444880ff00121b24448908901f9010e2b388a280131b24448804305b2168c2ca80090c221b0c306400980ba010c004841508263d3c7ad8f491eae112c04280c901e61f5c78d40c98b2a009c00f8017004a0bf4113821318d902164338825002e009406490130f79017602180850d86040c02e8418810b010c00f801701ba130c0798309010a1062081c82510ce17e443740438b2a005c0218c810d82168c2ca81030c1a010c06e8f5704923cd2081c1030309010e3648891008607a43e340438d9222440218103861203ce00485a30b2a198c361861080e30fb4079403785521a042d18595086e0afc24d82a7055214c420a801f002e105c20984a3023e040c01b844708f900de23c80030012104c01b8d471a06331c69f863904da20d42628824806f002412885b70006359c6688d0f0c7a00dc136807084a3000c00f8251197e092c87f8c2a84a3000c122825121fe308a15fc49b054e0aa42988681082e104c09282bf09c2128c1b6907489c3168c2ca865f0c150db61cb85310d92224420a801f082606d4828836d03de1ef215fc4e10552126c34085a30b2a1314236860b057d138615382a9024a126c34086c91122138426280a583de0292270c2a70552049420b8413093614c42f784a320ea0e5c00f84e120a206d2270c41305521a0420a836d104a21c42fb866110dd126e363849a8987219c41285fd10e112f600b8025023e032224dc5a30d021654308800301ba33546b182491a550a9e15486810d92168c2ca849b0c220a9c06e84d508da0afe15f8d62854f1a0424d85a30b2a18441548661098600241d4839f059a35bc6478d13054e20fa24dc417082a0aa425385310d021a0c3648891003e005c209849b094612f4451889d105e159c2a5857d0e961e440158897098a11f443544bd872e0e7c095840889370aa434085a30b2a10de32d860a8553) (q (ReplayFast.packedGroup 6 0x78c3f1443f887e1cf428144e18e7a1ce427844db8d6e2152262c5f518c9130e42787b7213e1f62233c3c31fcd10fe20784110d9d10ee0388fbf0131108e2b98407854e071a07fc1a101fe150a0aec02902ba058c056902e880b0f440db414f880a052c0a789aa880b26340a68b10802b00542e14361802a10fa1a8c01508450cd600a8466851f00541474333802a10ea15fc01506a101c600a807081bb005406e4009802a0022005c01500150af600a83348563005419942a9802a0afa153c01505790a8e00a82a884db00541534243802a0a8a114c01504d9084e00a824283fb005411441e9802a07a20dec0150379061600a81848053005401441fb8502084a00ac01503fa07ec06442018a56071a0e7c513030500761f28f6e802b005400e830910a6073c0f8888c839f1b1400e40d3879a204a00ec5a5002a073c1818597080e1014360801d0c1614ec096812701a60ac47c340d38b2e169430581fd0a7e080406942b18a820284100c4a10aad073e0e7885283ff10e418641cf83e2223435a90bb10a6005428381cf03ae20240ff830c839f162c0e741ff83fa07fc0738c2c83e7096c15841cf83fe07ec05c836081df0efc84285fd1f1d007629885331f0d005600a86c7003903b62a589670b71007627087c2802b224c00e80151131008e0a28542803b1f0c0f68853080e10140778f870a6e03b4100801d004631d43fe85b3103d03be076801d080a068c3fe85b30d6e207a076c01d002a16942cb82f70c1603b40d184db00e503b600a85970b4a0bdc305840503fa3e1c06985f71059034e2da8cf5045e34aa00ec0d3080a00542cb85a505ee182c0dd87c3003a008c076820101de07f40ff84c281db0684262807281a706ec20287c30b4a167c2cb85a701da173c0ee85d10d7616942cf862d01a6073c0f98f870342163464841f383e6324a2e8c0d30b4e165c2d281bb0b3e03b43dd82011f0e18b4457861b1925173e36481dd108116ce2d2859f03fa07ec34d862d0c3616cc7c38d2d19ee08bc66b45b38b6634bc1178cf886c30f4414e432384120c8a1afc36106be0eaa2e6c00f1f6d172e1ea8d80882f07140e1852b082d004e009800f0305172601e903a8b8b195436545c3834a06f41ca45b7899643da2d7c3e50b5d0a06001828080b7115402d45a986e62ee2260c2db0b51124601d878888271304209433180260cc20dfc56f037d024e24880928b6b000c66a45b380063362197c3b7065d16c677b8cc086a719f41a945af85b624ca2d6cc4f1aad0cce1e683328b570f7c84745a9877e34a22d1cc29117910fe818843f1bfd08060ff82010d060fbc1d5459d87f20eaa0f9c61b113d00563e1859d002a07cc446459d8d82214a2cac4e91dc116363ea87eb0c361fca2c5c5a50b2e408c7af86088b130c1c09a45878ae6071a2c2c31906750d562b386a4869f19f412d861b06a506e62b081b8869b16141a6834f1cdd0d361aa834d1dc51616784834d1ce915c612d8fda8aaf155c41b88310bea209a2abc557116617e444045578bfa17dc43d4237846e36fc1188ee2802b005400e851d010e14ee0fe81fb1b45141e3f081e310a513b61cb81b489c307b442944dd8a3a10c2262c4c5039e206426dc5f70fed13163f785f70fa5130e85d82d08983068434083d51f0d12f649884b5896a12cc4a3449ba21623cc47d85f511f906460c88d9b1cf2065c71741918936362c0c88e3e8937062c0c48dd0859b0b3412882c689330fdc7b2447d87ee039c0e1446787ee0a3a220c2d71c1910fe06f800886a30f1c2ac8ec706a206d221dcf671dee09b2198c02100360cc21a8d101084621d201bc25f058e3e1401b8294851f15cc7b28009038d0a06140828f07550d361a8834d1dd10d3e73a834f1cd510de22784b91fc24172211c08f0082002220ccf67082f0e3c0db441587864252209c5570ae60f540da8ec721463d940e3808f00110f9e0358fb68753127c10b8058874b137c2b2850286db047c800434b89321a62049c5e7012611da004c0091d69002e004800a866b002468243338012439a198c00921b50c8e0048d4485b3002465742cb8012436215fc0091a190af600490428553002465142a780122a1a151c009199d0a4e004862884db0024350426780122052128c0091939090e00486208453002484e41e980123e9a0dec00920f9061600485d2828f00247f64029801200a2082c3010595032e0de80cb048503de27d84c0819703dc0658003074a0e5c1a08229161d03de38c81bd000603dc6618253184503de124824b185d032e0a381bd205203dc065810508a60942082c0031846092461740cb873e0e94031824d20ca1ca406540f799fe018c81480f70b06415406540f7872e0e7c2048003074a0e5c1a18cff00c640a429b839f0a6214ec082822920a209b4065866d024606dc07b410599fe018c0a39029073e0e9408280cb20ca0932082c003074a0e5c1a1800307520e5c34086830d96196c14b80630a62412c87f81b5020a29844ba81eb14c9051e81481fd00060ea429f83970d021a0c1d2853b0686051c15d818500c632cc82580990452099c0f486610545099e0049065007e0a4a0c2c147057a06f481482bb0a6e099c1cb839f0d021a0c0c282a70547160c365909509b506160c280030c6e198415185df04a2137462d8d64828f) (ReplayFast.packedGroup 6 0x12de1ee83d7141d12d625a84b7175919364a384ad12691676341825f0b3918d632b8c408bd70a6c14c8047028d0cae2c785930b220cac7eb417b80ce3ea204bc5eb012e11da0b9c17b02e600a2317c651188118b625b84af178d0cf6001833c883f288c02d841f1e810f861ee83e507c118a605686288c4b1894594462b8c362f1a314c0bf03f914be29780988bc302b42f0462596ba2fa41b98bfc8c4315dc1fb8f67038e05c4121461f895e2dca30ec1d911d118460ec88da85f70bec306c1ef03b22392305c1d911c51806256894685f7068c2bb8fdf0bce0f447af860107ee097c7b381c701d215040fe80bf1dba06c420280470a620a5414e83ab05f63b4475246018bce16140f786010d6e252a300c53b12920fb47af86c708c20b4c484893507ca251c30d85a48b0b07bc0f8892486e70dcc2c245ff804a12b40ed45e783de079446645e58036003c0b1413f804204fc71445e387ee104a283c507058d178605f802886b70d6c3d145df8a9e15445e64427884e127a2edd0190ef1176630d801c8ba7136c7ce45238ba60caa006c00d0a45175613e82850755174e2cd85a10c5e31022e8c5f50bee2a4a2e7c0891b45170e2a790c68a7f156429f4383870607b44a1419b83361c1a291c19b0e8500360cd800c8963098415343838a46250c0f089bc85cb186c2fa84b105ca0594327838507063daa291c523146e07544a145b59cb63aec73245a7879a162a291c281057e2e02197c7910cf6431c3478523065d1046060845e85030a045f543299f3a1d447fc80af054e1042140c1ef128500de7c28295006e0ca414045a58ace1dca2cfd09b044601b483b4597a0da00a22c5c5591d8e06d4020855787e6108c0478f648a830b3c1a88f948a0f050c03681828a070bdc61e419b833607942cb44ef89863d9a271c3ed0aee141c07d44e1854e070a0e5c57703fa072a26dc0af018200a2245c0711f290d861fd8360881715dc271855d034207147b3841903fa0e7c82d438d84b600720cdc19b0fc6165c205838c881f0f4480b440d8aee130c0e285030831102e445840d03b207bc3e2854b0816103c84484db2212026c05c80b30915136e844854b0816103c26d809b008202e4245c0a7057a201424587f889b73e6c405855d0a560fb407d8ef701be0aa4277440d83b2222c26d840d03e207bc40088430f6e15dc1e684e71026213c27081b7036214bc0ab854089c3152c04d80b909c2208226dc4db03e2216226dc50f11150e360cd888b09b6165c3f185a7113614ec0ec8f950136159c205840f03de1ebc84488050a921b0c40b84ad0719150626184171ece07f41cd80988a7715dc07d83ed1f2a0b3c283c351038d140e05381fc89df2114206888885af421416b8f7089cf139c0b8815120e5105e261841689c3102c207848b8bfa1c2c24544c381c6037c014441187ee090c0e1440d8a9e13ba1d2c20107e615740e18f6702de14d4038843b08bd08060718dea83371f8c2cb819b074a16941e3816b02ce08040da855d0b66203a100c16b0402202a1c6c38d0af908060b3816b040210441e3816d07da41dc0e3840d0a56002c7cd884b090f04745084201878e0564020880f036e0fb4100441182ce05ac0b6841120ee07bc3d7438d871a121a208c40d00162222206c167003601ac034805f081a058c0fa884a881b0634205840d09f6376a0cdc3a50b2e066c0ec840d0822159428186d50e9a1e8c39e87910e56102c20781ef03e213847ca809b0d82130c2a48487095a16d424544e18816103c270880f103620043d7855d0a96422486b8f9b100a1fe404d85fd091513862b284e110b2218c3db8c290a96435c421857d10420eec25390850d26213c2f78813017610cc1c78d411ecd13862b285070afa138444445078a92152c29d44e1869615e42ae8f9b20f20f1c1f68ff909fe129c3e290d7211201c407181c31bd613843f384ad0a820c2409b44e1910e149c4244485886637fa0cdc19b03e21f620cdc48503361adc3fa419b8336155a242c54b0d821fc222fc1e91d9910ce071850686970f1c1f6833283730f542b0834b0372012421985bd0b9510fe15387e6874b165c26d84eb09fe1214205840d087e117c69a851f08ca0e94618445f89d613fc242851f09b610fc206845f074b151c2058411081a06340c984e10749117e22f846b186d10fe2a3856b0cfa102c208858b087e1cdc2cf45b590c21edc05c86bd104217f443145b387da080483c45a78b2e16960f8885489b7165c26d88a08b3f061c27844db83e2136a2cbc485111d16368198f95059e0d446ff458b8822103c33e856b0a51155e33e856b087d150645a9085106514ee44190890f99066e0cd87e2890b12143648854887f1044206843e8a0f037c0f48238890b15042838519111212142ab853b03ae201229dc557213e204c29d83cd0a9e075c27787fe8aaf1ad428984850d7e1b142ab88a910f2153c40984ef079a211a2abcf890ae6409c2ac84850a3a102c20684ff0aae02ec11c88130c2610641c7828f01c6012401d8fb71e4a06646ed455790fa20a4443883d1106188c2a785f71a3a1e822a0c1ed0f8914fe1e886e7015a06d405f833489df102c20885b90cd613ba29dc1d71035121624286c51129121635f889b0a3a102c20785f50aa20ed432687970e5a121425588688a0f))))) (q (q (q (ReplayFast.packedGroup 6 0x2b942b3854904b62f9c3268bf909be1e543cb8753077e17f4240873b0dee09e4593847f0642420c1a247158d460f1c2b38549147612b42be87491ec6009425484ad13a61d4c38a471785fa039c36647158d8227ca351c3c70d451c2e1bc82e11cdd1c260ec8a568ddb1bb40f289c48ddb1bb4146869103ca15942a489c1095a15f43a4874b1ec61e4401289831d5a25e484286c113851bb604981e513791b7617e83ed04be1b72254c2fd14210a363638b8901261b1c3768b81051a0b4c180830709521af45648a79170e096c0778203040a2c1c383c3cd0b970c841a1428d81261b1c3768b810e0e0a3407380a30d9a14ac60984a98d7a172a146c0930d8e1bb45c08707051a1af425485cb8d863b1459d44a987a202e486b8c13036214ac1a080e301be0aa42e54341838a1f9c097428d8d7a1c1c37686cd01be080404986c717023d1c38486c3159229e45c3878f07ca1d4c7b184a709521a9430a86630a362dfc2408b07079a0c841548341051a06c2384c6cd01be08041f983d10172435c60981b10a560aa40e39005007604e4253852e8d9b0fcc7b381c30a561b32383c6c708191bb636386908dbb039c81a847c8d9b08041d2816f00e218cc097803b03651abe85186ae8d872e1c8428a788d77149c59d46afa00a0b3a34fc3932069084e63c82128b7f15945f8458587ba0f6c5194093812600162c281ef126a16fc84b80048b7f161400282af009a16fa345c02b151d16fe0f281ef119516162df868b0d6e161233fc1ef124918462fc8b9c8b7f07c43458611067e1b1c2df46118c22001431081ef03ca1a2c17d857b0cfe136446690a30c1e126c36583c70a7237b40cc8f348cff1844002862103de1a2c17d869f21461b1c33f469f83de07942bd8161117e235c36185670ea6235234ec56717111a2e308857701460012315c9df0bfa2952308c6110c1918261e880b905f23e1431586088c5b2d6417689d48c570f4412f80b90cad18460f881d90c2118960ac81530c3b03840728028806f0fc40d083d104be02e417c803701b5184650a800507d60bf423085fe8c170f1c8548ff900e117fe0f281d912d5001604986b700090abe0f281d912d1001604980050bfe0abc0f281d903de26044f489070a76105c2bb8fdf15ba2ac41a58abd06e62b622ffc005012607940ec81ef137228cc49f853b082e15dc7ef8be116420d2c5aa837317a90abe0028093055e12bc07d80d10ace07bc34f825b0d8e24ec345801d85b60072257c1ef0c150abe0f284af012603ec1f68577038e05c426180d11fbe3bdc1f28567000a26d435786c700e218ac88486a500761e943d386fb0e5e18442ff82d3055e405410d8a6e8c230c0c2ffc139094e15f2257c00501db076451340058126001407681e503b207bc4c489f5122214ec20b85771fbe2bec55c834b158a0dcc57740ed800a1b3404980ed0b4a12bc17d856703de1b44476853b0ea6243a2d2c1ef0c2103b600286cd012616942ff8577095a159c0f289830696105c29d8ae715be03b455945ff83b200144f545a583ca07644c389f10aee14ec7ef834b082e2be45618aed06e62ada0b2c57b1ff61872002c0930d9a169435d80050a7607bc2ff82fb12b6256431688ff0d0e05922ffc57706963f7c29d84170c4900162b3853b03de17fc17d849b128e12b400245ff8ace15dc1a58fdf0a76152420b85ff0d391aee36e81d9147d044652b83c7060602e486b91091422283c35d8e011a0234f40888599044a1ba61708d7c8dbb159c2a485ff03b21b3451d45a58d9a024c36081ef03ca1b747ef86e9118a0bec46988bf11ae23541ef861b05b61692374c1e50dd227144e089c312f212b430d81648dd30fb4370c3c50606102236ec1d903ca25bc4b98971095a17d42b380048da307940f788c08d9f07944c146cd8d8e024a35dca59148e280c1b98a0e895f12b4257890c8d630f9433e90cc8d5f15dc29d834b17a51aa61e286a386062842350ca59210a278a33bc8f50ea62522326cbf9210a2a72324c5f50bf2278231ec5f50bf229d2316c4af0ced187e0ec89f48b7f187c49241fb8b7e07ea25ec6490c7912d625a84bc867f18b4326433d867e0cf20f9c2db03e5119e1f4846688470fcc21144b787b612da029c05f00a500161f2800484db0684136469f85f623ca34ecb5917f22c9c1b98be6895312a45b44699970a12b45b946978bea431a302c0b90c09024e0f8809283fb07f40e344418762110216bc3b505ad05961df82db02c916260de85888127103434880930b0a143c7ef84170b95102e2ae8577081602cc20c45cb970e2dfc59d8373160d14be5c38b7f01da2c1a20bc57709ce105c05980a7098607f40e244178aee139c347841703fa130c2974093812610360ec8a1481271a042bb86910ac23e548518585081a03fc04985ca8d2307944cf468f879a055c0d8468d83b2284a345c93b127e186c4834687928e242430d894a8d0b186c5c2467f83e2248c496892f1af223c2297cf67073614bc20c46799b561d5c14b467792b212b449f4675828e0a52338c575058519be71b8cd28cdb0a6c32b86088ccf0764500466580b21994124822f1de9199679982331dd519862c78e088c8f3c6431e8f570c823d6a31ec63d0c8e3d6232fc1a51f71196676a82988caf0a6c2df82948c9f000c1e2827d1ccd) (q (ReplayFast.packedGroup 6 0x14162a8904489530dd48224489947207444df447187ea3f1c70a8cf30d55097623886170be209742dd41f994fa027c4d141f783ee07e438243419d8a4212165c6f91bfe034480a42198432421a15ac61b0069086662b8440820b086408241fd8aee07f207cc5510bea0b9407c8488855f0f3460e815100e301c40db429d882e0d020f3ce37053903b61f285e8812f154434b4095812a00dc0f980ec812b025c04a808d006e024c0f981e7055e0a0634183fb0af20ccc8198ef71bfe313c00982cb056a3102076c1f103de248a04bc08d0d5a02540468683006e024c07683fb0af2079c6ff81f10d6e18042ae85b1012e310204ac08d0d06079c0768dff05020f341908c33012a12a42824281811a03b40f3858d03de07c42bc8037012615ec30f8281122a248c49e8481069624da30fc08d01da079c2c681f1006e024c1d286b70c032ddc5be8b0509022dd22ebd033040237fc0b780710a931a3c26144a9a1621a3a076c03701d90abe0f8868c83e71adc04640f38bee00ac80c80f283cf023401b81f103ca1adc4ce415b9882079c2eb832103460fd434190fa811b00dc5e580370126159c04682af03e607c40f28b77167226742d484ad059e2c1426f815b16e907ce01b8549055e02342b381f103ca07640f78b7b133a284c4918f9521460fcc81183a5014e1a6453b90e5054e15f40e1847d0e92034456386f903e50cfe1d286af08f90abe360808d8ace152401b809303e207940ec81ef011a2ddc8708a13133a2df449182af1672149c2d4816d0ce61e8c58286d518523de45ba42af96f6159c1d28b750d3212042be8b050e9210ec7b18025158d02360f780370a92159c04982af011a12a419f8bc30c3e18045e4461f923a149c2d4816d0ce61e8c48a86d518523de449b46018cce18042938b4e895f3e34015433f97b22d4c29385a902da19cc3d18b1d0daa30a47bc8bd0811b00dc5e484af006e152415784a9078e07bc2b3854b0c3e193419f857d0e961e44015808d11e519362a58567120e1f7c3d3872f067e15f230fc6a30e2e18040128ad68c031e843c8868a895f00dc2a48bc6895307944da42af83b200dc2a4856701260abc2578a2b0952281c29385a902da19cc3d189f90daa30a47bc8a2889530f1c5188a2f0d462764015878f1ec6009425489e88bd3186c36b44ad8a4e05b4256454983e200dc3638b72867b0cf41328028804f009c802445f83ca25ba139c2d504e510160b686731ef10e9610083a501be08a422f81e9072202cc03882a720710d061e880b9060e101434781b11826054429584c3068112c61e581a307e60c8483d90a5068612c419e403783e200da297c11d1f290cce1e880b90bd1076e2bc83fb1a2a37fa01bc1ef006e0794297860103b616344cf41db81260ccc3008b810aca152430f869903b615f230fc6b3006d14be300840c866718041998925006e1a4476e83cb03b202e40d8836114290cce30081d9006e024c34883d10a5e0e0c48988df07f615e42c68333125a182e24089268a5f0f4401b80930172435c81181b10bca182c8198361027a00ec30f869917021594297461f860e17ac32d81388c1727dc50c8a170902287a300c6b7006d17a68198dff002606140d842a585f21a0c1fc8d1904be0f2c152903d01c200540de871d05b1158618184608a0b0a9c819403783e200da27ac5610d020f3427a443b81ce028c100847d0a5614d40b7843b0561101605c83d11dba10140d882010a6205440a3c147186513d635e8505079d12c625884f487170ebc1738205215e0e2c19c4505986617a47d88cd283b71d2c3c886c2806f00dc0ed867e864f4014193816283b700dc0ed848b83de252a146c1ef03ca235a0edc03703b61b040f7828d0d8e159c3008676851b024c1c181ef0ace1524363828d0c0215f4281848a895b19cc282448b878e06843a48f630a4e122c76783210c9e0d0a146c1ef0d8e159c2a486010afa3ab43a48f63051a243c0128956851b1d2c3c887491ec60a3448690b91201122e5ac802512050a36012894683b700dc2f3411183de2332046c2f7142100de14686ed006e2e24049808d03b6199c08841db8d4604465f8856517f61b042568a9f0ea62ff2046c5490126293438484ad0afa1d2c3c881111d5a0232088ca4d0a921c24256857d0e961e4430f81d902220236360808c8223408c088408d83b21a8201bc6ed051a15240498567011a00dc0ed84ad170215f43a48f630d75076e5ac8b930a4e19cc2d4816d0f462c2c36a8c291ef22e3201bc08d0ace1bb41468549081a080434c8b850afa1d243a58f630f22009456480e708fa00dc0b7848b0d8503ce17580f2811b159c376828d0a92024c0ec860b011a1934256866703b615f43a48f630a4e29c43a986c116b5076e04986ed0c160a341e390950c9a12b42b3854903b60094570466787da02e460991090a563bdc7e181c68c9b2d645f685270ce616a40b687a30daa1dd45f38c29164d02362b3854901261934256808d0afa1d247b180250a4e279475689d50ea61b04506408d812619341e3808d212a27b2046c4ad0ace1524046464d96b2292c29386730b5205b43d186670daa30a43ba8a428c1707643768567051a152404986a30e2a080438b860b0c9a12b42be87491ec6009452e87530d822b9a326c3c717da2a743608a1105a6) (ReplayFast.packedGroup 6 0xcee069899e81ab07940f8867f0786025424581110d8e30a418d82a307060ce40f78687123e03544a040058636001219cc3ed1f1637aa197c8d311aa22fc2578024864b00944e0431b8abe41e427181b6855b2cec7ef8b80855702ec11c83610076012409c865d0b6d0a7e07190ac8503159c4e242758bae0a02139c4c701c6130c06e842684af05bc0aa425584c2412211fd01b008200ec097421d826e04bc26580cc8423132c05d813483373a9c3b38ec91b65013e34a8274804f2c9406b8bf503360b4c0278303004e422417e8ae3137e2a6c0ffc3b904b61d1410285f71f1d067e81b858f1f21066e027830917e5015e37b87970e89013e5c18b2504fe009c0278f5f0649013e02b804f004e0b4c0cf837d009a10e41d781ff153617dc0f189bf047205241088403070e0f742f6833b0335084638787410dfa0e2a0ffc3af181a301c1ee8267041a2d8c60083a503fd067e027830c80af009c02b8f5f0911015e027802705a6015c1d78389070e0ffc1ed89dd149e19342fb82750dea1bdc37f879706721d140a4823912d9015e1bd8ee50a66009c2af82d3075e100c38786fd0e82013c34585f7017606cc0a4838a809f2c945c183071536035c5fa80570d66013a08dc4330815013e06b8307203e06ec1808027099618dc23c82d301ea0dec102829f0e1a1c3c38886f90e821bbc08d83d904b609cc13a809b0bde0ea45fb84bf0e621b8c0278b5704220c92027c25b040a086c35882ab04aa067c027417987e6101a08dc2d30602035c183901f06f60a7c38787910b722bdc575817915820e9408d417984ce05e2108c3f301760e9487b82391a82184c02481c700123d9a0cdc3a51809015e5c180d717ea0c1c54d837b0d664354169867b0602035c183901f053e1c44377870f0e821c3437c8027099618dc23c80f5040a084412d8273065e026c2f785f30bf60ea410e8a39033a015c861831b097e1cd40cd421d843a0ab42e3825684230c0457141798a1e2bc2076c32f0e1d009e076802706062a6a013c179004e0fd2076c179004e035c134860f17b60fd417e8211047e2cc458d8ab5165e2ccc1df80ed210908fe06b826917b6183c102837f1d7d0846108900b216e08fa1fac0d70d9508fe3b38ec91eba37d411f8efc82f30c1c54d8b2505a60c1c1848301004e2f141db80d702f20dec14f870f0f22035c8428bf484ff035c5fa42479bd237cc2258de082f329f41028a7d0bd22de2019cdd50326390a013c027059e091c81980d702f20c0c21c860f17b608ec0198cef0b1e08420ffc1e3139905e6013824703fe40cc1fa817502f21e346204179804e40cc167824703fe0fd40ba817904fe0c9c6d18e031882385c10f846f17550fd617c82cf20660fec0d186830456368c2ea81430a450c9e0928dfe83ff009c12381fe859f04846ff42478c6a009a11ec247047a09241178ef8847b3b6c11e8ea2848f3ce475f82331ddd009e35b8026847719dc11d823d04a636ea11dcef9047637c2019c033059e091c1248df0859f37541258f3880673afc76d82531b5d009e359827f004e049c09580d700660be43078bdb0c3d00ce18680b91dc9009e35982cf04fe0be401980d7222a0f4486b81b10bca1a2c32785f10bea3ce470885dd0a4a1a04013807f04460fd4193468184fe3ce47778681046604b475f8f351c0611fc795468b972e075c527468184fe19de79c8dd5047e3bba167c6b304fe035c5ed8033059e19dc01384d4859f09fc3b382cf1d7d19de06b86b317b600cc13f861f8c3e009c292464f9732075c52842cf859e19340eb820514f9193610289dc804f37540c9818d1c8639f428a851b004d187e79c8f3508b63752300c06f02fd17c651681d716f117a65658b9904b603ba2ddc011001e1e2a145c9dd040a27fa144c0111999057603f807d005100ce06b85e9060e19840ae803284ff0dfc1c08b0882bb435c772403385f20a2c0ae8fcb0bca00ca0aec28904fe0a2c3418da3024204b488a82cf03620dfc2f2803b010e0574802865f07ea14540178b610b7639b2282c3b506fa14122f4c0d70cba183a2ddc2331cf516ae09e8fe481ab035439f86a6880b101417982dd15e5101656582e1172d035e36080d683cf314c0f340d79706035c192411b83c6261206bd023023503562b58404801b035c06a800c8a67075c4ee42cf859e2c22297c4cb0761046e35e811a87630fcc10081c3076204d227ad01d0ece04ba270c5ab1eda2eda250c4a10332063c6d044a19bae063473f43bd877a42621acc35917ed0f4e10d8ae2879f0fcc27043b182de03721acc61b15c5046e360811a867f006c00790e282372e0c08d8324859f075c4ff429f880638341ee8af68507127c250842908e600a210cc56f06b1046e1ea8813178a2fcc54d83b105da1ab408d85ed0432122414181e313320ddc20182670e1a272c1a7804d13090a0e0f189d08433046c35682ed0bf20ec41e78bf7043201345ab81b917d508667ca809b16ae2b8c1bb821883730ddc133411b864a0bb42fc84790d020f541e783f3074a13d419f81b917ba0b3c7ca816f0cbe070c141852f0236047c14f818d1ce10f3e0eb8a38864b078c4df421987620862166c399052f0e8419282cc85270ed41b7832f21d5099e1ee871284170f4c12f82971f0a0fe43418d190416099c1498533079d))) (q (ReplayFast.packedGroup 6 0xcb6196867f081a007c1ed8ac9012a204c1c78239017603541dd854b07ca1a141aa87a10f221a4c2f7838b094e43dc6a080f7038d0e2e1f2868506aa1e9c39782710d3a0e2a1edc1ef07b6270c360869107b70f6c1f0845f12910f865c383db8d820f6c49243df81d241b21d4c92111e213f4044837f00f608146d34389966e2cfc14b8a6a86530f1c19440b784e22e3c05b8b0c8673046c1fa432f87da157c1e38f9d20f21d441c4432d84e22e22193c271138909ce4a58271806e0ea413886b7065d09c60f8832d08e6025413885750a1e09cc2c680a3206637fc3598c411ebe08e4309817109861b4c0cf8fc5008e43dc19380c884e71adc206427188e602542bd82710af20fec2c68485014640cc6ff8ef71ebe09d411c813d03060b0c0cf82730a3d09c623980950d6e0ce413886ad07be0f847af851b0a4a076450e824d13ad0f7e35b83df170109c623980950d6e0f6c11c814907c2076450c8271142d11e64938373123511ce35b867e828305040b1445fa11202520d9d01d1d9606ca21fc3ed1d3910ce4098ee488530e4487841c39f6e3adc03581c2884f01ac097442587fe07944e0441587720bf405185350a5611f40558201142205bc153839301ba10a40678f930945101e07382fd07610ffe1ef83ff012a07640f881e504ca422406989f684cb15ec772826512c10ffe04a83df01aa00dc1de81f103ca1b1c4c543df87be120404a84ff03b207c41ff9089142a025484484cb16fe0fd6409838f047202ec1fa43ff8d8e0cba1f0c1d903e2287a1efc09503e20f7c84486bd170d0f7e0f281f10d8e1af44d343dba13e02521dec30101ce0842161c57905850ee635486dc875f172414c42cd8d0a2e2210fc3e1159e0f7c5a1420b8d0a2b22016c21f080200b2050c68305f20fe40e58d19041618742f78607059a02847b942918ce60a42141c55b0505079e72d81e6874315ac2564017860e005a002c3c700090c6e00185d482b71acc0ad41cb816a072a12ac3c7063508662b4821883e707cc55a401f865a007a058c0b104a904fe0d2813e8717152c2be435b81360f6c46d43398aca15a450c42d58bfa1842164c37b07150ace1bd82c885630c641b782b284db0ebc1b7826681d70f7c16a40b7974209c45ca403784ca02dc04a88c718520cb400f90dd04da0ac401b85630af203ac6f5838303e207bc497891b1fd2249a05bc339012901fe05b84c700fe04c219cc26501a60cbe0f88690852f15941264265865a007c20a826485230d6c29342658d6e0cb400f82650786179c002832f070630a414881ef129625047f4891e85230cc41484265865a007c1e190950c19039605580e484b30ce412c415d954e174455440e18d060fe468c83cb05f202f407083950b3903861e5825f05f202f405581cb0536195c14b802881570994070847301560262072c4c702ba04dc09c80e501b90cf62638fd4852f039414b42b18abe184c158433b857608842cb433980060d0a197c5670b7d0a461e183f703460c8447082910686429419e42b59f664162109c3f7206a070a00bc3f70346097c30183cb0426005a099c03d026509ee1d0850683970be412f83cb0e3900de1fb84e704f6090c83681ca803f007c0f980d5006d077615481b0806f076401b81dd056a1b1c22f42b5806e1b040ec81dd0d6e07944b9857b092613fc31187a10f220ad418186a90302258c0b6870a83bb00dc35b808d0d8207bc0ec90890d8e15ec1dc84e506763d7c7ce842711b100de0f881d90af6437419c80371425074e21284b4803f007c06a81d9146d024e37b83bc804b0cbc46b401f83b2074c0f980d50d8e024c36081dd0d6e0ffc844845f080e43d4012861b07ca1e843d287910df600ac00f8303017a1aa470085ef0d2631941708385201e258a1ffc0930d8215ec17d849306760ee41ff8f9d084f026c1ed41dd8a1e0772203c1e512e10ffe0f788d887b7096c16d85db00550ee67fd88e8867707bc47542d584b60b5484641eb827204d402f808683bf04d45b6813883a7074c06a8a3703be2e020e9c0d503a6024c0ef90dd03d6034c4b542b592ba00ac4b841dd8a96151c52241d38126035450a81dd03a60cec49242ab8bee0efc15a424d8a9600ac259896683e72acc06a82ab03e6169406981d903ca257a0fac24d03e90ce60698ee481ab07c406a833915660ee40f983fe8773034c367433981aa0ce40f7890086730ee41ed80d5080e02340f7890d067223b47af86d086731b04487891100561e3c7b186d10786001419c83830a4e240a203c6b707710ffe01b8ac687b71b1c1dc433986720a8a1dcc0d5055707c456440d58772035213ac4cb0555035604683db01aa09d484483fe803b096c00e43ff83ca263a1fac3a50866054c0e1870302610f6e06a81f1160d09d613a83b981aa0ea60f886b7160d0e2680285e51c4909d606a827503b63d7c0464387887e0c3e6b0907684eb09d40f880d5160e0c3c23181da84eb07c406a86c7160d076e0f281ef1185035606a81f103b61adc1c382750d210e1e35b84170d21076e0ed86b701a9076e06a857907f6068c6ff90331dee076c85e838703060ae41e688c6870f024c15188c681ab07c40f280d5071227141c3838907da0f0c36086c708120c0c1f289c3138225e430d85f7077e1b5c0154389870e42240464387811a) (q (ReplayFast.packedGroup 6 0x401402381851c420d7c6d14185878e0d4403a8147057e00240b781750ba603442a08ead0d6e413c0c281d3070e04541bf86af09fa152c0f982e509cd051e0db853102ea05bc3478146870f1a1423985f50c99074e004838302ea413c0c283510292002c2a082bf03a60e1c6ea8d7b06fe043c258854683a701dc2ff84df0962074a03ac18506a2002415f83cf00ea066408a802a879f0afc004816f02ea174c2a081850c1e1aac1c386dd00550e1e1e38ed71bd906160ba800902de174c15f86c709b100261e38009070e06140db852b1fc60494508400980120f3c83b40098012199c84482bf079e3f8c6ff852b20f204f43f3818300da121c0958462890f035c09b82fd061218c435886ab0c1e3bf41e980b6879f002408e846280130fb41e381b1036e14ac7f181c701be004c004418587da0afc1e38201070e06c40db852b1fc6071c06f8185055200ec0138138870f0f1c05980a7090e0f3a0a1c3ed078e06841c38fe3038e050c00483ab0a6241e21c3c3ed078e14ac29b865f20f1030e06180f5015a0fb405f85e11dee14ac2bc907909b21b741c38ead0c621ac479b438787da07f40cc8ead0c621ac41c38dee8dbb401c14546d39ebe0582368c567096a12b42a983c103f242143cc819521151b3e1e583ab05b20c8c05a86ce8aeb104410d860a897b12f432386430c963d72262c3f50b3a15d426285968d9f0e446b646c3800a1aee1da9044800b001468446b1800a42da1acc00506b10f4e00283d2880b00142024027800a009a06bc00501ad07e600281f8886f001421b46af800a418a1b8c00506e11ab600290ca8d5700145ed45ed800a17b2353c00519d51a860028fc88d3b00147de4699800a327a34bc00518f91a56002890a8d23001452f468d800a27ba345c00515e91a1e00288ac8d0b00144a84681800a302a33fc005139d19de00289288c9f00145e2464d800a24e231ac00517fd18860028ac08c3f00144cc4611800a2c02306c00516a1182e0028b3c8c0f00145b24603800a2d9a2ffc005129917ce0028bce8be3001452045e9800a2d7a2f3c005171517760028aea8bb7001460145d5800a30122e8c005154917260028bea8b8f001452445bf800a272a2dcc00517ad16de0028b908b4b0014604459d800a25b22cbc005145916360028a0a8afb00144ff457b800a286a2bac005149d15a60028b988acf00145bc4565800a2e5a2adc00514c9152e0028b1a8a8f001448c4533800a2caa291c0051659141e0028b0889fb001459844e7800a2cca272c00511f1132e0028a72897f00144ee44b9800a2a5225ac00514f912ce0028aaa895f001455144ad800a268a24dc00513a1124e00289b6891700144c84489800a271a23cc005097111ce002895288bf001456d4425800a261220ac00515e510460028aca881b00144e64407800a30021ffc00516c50fd60028a5087c300145cd43df800a294a1edc00518190ef60028bde87530014607438b800a25521c4c00515ed0d6e0028aae86ab071c7fa432f9df63b7c1178f3c865b26940eb896e865315cc7b287e9051d0c9e7ec84f0864b0e041bc891a85f70b8416e892a855b0e3c6fd42978ab23072146c005154a297c3118aae851700145f9428184de09ca13fc005056625f2139c005137d09c6002827e84df0744052426580d6385a126c00514ca2ab42dc8aa283e300145328aad041a2a8a085cdbf1e02042c70541ef800a42fc53e41e5800a0a2a0edc00514fa0ba449441d9800a2eaa0e9c0051232254c137894c8087126c02141658aa217f4173904482c700145924111a0d6071c1c78c8881e700145f240d5800a2a6a05bc00516ad02960028a38806f001401b40958bee17d453b408d800a2fd203fc00515c500de1028a72805700144a24025800a2fda00fcb83000b07c40f283db000a01fc00f8037131d007e088801f0bfe01344de8481064e16a44cb82710d8e0ee414080950d12101c20a84c7139225ec12689aa803f076400f80d504c9007e3638983003e0c9c01283bb04e202342a583250f421e442dc86930bde02944de850f139200ac4bd40a5817a0c0c7004025884a12044c182710502152c05289a90a3626ea00fc1ef04e2007c14681db11821b1c2b381ef04e2152c34488d3004a0bec1c18481014a233c28d88c880ff267c002c3db03a601fc363845f016e07bc01b891704e202347ce809b1ebe117c002838303de12040b185a902ca03cc4a7832916b1059647b832911dd058e13888ff01e6256205bc45f04e2059404681d903de3d7c7ce88d9006e026c07988dc80ff074c1ed8271081a02340f783df006e01fc1de8913016e0e0c7ef85770c4211e43a38410816f09c40468f5f006e07bc0e9840d00fe0ef448983db0c16146c1d4407f83a6103433f804d170200dc58383db04e202347af867f017610340e9804d014614d411c8149016e11f409e80e7090216a403f83a5067a0e2203fc03707b62e3453d8163052e01fc5b540b7806e1a241388b9f016e2a0414b833d16e1074e1ed82ad0d8e117c00f8271065a0fb400280d507060eec2b2808d03de0cbc372827303a6242413883e50d0e0d520e9c54b0f421e9c3c8872f0d2615f42f784a703a50cb622f827102ca02340ec81ef1ebe3e741ad88d8855b0f6c20680d50cfe025419683ff09960ce45bf83730559) (ReplayFast.packedGroup 6 0x9465e5861b15ad086e20f821b08ae11246f2421b9bbe11447a141d183a209ca105c20b059a2b3a0eac4c320d502661af9092806b0984054809908ea19b2003c2d103ae001c5c981d70a261592003c1d5128e0734364840d01ae0f0c35b9095082a00d43548561060602e45ac82ad0cc2001c112837904361ac477840358d6e0f6c1e19095178e09442a880d70d5612cc1df803485a307544a381d7039a06745e3856d170a0f0c168840d01ae0944614867b0aa2101c26f86b7212a0f6c20a8ff107fe3b3c35182d30d5612cc1df908504b61e3c3ca879701de14a439d86f70406428423d832685a31b245c2425181ae1a02121c2710082090c0b1825104e60e947ef80f309021722128c1e3003d090e2eb826c842f0bcc17584b48387090c25a82e30d21011e02383608253156c1ad85d10b52132a020c1290082009c15480e70c6e11f40d883ed0d3e10220d8c47d01ce08040b781c3026e06c409741c38402028c29a852b01ce0fb45088393010e3e641638039007e1ddc3ce8251026a128c26a412985520fb40208027020618dc1ac86310252085c78b81c30a1210fa094c6370c620d640138129042f0b8403f41299e42112c22784531e263c746e5842f02523804783821704923aca15fcf5f04d90af60a180b6856f0d6c1f081430c05010606b80f505520fb40048f6100820adc139808d0b5e009215bc30301a90aa606b86370d950a4e2b481e30cfd09b600f825583c609ca123c2e303c61092121c2db05da10420e9c2e1069906de12381b708a611347a541b79eaa11647a241b181ba1352081c1d90d6a076435f81d3030a06c40ec80e90c36040c1ec82e31f0206dc201870d1ec61a94311852104862d2c1a78a8a848741142fb8513150906de0e981851f0206c40ec80e902060ddc1be8aff14da2d2c2fb8519168e153c34981b70f1e105c7b186231691074e0c2838103b2409c0c281b101d2040c17181d3132a1afc4d88267135906c60ec81850486409c0d8424383b21afc12189b3151a040c5a68185177e154c0a14243848607640748a8d04b6040c5a6818507b20b8c84f80d3177e2c5c2fb829284872a340818b4d030a07645d386bf177e15440a141d383c606120d8c1e31365040e0ec818503623e2431b816f02062ebc0ec83f31eca03441008fdf01d20b8c3648ba90ad6188c2ec838d0f520e1454186db1c1a06f476c41b1830a06c40ec8573038a038c0e383f3175e074c2ac82af0a262c3c5a2826d1751074e0f189a8836f0ddc0f189948363076407482e3030b07643648b68828f028c2958c12828717dc1df83d705da12a2087c5f501f7154425440e98d92030e28c80c301d2144c7c48ae081d31ad407480fb09be3e24574848107422acc55f85a703c6260a07dc0e91f122ba426f83a11f122b9c55f83f303c6104c4c140e99f122b22061cf8915bd027625a81e312f10246020808183c23ff403bc00904e501d619d82d0808301fc17e802a806b1ac401a40338b1e411a00ec64913b217dc518400b8c5628ba004c009057e002c20b802708c5002e02086b7057e00741e383ed001215dc00580f51dee3f7c3018ed700ee3ab42cf8d5b07110076004825501ea03ec00583ed0aee3bdc29d82bf00660a8403a86b90d56183c68b8e2b0102007203ac3bd06b602741d440338066002415f82550a7603ec07482bd00ea002c07a80250d721aac30784d90dba39540c98dec8067002415f82550a7603ec07482bd00ea030c00583ed0aee3bdc7ef84e3055200cc35c860309ce0dcc1d440338d56183c00e400b801203ec15f800b006601d407482bc8067002c00482550a763f7c15f809108c6043c355860f0066138c00e410782861a2a00ec0f509b21b7400e81071c25050e310837303e503a6074807e821f0bfc32e845f0d161a442cf85fd0475030e004857706960afc079409181ea00241f68577038e05c477b8255057e0f1c31481b10122325c2f5865b09b1024600582bf05ee01fa03ac03b0072442200ecd7b021e37b2005c00901f603441f6853b04aa0afc1e3864f011a0b941458409060a027406a400981860fb400e80090706002c03a8c4f18ea158c0b382bf012202da061c009001601d4627801d07da0afc63a8579004901d603a800b057e02da048c6730b52149c3d186d51ef203cc614816280eb00241c1816d00ea41dc1f6801d038e14ac7cd900300d20c3c15f83d300ee364a00ec00b00120e0c15f83c708c614e400e8075016e0094339837900ee376203ac00900830afc015401d801637fc819806701d20adc00981430305002e36382bf05160fb400581c720660afc02086b100ea3d7c2b1907701a20024048838b09ca007434a4091857e01d47af80d5057e002c819802505de002c83b83ed038e010481982bf0d62158c068838d00fd0106005907707da071c2958f9b011e16cc02083c70486050c15b8a1080eb002c83b83ed038e14ac7cd808f0b66010400483c7191201d4121825f028501d615f83ed038e0f1c83b852b19123e6c85e80c30055002e00483c702ea3b5c0b7817500160f1c7f1852b1f36178429b907900820a9c0488c3303420d7c80e8da2801705bc0ba85d3057e150400591090bc2409436386ab0c1e00ce0198199032a363a005c6c7078e0fb42048351036e14c40ba800b0012068403a904f028e)))) (q (q (ReplayFast.packedGroup 6 0x3ac41278eda82ab09241208f1e82873c1479c82451d7d04fe1f8902c823719443074107804a0fd207dc37706fa1842072c5070ad2179c1b9860a81bb037420883e507c103761ee83d90711028e08385dc813b19f433d83a880ef1a8433b82dd0d2901061a083e0804b01dc0f18273013a09c40698c29004a153c2a885f2804b027413886370146009402081c3027e0f6406e82bd076a035c4bc84cb01a61aac07d84b881bb0274051802501ae18dc06e811b12f1037607282710bee04fc1ec83b5004a010405181c30586185406e869305961e3a06ec0d7004a18dc161829f013a175c02080a304e2153c1d3848904ae03740cf8283098e090a09fc271013a028c020802501ae18dc34881e3084a034c22f85510286188408dc5d70d95027601280410146070c06b8637004e02740aa8691096a156c1ec837d03c607c44bc840b0236037c07186ab0c1e07a409f8e3c82ab009400f82710bee009404e80410146070c0ad8fdf02aa18440a1854f0aa214cc08d854a82ab3f7c34b83bf06fa03b4822820d0aa2177408d845e813b09c404e80250082028c0e1815502b6104428381ff0959056e2fb81e3084a122c1be80ed87b2096c076844082ab09c404e85f702b6039401280410146070c06b8637047240cc1b080130586067c0aa409d82b6039401280410146070c06b8691096a156c1ec809d090a0df40f8415b804a035c31b86cb0c6e009402080a30386035c355860f02ab009c09f8e3d06c200ec6e481991e0904fe01381951e09028e05180e5804a0aa2051c0a30096035c0d186370d060fec072813f20660ccc1e880b9008e05c420b86590656310209fc2710082028c03b80e50d2e00943538247074e0ed482285f503c6124a072c0770146010413880e502aa056c09f4155853e012c819840f07a202e40b785ea827f078c09f4047808e103a09fc3b5074e1094249848b05c60f642fa837d2089039605180d70c6e0b0c3308041206d028e01282be8083010406a8077028e095203bc025003d0106012801f014614d421c804104e209a40f1807709360394012843904e2027c15b40e58a9e15442ea83bd01760cf204fc0e70876009c366407783c60bb405185350872010413885f7077e0f7413980770f361b6c1c0840280ef025c349864f0a9e02ec19e80f2804b035c04680250d6e027c072807707720352072c63701ae0fb435b80911ec2010400486a90d2225e42ad80e708fa08fc0b780e502961aac307837f1c85027e35b804100120fb406b82a100ee3f7c354828d0f421e4428d824d07860c8483d90a5068632f40af80030b2204fa012c009004a09ca03bc077004a01fc31b86310d62035405b804b05c2167c1e98ee6804b009404f80b6804b055403f80251bfe034484886f901d5009603f825b05b60f0431b86b1004a0d4c8484155809a10e42e490c90049027e3a287990db2154c1e08155012201fc767843908fa058c020816f029603940d6809f0c9d05567ef85c90e8a1e3c7b18623025b1adc01240e9a01203a479f86451e7503a680480e90c7e3ce2074c63b2011012e025830301d2049600f812183ae0292074c2f901d2012c01385791bfe038c0d183fb01be0b34238822b059e368a074c04b0606035c18386ca80970c1c17c8303204e012c67286b50416078c4e080e90c36271205ac251178d012e35a82f9060e18c40259027016a3cb40ca818f0332393474481211bc102d617c83070c62409c18180b5025a055428e812508aa3cec0ca818f1d2a43e472c41559e6e06540c78e571d26048609e803b21f2145c0af40b585f20c1c31880b5094204842238457089214246f44121894e012c813830705f20c0c09285170242317c2374121894204840c981991c8a3bc409e815f011608241188ec0824312846de8dd7032a364409e815f011608241178db0816b0be418386310096409c18180b50242133c092412182421282092c525020626bc0f18b6e824338d40db40b59bde066479b405d88ca415a025c51d0a32160c02e803f1fba0be41838cfd010e409c70d906f1c3e40ec09080b500960c0c289802f1a4a0da411e866505ee08cc71c8187066e39fc31d8b2680bb160c02582f90a32387c02e80bd0aaa04c4144906f08420c6a05ac58300960be4832851d0b02146402e80bd02620a2436f906f084101762168e5b0b75012e2b9804b0256049426484cf1eca07140e48dab0736086c1f981e71f761434009404b80ba012c28c81550b7a02d405480df04363d920aac51d085502d602582f90b1e02d410084231f9600fc6d140b58b7a012c2b98155016a086c125c1c70383144c00941558a32017428e842c80bb012c2b982f9017a0c3c09880e300ba163c7e58da2829f13ec2d5405d817a15cc187813101c6012c81385130a3214742188fb700920d1c02e8155049609240e0405d829e065402e424b82aa06646c641c18332360a0aace411b0e092c719404b8ae6068c001828704fa0a142e0804b1c060c3c09880df01c6130c16c81c102aa137218dc1311932368a187c12120ca071202ec05d061e3ae41258f30861f114469042339de608cc197421b871e353202dc21b083e016c22e43058ade434217fcdb71bbe08cc6d442f787020de450281cd13250bbe19681e3039a2872172c18f0332367a168c38106f22ce2166c3230635) (q (ReplayFast.packedGroup 6 0xd0c18b808507520d6c0b3849a810b027c04284bf0b5e1672042c6ad043206a41df8084836f009406b85db095e17c42ea83bf060a0aac2f99089036d015e02b89790cfe167424d84c10de62eda02bc057039a0fd202bc057035103ee18480fb04da009c614811d041103ee18083090c6e009c02582d302aa05cc07d8c290bce12bc2ee85e90c6a0dd413382d70baa17cc13a820881f70844169804b061218dc0aa81730d4e1acc05b80fb03c616fa07dc26701f5084618083090c1616dc2ba86a702da0a4435983e0841f009c6148ee48413179c0eb85f083870c2400f411d87e60804157852b038e3d9c0b7811d0a91052e0a581c31209045e025811682071164081420788ae040a0ffc455020507ee229810283f3114408141f5889e040a0f7c44d0205079e225810283cb1124081413388b6040a073c0e7026503167d980c48003113c00041dd801202920edc15906510766219834882130424304414381ea050a0e5c3cd03b9070e16f82fa8187030c01241bfa1e6087a068c6bf01a106f62ac8e65007618ca04bc17305161a6404b879b0db642020dbc54f0aa612220bfc0250d660a2a0bbc2e705ba1a4204bc28b012e1aac2e185f2829b144c35b815f029a144c359817585160094090414d8a2605320b3c3c10cf615c43a24165861a012c189414d8d6e007a03cc0790205002e00e800a8217198c4a38051897a191c085805080af015c260410b8c8e18fc3228f2280f7042c03d8db882970bc417a82df1599051e03087031eea05fa099cf3b1e66190c7814117837a19d2084c6bf01ad0416255810281cf04140738f00820b192c3208f3681cf18fc78340d181ae06da00ac0d70c6e1b2c2028015042d031682f9059058d02ae24d81cd07bd027e1fa81cd0cfd000623c84370e6600043da40879ece071c2d8808706a213b2043cc4f0026031203dc1170212383a026c7c1068500b603d8102802f3e24012828b0d8e3e24012828b0156005c02680e708fa0c0404f8c4f0026021c068809f07ee039c7c4802505160c0423e804d015606fc7b385370a56068c06983cd183a30a415783ab0fce19bc037813709a200b40814087843a1f9c043409f9f120094145830101ce14bc04f80ab002e37fc06b80d101b70ecc1498381038503467c4801e815711f47c4802505160c0407383f70156027c0ba816f047e04fc0688507095a052c06d84f503de38ca06dc30101b6097c0de85890ca60b1c09784d1075d03ee0f1849a81a33e24055809f01a2078c24540d19f120094145830101ce02ac23e816f02ea027c6ff80d707ee078c06880db0b8a1622068c4f504fd02ae7c4801f1f1203ec0128155076a039c23e8167009a37fc1458301015608440a3812901a2169430183bd05ce05da068c0e71bfe3e240268147025200941458301042203ec0aa83b50bda0fdc7b3856308fa059c06881650c19034606885b90a46421418c878f1ec61c0435283570c2a0412068c5a90682152a055c0ab03c6141c2db80d107c102ae24584ad0936187c15885be810f11f4030804d01ce37fc7c480250516035c04384d107ee039c012828b060206fc00b81a3068a0eb41c983cd206a0b1c82f83470f8204cc15381fb0156016c149836b0a3605341c086d0829b070c25a8567095a179c2fe814d1c85070e1d381e312f2124c24d82e70bfa43b20dfc32104f5016e237805b020506de01586c11ffd061620e810281db17dc0764103820606120d8c3130a7e0c52081c1b10a4a1d540818bac83631b140ec4047809602e43178047053106b67db8019003616520cfcff51849064e1bc8afc827f0e041bf8506821f05840128ee481c30c841f481f481430f0c160404f840e19a42fd804e802b0a9407080a107f2072c3418d190c3a036c313860904be012c1e58035002a04fc0c986c9033e26d44cf89c11386265c1da83d705e6043a0cfc1930d92072c34183f91a32187412f804b058e028407083cb054a00d400a806d06ba33720c9c1cb0d060fe468c861d04be012c16380a101c20f2c1528035002a01b41ae81930a0609bc00f4193854a072c34183f91a32187405080e101b6189c3048272802b0054367418783f2159a020c6b302be0a740b980d30082182c30684cb0bda15442fe86a7208901060af829d02e61a9c0204173876a0efc25a404182be105c069829d185205cc020856704ce0ef2020c15f082e034c14e8c2902e605dc02084b482ef15442f6904504ce17f41ad41738b6e16e42e885df076a0ddc2f685fd2089057e7ff802a82b740cc0338dfe806f00dc308415585161af4046414385e2076a09ac2a105ba088c670412d8aee038c0bb411b81ae00aa068c5a90c15033e26484fb093d014678f863b1e4100f6107901d007a04e201cc2fd07e2118401c86c904e500e601c86c90d8e0a2a01cc2fd007242541c98f9901a20fc41c8836702ce033c1e48ead00a2046c09681bf0dd61e443a286c901a904b6364812c82371b2405240518d92023201cc2fd07e21184028909507220f141b28367058a13d408d80ab0d9208fc01c813508720ec426381b0826b06a409a820506fe42cc71982eb0296103209ac1430af900e627a86550a5e04dc09a803902e600bc0f281a9040a050e0e6848a82371b2417e909507920f1408d86c70d5601441f8839106ca0b1427a814302aa) (ReplayFast.packedGroup 6 0x1aea067cb270a0a2f1a03ac0fb014200140798a3509021ad4501403381de00142ac84ff0142012c16984c9017608e435a80331406295c4f1837d01da12044fa8a350c4a06cc1b181308067001411c81490176012c34480ef203e028416983dd00662a74593837d0902100c51a870f019e1d0437e85ef059100ce02580a113b60b4c002804b0d1203bc80f81b9047202ec03a8033019d01d60508a35090227ea019c04b0d1200cc002881307260e3c35a823901420b4c0ac81531f5e27ec504837d01da27ac312807481f703d4050801d0096001406880fb143a275c4b28b870bee156406982af1da60efc3078a13024e1ad4510856b0682434450289e7044208ea07dc0d101ea03ec1908101020e02844b5410781a20284025800505a6034c6148297079a3b4c0058a350292026c26f854f218e1e543cb873b0dee13c41a1820304ee276428e81848203028451e40fb81a213fc050804b030203ec4b88a0d01a60ddc0b6800b0c1e39f207dc4ff01420604068804b000a0b4c07d80d318523b4c005860f146a049c2a786b5096e0b9435d40fb876a258c0dc86b512e503d6050801d03c62852079c519000903be050801d1429015e322863900ad03862fc815c818f031c1b78234819b2f1c7d58bf8818f2d6431e8b4e815717347db83e7087a0064098859b0b3203340d081ac8143001400b801d0d8a059204fc10516e5025600e804b170e025453f85f705aa2f1a04ece5b04d604e204bc6b3021e0a2a048c2a1012230f2047cf331e4e079c7974089878a00ac0028a1081030734052407b8b423a9413140798112325a03bd011128d00be01784d1099a0204015402f89a213340af400f801e00bc04f8096801f03d403c80770286097c00780a11fed003e007805300f21a9c079400f80f2050c07a807705a6003c2528c96801f097c35380f5001e01ec711829507a2058203cc51d005f02ac07080f301c200bc03c80ab020235fc07780fb01ea041c2b9808f14b60db41fb824a811f03ec083857301560384017807901de04046bf808f01ea0b4c04e8c7501e20e3c1cd806b0cf2373c6e681e71ba502762b9808f00f207840f680f507ee14fc1aa80c7013a26740098dcd030a14344d0410781c201e405581011afe03bc07a8fef00d236d207dc02f01ea135a017c0f5005e1b4c0a140f3822604646e8402f8d8a00ba077c113021a35da075c05b0a3210c2070c40106f22cea06dc37f032502ae07a808881430b4c109409f899a00ba04ec045092a3fca02cc2f100b1025e178801e80b30ba453c402f85e20bd45c24001812e0004236802e8003025c0008eab08ca00be6d2809d1d5d000604f8ea900b210d402d80a1005e00040298dfc80033abc23f80c909f212ec00040a18a2a025a04fc0971d5e11ac6d2809d84a63a9a04bc09d0ed63abc04e8da503f6025a04ecea7031e065472e90f91c61025e8148eaa8127003c218407380e6007406185850126025c1bd8b18812f001416986bb0a9e14645e0409385a630a41c086bb0a9e02160eb8a3480e718dc00e82a102c9015e6f78f5903f63d42013c51300090076364800581ae023400e81750602021402b854f01e600741fe8005004e035c02582d30d6601cc08e80da80e70e0436180318bfa193a00ec04b01aa035c046804b010a035c0e186ab00ae153c1df86930f2e1bdc30780730516009c002832105a600740488411021e0fc41e68258803b012c04280d703861aac02b854f077e1a4c3cb86f7051600940138005064213ac15084c1210e080c00e81870786024c050833f07c61b5c07080ab0c2a19c4806401d804e0f34025808501ae070c35580570a9e0efc34987970dee0a2c26082030b960016042802700960b4c0188005009e05cc00e8567096a15ec2fe9085002e00943cb841105161bdc12d82790082061a00ec01d00621a9a00ec04b000a013c02b854f010a0b4c00e828b06021a5c35d80970bfa035204bc0850c9d007602780d7004a007434c86ba809f035c0838154800b013c07980050062021400f86a70c6e055416b864e800b03cc0dd8031010a015c169804f0c6e0c040aa8411000a117c310854f06ea17f435d404f8062007c018804b010a035c02b808d037613ac06b86a7012d00c604280d700960244184828b004a027c049400d81d60efc12d809d07c606742a680b70556421407787790d0e180c027878f0dae00c437c825d0e0a186400640eb8c0e13841d440b78de21bdc7b18797176e42141d440938516077426285970b3a12fc0498796813f012c06a80570096035c04283090d560234169809104b60a2c2a783bf0d261e5c37b8779098200c40ce867b07c61e3c38286f903ee013c36b86170c3202dc006c0eb063a0c7c006408581ae0234042828b0612007c04f8254810b02142fb80f380960352042c0fb01e6012c04f8085004a015c2a786930f1e3d8c0b384b5097e2edc35b835a82cf03ec079802502ce1a741f186b70af5059e079809f0096021407d805702ce007a055c6d70c3602aa0b3c54f0d260a8431b86b70d621b5a07dc09f004a0a02079c0f3004a0292079c0f3013e0742079c091003d027e0698026810b0f041df897880af015c28780f280af015c07d828b004a08241458025041d015e35b8091004e0f0c07d828b004a035c025869d036e30a435680570406))) (q (q (ReplayFast.packedGroup 6 0x76003800f00623d7c2b9855f071e0e4c1cb81c91dee071c00e84db010e42f40b880ff091e00dc362803c806f031402d401d808e0f340038e2d071e15cc0e3813d008207241c9800f00623d7c2af80090a2600da007c005099202ec4098339047204e41c7861300760a3a003c001003a003c14b815702a2130c002841703aa051c003806d1b65003e00e85a7079a3b1c007809f0a2616b201ec009036100be1c080da803b002400780010ae6156401e8005008600bc0298f951d8e399420c838f01c6037c2c3828f03d200ec09c84d303823f7c00e8059164e03345f384f317f1016617080c280a700f400085590166155c02c8053039241ac11681b480b301640d78001007a001405980a7009e15642b9800f00e2038c08f82290a261474055809d00b501c6835805f8a32401202cc001007a02cc053804f0aae15642b981b5071e07240fe811f0b6211dc2c8859920b21474075404f8ab20e7c1cb828f0369010e35a8000807b000435a8009007a003c02c800114b60b4c2ac80310bc606cc362860f008500f601e851d000100f601e800f0002027c2ac8573039210642c581b5191a41fc7f581830a1a32e201ec04f001e000404f80310ab206cc033803d218a017c038807480bf003c0008559009e00c40d98ebc809f003c000809f00620024036803d009e066428985190b5a110c2da83f300be02647b2409f8ab215cc0884071807a00040178031001e002420d8033010e01c4027c09f1fbe3e84849804f0576126204fc5ad08860fcc7b2804f01330aec18540878ab215cc06084db091a155c09e817101fa021a038c02f0002003c2ac81b30b9d00f6023803c80bf37046e181e71b8d013e77f8dbf03f63c0a023c583000101067e284f703b500f60008e65027a3b1c1c9838f0ae6156420c8f95005e00c40078009044e073c7ef803700b63f7c132803d192e042c29e9058807b1b1418a4037893e1274372805b056a197418a4031806201842488e1d1cc900c62b9906b038e017c1c78ed6805f00042ac802f0b163b1c0da803100a608b48354031800200bc2ac81b51d8e0014018813706a200dc6df818d1cdd00de0cc818f1b2900c600080050ab200bc0da8ec7014e02cc147839f073600242c58813002e003c0d981a3023e134c8358099006200f435f8036807b001411b40318c62036c1058f06805f005c00280010ab2003c0d98009071e07242c3803d213600bc01880db024608da01ec1c901be0e3c2c383d5002e00141d2842302de02cc0de8e6502723f1426784c909a6183c318802d1aea37046e48dcb090602d2017c3d5000a15640d9909b005e00c409184d3046e00de3078199018e3722018c005006204e40d78e3b033206546c2403180a608b4732402f800a132405d8239045a04e2000c00f0012025404f8031075a0f34020800102c6005c1b8802f006e02841018177000a011c159812d026a1a42017c177000a066a000c01702ee009414580d7000a00241d28fdf009e0004017803c809f03740bb816306f608140f8404182fe027a018c09f02fe027c00780950702204c004800501ae005c0208071009e0354157854501ba05dc04680310d75013e06e817720ce04fc000804f03e101c62ae8ff900e1013e102854b03e60b5c27e4041802e05dc012828b000a06ec0ad8201025a010402740a186b608142734041801205cc0209067008e0d6c85984e6808f000401b81b9025242cc291400f801e011c04fc00902bd0256004801e808f435c2078c13004a02e4295854505160a7465c8047004a0a2c0028fdf02f200ec09c802f805e147a023c02505160a7400b80d7081e435c002800904e2011c2f2813f037e039405182dd026a0854308866b0bd1003e362853f0dce02b405f83d10ab206d414783fb0b1600248138f5f02ca027c04a800f02960bcc4a34095a04e1b9c2b983d10ab206d404a8dbf0a3a00b204fc37905a20e0419286bf16b22d045a180f9157502560298491038902160028138803b1b2400e4027877e0c1200ecb81004e13245e1809f07ba025401384c90ab2304c00e8c290d7e02140508bef0a0a2c8a050c63701c1007601384c9099e025431b8559182600142da86bf0c1e0214070801d1e21027e35a8bf0804f1464013408585da2a62013c0950d6a15646098005013e204c05d8239213e034c1c781390076184c8028429051e2fbc25b8637004e0df404281d7041a0dcc316409f8a3a02542ac8c13000a16d404f8bc30c6e04140c28f0d0d7e0bb4307815d1e91027e31b8aa1179a0bb42fc81051e361afc30740958d8a2fb2013c1d713f900760c28be2800b009c00280a1003a075c51b401d800a00740138b8080eb00b417f404b9b1a07d46c44033809600cc10381ff1ba5012e7938dd102063cca019cdcd02663ca2005ce8f040e3a12003c559055d001600286c500160344067809501da001428e804b00660344067860f001605ac27f80a1003a001c0eb8075052e3b4c2d181510256027c7a48ded1d2207bc3008f4e81db001401981271da601d204ac1d70129033e01980d300eb028400e8ce48067002c00281d70a3200cc00e8b0680670074005803300e6120400e8b7e80e7075c5c3400b8016028451e80338d7e0012005c0f5014225ac34480fb0142012c16980ef0066002c03a869b07ba033c03985510702) (ReplayFast.packedGroup 6 0x12c01a84310b2641bc01080250006032c0148041002a00640158031008a006c198808300aa001c3c3877700ee003c00e8057094218ec02340078082003c00e8035003200a406580030862164c0228331003600842478023001a001a022c035004218cc2748496806b01140248034809700540cf8005001e0074012803720de017c00a802b0eee01441774029802a00640d181a7034206943c0804b030201340cf8011006e00a40318c1a809b06840d1800f003a387c00a819f000a0322025c1a50346003c00e8e1f0032012c09d81aa80970e741d183668083006400e800f00a500fe0ff81e51d1900b60208008800f00b4003403d80ca00f479781331e6100f60fd81f91e6500b601681910312065c0fc8e76805b001c0328191031636740fa8d98800f012c00381991c81008e022848f086211a42c980228003007401e8509000200fc832802d00960654032403f9c3e053c38380f6800f012c02681331c9d000600c804f007e00f4832801d1c3e004c0c0906f086200040158025002a053c3bb8347005e0454003404f807a00740228e5b0862164c0a280cb0032013c24b80270301013e0d18180807f00f4832801d010a01142188593028a396c00281370196019c2348031092d00f601f90f90a1200f40ca8058807b013c01e403f8a12016a005c03f0016040c0998e8280cb37446e781f51ba5016602c808e80c3004400281ea80b301640f281ff1e61017e00880370861016679481f51e49011e7998047031e401474740558022015402c8de71bda07d46f8405980b204cc0fc8f5280b33d5c0fd8f4e80ab40a411d40539f6e10f42c78092809f013c0fa81ff1c8d013e72881e51c95012e0258d8a809b07ec0fa8d8a808f394c0ca8f3280870fcc0b784ee807b00f4729404183ea3a1201fcd9b1b2e07fc6ce403d9c9e079c72440038b6a000a01dc28f000500e67638002806b399400140318afe000a015c6c50005009e2b98002804b1ad400140218ab2000a00fc5550005007628c80028033144c00140158d92000a008c5830005003e28e8002801b150c02a814080133a0c74581e71d1d001e0748946800700f40158043001a000c01883c5000e0fac01c8025034202e484480092211001e03f803d023602340038041006200f401590890a21001e0188007001a010c145803d0056010400f82730d46435c00783bb00220c1430183730ba9004630683730be5003e0018162801301ec084400780060034004803d00561adc04b814d001e435c003801c801f00f435b8009023601cc1fa4003806200f4015800502361adc0218f6107323b3c00c8003001e009c0068d3d00220ab43308e05044a00540e682730c0a072c609852d0a560084285851f00fa1ac42504021800a01942134011807a00ac00680b900321adc0028ecf00210066006803d005600147b0801907960e647678009004204bc0bd83448043009c8498015001e01840e58510803300f4015800d017209cc0028ecf004e424c0e6801580860a2c004803d0056001434686e90b19000e00a8009001e009c00186df007a00ac002800d017a006481081df025e131c1b54019801a00f40444003807a00ac844800307361adc70a8010800700f40159089000a003405e839507960a5400184670076004601380430c621ac401384a1189600fa007c027001a0f2c004803d0056004400c8021034e098408b8003001e00d42339089044605f401fc27300860a2c004803d005600140e6868d03a6163201dc3ef0dc100d60078015801a0f2c00481d8801f003413083cb007a00ac00280a90536069c0108019004e010c004811b0cc20054202803f05721a9c0be814d088a003c2e44015807a00ac002800d0796102400c8021001200341e5803d0056004408b8003034e0984233817d004e0014054811b00860a6c3308fcb0cae381401a828b07de1ac46d9812301ce00540c78e72806b0034021803d0056001408d80b10069009e0488030801b0034012c273003f0734020400d807a00ac0188005001a0fac230400d808e007c004802500fe00f40158005078e2844021908901aa0a2c35b8041001a183427083bc801b010401e802b000a010c08d828b01aa1adc1e38a11001a181c0138602801b00f401580050086046c84486ab0c1e0a2c06a82db0d6e0f1c5088009016e05a47389021007630a400681b68077010c14582db04b600f408d803b013609e43bc83b709f9011e0048120802b010c145803d00560b8400a83eb00fd010e3638030803b00f408d801d0b6d010600480a4807f00f408d86ca806f001401f8036807b3ff40f681e1012a09ca01dd1092152401201bc045027100c60048124804b020413940098002002200ec5e70a0e12042b4400980120074145802502c1002600e828b004a00ac00481e104e50076363801f00020952003c1d7146a171c240857c8003001c000400f9dfe39bc2808f08800f001c0078f5f0abe00c400e87511d8e06d4057828f073200dc151803b009a00f4835806b00b500f6037805a8077001c7af800f006e30a42af801d036a1d4476380af051e0e64027857303423f3c2a1803b20d605142c98cbc8077001c2af8f5f001e00c400e87511d8e02bc0da80370546002419a830b00d236ca01bc0070abe007400781b50ea23b1c057833500be41ac07885190bc9)) (q (ReplayFast.packedGroup 3 0x6402e818f00b1001e0c78032800b002401f802d1d01000e00880250032000c0038027000a003400981c5038e0fdc715400d803a00640078029000600340038027000a032c0208e1f002a10c4837842d068e00ac00b877700363bdc3a3821b062201e4085401b810600bc01e4017803e164c013848f092e16c40a284e907ee42f40e2400d804e032c70f80491d7610c48378593001a389c24b400d803e108401d838f01b200e404540078006003c01383f30002071a002c003004e00dc00283f30086071a002c003000a003c00e8e1f00be163c00b82250191000e007801d0096000c01a800701760182003c01d001e) (ReplayFast.packedGroup 1 0x88003001e000402d8509000e002a000c019001e000c02e800900020012004c003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24079 : (runProg 6 (evenMask 217) (s24079,get4 s24079 0) p24079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h76 h80 h84 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s24079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4211,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5243,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),Z5843,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2757,Z6949,Z2757,Z2757⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4614,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1128,Z5463,Z1128,Z1128⟩,⟨Z1940,Z6130,Z1940,Z1940⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7353,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z361 16),Z4813,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1237,Z5593,Z1237,Z1237⟩,⟨Z2209,Z6454,Z2209,Z2209⟩,⟨Z3572,(R Z7635 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z561 u76 76),Z5106,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z5726 u39 39) u103 103),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R Z6742 u116 116),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4327,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5267,Z979,Z979⟩,⟨Z1735,Z5974,Z1735,Z1735⟩,⟨Z2817,Z7087,Z2817,Z2817⟩⟩,⟨⟨Z268,(R (R Z4647 u39 39) u103 103),Z268,Z268⟩,⟨Z1148,Z5488,Z1148,Z1148⟩,⟨Z1974,(R Z6192 u92 92),Z1974,Z1974⟩,⟨(R Z3233 u64 64),(R Z7495 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z385,Z4849,Z385,Z385⟩,⟨(R u93 Z1281 93),Z5624,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2297 45),(R Z6502 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3642,(R Z7674 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5141,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5752,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6775,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4402,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1000 20),Z5293,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1814 u103 103),Z6010,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2847,(R (R Z7242 u92 92) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z291,Z4754,Z291,Z291⟩,⟨Z1187,Z5527,Z1187,Z1187⟩,⟨(R Z2055 u39 39),(R Z6358 u92 92),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7518 u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4876 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1354 u92 92),Z5661,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2326 109),Z6550,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3722,Z7733,Z3722,Z3722⟩⟩,⟨⟨Z767,(R (R Z5168 u39 39) u103 103),Z767,Z767⟩,⟨(R u29 Z1510 29),(R (R Z5789 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2558 113),Z6819,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4017 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4539,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z5432,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1849 108),Z6064,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u128 Z2886 128),Z7310,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z329,Z4774,Z329,Z329⟩,⟨(R u20 Z1208 20),(R (R Z5560 u39 39) u103 103),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u45 Z2095 45),(R Z6406 u92 92),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3375,(R (R Z7555 u116 116) u123 123),Z3375,Z3375⟩⟩,⟨⟨(R Z508 u76 76),Z5060,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1403,Z5693,Z1403,Z1403⟩,⟨(R u109 Z2365 109),(R Z6654 u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3794⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z5220,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u29 Z1566 29),Z5816,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2682 49),Z6844,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4158 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4222 u39 39) u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,(R (R Z5250 u39 39) u103 103),Z926,Z926⟩,⟨(R (R Z1653 u80 80) u92 92),Z5856,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2781,Z6955,Z2781,Z2781⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4623 u39 39) u103 103),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1134,Z5469,Z1134,Z1134⟩,⟨Z1948,(R Z6146 u116 116),Z1948,Z1948⟩,⟨Z3158,Z7358,Z3158,Z3158⟩⟩,⟨⟨Z365,(R (R Z4818 u39 39) u103 103),Z365,Z365⟩,⟨Z1247,Z5603,Z1247,Z1247⟩,⟨(R u108 Z2224 108),Z6462,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3596,(R (R Z7641 u92 92) u123 123),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z567 12),Z5114,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1474 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2495 49),Z6755,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4335,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z986 u84 84),Z5278,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,Z5982,Z1756,Z1756⟩,⟨Z2831,(R Z7093 u123 123),Z2831,Z2831⟩⟩,⟨⟨Z276,Z4687,Z276,Z276⟩,⟨Z1167,Z5497,Z1167,Z1167⟩,⟨Z2041,Z6216,Z2041,Z2041⟩,⟨(R u128 Z3245 128),Z7502,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z392,Z4854,Z392,Z392⟩,⟨(R u93 Z1293 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2312 45),(R Z6514 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3651,(R (R Z7691 u92 92) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z671,(R (R Z5149 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1497 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),Z6796,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4479,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1004 20),Z5298,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1819,(R Z6024 u123 123),Z1819,Z1819⟩,⟨Z2856,Z7249,Z2856,Z2856⟩⟩,⟨⟨Z296,Z4758,Z296,Z296⟩,⟨Z1196,(R (R Z5534 u39 39) u103 103),Z1196,Z1196⟩,⟨Z2071,Z6366,Z2071,Z2071⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7526,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z459,(R (R Z4881 u39 39) u103 103),Z459,Z459⟩,⟨(R (R Z1359 u92 92) u122 122),Z5666,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u45 Z2331 45),(R Z6560 u122 122),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3758,Z7743,Z3758,Z3758⟩⟩,⟨⟨(R Z774 u80 80),Z5174,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5794 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2577 49),Z6824,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4559 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5441,Z1095,Z1095⟩,⟨Z1857,(R Z6078 u116 116),Z1857,Z1857⟩,⟨Z2963,Z7315,Z2963,Z2963⟩⟩,⟨⟨Z340,Z4780,Z340,Z340⟩,⟨(R u20 Z1213 20),(R (R Z5565 u39 39) u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2133,Z6416,Z2133,Z2133⟩,⟨Z3460,(R Z7576 u123 123),Z3460,Z3460⟩⟩,⟨⟨(R u12 Z518 12),Z5064,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1410 u92 92) u123 123),(R (R Z5709 u39 39) u103 103),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u45 Z2386 45),(R (R Z6664 u116 116) u122 122),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3811⟩,⟨⟨(R u16 Z792 16),Z5226,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1580 93),(R (R Z5822 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2714 113),Z6852,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z931 u84 84),Z5258,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5930 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2785,(R Z6987 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4632 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,Z5474,Z1140,Z1140⟩,⟨Z1960,Z6154,Z1960,Z1960⟩,⟨(R Z3181 u64 64),Z7372,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z369,Z4825,Z369,Z369⟩,⟨Z1251,Z5610,Z1251,Z1251⟩,⟨(R u108 Z2273 108),Z6474,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3617,Z7647,Z3617,Z3617⟩⟩,⟨⟨(R u12 Z573 12),Z5122,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),Z5738,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),Z6760,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4354,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z992 20),Z5283,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1762,Z5989,Z1762,Z1762⟩,⟨(R Z2837 u103 103),Z7203,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z283,Z4713,Z283,Z283⟩,⟨Z1172,Z5512,Z1172,Z1172⟩,⟨Z2046,(R Z6272 u116 116),Z2046,Z2046⟩,⟨(R u128 Z3294 128),Z7507,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4860 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1321,Z5645,Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R (R Z6524 u92 92) u122 122),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3689,(R (R Z7699 u92 92) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R Z718 u80 80),Z5155,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),Z5770,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z6802,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4520,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),Z5305,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1825,Z6048,Z1825,Z1825⟩,⟨(R u128 Z2868 128),(R Z7259 u116 116),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z300,Z4763,Z300,Z300⟩,⟨Z1200,Z5542,Z1200,Z1200⟩,⟨Z2075,(R Z6380 u116 116),Z2075,Z2075⟩,⟨Z3326,Z7535,Z3326,Z3326⟩⟩,⟨⟨Z491,Z4894,Z491,Z491⟩,⟨Z1370,Z5675,Z1370,Z1370⟩,⟨(R u45 Z2337 45),Z6582,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3762,Z7772,Z3762,Z3762⟩⟩,⟨⟨(R u16 Z780 16),Z5186,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1534 93),Z5798,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2589 49),(R Z6831 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4584,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R (R Z5446 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u45 Z1879 45),Z6088,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z3011,Z7338,Z3011,Z3011⟩⟩,⟨⟨(R Z349 u103 103),Z4802,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1218 20),Z5572,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2158 u44 44),(R Z6428 u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3527,(R Z7584 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z551,Z5071,Z551,Z551⟩,⟨(R u20 Z1415 20),Z5716,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2411 109),(R Z6680 u122 122),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3823⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z5231,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1590 93),(R (R Z5827 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2737,(R Z6869 u116 116),Z2737,Z2737⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4246,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z5262,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2794,Z7083,Z2794,Z2794⟩⟩,⟨⟨Z244,(R (R Z4642 u39 39) u103 103),Z244,Z244⟩,⟨Z1144,(R (R Z5482 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1969,Z6178,Z1969,Z1969⟩,⟨(R Z3209 u122 122),(R Z7490 u92 92),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u16 Z373 16),Z4833,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 Z1255 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6494 u92 92),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3633,(R Z7661 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z5133,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1489 93),Z5745,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),Z6770,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4364,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z996 20),(R (R Z5287 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1788 u39 39),Z5996,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2841,(R Z7216 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z287,Z4717,Z287,Z287⟩,⟨Z1178,Z5520,Z1178,Z1178⟩,⟨(R Z2051 u39 39),Z6350,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u128 Z3299 128),(R Z7513 u92 92),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R Z405 u80 80),Z4871,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1328,Z5654,Z1328,Z1328⟩,⟨(R u109 Z2322 109),Z6536,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3708,(R (R Z7718 u92 92) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z722,Z5164,Z722,Z722⟩,⟨(R u29 Z1506 29),Z5782,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2530 49),(R Z6812 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4527,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1042,Z5312,Z1042,Z1042⟩,⟨Z1834,Z6056,Z1834,Z1834⟩,⟨Z2876,(R Z7279 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R Z322 u39 39),Z4769,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1204,Z5552,Z1204,Z1204⟩,⟨(R Z2080 u103 103),Z6388,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3337,(R Z7543 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z503,Z4900,Z503,Z503⟩,⟨Z1383,(R (R Z5683 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2359 109),(R Z6608 u116 116),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3769,(R Z7804 u116 116),Z3769,Z3769⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5213,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u29 Z1555 29),Z5803,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2617 113),(R (R Z6837 u92 92) u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4147⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4599,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1119,(R (R Z5456 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1924,Z6122,Z1924,Z1924⟩,⟨Z3105,(R Z7345 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z355 16),Z4808,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1230,Z5582,Z1230,Z1230⟩,⟨(R u108 Z2175 108),Z6436,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3536,(R Z7618 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z557,(R (R Z5094 u39 39) u103 103),Z557,Z557⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5720,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2424 109),Z6723,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5238,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5833 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2750,Z6918,Z2750,Z2750⟩,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4212,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,Z5246,Z883,Z883⟩,⟨(R Z1628 u64 64),Z5845,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2773,Z6950,Z2773,Z2773⟩⟩,⟨⟨(R Z189 u76 76),Z4615,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1131,(R (R Z5465 u39 39) u103 103),Z1131,Z1131⟩,⟨Z1943,Z6132,Z1943,Z1943⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7354,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z362 16),Z4814,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1241,Z5598,Z1241,Z1241⟩,⟨(R Z2211 u44 44),Z6456,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3575,(R (R Z7637 u92 92) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5107 u39 39) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6750,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z983 u84 84),(R (R Z5269 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1736,Z5976,Z1736,Z1736⟩,⟨Z2820,(R Z7089 u116 116),Z2820,Z2820⟩⟩,⟨⟨Z269,(R (R Z4648 u39 39) u103 103),Z269,Z269⟩,⟨Z1154,Z5489,Z1154,Z1154⟩,⟨Z1975,(R Z6210 u116 116),Z1975,Z1975⟩,⟨(R Z3234 u64 64),Z7496,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z386,Z4850,Z386,Z386⟩,⟨(R u93 Z1286 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2301 45),(R Z6504 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3644,Z7678,Z3644,Z3644⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5143,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),Z6793,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4427,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1001 20),Z5294,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1815,Z6012,Z1815,Z1815⟩,⟨Z2850,(R Z7243 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z293,Z4755,Z293,Z293⟩,⟨Z1190,Z5528,Z1190,Z1190⟩,⟨Z2056,(R Z6360 u92 92),Z2056,Z2056⟩,⟨(R u128 Z3305 128),Z7522,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4877 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1355 u92 92) u122 122),Z5662,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2328 109),Z6552,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3733,(R Z7735 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5170 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2574 u116 116) u122 122),Z6820,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,(R (R Z4018 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z5434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z6068,Z1851,Z1851⟩,⟨(R Z2889 u116 116),Z7311,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z331,Z4775,Z331,Z331⟩,⟨Z1210,(R (R Z5561 u39 39) u103 103),Z1210,Z1210⟩,⟨(R u109 Z2110 109),(R Z6408 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3382,(R Z7567 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z509 u76 76),Z5061,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1407 u92 92),Z5698,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2382,(R Z6656 u116 116),Z2382,Z2382⟩,Z3795⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z5221,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u29 Z1567 29),(R (R Z5817 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2705,Z6848,Z2705,Z2705⟩,(R (R Z4159 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4223 u39 39) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z927,Z5253,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5864,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2782,(R Z6971 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4627 u39 39) u103 103),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1136,Z5471,Z1136,Z1136⟩,⟨Z1949,(R Z6148 u116 116),Z1949,Z1949⟩,⟨Z3175,Z7362,Z3175,Z3175⟩⟩,⟨⟨Z366,Z4821,Z366,Z366⟩,⟨(R Z1248 u84 84),Z5604,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2241 u123 123),Z6464,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3613,Z7643,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z568 12),Z5116,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),Z5733,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2499 49),Z6756,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4336,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,Z5279,Z988,Z988⟩,⟨Z1759,Z5984,Z1759,Z1759⟩,⟨(R Z2834 u103 103),(R (R Z7122 u92 92) u116 116),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z277,Z4693,Z277,Z277⟩,⟨Z1169,Z5499,Z1169,Z1169⟩,⟨Z2042,(R Z6224 u122 122),Z2042,Z2042⟩,⟨(R Z3263 u123 123),Z7503,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z395,Z4855,Z395,Z395⟩,⟨Z1304,Z5633,Z1304,Z1304⟩,⟨(R u109 Z2313 109),(R Z6516 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3672,(R Z7692 u92 92),Z3672,Z3672⟩⟩,⟨⟨(R u16 Z682 16),Z5150,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1499 93),(R (R Z5763 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z6798,Z2522,Z2522⟩,Z3958⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4487,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1005 20),Z5299,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨Z2859,(R Z7251 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z297,Z4759,Z297,Z297⟩,⟨Z1197,Z5537,Z1197,Z1197⟩,⟨Z2072,Z6368,Z2072,Z2072⟩,⟨(R u128 Z3314 128),Z7527,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4882 u39 39) u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1360,Z5670,Z1360,Z1360⟩,⟨(R u45 Z2332 45),Z6572,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3759,(R Z7755 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z776,Z5178,Z776,Z776⟩,⟨(R u93 Z1531 93),(R (R Z5795 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),Z6825,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4560 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z5443,Z1107,Z1107⟩,⟨(R u108 Z1859 108),(R Z6080 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2965,Z7320,Z2965,Z2965⟩⟩,⟨⟨Z343,Z4782,Z343,Z343⟩,⟨(R u20 Z1214 20),Z5567,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2136,Z6418,Z2136,Z2136⟩,⟨Z3462,(R Z7580 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5065 u39 39) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1411 u92 92) u123 123),Z5710,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u45 Z2394 45),(R (R Z6668 u116 116) u123 123),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3813⟩,⟨⟨(R u16 Z793 16),(R (R Z5227 u39 39) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1581 93),(R (R Z5823 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2719 113),(R Z6857 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z932 u84 84),Z5259,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2786,Z7011,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4634 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,Z5475,Z1141,Z1141⟩,⟨Z1962,Z6156,Z1962,Z1962⟩,⟨(R Z3182 u64 64),Z7373,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z370 16),Z4827,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1252 u84 84),Z5612,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6476,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3619,Z7648,Z3619,Z3619⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z5127,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1486 93),Z5739,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),Z6766,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4355,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z993 20),Z5284,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1763,Z5990,Z1763,Z1763⟩,⟨(R Z2838 u103 103),(R Z7204 u92 92),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z284,Z4714,Z284,Z284⟩,⟨Z1173,(R (R Z5513 u39 39) u103 103),Z1173,Z1173⟩,⟨Z2047,Z6274,Z2047,Z2047⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7508,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z402,Z4863,Z402,Z402⟩,⟨Z1322,Z5646,Z1322,Z1322⟩,⟨(R u109 Z2317 109),(R (R Z6528 u92 92) u123 123),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3690,(R (R Z7706 u92 92) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z719 u80 80),Z5156,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),Z5775,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),Z6806,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4522 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),Z5306,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1828,Z6050,Z1828,Z1828⟩,⟨Z2869,(R Z7266 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z308,Z4764,Z308,Z308⟩,⟨Z1201,(R (R Z5543 u39 39) u103 103),Z1201,Z1201⟩,⟨Z2076,Z6382,Z2076,Z2076⟩,⟨Z3327,(R Z7540 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z492,Z4896,Z492,Z492⟩,⟨Z1375,Z5676,Z1375,Z1375⟩,⟨(R u45 Z2339 45),Z6584,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3763,(R Z7782 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u16 Z781 16),Z5208,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1535 93),Z5800,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2591 49),(R (R Z6833 u92 92) u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4130⟩⟩,⟨⟨⟨Z139,(R (R Z4589 u39 39) u103 103),Z139,Z139⟩,⟨Z1116,Z5449,Z1116,Z1116⟩,⟨(R u109 Z1906 109),(R Z6092 u122 122),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z3018,Z7339,Z3018,Z3018⟩⟩,⟨⟨(R Z352 u103 103),Z4804,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1219 20),Z5577,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z2159 u44 44),Z6430,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3528,(R (R Z7585 u92 92) u122 122),Z3528,Z3528⟩⟩,⟨⟨Z554,Z5072,Z554,Z554⟩,⟨(R u12 Z1416 12),(R (R Z5717 u39 39) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2412 109),(R Z6696 u123 123),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3826⟩,⟨⟨(R u16 Z797 16),Z5233,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1591 93),(R (R Z5828 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2743,(R Z6870 u116 116),Z2743,Z2743⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z941 20),Z5263,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨Z2796,(R Z7084 u92 92),Z2796,Z2796⟩⟩,⟨⟨Z247,(R (R Z4643 u39 39) u103 103),Z247,Z247⟩,⟨Z1145,(R (R Z5483 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1971,Z6180,Z1971,Z1971⟩,⟨Z3211,Z7491,Z3211,Z3211⟩⟩,⟨⟨Z380,Z4838,Z380,Z380⟩,⟨(R u29 Z1261 29),Z5620,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6496 u92 92),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3635,Z7662,Z3635,Z3635⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5138,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5746,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z6771,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z997 20),(R (R Z5288 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1789,Z6000,Z1789,Z1789⟩,⟨Z2843,(R Z7227 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z288,Z4720,Z288,Z288⟩,⟨Z1180,Z5521,Z1180,Z1180⟩,⟨(R Z2052 u39 39),Z6352,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 Z3300 128),(R Z7514 u92 92),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z406,Z4872,Z406,Z406⟩,⟨Z1330,(R (R Z5655 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u109 Z2323 109),Z6540,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3710,(R (R Z7719 u92 92) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z724,(R (R Z5165 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1507 29),Z5784,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6813,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4528,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z5420,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R Z6058 u92 92),Z1837,Z1837⟩,⟨(R u128 Z2880 128),Z7307,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z323 u39 39),Z4770,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1205,Z5554,Z1205,Z1205⟩,⟨(R Z2081 u103 103),(R Z6392 u122 122),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z3339,(R Z7552 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z504,Z4903,Z504,Z504⟩,⟨Z1384,(R (R Z5685 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u109 Z2360 109),Z6610,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3773,Z7808,Z3773,Z3773⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z5214 u39 39) u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1556 29),Z5807,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2626 u116 116) u123 123),Z6839,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,Z4148⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4606,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1121,Z5457,Z1121,Z1121⟩,⟨Z1931,Z6124,Z1931,Z1931⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7347 u92 92) u116 116),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z356,Z4809,Z356,Z356⟩,⟨Z1231,Z5586,Z1231,Z1231⟩,⟨(R u108 Z2177 108),(R Z6440 u122 122),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3540,(R (R Z7620 u116 116) u122 122),Z3540,Z3540⟩⟩,⟨⟨Z558,Z5095,Z558,Z558⟩,⟨(R u20 Z1424 20),Z5721,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2435,Z6726,Z2435,Z2435⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5239 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z5834 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2752,Z6946,Z2752,Z2752⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4219,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z894 20),Z5247,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u128 Z1641 128),Z5846,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2776,Z6951,Z2776,Z2776⟩⟩,⟨⟨(R Z190 u84 84),Z4616,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1132,Z5467,Z1132,Z1132⟩,⟨Z1945,Z6136,Z1945,Z1945⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7356 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z363,Z4815,Z363,Z363⟩,⟨Z1242,Z5599,Z1242,Z1242⟩,⟨(R Z2212 u44 44),Z6458,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3589,(R Z7638 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R Z563 u76 76),Z5110,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5728 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),Z6752,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z984 u84 84),Z5273,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1749,Z5978,Z1749,Z1749⟩,⟨Z2822,Z7090,Z2822,Z2822⟩⟩,⟨⟨Z270,Z4668,Z270,Z270⟩,⟨Z1155,Z5494,Z1155,Z1155⟩,⟨Z1976,(R Z6212 u116 116),Z1976,Z1976⟩,⟨(R Z3235 u64 64),Z7497,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z389,(R (R Z4851 u39 39) u103 103),Z389,Z389⟩,⟨(R u93 Z1287 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2303 45),(R (R Z6510 u92 92) u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3645,(R Z7688 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5144,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5757,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z6794,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4439 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1002 20),Z5296,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1817 u103 103),Z6016,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2852,(R Z7244 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z294,Z4756,Z294,Z294⟩,⟨Z1193,Z5531,Z1193,Z1193⟩,⟨Z2068,Z6362,Z2068,Z2068⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7523,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4878 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z5664 u39 39) u103 103),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨Z2329,Z6554,Z2329,Z2329⟩,⟨Z3735,Z7737,Z3735,Z3735⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5171 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5791 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,Z6821,Z2575,Z2575⟩,(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4548,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5438,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1853 108),Z6070,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2895 49),Z7312,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z332,(R (R Z4776 u39 39) u103 103),Z332,Z332⟩,⟨Z1211,(R (R Z5562 u39 39) u103 103),Z1211,Z1211⟩,⟨(R u109 Z2116 109),Z6410,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3385,(R Z7572 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z511 u76 76),Z5062,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1408 u92 92) u123 123),Z5700,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2383 45),(R Z6658 u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3799⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5223,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u29 Z1568 29),(R (R Z5818 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2708 113),(R Z6850 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4160 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4224 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z929,Z5256,Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5865,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2783,Z6974,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4630 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,Z5472,Z1137,Z1137⟩,⟨Z1954,Z6150,Z1954,Z1954⟩,⟨Z3176,(R Z7364 u116 116),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z367 16),Z4822,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1249 u84 84),Z5607,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u108 Z2269 108),(R Z6470 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3614,Z7644,Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z5117,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1483 29),Z5734,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2505 49),(R Z6758 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4338 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z990 20),Z5280,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1760,(R Z5986 u92 92),Z1760,Z1760⟩,⟨Z2835,Z7174,Z2835,Z2835⟩⟩,⟨⟨Z281,Z4705,Z281,Z281⟩,⟨Z1170,Z5501,Z1170,Z1170⟩,⟨Z2044,Z6260,Z2044,Z2044⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7504,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z398,Z4857,Z398,Z398⟩,⟨Z1307,Z5638,Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R Z6518 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3675,(R Z7693 u92 92),Z3675,Z3675⟩⟩,⟨⟨Z696,Z5151,Z696,Z696⟩,⟨Z1500,(R (R Z5764 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R Z6800 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3980⟩⟩,⟨⟨⟨Z88,Z4516,Z88,Z88⟩,⟨(R u20 Z1006 20),Z5302,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨(R Z2862 u64 64),Z7253,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z298,(R (R Z4760 u39 39) u103 103),Z298,Z298⟩,⟨Z1198,Z5538,Z1198,Z1198⟩,⟨Z2073,Z6370,Z2073,Z2073⟩,⟨Z3318,Z7531,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z472 12),Z4884,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1368,Z5671,Z1368,Z1368⟩,⟨(R u45 Z2334 45),(R Z6578 u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3760,(R Z7770 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z5183,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1532 93),Z5796,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2579 49),(R Z6829 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4573,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5444,Z1108,Z1108⟩,⟨(R u108 Z1862 108),Z6082,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2968 u60 60),(R Z7321 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z347,Z4799,Z347,Z347⟩,⟨Z1216,Z5568,Z1216,Z1216⟩,⟨Z2156,Z6420,Z2156,Z2156⟩,⟨Z3506,(R (R Z7582 u92 92) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z522 12),Z5068,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1412 u123 123),Z5712,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2395 45),Z6674,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3816⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z5229,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1582 93),(R (R Z5824 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2720 113),Z6858,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4236,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z933 u84 84),(R (R Z5260 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2787,Z7054,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4635 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,Z5476,Z1142,Z1142⟩,⟨Z1963,(R Z6160 u122 122),Z1963,Z1963⟩,⟨Z3183,(R Z7384 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z371 16),Z4829,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1253 u84 84),Z5613,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6482 u122 122),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3620,(R Z7654 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5128,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1487 93),Z5742,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),Z6767,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4356,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z994 20),(R (R Z5285 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1765,Z5992,Z1765,Z1765⟩,⟨(R Z2839 u103 103),Z7207,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z285,Z4715,Z285,Z285⟩,⟨Z1175,Z5516,Z1175,Z1175⟩,⟨Z2048,Z6276,Z2048,Z2048⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7509 u122 122),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4868 u39 39) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1323,Z5648,Z1323,Z1323⟩,⟨(R u109 Z2319 109),Z6533,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3691,(R Z7707 u92 92),Z3691,Z3691⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5157 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1504 29),Z5779,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),(R Z6807 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4523 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1010 20),Z5308,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨(R u128 Z2874 128),Z7267,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z314,Z4766,Z314,Z314⟩,⟨(R u20 Z1202 20),Z5546,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2077 u103 103),Z6384,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z3333,Z7541,Z3333,Z3333⟩⟩,⟨⟨Z495,Z4897,Z495,Z495⟩,⟨Z1380,Z5679,Z1380,Z1380⟩,⟨(R u109 Z2357 109),Z6588,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3765,(R Z7783 u116 116),Z3765,Z3765⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z5210,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1536 93),Z5801,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2613 113),(R Z6834 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4134⟩⟩,⟨⟨⟨Z141,(R (R Z4590 u39 39) u103 103),Z141,Z141⟩,⟨Z1117,Z5452,Z1117,Z1117⟩,⟨(R u109 Z1917 109),Z6114,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z3021 u60 60),(R Z7341 u123 123),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z353,(R (R Z4805 u39 39) u103 103),Z353,Z353⟩,⟨(R u20 Z1220 20),Z5579,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u108 Z2166 108),Z6432,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3530,(R Z7606 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z555,Z5089,Z555,Z555⟩,⟨(R u20 Z1418 20),Z5718,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2420 109),Z6719,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5234,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5830 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2748,Z6874,Z2748,Z2748⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z943 20),Z5264,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1723,Z5966,Z1723,Z1723⟩,⟨Z2809,Z7085,Z2809,Z2809⟩⟩,⟨⟨Z263,(R (R Z4644 u39 39) u103 103),Z263,Z263⟩,⟨Z1146,(R (R Z5484 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1972,Z6186,Z1972,Z1972⟩,⟨Z3228,Z7492,Z3228,Z3228⟩⟩,⟨⟨Z382,Z4840,Z382,Z382⟩,⟨(R u29 Z1266 29),Z5621,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6498 u92 92),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3637,Z7663,Z3637,Z3637⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5139,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z5748,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),(R Z6773 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4387,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z998 20),(R (R Z5290 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1812 u103 103),(R Z6006 u116 116),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2844,Z7233,Z2844,Z2844⟩⟩,⟨⟨Z289,Z4751,Z289,Z289⟩,⟨Z1181,Z5523,Z1181,Z1181⟩,⟨(R Z2053 u39 39),Z6354,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R Z7516 u92 92) u116 116),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5658,Z1341,Z1341⟩,⟨(R u109 Z2324 109),(R Z6546 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3718,(R (R (R Z7720 u92 92) u116 116) u122 122),Z3718,Z3718⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z5166 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1508 29),Z5785,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2554 113),Z6814,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4532,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1057 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1845,(R Z6060 u92 92),Z1845,Z1845⟩,⟨(R u128 Z2881 128),Z7308,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z325 u39 39),Z4771,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u20 Z1206 20),Z5557,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2082,Z6402,Z2082,Z2082⟩,⟨Z3372,(R Z7553 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z506 u76 76),Z5058,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1385,(R (R Z5686 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u109 Z2362 109),Z6612,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3774,(R Z7833 u116 116),Z3774,Z3774⟩⟩,⟨⟨(R u16 Z786 16),Z5217,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1557 29),Z5809,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u20 Z2647 20),Z6840,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z4152⟩⟩,⟨⟨⟨Z174,Z4607,Z174,Z174⟩,⟨Z1122,Z5459,Z1122,Z1122⟩,⟨Z1936,(R Z6126 u92 92),Z1936,Z1936⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7348 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z357,Z4811,Z357,Z357⟩,⟨Z1235,Z5587,Z1235,Z1235⟩,⟨(R Z2187 u122 122),(R Z6450 u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3564,Z7623,Z3564,Z3564⟩⟩,⟨⟨(R Z559 u76 76),Z5097,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1425 12),Z5723,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6734,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3845⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5241,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z5837 u39 39) u103 103),Z1606,Z1606⟩,⟨Z2754,Z6947,Z2754,Z2754⟩,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4220,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z896 20),Z5249,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u128 Z1647 128),Z5853,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2778,(R Z6953 u116 116),Z2778,Z2778⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4619,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1133,Z5468,Z1133,Z1133⟩,⟨Z1946,Z6140,Z1946,Z1946⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7357,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z364 16),Z4817,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1243,(R (R Z5600 u39 39) u103 103),Z1243,Z1243⟩,⟨(R u108 Z2219 108),Z6460,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3591,(R Z7639 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5111,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1473 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2494 49),(R Z6753 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4334,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z985 u84 84),(R (R Z5277 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1751,Z5980,Z1751,Z1751⟩,⟨Z2828,Z7091,Z2828,Z2828⟩⟩,⟨⟨Z275,Z4680,Z275,Z275⟩,⟨Z1158,Z5495,Z1158,Z1158⟩,⟨Z2030,Z6214,Z2030,Z2030⟩,⟨Z3237,(R Z7501 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z391,Z4852,Z391,Z391⟩,⟨(R u93 Z1292 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2305 45),(R (R Z6512 u92 92) u116 116),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3649,(R Z7689 u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5146,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5760,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),(R Z6795 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4447,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1003 20),Z5297,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1818,(R Z6020 u122 122),Z1818,Z1818⟩,⟨Z2853,Z7248,Z2853,Z2853⟩⟩,⟨⟨Z295,Z4757,Z295,Z295⟩,⟨Z1195,Z5533,Z1195,Z1195⟩,⟨Z2069,Z6364,Z2069,Z2069⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z7525 u116 116),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨Z455,(R (R Z4879 u39 39) u103 103),Z455,Z455⟩,⟨(R (R Z1357 u92 92) u122 122),Z5665,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u45 Z2330 45),Z6556,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3756,(R Z7742 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z773 u80 80),Z5173,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2576 49),(R Z6823 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4020 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4556,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,Z5439,Z1091,Z1091⟩,⟨(R u108 Z1855 108),Z6072,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2952,(R Z7314 u116 116),Z2952,Z2952⟩⟩,⟨⟨Z334,Z4779,Z334,Z334⟩,⟨(R u20 Z1212 20),(R (R Z5564 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2122 109),Z6412,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3456,Z7574,Z3456,Z3456⟩⟩,⟨⟨Z512,Z5063,Z512,Z512⟩,⟨(R (R Z1409 u92 92) u123 123),Z5701,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u45 Z2385 45),(R Z6660 u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3801⟩,⟨⟨(R u16 Z791 16),Z5224,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1569 29),(R (R Z5819 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2713 113),Z6851,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4227,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z930 u84 84),Z5257,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5868,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2784,(R Z6984 u92 92),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4631 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,(R (R Z5473 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1957,Z6152,Z1957,Z1957⟩,⟨(R Z3180 u64 64),(R Z7371 u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z368 16),Z4824,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1250 u84 84),(R (R Z5609 u39 39) u103 103),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6472 u116 116),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3615,(R Z7646 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z5119 u39 39) u103 103),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1484 93),Z5737,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),Z6759,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4340 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z991 20),Z5281,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1761,(R Z5988 u92 92),Z1761,Z1761⟩,⟨(R Z2836 u103 103),Z7180,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z282,Z4706,Z282,Z282⟩,⟨Z1171,Z5502,Z1171,Z1171⟩,⟨Z2045,(R Z6270 u116 116),Z2045,Z2045⟩,⟨(R u128 Z3293 128),(R Z7506 u116 116),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z400 u80 80),Z4858,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1316,Z5643,Z1316,Z1316⟩,⟨(R u109 Z2315 109),(R Z6520 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3677,(R Z7697 u92 92),Z3677,Z3677⟩⟩,⟨⟨Z714,Z5153,Z714,Z714⟩,⟨(R u29 Z1501 29),(R (R Z5767 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z6801,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4519,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1007 20),Z5303,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1824,Z6046,Z1824,Z1824⟩,⟨(R Z2864 u64 64),Z7257,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z299,Z4761,Z299,Z299⟩,⟨Z1199,Z5541,Z1199,Z1199⟩,⟨Z2074,(R Z6378 u116 116),Z2074,Z2074⟩,⟨Z3325,(R Z7533 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z475 12),Z4885,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1369,(R (R Z5672 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2335 45),(R Z6580 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3761,Z7771,Z3761,Z3761⟩⟩,⟨⟨(R u16 Z779 16),Z5185,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1533 93),Z5797,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2587 49),(R Z6830 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4576,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z5445,Z1111,Z1111⟩,⟨(R Z1867 u116 116),Z6084,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2970 u60 60),(R Z7332 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z348 u103 103),Z4801,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1217,Z5571,Z1217,Z1217⟩,⟨(R Z2157 u44 44),(R Z6426 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3512,(R Z7583 u92 92),Z3512,Z3512⟩⟩,⟨⟨Z550,Z5069,Z550,Z550⟩,⟨Z1414,Z5713,Z1414,Z1414⟩,⟨(R u45 Z2398 45),Z6676,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3818⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5230,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5826 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2734,Z6859,Z2734,Z2734⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4239,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z5261,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5958,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2791,Z7082,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4636 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,Z5477,Z1143,Z1143⟩,⟨Z1968,Z6170,Z1968,Z1968⟩,⟨(R u128 Z3199 128),Z7489,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z372,(R (R Z4830 u39 39) u103 103),Z372,Z372⟩,⟨Z1254,Z5616,Z1254,Z1254⟩,⟨(R u108 Z2279 108),(R Z6486 u123 123),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3632,Z7656,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5130 u39 39) u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1488 93),Z5743,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z6769,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4362,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z995 20),(R (R Z5286 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1786 u39 39),Z5993,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2840,(R Z7209 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z286,Z4716,Z286,Z286⟩,⟨Z1177,Z5517,Z1177,Z1177⟩,⟨Z2050,(R Z6284 u122 122),Z2050,Z2050⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7512 u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R Z404 u80 80),Z4869,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,Z5653,Z1327,Z1327⟩,⟨(R u109 Z2320 109),Z6534,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3707,(R Z7708 u92 92),Z3707,Z3707⟩⟩,⟨⟨(R Z721 u80 80),Z5160,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z5781,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z6808,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4524 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1011 20),Z5309,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1831,Z6054,Z1831,Z1831⟩,⟨(R u128 Z2875 128),Z7268,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z317,Z4767,Z317,Z317⟩,⟨Z1203,(R (R Z5551 u39 39) u103 103),Z1203,Z1203⟩,⟨(R Z2078 u103 103),Z6386,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3335,Z7542,Z3335,Z3335⟩⟩,⟨⟨Z502,Z4899,Z502,Z502⟩,⟨Z1381,(R (R Z5682 u39 39) u103 103),Z1381,Z1381⟩,⟨(R u109 Z2358 109),(R Z6606 u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3767,(R Z7803 u116 116),Z3767,Z3767⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5211,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u29 Z1554 29),Z5802,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2614 113),(R Z6835 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4136⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z4592 u39 39) u103 103),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1118,Z5455,Z1118,Z1118⟩,⟨(R Z1920 u103 103),Z6120,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z3023 u60 60),(R Z7344 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z354,Z4806,Z354,Z354⟩,⟨Z1229,Z5580,Z1229,Z1229⟩,⟨Z2171,Z6434,Z2171,Z2171⟩,⟨Z3531,Z7607,Z3531,Z3531⟩⟩,⟨⟨Z556,Z5093,Z556,Z556⟩,⟨(R u12 Z1419 12),Z5719,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2421 109),(R Z6720 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5236,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5831 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2749,Z6887,Z2749,Z2749⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z5266,Z962,Z962⟩,⟨Z1733,Z5968,Z1733,Z1733⟩,⟨(R Z2810 u39 39),Z7086,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z267,(R (R Z4646 u39 39) u103 103),Z267,Z267⟩,⟨Z1147,(R (R Z5487 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1973,(R Z6190 u92 92),Z1973,Z1973⟩,⟨Z3229,Z7493,Z3229,Z3229⟩⟩,⟨⟨Z383,(R (R Z4841 u39 39) u103 103),Z383,Z383⟩,⟨(R u29 Z1267 29),Z5623,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z6500 u92 92),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3639,(R Z7673 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5140 u39 39) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),Z5749,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),Z6774,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4392 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z999 20),(R (R Z5291 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1813 u103 103),(R Z6008 u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2846,(R Z7240 u92 92),Z2846,Z2846⟩⟩,⟨⟨Z290,Z4753,Z290,Z290⟩,⟨Z1183,(R (R Z5524 u39 39) u103 103),Z1183,Z1183⟩,⟨(R Z2054 u39 39),Z6356,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7517 u92 92),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z5659,Z1350,Z1350⟩,⟨(R u109 Z2325 109),(R Z6548 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3719,(R Z7723 u92 92),Z3719,Z3719⟩⟩,⟨⟨Z750,(R (R Z5167 u39 39) u103 103),Z750,Z750⟩,⟨(R u29 Z1509 29),Z5788,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2555 113),(R Z6818 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z5426,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1846 108),Z6062,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2882,(R Z7309 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z328,Z4773,Z328,Z328⟩,⟨(R u20 Z1207 20),(R (R Z5559 u39 39) u103 103),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u45 Z2084 45),Z6404,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3373,(R (R Z7554 u116 116) u122 122),Z3373,Z3373⟩⟩,⟨⟨(R Z507 u76 76),Z5059,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1400,Z5688,Z1400,Z1400⟩,⟨(R u109 Z2364 109),Z6616,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3793⟩,⟨⟨(R u16 Z787 16),Z5218,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1564 29),Z5810,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2649 u60 60),(R Z6842 u116 116),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z4156⟩⟩,⟨⟨⟨Z180,Z4608,Z180,Z180⟩,⟨Z1125,Z5460,Z1125,Z1125⟩,⟨Z1937,(R Z6128 u92 92),Z1937,Z1937⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7349 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 Z358 16),Z4812,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1236,Z5588,Z1236,Z1236⟩,⟨Z2189,(R Z6452 u92 92),Z2189,Z2189⟩,⟨Z3566,(R Z7634 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R Z560 u76 76),Z5100,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z5725 u39 39) u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u128 (R u108 Z2467 108) 128),(R Z6737 u92 92),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5242,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1612 16),Z5838,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2755,(R Z6948 u92 92),Z2755,Z2755⟩,Z4203⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24079 ok24079)
