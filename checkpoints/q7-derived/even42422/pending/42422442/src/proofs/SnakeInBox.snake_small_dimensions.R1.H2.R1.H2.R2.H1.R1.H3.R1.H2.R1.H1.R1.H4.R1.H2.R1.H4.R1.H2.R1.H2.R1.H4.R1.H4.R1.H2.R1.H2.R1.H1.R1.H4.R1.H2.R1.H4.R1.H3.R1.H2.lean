import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s24843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 711647910458277904) (lf 57349) (lf 57349)) (node (lf 35736342700049) (lf 7084360459103108497438) (lf 35736342700049) (lf 35736342700049)) (node (lf 1548349) (lf 882802293115224072) (lf 1548349) (lf 1548349)) (lf 15906676901)) (node (node (lf 13745036271623) (lf 1144031961552699459) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121808009) (lf 7084369478396991160372) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466154191170060422) (lf 6789077440436839301140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13798732086116386258998)) (node (node (lf 96217938911371) (lf 6715371531134182948888) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524526761) (lf 129752775098380) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 882795691481792544) (lf 1728595) (lf 1728595)) (lf 3293461)) (node (node (lf 87421443301523) (lf 116559775957036) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 15839133851) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 891813893100847160) (lf 1728715) (lf 1728715)) (lf 3162439))) (node (node (node (lf 1597579) (lf 878301993096364056) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 7822194198753371848744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 130855843463176) (lf 8523341879) (lf 8523341879)) (lf 15503777959)) (node (node (lf 84122371432581) (lf 109960827043856) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 8265060179407863906358) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 792723704303091732) (lf 13490495625) (lf 13490495625)) (lf 16577896633)) (node (node (lf 97316511015053) (lf 9371729699350954491928) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 85222217744406) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 15839133728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260709)) (node (node (lf 13745439023113) (lf 117659824472116) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 129755660902470) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523620447) (lf 936856486981173304) (lf 8523620447) (lf 8523620447)) (lf 3539279))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 7822284270745919422504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362543137) (lf 129754184384524) (lf 4362543137) (lf 4362543137)) (lf 130307497500845)) (node (node (lf 80396297311661228071944203) (lf 9371729694952907980816) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103915460010125) (lf 9371909876321398472788) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 130855843561492) (lf 114912724082829) (lf 114912724082829)) (lf 1040481)) (node (node (lf 1543675923) (lf 7896107267041817853976) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 15838961696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430036119) (lf 130855171833888) (lf 14430036119) (lf 14430036119)) (lf 3440943)) (node (node (lf 101715094462601) (lf 116561655005256) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 1071934785766670344) (lf 12953526455) (lf 12953526455)) (node (lf 15101305041) (lf 1107999870696734788) (lf 15101305041) (lf 15101305041)) (lf 3408225))) (node (node (node (lf 4764852231) (lf 963857187447791646) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 9371810775139363586092) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 114358739009550) (lf 46734412161093) (lf 46734412161093)) (lf 1108019665060905138)) (node (node (lf 918813498284261508) (lf 112160387203096) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510375) (lf 882790748243132424) (lf 97318524510375) (lf 97318524510375)) (node (lf 5033746447) (lf 1107982275423682582) (lf 5033746447) (lf 5033746447)) (lf 3178761)) (node (node (lf 954846693886673028) (lf 117658348077086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002839869819446395028) (lf 130852889853979) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843401) (lf 936856485638996004) (lf 1843401) (lf 1843401)) (lf 3309881)) (node (node (lf 86441664369572614550798358) (lf 6715371534432717832222) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516139) (lf 828737101985218568) (lf 516139) (lf 516139)) (lf 1892515) (lf 3309943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 7527091324072197799966) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 7231952413996934955016) (lf 12953559221) (lf 12953559221)) (lf 1892455)) (node (node (lf 40133852274697) (lf 6641512492847125954576) (lf 40133852274697) (lf 40133852274697)) (node (lf 792726454291169416) (lf 7527136372163099492404) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 40136939708425) (lf 1062931985363812372) (lf 40136939708425) (lf 40136939708425)) (lf 16577880279)) (node (node (lf 783705509597364358) (lf 8264898033328603856920) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524493969) (lf 96767426281486) (lf 97318524493969) (lf 97318524493969)) (node (lf 46734814781461) (lf 1107975676205760544) (lf 46734814781461) (lf 46734814781461)) (lf 3326231)) (node (node (lf 100615582834823) (lf 100067235512366) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 882806692436803640) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 114362364067908) (lf 1810525) (lf 1810525)) (lf 3342663))) (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 7379481348182792060968) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 936830095748923404) (lf 12953575607) (lf 12953575607)) (lf 1621351947657871400)) (node (node (lf 110512261111941) (lf 123154966773776) (lf 110512261111941) (lf 110512261111941)) (node (lf 1351104630041640972) (lf 7822320312737077985344) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 630859) (lf 7305658332095684329492) (lf 630859) (lf 630859)) (lf 1040507)) (node (node (lf 114910844559503) (lf 7527082313574408159256) (lf 114910844559503) (lf 114910844559503)) (node (lf 12282405043) (lf 828747553654112278) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 882806686598234144) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 31337759301641) (lf 109963377180726) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542185) (lf 15973613723) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054815) (lf 1062958376059191352) (lf 6376054815) (lf 6376054815)) (lf 3408215))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 9371846801737359360040) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304816) (lf 130855843495948) (lf 106115624304816) (lf 106115624304816)) (lf 140203773452463)) (node (node (lf 13624270987) (lf 8265006115321614434320) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 15838961787) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 747680004065984534) (lf 130306155323589) (lf 130306155323589)) (lf 3162371)) (node (node (lf 12013723795) (lf 9371900836136794882072) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 135250333057056) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 134154378182688) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391797)) (node (node (lf 12416393365) (lf 116561923440716) (lf 12416393365) (lf 12416393365)) (node (lf 106115288703145) (lf 6789068426640514777096) (lf 106115288703145) (lf 106115288703145)) (node (lf 827459) (lf 1107999870830952518) (lf 827459) (lf 827459)) (lf 3539297))) (node (node (node (lf 9597689991) (lf 878297596123529256) (lf 9597689991) (lf 9597689991)) (node (lf 2751782921) (lf 7822230230848925761582) (lf 2751782921) (lf 2751782921)) (node (lf 7822338331541218279556) (lf 936838891976294414) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13724904574675183108148)) (node (node (lf 918828891648401540) (lf 139648178307096) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 1098963530357309448) (lf 97318524477583) (lf 97318524477583)) (node (lf 183623408467982) (lf 7305793441184017317910) (lf 183623408467982) (lf 183623408467982)) (lf 3293449)) (node (node (lf 954862087250813060) (lf 98967321215016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772698647) (lf 828753601303609382) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 130855843692580) (lf 778323) (lf 778323)) (lf 3473723)) (node (node (lf 122606218043535) (lf 9371702681051725103134) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558540946620442) (lf 129751499145224) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990851) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 963849490866397200) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 7527172388865490616350) (lf 1351843) (lf 1351843)) (node (lf 1548469) (lf 7305793433487435923464) (lf 1548469) (lf 1548469)) (lf 7986798663)) (node (node (lf 79791760533807327459983364) (lf 9371630615761105649680) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 7896161325630509187124) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 828743699054985236) (lf 114912455614661) (lf 114912455614661)) (lf 17114783927)) (node (node (lf 1187857) (lf 6715389545532692463640) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 130852286742542) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 891803990382395424) (lf 14295916741) (lf 14295916741)) (lf 3359007)) (node (node (lf 6715326495144419672198) (lf 117659421818926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 891820483057057819) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 114362498285638) (lf 15101305045) (lf 15101305045)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 7896017203845363302440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 828739301008474124) (lf 12819292335) (lf 12819292335)) (lf 16040943819)) (node (node (lf 6198790635083801870468) (lf 6715326490739862650896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577771) (lf 9371864829330008408128) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 7231952420594004721684) (lf 13758980235) (lf 13758980235)) (lf 15839494332)) (node (node (lf 114910844559497) (lf 8264961083723387158552) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308953267) (lf 1098963531296833558) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672278) (lf 1107986671322202144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375405)) (node (node (lf 31338296188937) (lf 123157516910646) (lf 31338296188937) (lf 31338296188937)) (node (lf 11511025036863824265240) (lf 134156257550452) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114603743) (lf 1107999869891428408) (lf 17114603743) (lf 17114603743)) (lf 3539287))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 6715425585324827770924) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 1071938084704256014) (lf 581699) (lf 581699)) (lf 139654017630382)) (node (node (lf 42334217707533) (lf 86871619387416) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 698136016694919176) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 891795194289324054) (lf 121509793800333) (lf 121509793800333)) (lf 3285391)) (node (node (lf 10182836929063844724740) (lf 94568603549726) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 96768030367780) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843415) (lf 135255903092768) (lf 1843415) (lf 1843415)) (lf 3359031)) (node (node (lf 253979) (lf 117661971955796) (lf 253979) (lf 253979)) (node (lf 12416622745) (lf 1062930885046861832) (lf 12416622745) (lf 12416622745)) (node (lf 1892581) (lf 135255904059510) (lf 1892581) (lf 1892581)) (lf 3260777))) (node (node (node (lf 10134610055) (lf 900812289283219496) (lf 10134610055) (lf 10134610055)) (node (lf 3825541129) (lf 7379517380278345973806) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 130853696028686) (lf 1630279) (lf 1630279)) (lf 2007253)) (node (node (lf 3154255887) (lf 6641539518842936737816) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 85221546655756) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724066449) (lf 1071965573032230934) (lf 114912724066449) (lf 114912724066449)) (lf 3244301)) (node (node (lf 47832447000599) (lf 117659019165736) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 129753513418790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007691) (lf 828759099599945766) (lf 1007691) (lf 1007691)) (lf 3408193)) (node (node (lf 999903581552459918) (lf 7895981169550786134046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548443) (lf 6125057697579801018376) (lf 1548443) (lf 1548443)) (lf 958565) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8265105202209998159902) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 936857583271591944) (lf 4362592303) (lf 4362592303)) (lf 16040911047)) (node (node (lf 79791760605869320014209028) (lf 95667175669776) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11611234443) (lf 8265006136212335362102) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 129752304451604) (lf 114912455614601) (lf 114912455614601)) (lf 140204310323415)) (node (node (lf 18143082815497) (lf 6641611576436974796824) (lf 18143082815497) (lf 18143082815497)) (node (lf 797232803100295312) (lf 882790749048438804) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443416773) (lf 101166881374240) (lf 16443416773) (lf 16443416773)) (lf 3490079)) (node (node (lf 7896026205551489900678) (lf 105565196386356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 129755526684740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810637) (lf 15839396016) (lf 1810637) (lf 1810637)) (lf 3408207))) (node (node (node (lf 4630683653) (lf 12886237248) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 7822239234749645635624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 936838891842076684) (lf 17114325167) (lf 17114325167)) (lf 15906726093)) (node (node (lf 7379454317793767399558) (lf 7379454313390888255504) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390243469) (lf 9371900864724097204300) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495245658989871172) (lf 9076680871163843870740) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 140204243271902)) (node (node (lf 936845489248256140) (lf 7822284261949826400280) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339638464533) (lf 11812429856) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650899) (lf 130855037599776) (lf 16577650899) (lf 16577650899)) (lf 3506477)) (node (node (lf 10330428900450345582600) (lf 116561118134336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107974297) (lf 135255903395958) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587295) (lf 1071965576119238724) (lf 17114587295) (lf 17114587295)) (lf 3473755))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 9371756731943835041836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 96766552965134) (lf 1630403) (lf 1630403)) (lf 16443662547)) (node (node (lf 95117487743115) (lf 98966247473176) (lf 95117487743115) (lf 95117487743115)) (node (lf 1360121175480811558) (lf 738675560167014408) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 8707800064226900869260) (lf 6125057705276382412822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3449251)) (node (node (lf 117108257235091) (lf 105563719991326) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 114360215437339) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101239497) (lf 936839992964333604) (lf 15101239497) (lf 15101239497)) (lf 3506487)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 1062931984558505992) (lf 12416524441) (lf 12416524441)) (lf 1876131) (lf 3482023))) (node (node (node (lf 13355901063) (lf 963877534855512118) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222823) (lf 8265006131814288850990) (lf 101716705222823) (lf 101716705222823)) (node (lf 98531217821732469624815622) (lf 130855843512334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443416757)) (node (node (lf 87420906365067) (lf 7895918115857467949080) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651750) (lf 882790748511567884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912656949392) (lf 1108015260772515862) (lf 114912656949392) (lf 114912656949392)) (lf 3490065)) (node (node (lf 84022336846697872777953286) (lf 98967589650476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407757334) (lf 101166881923128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 1071965574105972774) (lf 1810587) (lf 1810587)) (lf 3178821)) (node (node (lf 53328528793625) (lf 7084333437505344225310) (lf 53328528793625) (lf 53328528793625)) (node (lf 1466539) (lf 792724803009429512) (lf 1466539) (lf 1466539)) (lf 7852564517) (lf 684626312694005776))))) (node (node (node (node (node (lf 155653) (lf 878288798419763216) (lf 155653) (lf 155653)) (node (lf 53328528744465) (lf 7896017198347805163550) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362575925) (lf 891809492369981448) (lf 4362575925) (lf 4362575925)) (lf 16443547845)) (node (node (lf 22541129293831) (lf 83572547584016) (lf 22541129293831) (lf 22541129293831)) (node (lf 101716168319113) (lf 7822239241346715402292) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575395639430) (lf 7231799298206673846292) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13798700558169410289718)) (node (node (lf 96217938911367) (lf 7084306412609045069848) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 1107970729880502284) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 891802890870751264) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 87421443301511) (lf 117659287601196) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 15973351579) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 129754721550392) (lf 1728667) (lf 1728667)) (lf 3211591))) (node (node (node (lf 1335443) (lf 963877532842246168) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 7895981175048344272936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 1107999866670202888) (lf 4228243487) (lf 4228243487)) (lf 1108016365720617126)) (node (node (lf 92918464454789) (lf 112159850332176) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 8265105215404137693238) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 6789140490831622602772) (lf 14027399305) (lf 14027399305)) (lf 2023609)) (node (node (lf 114908697059469) (lf 6715425574329711493144) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691421747) (lf 738675561106538518) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 15973351456) (lf 1761367) (lf 1761367)) (lf 3309861)) (node (node (lf 31337759301653) (lf 123157382692916) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 130855172530246) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338079) (lf 1062957276547547192) (lf 6510338079) (lf 6510338079)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 13690830915) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 8265006128515753967656) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779568160) (lf 936849886958518284) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15906480301)) (node (node (lf 9597722763) (lf 7379517363785671557136) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 85221547401228) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1107999867475509268) (lf 112713566560397) (lf 112713566560397)) (lf 1040449)) (node (node (lf 10134659219) (lf 9371846792941266337816) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 15973179424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650839) (lf 1107994367903711264) (lf 16577650839) (lf 16577650839)) (lf 3457327)) (node (node (lf 10268893321) (lf 117661166649416) (lf 10268893321) (lf 10268893321)) (node (lf 101717107875993) (lf 5534689829625983565832) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709958095056) (lf 1108015263859523652) (lf 123709958095056) (lf 123709958095056)) (lf 3440993))) (node (node (node (lf 2617434119) (lf 963877533244899358) (lf 2617434119) (lf 2617434119)) (node (lf 2751782949) (lf 7896161321232462676012) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 129751901798414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2007157)) (node (node (lf 7527046280383705464964) (lf 116558433779736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 114359612276744) (lf 97318524510351) (lf 97318524510351)) (node (lf 6375923727) (lf 7231952421693516349462) (lf 6375923727) (lf 6375923727)) (lf 3211529)) (node (node (lf 954862087250813074) (lf 123155906297886) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857884217955877012) (lf 130852890828836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843353) (lf 936857585150640164) (lf 1843353) (lf 1843353)) (lf 3359035)) (node (node (lf 86441664369572614550798350) (lf 7379454321087469649950) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1007679) (lf 882780298318970888) (lf 1007679) (lf 1007679)) (lf 1990891) (lf 3342711)))) (node (node (node (node (lf 1106053) (lf 900809545336029200) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 7896026205547059920926) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 7305739390291907379208) (lf 12953559213) (lf 12953559213)) (lf 974951)) (node (node (lf 40134926016521) (lf 6715299469142098378768) (lf 40134926016521) (lf 40134926016521)) (node (lf 828755251310133384) (lf 7822284277342989189172) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528713) (lf 738671705165398036) (lf 4899528713) (lf 4899528713)) (lf 16577880247)) (node (node (lf 783713206245908618) (lf 9371702677753190219800) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106114751783057) (lf 882790748645785614) (lf 106114751783057) (lf 106114751783057)) (node (lf 51132995510293) (lf 96768163627040) (lf 51132995510293) (lf 51132995510293)) (lf 3375385)) (node (node (lf 100615985488019) (lf 105564793733166) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 891813891691561016) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321749) (lf 129755526856772) (lf 6510321749) (lf 6510321749)) (lf 3375433))) (node (node (node (lf 872488965) (lf 11275624488) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 8264925063722461151272) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 738667307118886924) (lf 12953575599) (lf 12953575599)) (lf 16040960235)) (node (node (lf 92919001391241) (lf 139647641436176) (lf 92919001391241) (lf 92919001391241)) (node (lf 1351112876580225036) (lf 9371846814931498893376) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 876619) (lf 1062940781456965652) (lf 876619) (lf 876619)) (lf 16376496348)) (node (node (lf 97316510998665) (lf 7084369463003828371480) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170899) (lf 891797948437413910) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 891813885987192864) (lf 65426780905495) (lf 65426780905495)) (lf 3260711)) (node (node (lf 18143619751945) (lf 112162400469046) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953542169) (lf 134154378502260) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 1071965575313932344) (lf 778271) (lf 778271)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774343) (lf 7896161319033439420456) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624272048) (lf 1098992667683880972) (lf 106115624272048) (lf 106115624272048)) (lf 139654017663206)) (node (node (lf 13624500363) (lf 9371810759746200797200) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488486540) (lf 15973179515) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 96767089836054) (lf 114912724033677) (lf 114912724033677)) (lf 3195139)) (node (node (lf 14161207443) (lf 8265105198911463276568) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 135248185573408) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255893) (lf 135253889826848) (lf 15101255893) (lf 15101255893)) (lf 3424565)) (node (node (lf 12416393353) (lf 117661435084876) (lf 12416393353) (lf 12416393353)) (node (lf 106115288703129) (lf 7231790284410349322248) (lf 106115288703129) (lf 106115288703129)) (node (lf 942183) (lf 1108015263993741382) (lf 942183) (lf 942183)) (lf 3309923))) (node (node (node (lf 10134560903) (lf 878300894658461736) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 7896017207143898185774) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 1071946880797409294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007283)) (node (node (lf 1171471) (lf 6198817661073102192664) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 698136016963354636) (lf 131403519221927) (lf 131403519221927)) (node (lf 183624750678030) (lf 936856484699471894) (lf 183624750678030) (lf 183624750678030)) (lf 3326217)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 882796796832153638) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 1098992669294493732) (lf 778315) (lf 778315)) (lf 3522875)) (node (node (lf 855771350710796430) (lf 6641602572536254922782) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 130851010773000) (lf 1564861) (lf 1564861)) (lf 1990819) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 963877532305375248) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 7896107270340352737310) (lf 1368227) (lf 1368227)) (node (lf 1548461) (lf 936856483759947784) (lf 1548461) (lf 1548461)) (lf 7986798631)) (node (node (lf 79791760605864921497911300) (lf 86871082516496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154485291) (lf 9371900851529957670964) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 882786895388737556) (lf 13490512069) (lf 13490512069)) (lf 16577781975)) (node (node (lf 9346855575561) (lf 7895981166252251250712) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751733905) (lf 698140415546802196) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443416787) (lf 114360349671456) (lf 16443416787) (lf 16443416787)) (lf 3408159)) (node (node (lf 7895918115861830975622) (lf 123156980039726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 891820488761327684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 129755661074502) (lf 15101305037) (lf 15101305037)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 13087703092) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 9371756729744811786280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 114358604791820) (lf 12819292319) (lf 12819292319)) (lf 16040943787)) (node (node (lf 7379382255801213173892) (lf 7084261372214724771856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 8265096213702441074752) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 936849887495389204) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 134156258083004)) (node (node (lf 792713258540826760) (lf 9371765728147973521432) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8929043885775664726162) (lf 1107970730551590934) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 891820483057057824) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3391789)) (node (node (lf 10330320810210796666888) (lf 139650191573046) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11511056563710617518104) (lf 135255768875035) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15101321375) (lf 130857722904632) (lf 15101321375) (lf 15101321375)) (lf 3359067))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 7084360466799689891884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 675618011578810382) (lf 614467) (lf 614467)) (lf 1144045712696983726)) (node (node (lf 9887652990688889487364) (lf 92369177608216) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 698139315229851656) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 129752438669334) (lf 130305886822541) (lf 130305886822541)) (lf 3293443)) (node (node (lf 10182981059645083369476) (lf 95668115193886) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702591025317) (lf 828752501791981604) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255833) (lf 1108019656671526944) (lf 15101255833) (lf 15101255833)) (lf 3408183)) (node (node (lf 1302683) (lf 123159530176596) (lf 1302683) (lf 1302683)) (node (lf 106115288604825) (lf 675614713043927048) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925349) (lf 1108019664590389364) (lf 1925349) (lf 1925349)) (lf 3309929))) (node (node (node (lf 11208351879) (lf 900827139132686376) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 7896026214343152943150) (lf 97318121824421) (lf 97318121824421)) (node (lf 5839069255) (lf 936849887092736014) (lf 5839069255) (lf 5839069255)) (lf 2007221)) (node (node (lf 2080497675) (lf 6715326495137909162008) (lf 2080497675) (lf 2080497675)) (node (lf 131403384938639) (lf 738675560435449868) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556881) (lf 9076689879462610255894) (lf 123709085556881) (lf 123709085556881)) (lf 3162383)) (node (node (lf 47830836371475) (lf 123156577386536) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855654) (lf 130853025046566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 1107982276497424422) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440961)) (node (node (lf 8191210140077751713934) (lf 8264916051025648255006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564851) (lf 792723703497785352) (lf 1564851) (lf 1564851)) (lf 827461) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 9371909846634584522782) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 1071965572092706824) (lf 4362592287) (lf 4362592287)) (lf 16040911015)) (node (node (lf 84122371432583) (lf 98965710602256) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 9371810780636921724982) (lf 15772000427) (lf 15772000427)) (node (lf 13490512009) (lf 130851816079380) (lf 13490512009) (lf 13490512009)) (lf 140204310192311)) (node (node (lf 1224996691971784716) (lf 7084333434206809341976) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 864788446912544912) (lf 891797948303196180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 107763951239200) (lf 14295802005) (lf 14295802005)) (lf 3522847)) (node (node (lf 7896026205551422750854) (lf 109963242962996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 130855038312516) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 15973843120) (lf 1826911) (lf 1826911)) (lf 3440975))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 7896026211044618059816) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 1062939681408450572) (lf 17114325151) (lf 17114325151)) (lf 15906726061)) (node (node (lf 7379454317793767399556) (lf 7822176171160722800656) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577765) (lf 8265105227498765598796) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495245658989871116) (lf 936857584076898324) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 140204243271870)) (node (node (lf 936845489248256136) (lf 7896071238244798824472) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864357) (lf 101165472088096) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134423) (lf 1107993268392067104) (lf 14430134423) (lf 14430134423)) (lf 3522861)) (node (node (lf 84122774184073) (lf 117660629778496) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 1071933686255026184) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 9076689904751377694788) (lf 1843297) (lf 1843297)) (lf 3539291))) (node (node (node (lf 4764803079) (lf 878294296917508126) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 7822239236948668891180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 828740400520101902) (lf 1663171) (lf 1663171)) (lf 16443662515)) (node (node (lf 95117487743109) (lf 100065759117336) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360112928808026126) (lf 747682759421771784) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 8707854109071898132620) (lf 936838892513165334) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3482023)) (node (node (lf 117108257235077) (lf 109961766567966) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 114360216412196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843413) (lf 828759099465728036) (lf 1843413) (lf 1843413)) (lf 3178809)) (node (node (lf 18144022421519) (lf 139653010145376) (lf 18144022421519) (lf 18144022421519)) (node (lf 7084382990303170461848) (lf 1071939183813246984) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1925351) (lf 3277173))) (node (node (node (lf 13356032135) (lf 1144014369366499382) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 9371810776238875213870) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575462789314) (lf 1108015260235644942) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2023543)) (node (node (lf 87420906365063) (lf 8264852997332330070040) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781442908838841073806) (lf 891797947766325260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329734800) (lf 747687700647411744) (lf 123159329734800) (lf 123159329734800)) (lf 3522833)) (node (node (lf 84023517438318590189256710) (lf 100067101294636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957927) (lf 107763951951940) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 130855843708966) (lf 1827027) (lf 1827027)) (lf 3195205)) (node (node (lf 35736342749201) (lf 7895990176750040891422) (lf 35736342749201) (lf 35736342749201)) (node (lf 1466523) (lf 6789149491433807593480) (lf 1466523) (lf 1466523)) (lf 6778560549) (lf 878285499884830736))))) (node (node (node (node (node (lf 286727) (lf 819734301515366416) (lf 286727) (lf 286727)) (node (lf 53330676293657) (lf 9371756724247253647390) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362575917) (lf 114361021562888) (lf 4362575917) (lf 4362575917)) (lf 16443547813)) (node (node (lf 40133315338247) (lf 5829855753602429288464) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716705222793) (lf 7896026217641687826484) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 7305586274501646270484) (lf 1646665) (lf 1646665)) (lf 13798732086115580952630)) (node (node (lf 6420178585566483398790) (lf 7527028270378879615000) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526737) (lf 698140415144149006) (lf 97318524526737) (lf 97318524526737)) (node (lf 8929188018558074372242) (lf 114360215437344) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3277079)) (node (node (lf 100615985504407) (lf 123156845821996) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 134152231018612) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 1107986675215024184) (lf 1663131) (lf 1663131)) (lf 3260743))) (node (node (node (lf 1597587) (lf 1143997876692082712) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 8264916056523206393896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 1108015259832991752) (lf 8523341871) (lf 8523341871)) (lf 843849)) (node (node (lf 110510650499205) (lf 116557896908816) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124849165) (lf 9371954895824997842998) (lf 33538124849165) (lf 33538124849165)) (node (lf 936859236700815496) (lf 936838892378947604) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007225)) (node (node (lf 97316511015049) (lf 7084360455804573614104) (lf 97316511015049) (lf 97316511015049)) (node (lf 3557187603) (lf 747682760361295894) (lf 3557187603) (lf 3557187603)) (node (lf 65426781003847) (lf 134152230699040) (lf 65426781003847) (lf 65426781003847)) (lf 3326245)) (node (node (lf 18143619768329) (lf 139650057355316) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737953558553) (lf 1107994370387132486) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 9076680890955053170744) (lf 778327) (lf 778327)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 14228414548) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 7527172394363048755240) (lf 96218610196615) (lf 96218610196615)) (node (lf 869299194305118384) (lf 1071957875779633164) (lf 869299194305118384) (lf 869299194305118384)) (lf 1067481769849749676)) (node (node (lf 13624254603) (lf 7527136352371890192400) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 11812429947) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 130857722609684) (lf 130305886871693) (lf 130305886871693)) (lf 8523620417)) (node (node (lf 12013707411) (lf 7896125281440327368728) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 134150821412896) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164759) (lf 15839395872) (lf 135804116164759) (lf 135804116164759)) (lf 3506479)) (node (node (lf 12416393367) (lf 123158724870216) (lf 12416393367) (lf 12416393367)) (node (lf 12416639145) (lf 666607513789169672) (lf 12416639145) (lf 12416639145)) (node (lf 843877) (lf 130855843971142) (lf 843877) (lf 843877)) (lf 3473761))) (node (node (node (lf 4764917767) (lf 1144001175226966046) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 9371900847131911159852) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 130851413426190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1675403390463279188)) (node (node (lf 918828891648401546) (lf 117657945423896) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131403519221931) (lf 129752775065608) (lf 131403519221931) (lf 131403519221931)) (node (lf 183624750678086) (lf 936849887629606934) (lf 183624750678086) (lf 183624750678086)) (lf 3227913)) (node (node (lf 7822230218758660702340) (lf 139648580960286) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 130852890566692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1646745) (lf 1071965573971755044) (lf 1646745) (lf 1646745)) (lf 3391803)) (node (node (lf 86441664369572064459407374) (lf 7895963155152276619294) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 417835) (lf 891787497707929608) (lf 417835) (lf 417835)) (lf 1925315) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 900827137522073616) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 8264961087021922041886) (lf 352291) (lf 352291)) (node (lf 1581245) (lf 936849886690082824) (lf 1581245) (lf 1581245)) (lf 843847)) (node (node (lf 40134926082057) (lf 7084234350616960499728) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 8265006135112823734324) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 4899512329) (lf 747678904554356756) (lf 4899512329) (lf 4899512329)) (lf 17114783975)) (node (node (lf 783713206245908614) (lf 6420241640352802766872) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751766697) (lf 114359612325902) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327135043605) (lf 828753594659684384) (lf 64327135043605) (lf 64327135043605)) (lf 3408153)) (node (node (lf 100615985488007) (lf 109962840309806) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642742935) (lf 129754721378360) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 130855038484548) (lf 6510321741) (lf 6510321741)) (lf 3375437))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 6715425583125804515368) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 747674506507845644) (lf 12953575583) (lf 12953575583)) (lf 15906726091)) (node (node (lf 110511187435657) (lf 6198817656675055681552) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351112876580175884) (lf 7822338327135587500096) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 614411) (lf 1071947980711706644) (lf 614411) (lf 614411)) (lf 16376496316)) (node (node (lf 114908697043081) (lf 7379517368183718068248) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 129752775180310) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672326) (lf 114361557778464) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309863)) (node (node (lf 31338296188949) (lf 116560447045686) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638497305) (lf 135253890130038) (lf 31339638497305) (lf 31339638497305)) (node (lf 8523603999) (lf 9076689898154307928120) (lf 8523603999) (lf 8523603999)) (lf 3473751))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 9371900844932887904296) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115490054320) (lf 1108015260101427212) (lf 106115490054320) (lf 106115490054320)) (lf 131407344877742)) (node (node (lf 1155085) (lf 9371864802941729341456) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 135250333098102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 828744798566613014) (lf 130306155323533) (lf 130306155323533)) (lf 3219847)) (node (node (lf 1220629) (lf 9371909843336049639448) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 747687708499165220) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761493) (lf 15973842976) (lf 1761493) (lf 1761493)) (lf 3473717)) (node (node (lf 828746454143238280) (lf 123158993305676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 7305577260705321746440) (lf 12953526453) (lf 12953526453)) (node (lf 843811) (lf 135255769612406) (lf 843811) (lf 843811)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 819747494782369827) (lf 11208302727) (lf 11208302727)) (node (lf 3825541157) (lf 9371756733043346669614) (lf 3825541157) (lf 3825541157)) (node (lf 8412670170696942895236) (lf 792724803412082702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443662517)) (node (node (lf 25840603766799) (lf 6346391613663047041048) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155279) (lf 698139315498287116) (lf 105015240155279) (lf 105015240155279)) (node (lf 183624750645262) (lf 9076680872263355498518) (lf 183624750645262) (lf 183624750645262)) (lf 3391755)) (node (node (lf 30238650343447) (lf 109962437656616) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508503) (lf 891803996086911014) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007711) (lf 1107999868549251108) (lf 1007711) (lf 1007711)) (lf 3350935)) (node (node (lf 999886538786652302) (lf 7527046288075924013086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548467) (lf 1098953083653980168) (lf 1548467) (lf 1548467)) (lf 8929278100447367282850) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 1143993478645571600) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 7896125284738862252062) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 1071964472581062664) (lf 1564735) (lf 1564735)) (lf 6912794663)) (node (node (lf 79791760605869319544422404) (lf 92368640737296) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154468875) (lf 9371954894725486215220) (lf 3154468875) (lf 3154468875)) (node (lf 110514274869385) (lf 891794094777696276) (lf 110514274869385) (lf 110514274869385)) (lf 16577781943)) (node (node (lf 18143082831885) (lf 8264916047727113371672) (lf 18143082831885) (lf 18143082831885)) (node (lf 7084346957107568115856) (lf 85222083526676) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916693) (lf 130853024088096) (lf 14295916693) (lf 14295916693)) (lf 3440927)) (node (node (lf 7896026205551489900690) (lf 139649654702126) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 891820486613844036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 130855172702278) (lf 1843421) (lf 1843421)) (lf 3539277))) (node (node (node (lf 4630618117) (lf 12214362166) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 7084369471799921393704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 1107962482066194444) (lf 17114325175) (lf 17114325175)) (lf 15772246187)) (node (node (lf 7379454313395251101828) (lf 9371657637358869921808) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125901) (lf 8265105220901695832128) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 7305793440084505690132) (lf 1679437) (lf 1679437)) (lf 2089087)) (node (node (lf 936828446616682632) (lf 7379562404179991855128) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482805) (lf 90170355646496) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 114362363183136) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3440941)) (node (node (lf 10330428900450345598996) (lf 109964048269376) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11511056563710483300376) (lf 135255769178230) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 17114587351) (lf 1108015263054217272) (lf 17114587351) (lf 17114587351)) (lf 3391835))) (node (node (node (lf 1006706695) (lf 17046986878) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 7896017206044386557996) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 738668406630514702) (lf 680003) (lf 680003)) (lf 7986913395)) (node (node (lf 9887797105876965343236) (lf 94568200896536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 698140414741495816) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629901) (lf 130851950297110) (lf 130306960629901) (lf 130306960629901)) (lf 3318163)) (node (node (lf 10182981059645284720644) (lf 98966650126366) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025301) (lf 828752499644497956) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761481) (lf 792724804888477732) (lf 1761481) (lf 1761481)) (lf 3424567)) (node (node (lf 1269907) (lf 139652204838996) (lf 1269907) (lf 1269907)) (node (lf 12953526441) (lf 6789077433839769534472) (lf 12953526441) (lf 12953526441)) (lf 1990885) (lf 3342697))) (node (node (node (lf 13355835527) (lf 1144021519011135528) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 8264961095818015064110) (lf 101716168335525) (lf 101716168335525)) (node (lf 6912925767) (lf 1071957875913850894) (lf 6912925767) (lf 6912925767)) (lf 16443547829)) (node (node (lf 3154370575) (lf 7084261376612771282968) (lf 3154370575) (lf 3154370575)) (node (lf 131404458745999) (lf 747682759690207244) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085524113) (lf 130855843577878) (lf 123709085524113) (lf 123709085524113)) (lf 3408145)) (node (node (lf 47832446984211) (lf 139649252048936) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 1107976778201088038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 1062950678269722662) (lf 1827037) (lf 1827037)) (lf 3473729)) (node (node (lf 18144022437905) (lf 9371720695450234617886) (lf 18144022437905) (lf 18144022437905)) (node (lf 1564843) (lf 6789140484234552836104) (lf 1564843) (lf 1564843)) (lf 827429) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 711652308504789016) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 9371954882630858309662) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 9002902895471056437256) (lf 4228309039) (lf 4228309039)) (lf 16577781959)) (node (node (lf 92918464454791) (lf 100065222246416) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772016811) (lf 7896107283534492270646) (lf 15772016811) (lf 15772016811)) (node (lf 14027399365) (lf 1107966880112705556) (lf 14027399365) (lf 14027399365)) (lf 9372058511608756486326)) (node (node (lf 1224996691971784712) (lf 7527055291976643887128) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 864788446912512144) (lf 129752775163924) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443416725) (lf 108863462883360) (lf 16443416725) (lf 16443416725)) (lf 3178789)) (node (node (lf 1253401) (lf 112162266251316) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 1107993270875504708) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338135) (lf 135255769350262) (lf 6510338135) (lf 6510338135)) (lf 3457359))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 8264961092519480180776) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 6789149493632830849036) (lf 1581121) (lf 1581121)) (lf 15906676941)) (node (node (lf 1138699) (lf 9371720687753653223440) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 9371909871923351961676) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 1071965572898013204) (lf 114912724082885) (lf 114912724082885)) (lf 140204243140798)) (node (node (lf 936845489248239752) (lf 8265006119719660945432) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864341) (lf 107762541953056) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967038151) (lf 114362497417248) (lf 14967038151) (lf 14967038151)) (lf 3359023)) (node (node (lf 101715094462613) (lf 123158187999296) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719529) (lf 639585916024897544) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585320401457348640) (lf 130855843954756) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 819741998096760862) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 8264961094718503436332) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 882783596853854222) (lf 1728707) (lf 1728707)) (lf 16577880275)) (node (node (lf 112711552868493) (lf 105563317338136) (lf 112711552868493) (lf 112711552868493)) (node (lf 1360121175480811534) (lf 96767426232328) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 8707854107422429315212) (lf 792724803948953622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3514795)) (node (node (lf 117110136316053) (lf 112160789856286) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 114360216150052) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1745097) (lf 114361021792292) (lf 1745097) (lf 1745097)) (lf 3211577)) (node (node (lf 86440483642843358226989070) (lf 6346436652957855711262) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 499755) (lf 738665108095631368) (lf 499755) (lf 499755)) (lf 1990887) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 1008913531800387648) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 7527172397661583638574) (lf 101716168335497) (lf 101716168335497)) (node (lf 963880284776317062) (lf 675621310113693716) (lf 963880284776317062) (lf 963880284776317062)) (lf 69826975031351)) (node (node (lf 96216999387271) (lf 9371657641756916432920) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651726) (lf 114359612309516) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123159329702032) (lf 96768029392928) (lf 123159329702032) (lf 123159329702032)) (lf 3195157)) (node (node (lf 84023517546404981246148614) (lf 105564659515436) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 108863463579718) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 1108015261846257702) (lf 1827019) (lf 1827019)) (lf 3293509)) (node (node (lf 53328528793617) (lf 8264925058224903012382) (lf 53328528793617) (lf 53328528793617)) (node (lf 1400987) (lf 1071947979906400264) (lf 1400987) (lf 1400987)) (lf 16443613413) (lf 10939924496))))) (node (node (node (node (node (lf 155659) (lf 878301992559493136) (lf 155659) (lf 155659)) (node (lf 53330676293649) (lf 7379517371482252951582) (lf 53330676293649) (lf 53330676293649)) (node (lf 4094074925) (lf 130853695979528) (lf 4094074925) (lf 4094074925)) (lf 15369543845)) (node (node (lf 22541666230281) (lf 6420151563962208682000) (lf 22541666230281) (lf 22541666230281)) (node (lf 828759099802173604) (lf 8264961099116549947444) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 4899528773) (lf 936831195797438484) (lf 4899528773) (lf 4899528773)) (lf 17114783987)) (node (node (lf 711647915559436422) (lf 7895963151853741735960) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783081) (lf 738675560569667598) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 130852889853984) (lf 1744981) (lf 1744981)) (lf 3293463)) (node (node (lf 118208171548823) (lf 139649520484396) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 135251742646390) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920077649821850) (lf 891820490170613828) (lf 999920077649821850) (lf 999920077649821850)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 9371720700947792756776) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 1071934786035105804) (lf 8523341855) (lf 8523341855)) (lf 598057)) (node (node (lf 92919001325701) (lf 117657408552976) (lf 92919001325701) (lf 92919001325701)) (node (lf 1351112876580225060) (lf 7527172407557188288576) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1663051) (lf 1071946881200062484) (lf 1663051) (lf 1663051)) (lf 16510779576)) (node (node (lf 114908697059465) (lf 7379508360984463310872) (lf 114908697059465) (lf 114908697059465)) (node (lf 7717953587) (lf 96767426347030) (lf 7717953587) (lf 7717953587)) (node (lf 47834326425623) (lf 135251742343200) (lf 47834326425623) (lf 47834326425623)) (lf 3162407)) (node (node (lf 31338296188951) (lf 105565330604086) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772715033) (lf 15839395995) (lf 31339772715033) (lf 31339772715033)) (node (lf 8523604055) (lf 936857586492817464) (lf 8523604055) (lf 8523604055)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (node (lf 127005338443943) (lf 7896107275837910876200) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115624304824) (lf 936857583540027404) (lf 106115624304824) (lf 106115624304824)) (lf 140203773485231)) (node (node (lf 11476787339) (lf 7822284257551779889168) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 107762542403652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 1108015260638298132) (lf 121510062301381) (lf 121510062301381)) (lf 794689)) (node (node (lf 14161191059) (lf 9371864807339775852568) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 135247849324571) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 15973613600) (lf 135804116066455) (lf 135804116066455)) (lf 3522863)) (node (node (lf 10268876937) (lf 139651399532616) (lf 10268876937) (lf 10268876937)) (node (lf 12416639129) (lf 6051198663690790535176) (lf 12416639129) (lf 12416639129)) (node (lf 942181) (lf 1098992671576195142) (lf 942181) (lf 942181)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 878296496611885096) (lf 4765048839) (lf 4765048839)) (node (lf 3825541159) (lf 7084360467899201519662) (lf 3825541159) (lf 3825541159)) (node (lf 8412670172896167502018) (lf 1107963581577822222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1675403390463279156)) (node (node (lf 918828891447050372) (lf 123155503644696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 130852286693384) (lf 105015240155303) (lf 105015240155303)) (node (lf 1504253957554880526) (lf 1071957876450721814) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 3260681)) (node (node (lf 954862087049461892) (lf 94569274638376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 96768164585510) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 129756332064804) (lf 761931) (lf 761931)) (lf 3440955)) (node (node (lf 105014031999119) (lf 8264898036627138740254) (lf 105014031999119) (lf 105014031999119)) (node (lf 1007659) (lf 114358336356360) (lf 1007659) (lf 1007659)) (lf 1925283) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 954870333050617872) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 9371810767442782191646) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 1071957875511197704) (lf 12685058221) (lf 12685058221)) (lf 843815)) (node (node (lf 79790579942186610048679940) (lf 7895891089861657165840) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 828759099802157192) (lf 8265060178308352278580) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1477220814650114056) (lf 96766955618324) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 17114783959)) (node (node (lf 783713206178758790) (lf 6641602569237720039448) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318390276241) (lf 129752775114766) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262509879316) (lf 882796790993436704) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3424537)) (node (node (lf 118209782210711) (lf 116559910174766) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 130854233006136) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1107993272284790852) (lf 6241820749) (lf 6241820749)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 12080930868) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 7084360464600666636328) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114341567) (lf 96766418747404) (lf 17114341567) (lf 17114341567)) (lf 15906726059)) (node (node (lf 110512261243017) (lf 6346391609265000529936) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 8265060184905422045248) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 130853696077844) (lf 15772262603) (lf 15772262603)) (lf 16376365244)) (node (node (lf 114910844559501) (lf 7527091320773662916632) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388627) (lf 130852286808086) (lf 12282388627) (lf 12282388627)) (node (lf 12617996332616565440534) (lf 130854232195104) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3326247)) (node (node (lf 31337759285257) (lf 117659958689846) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 15973843099) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101321431) (lf 130855843856440) (lf 15101321431) (lf 15101321431)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 8264925065921484406828) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 6051198666989325418510) (lf 565315) (lf 565315)) (lf 139654017663150)) (node (node (lf 42332338626571) (lf 9371900831738748370960) (lf 42332338626571) (lf 42332338626571)) (node (lf 8707709976289488437388) (lf 698134917183275016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 882787994900365334) (lf 130306960629957) (lf 130306960629957)) (lf 3260675)) (node (node (lf 46732801155093) (lf 92369580261406) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 96768029392923) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101255881) (lf 135255768875040) (lf 15101255881) (lf 15101255881)) (lf 3522869)) (node (node (lf 1269787) (lf 139651667968076) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 936830095480487944) (lf 12416622761) (lf 12416622761)) (node (lf 106994141370981130044981282) (lf 1108019662711341172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 878301994170105896) (lf 13355786375) (lf 13355786375)) (node (lf 2751766537) (lf 7084369475098456277038) (lf 2751766537) (lf 2751766537)) (node (lf 8412670172895966150788) (lf 891809492772634638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007269)) (node (node (lf 2080514063) (lf 6420178589958019465240) (lf 2080514063) (lf 2080514063)) (node (lf 131403519221903) (lf 698140415009931276) (lf 131403519221903) (lf 131403519221903)) (node (lf 1504253957554880526) (lf 936857584211116054) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 3195149)) (node (node (lf 47830836387863) (lf 116559507521576) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 114360350629926) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 1108015261712039972) (lf 680011) (lf 680011)) (lf 3375425)) (node (node (lf 999903581552459926) (lf 7822194193255813709854) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548459) (lf 1107960283042938888) (lf 1548459) (lf 1548459)) (lf 1876069) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 8265060166213724373022) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 9076680864566774104072) (lf 4362592311) (lf 4362592311)) (lf 16577847527)) (node (node (lf 79791760605869320014209030) (lf 94567664025616) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745468587) (lf 7527136373262611120182) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 114359141662740) (lf 14027399367) (lf 14027399367)) (lf 140204310421719)) (node (node (lf 18143082831881) (lf 9371720692151699734552) (lf 18143082831881) (lf 18143082831881)) (node (lf 864788446912544936) (lf 96767426330644) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443482325) (lf 1107976775717404704) (lf 16443482325) (lf 16443482325)) (lf 3473695)) (node (node (lf 7896026202252887867526) (lf 100067638165556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 114362363895876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810645) (lf 1107994371796418630) (lf 1810645) (lf 1810645)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 7379517376979811090472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 6789140486433576091660) (lf 12819226783) (lf 12819226783)) (lf 1071986469458493610)) (node (node (lf 7379454317793297612932) (lf 6420223621556246741008) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915728511141) (lf 9371954901322555981888) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 936856484565254164) (lf 42336231399437) (lf 42336231399437)) (lf 14093884496544902398014)) (node (node (lf 7674638247921714299016) (lf 7527136356769936703512) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412517) (lf 91269867290656) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134471) (lf 129755525972000) (lf 14430134471) (lf 14430134471)) (lf 3457325)) (node (node (lf 10330428896601853558792) (lf 112163071557696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719541) (lf 135255768916086) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 936857587298123844) (lf 14967038111) (lf 14967038111)) (lf 3440987))) (node (node (node (lf 1543577607) (lf 17046683715) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 8264952087519248678956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 747675606019473422) (lf 1614019) (lf 1614019)) (lf 16577896691)) (node (node (lf 81000834017446539126980612) (lf 95667712540696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142112669538808283150) (lf 85221278220296) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8117504253868195217548) (lf 1107967979624333334) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3350935)) (node (node (lf 99516071190675) (lf 100066161770526) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 882795697320525860) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761433) (lf 6789149506826970382372) (lf 1761433) (lf 1761433)) (lf 3473719)) (node (node (lf 1269899) (lf 123159664394326) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 936831194992132104) (lf 12953526425) (lf 12953526425)) (lf 1876163) (lf 3285391))) (node (node (node (lf 11208417415) (lf 878301994572759086) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 7527136368864564609070) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839052807) (lf 936857583674245134) (lf 5839052807) (lf 5839052807)) (lf 16443547829)) (node (node (lf 81604190059559036492267526) (lf 7526983234382605828120) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7010555477762724118670) (lf 96767426265100) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123159329734856) (lf 1107999867609726998) (lf 123159329734856) (lf 123159329734856)) (lf 3457297)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 101166882185272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810635) (lf 1071957877524463654) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 35736342749209) (lf 6641611579735509680158) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564827) (lf 936838891573641224) (lf 1564827) (lf 1564827)) (lf 7852564549) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 878288798956634136) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 6715389554328785485864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 9076689871766028861448) (lf 4228309023) (lf 4228309023)) (lf 16577781927)) (node (node (lf 110510650499207) (lf 105562780467216) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633859947400709554314) (lf 7896125297933001785398) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 6125057704176870785044) (lf 114912455598217) (lf 114912455598217)) (lf 2023669)) (node (node (lf 1224996691971768328) (lf 8264925054926368129048) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 864788446778294416) (lf 130851816038420) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 134704470204565) (lf 13960085536) (lf 134704470204565) (lf 134704470204565)) (lf 3195173)) (node (node (lf 18143619768341) (lf 116560312827956) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813353) (lf 114362498113606) (lf 31339772813353) (lf 31339772813353)) (node (lf 794719) (lf 7305793459875714990136) (lf 794719) (lf 794719)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 13423108168) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 9371765736944066543656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592289) (lf 114361021595660) (lf 4362592289) (lf 4362592289)) (lf 15906676909)) (node (node (lf 1006739467) (lf 7084333429808762830864) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 9371954907919625748556) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 9076689878363098628116) (lf 130306155323595) (lf 130306155323595)) (lf 140203706269886)) (node (node (lf 1204243) (lf 9371810764144247308312) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 108862053597216) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650887) (lf 129755660206112) (lf 16577650887) (lf 16577650887)) (lf 3408175)) (node (node (lf 10268893333) (lf 139650862661696) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719513) (lf 792711608869699592) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321425) (lf 1098992671441977412) (lf 15101321425) (lf 15101321425)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 900806791725080606) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 8265006130714777223212) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 891790796242812942) (lf 1613893) (lf 1613893)) (lf 16577880243)) (node (node (lf 774698310208405636) (lf 109961363914776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1360121175480778766) (lf 828747552714588168) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8707854109071898083468) (lf 828759098526203926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3547567)) (node (node (lf 810731505810817156) (lf 116558836432926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 129753379201060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745049) (lf 936849888569131044) (lf 1745049) (lf 1745049)) (lf 3277113)) (node (node (lf 86441664234464075638292494) (lf 6641584558137745408030) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516147) (lf 747672307484590088) (lf 516147) (lf 516147)) (lf 1892547) (lf 3252619))) (node (node (node (lf 1122313) (lf 1144024264971190339) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 9371954891426951331886) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035937878814244998) (lf 6051207677487115059220) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13798732086116386390102)) (node (node (lf 96217938927759) (lf 6641584554839210524696) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 129751767539724) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008921229187940496) (lf 828752495148040224) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3277077)) (node (node (lf 84023517546408279848181766) (lf 109962706092076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669491) (lf 13960085659) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 882806693846089784) (lf 1826971) (lf 1826971)) (lf 3342661)) (node (node (lf 53330676293663) (lf 6715425577628246376478) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295240175770) (lf 828759097586679816) (lf 855787295240175770) (lf 855787295240175770)) (lf 15906676933) (lf 13087408144))))))
set_option maxRecDepth 524288 in
private def p24843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1844762817c9dcf069c6824ee58c0614647324ddd88ae3772771c05702fa000c04a4ee1834a341276fc36f1d913b7624284930c5217cc6b04edb805e00ac61c4ec59d8a1e12308c6110a5611e276cceb300b61f4c04a8ed78f7a1ba276ac1c300d602da1ccc61d00de12021cbc39707e60e6202ec05d03b605ea769c05d017e002272ac2091ca93b261058ec89da315042404ecf801e002c0c84ecd8016064a765c20b04ca08fc73880949d93183c031824088f7116423d4ec7841605040d18369048205f43958ec58fae1c12761c07508fd0d96347869103290d861b283ed06c11ebe03d87ae9d8314fc23d4ebf8aea066621a86bc832b066400b81949d7b1a443804ebb9d7609bc1388cfe9d772f841368bdc97db2f145f6833f17b93ae6108804704613ade1d6839f075224aa75ac3eb0d7d1cde3ec87368e771ddc39d4eb38c1a18a2758c29305b93abe30382389d5b030c06f41f187e20fac2d981f09d5710cc21b825a9d5323d4478839d11e53a9e39380f1047d3a9636088fc9d4710b42234ea181a22732082c0c302093a7e360893e9beb074c6fa85869d3b084c74dc61f04b53a66084829901860b3274bc30d1d270f5405d4d039a063a4a3fbc30d08911dae3fb83e90eee1daa74ac7f10eab1f943aa4e9391ce3a460fa89629d1f0f5422247d18fa2081c10188dc9d1b3a3410081fb11a13a3646e81f512b13a2e0eb80e09d13030c0834e87842a0a640134e8586d60902741c42b08893a06168864c9cff0bac3264e7d88a2019c23c47db8fae1f6a73dc32907fd1d7e0e1875e9cf30fc41fe82c49cef01340b04e758426186c2f64e73848239c632886e08a77052c29d85049cdf024c38fc71f1cdb1fa43714e6b8ca21f32734c7810fce1b82733c017003a041a3d2c7e50f49399622b84a1008611b2731c0090e3a1f9c3644e61889e118a72fc7e70f01342e67e82631a15088610482209cbb26d44ad81f711bd396e08c8c3e9cb306ac0d281b11901223e447888b02ee2212589cb1315aa067c5694b13835606945894e578cb2161a72ac3390bea00dc1114e5387621d6e39387e70eb519e633c86ae9ca3050c0b04e4f83de10ec21b864e81d316e421d86be81cb039400680e89bbf10cc6ef469b8b6a1a6c35e4e4d83a2107c0b681e09c97074421180f503c5392621786870d7907be0e981ee9c8f10bc2d886bd0c2e10342ca86b10c56112a71cc5b11c6938de2cb86710d6538d621786be9a231b6438a4d03840607f446847d191ce08044de444d8b321ac2225c6af0d62195c0b4c5fd0bd9058e0b1800f02d102ee22683eb089502e605d800b01711d7e03580b88e1f013423446cd80121b34365410d8c6212ca042c6870d7a15ec33040838f8602063f2870e800b015c02c805b00aa044404280810106046471a810d18be334468e8d1105d238e400246d18bea0882002c0530426001400087d104ae096c6958273071e340c6a185f50c161b42086c1190222015c02c805500a611643af8b2118a6332466582e90c42043424187df0b6e10cc0f747d18426391a36bc4590dad1d7e22c81190222016402a80531c6e347c6308d130ebe188472487de8ebf1d7c62b82ef1a291d7e17582e918c91b4631487cf0fa21b34368871f0ebe08841d982a1087a0c6a724c10d031e120a723c27907060962380c4350d751b5639181510daa1c02722c6830b8e18a2721c33107fd390602681648ebb38a43ae4e3f8fce1f3271ec143032d38ee3eb875e9c6b046402b805900aa014c1b38e3b1c6a314c6648ccb05d21f7a71dc3670232016402d805500a6317c68e8d1105d2084c12d8e398c36350271bc0530e4938d671a80590232014c689872588b21c9271ac3670232015402987df1c6a347c1748c609c6b18840298e33892e38921abc4570422013c013434986920d5c1ff44cf8bfe133c2334e2f9c5e18a237ec7e90df938c636a87dc96232c442c34e2f9c521f3a716c607009e11aa715c7bd0ef938a63f4871e91ff0e7447f47258a82125c23e46d78a82125c24042e78dae1c92170c2e705c20ffa713c45908f9389622c847e9c3b116470e4e1787de0bf2388ce170e21388e2738e218db61c5a70fc6010c893876310847e9c37084c12d4e198286064270bc7ed0f7d056e0ac815b004d385614b82fc9c2711642414e1188b2383e31084828fbf084c310825a8de31f7c3784797881a11223a7c7ed0f2d1bfe3eb86fe8dbf1b7c3a74e0d88221ac2705c7e90ef51ebe31082588f4f1efc3cec7ed0f4d1b6e36d879c8e671fac39946d98db21eaa3acc7af0f8e1d6226ec59909b93826314877b0fd21f3a703c1d303ae041a702c29705f1380e2ee85e30c9538062e885d30c9537fe10a821707fd37f614b82ca9bf7104c32186b29bc3105c6f046f98db61bdc08d46dd8dba1be26fcc227081e0b126fbc10303e137d60a581ee8e931fac3a4480d88b611742c3480b901a202c0134df38a06143a6f8c5030a6137be1a28dea9bdb0ca46f5c297081e0ffa6f4c14d0369379e20782cd0596089c18e4de591be08044504de385ba0f941ba4de186460dd26efc1d3030a07ba6eec60308d919463f387268c9f193c2ed86508217042c00a810c8e8f1b7c3a347438fb21d0a39ec7ed0e79376e0a180269bb3074c0f84dd78ede37563f687108feb1fd438cc7c70e31) (q (ReplayFast.packedGroup 6 0x383c6af82e317ee3bf4317c10508b22fdc04a8031005a3b6c6b08ca50926146c38784d31acd0b8e08284591aba2fdc37582e30eda014c02c805700aa1f546ac8cdb18d218841748481071e120a171c10508b2357437586e90eda1ef43ea872d05c601e43178d6d0c16026476e8d590c421202317c61d0a8e3b743078d690d0235622e3c20b04810b8e37487bd0e5a1bac3b687d5020a116466d82ed1ab201ec31082e30902120e7858d6c85db082c3078f1e85c7120c082cbf71ac61144306805b020a148c23c87870f021ef43f387d30dc23acc2f885f31ad6358428c8f0f05d905ee31782e2820b358c0828bf700b6241c66d8eed1ab23d2c0bd83671e021a943978d6b0eda1f543cc42ed98723b6c78c809282f704140e2817b17ee016c30685c718d23a6c7a687cd0fce3a9c0498029006200b46b082ed19493d363cc8eb31ad617cc6b085191e1f01247874f4b9ac60414375876d0faa1e647a4c6a51ad53bb66b18105120e336c742cd5d042609e4739c38300ee291e7568252920f291c6b68d63020a2fdc02d84511aba3bbc308852b1ab21e0413c87e70dc23b8404a8907005a07246524a479ac61a8c082468185d60e3a2e3c07104931a14742417b84162fdc02d860d08a235740008095005200c40168edb1ac2329428d8f0f0f9e1f343f487e70ef61c9c75380e3047e31a41688120820b09246ac8d5f17ee016c08286e90b8e1ef46b6872d013104166af8bf71dfa357c1248d5902f6336c5fb805b0c1a0414000868100e21de463487e71d4d1a065fb805b08a2041400080950016038c76d45c78416183437487bd0e5a08fc1688d671ad2185c71e417b97ee016c3068451035205ec73983691e5e00a40018edb02221ca439587e90fae1dec38280e302f207640778eec8493357c5fb805b0c1a1144523852308f21e1c3c087bd0fce1f4c37082491ada3acc2e38680849318342288bf700b6291c29184790f0a1f5c38287810fce1b843c187e90ef6084c1248d5f0a86187c66d81a91dc6000404a836700523b6c0718258948f09246ae8a4719b601dc7a3c2131d5a1c0c12b4a478492357c5fb81a91e8635b42958a470aca241a7a1cf431ab93d1675682569e87187c7568d691c7a359a340ccdb00ee3d0a124c28b1aba09243404f439dfa041274dcc391db6096e0898092820b016c082424980ee084c7568d670492096c381c61b1ad109261248e3d1ad10e3e03b8213071e3a6a340c28b1abe2fdc02d845119b606a47a18001012a00a40018031005a3b6c6b08ca50d021c0c6b68611057a3c3a381cbf70352084c02d84511aba187c3818f0f0f9e1fa43bd80e304b63ab61758d6881c704446ae8bf7002a3ab40718d668e0704441b382431e1e1f343f3870302f20764077810b18d13c3e22b8eb30bde3c3c6b34f4397ee336c02d84510dd61db43c487d50c2235b475985f11e831a7c6b54e458faa1f8c7224f3f8dd61c247714e6d842639b2082c001020a0252241c61d08b2120a707c05300b2383c6ac4f3d80f211f277ac07b1dea35647298d6a9e77016479d82131ab1120e03d84828f571eac3f287b69e77016402b8d5919b639b61c187ae8f3317c475946ed8c3e39b2060c4eb01821e643f586ec8c273294016861301293c2e3058edc8d03122c22885070a363c2c6b0803108ca1a0404a4f39890a38922a3c45900f2151c2404ec780c63b1a3adc75b076511fe22c806f08fd3cde22c807b08fd19a62fb850d0cd11bce3f386f29e6b071c01f80b69e1b019c7864f318b62170a3b1c7ed0ec60fa2782c36f1e091b2e7858e651ac117360ec810a81e700b40a080f3012105ee0d48f3081e71b843f387030dd61db43c486e30fd21b2c228847902f6173407980089e67178c3264ec58a560db47624f3184ca02547388f2f86d23c02796c1c7007e02ca795c2130f5d249e6528d5f1ad60d8419e89269e53115c2364f27994a06b46824f0d9e0202641b38f0d1ad93c962e9864c9e470fbc17b4f218fce1c0a78fc36904813c3e269846e8b93115c0248f0e8b8f17242e385c50a5618441b68f058f0e3c143414f0b8a3614747858d608133082c04c4f1d98d2044c61c4f1b828205f278cc1191a093c5e2ef85e1004d3c5616881089ddf11441b786111e023bbc3c34f1398d2045c6824f11803a003c06f4f0f89a611aa268c4d10986161a786c543032d0b8e17182b1018e0a7a33fc6c10cfd3c2e2fb8d6a9e131a1c2f64f078eda1f8a782c7bd0fc13c0e10982589c6338c43be4e85994a184e0d58d048243030c09081088133184c74240978c561912000c09700020262736c38504b138f6315864c8d0b06f471e46819cda1dea2e5c6850b961a02780c20b0c2a090277fc5b90d7939ce10581a906d239cc04b4efd8362341277dc1cb050a02e277cc43b0b7207ba753c20b1d4d3bde3e986289ca70da419e8e531d913bd6005801b0c063bce28c846c9de3146c0b043558016005c28e835502c93bbe3de872c81c70afc07184b509a6358401884629d5b002c00a8d670be60afc6b084d301c5194e2f1865285db146c72842bd9cbe1f32082cd05022200b465281430062358422b8edb00522d6c08b8d5d18d2030c0138217042a0af41ff81e705da041215ec2bd1d593bb67448c689dd701ec70e46578cae180c2f64ee9889e0194243852b1d8b) (ReplayFast.packedGroup 6 0x9f610584510e4e1e04120847906ce148c0cb40e381c6358c13e84871ac2146c00185cb1cc912c625884da8abb0dec1ff427d8006071c01f84631ab205f46af862f19b601ac0a1827d0a133b542aa855d0d0a0eec0b2417d82fa000c0e3860d04ce18a43e687e70e4e0bb466d806b02863c32231c00300da357413d8f4682ff00d4068846282fb000c2f785f30d95038e0018d630a12121c6b08ee51ad6038c0be8d59194a183433285cd19b6050434086550a560dbc0bf466584fa038a284c0e302fa35646b1850919b618be30684510d461a946b68d6b0caa14ac78286108a13358c65280e304fa14246b580030b9a358435184651ad9173602184a11da9119632a85f108a200e428684650efa1ef43ee86648a131a94071427d80060a146ae4259832e0074084417d8006038c13e806d1ac6072c0be8485090e02dc0218d6082fb038c6528d63000609f4036846d1ada084c2288e8519b6050429586110f0a1f5c382817d06ce1c0c12c40f381920422071cd5f194a358c306800301c6121c6b08ee51ad603cc0e18cdb028214246b68f431ab2142e1338e528a1319541b6852b02ff05f43418f070e1103ce6528d5f0006358c2438d611dca35ac19e836111b1038e6af8ca51ac618340018b5d16b2038c66d81c302fe35842f980f31ab2099c1d98eb3007211443e787cd0fd21f9c3bd878108c6119423c850b0a12169425485730f5614c21d9c26701320d56735862881e7000c0718cdb00d603cc7a38d5c869f02c4006810881e703cc001417f80063b94250892681c7357c6528d63000605041aa8d6d01c63564036817f069e3572071c26701c50d3e30f834e86ab1144762434f84263d120bcc7d70e0a05e20bfcd63000632946af825d01c63564079c27b1ab9038e7778e531e8235b2001cbf7076609741388d5f0006016c79d8d62800735745fb83b304d2356412e8213000601ec3108f4480072fdc1d982691ab2084c1388d5f04ba35740018e7319b5000e5fb8ee11ac618342288bf7091603cc29184790f0a1f5c38287810fce1b843c187e90ef60ecc1348d5902fe01cc0718c690122000c1a7417f9ac618342288bf7091603cc29184790f0a1f5c38283b304d23564109825d1aba05fc001862e82ff2fdc1d98d630c1a114424580f30a4611e43c287d70e0a1e043f386e104d2356412e8d5d01220444789852304260ba412983670b9a05fa071cbf7076609a46ac800b00e6038c78e434f80ba3412079cbf7076609a46ac821304e2357c12e8d5d1ce62fdc66d8ee119b603cc6528bf7076609c46af86e903920d546b580171ac6122c306845104d2356412e8d5d16b61bb428d8e41068e0d3c1708761070a35b4308852b0caa1e1c3de85610fc219fc4a5438584260e1430f82548ec307244a0852b0d011bb65fb83b304e2357c66d80f3194a07246b1848b094a2504376852b1ad91ba666d8bf71dc21ba2395c21304b2095c1bd82e08dd32fdc1d982711abe03cc65281c91ac61144245825d04d235642368d6d0c221e143eb87050a56084c4a084a50a360134374825306ce05f409f81608dd32fdc1d982691ab23ab46ae40f39ac61ba407986ed1ad903ce5fb83b304d235640398c690016068424584510c2214ac3c180f30fd2044c3bd80e318711bb65fb83b304d2356410982711abe09746ae83850c3e3ab412a46e997ee06840a08d63091611441d982691ab2084c1388d5f04ba35742368d6d0c2214ac3c287d70e0a18be0be8367148d11b610986ec87672fdc0828485091a122c6b08d6308ae0ecc029805900ae356466d86211da10ece5fb8105091a358422b84850766146c23643b397ee04142468d610916358c24283b30a82115c79e43b397ee329401683b3020a122c6b184851aba336c0a081a10dd2148c29f8d6d0c5e05f438287d70e563b247758d588dd32fdc082848b1ac612346b084850ec235b43d1807500f631a46ac86e91dbd1e8e5fb81050916358c242848d1ac2115c23e476188ae1c1e30e8ec08dd31c9c3f386e1011e359c08985ff0b9230e21d9cbf7020a12346b084570766146c242846d809a11b42e5c5ff1acd0ece082848517ee12346b0848b1ac6115c1d985411e790ece6af8bf7194a06bc082848b1ac6336c0a086e90a4614fc6b6836d02fa1c24383876d0f7a1f8c3b085cb0d860eca374c105090a2fdc2458d631abe32940d7848d1ac2336c77a8457090218743108d6d072e0a2c1b681cd1201184e3f587a2890709e473642e39cae161c0a58504849301ec70841059aba2fdc08282490a4614fc2a08d6d19b6120c6af862f05c61db437587090c2518be1b3836f1ab209e479546139dc23b8a241c36d03520b8c3b68f3e85c7182c7224249820a35745fb82e30492016479d82791ab10926171810517ee1ebc66d8483049235b4305861300f21a141b383831ab2082c48382408493120c08287af19b601e41718bf7070e09243174483820a1ebc66d807905c6071422c86eb0dd2120c3b687bd1ab21f54396820b0c1e09041b38197001e18a476e85ef0be217cc6b58ef31ac13a6e2868e0f889e1192483c72f0eda1f5431485f11e911ebe5fb87af1dc218ba3d7c2e30dd21ef439684831ab23b7c340c6a31ad9120e375876d0faa0b8c08284591aba084c03d862104f212043d7838509050b8e082845917ee))) (q (ReplayFast.packedGroup 6 0x132c111803318990b261b4892d034e353a092c06d04f602c205ec1311b9902be7148222815302a412e812500d202bc6da80bd039602c205ec0bd1afa02a402082631add02f60578db501520974092806905d2072c1a740af815209740928069176a09b46b7804104ce35f416482e90ba2094c11a823706520adc15783ff0866042a054c12500d20b3c13d82851afa36d43f280af1b8602a405e84871b9a372c7968cc71c4e17242918ec719f102f605480af1b860b3c1408d6f1872313401985f5050a36d409280bd007e373466386650e4638ac7308241896a13e2054c0af1b860b3c24280a9017902be16782811ade17d43f282851b6a09ec6be812500d21f2c24280af092a372c5ae806704821f341b48b5b19f200740be47cb859e0a146da8069024a09ec6be86d5808602cc0ce8ee51e5a070c63442cf824a01a41678dc30086128405a42cf824a0b3c0148041007e35bc66385fb0fc602e477d819d038636d467c833902821b5411142cf824a01a405a8485017b02f42278c390be6313401a81c70396070c6638db519f205041678d7d072e082c03182ed0e52382c3668e61019e1f8c3e542cf8fc60b3a3f2c6090c1e0b246be40bd824a01a405880b304f635f405e860f003a2d743e68b5b1b9612646e647e38946373205ecdcd024a30e4626827b050a0a046b780330bea35f46da80690fc612640578dcb00ce1f9405e817d19f11f8e2fa860f01661f8c6638e2f0cc91f8e0dd8cf900c60da43f14c3998723732634ccf9198e142c6e947e58be61f9261cc13100d2030c6e88bf785de04225aec2811ade17d4314412185de048226fc60f04d208fa26cc4d90aee137a3f0c65116b61ba400e87e0817b1854033820b08a2194472f8b5b0dd211e405e817500112d6e30a80670ca23c5411f4b5985e6186c70d479385e61e4a54ec66b0bd9291e14e85ec94271594058494185a20a8418c49278b2a1aaa1bec37d032d241e03182ec8fdb0f140ca47eb88761fa62dc8dd88fcf17cc31447e58f9a3aca3f1c5f304811f861b381968fbf17c431445f78bee383a3eec7dd142605b454e47dd82e205bc50347d98a363ca23ebc57d0b851f5613d806d0f3d1f2e1b48267146e02ac46147c78b6607b23dec51f1bb91eee0378e268f7316e40f947b7874a2a1a3dac5ff08d51ece21987af8b6637623d5c06b038602ca3d1c5b10b26170a3cfc2eb0f27186c12b47918be63aca3c7c62109010b8e40682e28e5709e4395478780b23b2a3c2c48b1db105fe227817e80c3115c03042cf80e60b3a32bc4570cad1e060338eee8c231144308477d80ce3cba368c2090da11dee1018e908eef391c71c41dd83a207720f1c1d103c508961048224843f082410f42238412088a3b6c39d1bc107960e881e483c307440f041df83a2077a23cc45108f108fe105823e8ed310dc6fb46b78d521ada38dc7770e351bee3bb86fa8ecf1f1c3cf47658f8e1e4a375c76d0dd51b4e3de86d28ec31ef43c347518fb21e4237bc7d90ded1d2e3f2874a8e0b1fac38246c98fd61b22397c7eb0f1d1c263f687088e4f1fb43a846ef8fd21bba004c7e70011173e3e585ce8ae71eec2b947258f6e15ca387c7b90ae51c263d985728e0b1ed42b943e98ece0fa2381c76907d11b263b283e880131b2400446d38da60022376c61908f51ba60338f008daf116476146cf84263aaa365c2111d5d14ee22e853a8d3716c475a410d88b60432341c5ab1c9519961368e548c5f115c38745c980f21c92267c457099d151e03c86d6853f085414f42578426095a12ac21304a912ce22d84b28473084411c4237842208da119c211046508d6108823484a7084c129446988ae11a2237c45708dd120622c84808667085c199450588ba1412118c211046107b60e981ec83e7074c0f941eb83a607aa235c45708d5119e22b84668a7f18742a3417b842a05ea284c4350d3511f603d87de81c7115c71640658b3237ea030c4cb08d5000e0328d6301c6019c6ac800300c231a46ae87030591118e0c08026859f09ec09280b480cb0b3c22c800300ca01ac2a0847c859f126c00142418c1e082c1aa8240859301b4109827b05d2095a0bcc2c907de0b3a032c509000605e40368cdb00ca118c6b14509800605e403680e308c7188424d8e248767049477d417999b635640318179090a3564001806301c601bc13e8d6882f3336c0bc83b2873301bc13ec6191c4905e600181cb01c609f46b6849b0cca01bc1cc820b06de118c12e8f35016e02e46ae8ca50052010c01e81250282358461c8d0518d2113c769819f03b605e436744638c160d5476f43998006038c24d806f07310ece00180e304fa35b4305849b0cca01bc6af83b3073338746ac427d8936116429f839882fb183413e8e3f1d65038e071819d1ac6000c0be8463090a121c6b080431aba0a142e680b719b6005c682819f1de23292232c5ff0b91118e0be8d6300061424652846319b6357414285cd1ac21a8c3528d6d08ca35aa284c17d01c60674001803f1aba0a142318cdb00d6050c284446382fa118c3178d628cff10c46f6417d81c6358c6af817d090e358479380030cfe357a0bec4631abe038c6b1817d1e4d19fe0ce80430a36394433f446388c63562340c2a101a519fe7738cda8ccb000c2f885f31ad63b946b045cb8eda1cba176c26705d9) (q (ReplayFast.packedGroup 6 0x34e30786288153034c01c8c2518f601540548dc300623a440498ed70fa61f9c12b860f1af9034e01c8c25015212346e140a98152095c6be8039184a31ec02a8bb3176e034c626821f0a360b3c6b7802f05aa3a140498485059218ba16ac5f5005e183c02a86e30dc238a432886d10446137c2e38323080e0b4c16a82ed8ec61cc415542cf8152146c0698c4d05920cf210fc25702cf35f401c82691849034e054804d01a6095c6be860f007230941348c7b022602fc02a8dd10a363ca423485d10ba612d40b387291d0208fa0b3c039184a00ac37780d481af07240b140d384ae35f401c8c250c1e31ec134848504b61b8432880550b8e3b5c3e980d701a636d20aac5dd1e65035e12b8d7d0c1e00e46128269015201341b48cf90c52050c2fa85f11ade374c1ac851f02cd034e12b8d7d0072309463d860f04d2096c6ce8ed70fa638b2054c2571afa183c01c8c2518f6331c1678db504ae35f413280a900aa00b40d78111011e1b8432885c71b3a1b8c71486651ade035c6e18dcd0c0e013c01c8c25005a01540d78111011e1b9c71d86e30dfa1bbc0978c4d017e034c06a82a1096a087c237839d02a9035e12b8d7d007230941678db504ca331c0168c7b00aa06bc0548111011e3b5c3e983b4815300e46128c7b125a331c05480d7087a00e461282cf1b6a06bc12b8d7d04ca00b463d8055011e1b9c76b8e3b0fa60bb46b7821f1b86183c1dac48d0fcd087e027821f0d950bb63738e3b007230940d78339076905562838154843f0cd41da40a981ae331c01c8c25059e36d40d782571afa09940168c7b00aa0a846ce830d1d0a023c3718e29043e35bc15c80a881af373417685c5198e00e461282cf1b6a06bc12b8d7d04ca00b463d80551b3a37ec04a87870dc60b443778e2906360a8410f8d6f057231342f980bf0226370c06b84b5093a038a10fc339043d37ee17684850bde17cc2fa85f11b8635bc6fd8dd285db331c01c8c25059e36d40d782571afa09940168c7b00aa0bb4496808e85db095c6be860f198e00e461282cf1b6a06bc132802d18f601543708ed70ca21f4c1768cf91d361e146e54e9b9ba2186403c8f390c510b3e1678cc69d233a1463d42cf8072309463d892d1b3a095c6be860f00723094134802d18f6015416780931dae1f4c3f38dc31c5b18a42f785f50be235bc6e9804f1c5937de3038df6859f00e4612802d00aa3744242848b1b9a372c30c854708f633e429181410342023c3708f21059d3a1601c892d184939ee2db8dd89ce7002c11b4e6d82760392735c65b06650496303804f02491a067058039184a00ac53886ef0d0208ca538c5ef0c0e18145388dc29cab012c3028359046d35b63d4852c940f012423447d989261f6212bc2571b390cf6303804f08dd095e12b833c86f718cc14f42579ba20bac30d8f251ba20bac30d825d04ae002c12a8039184a2ed4138826f1b6a35bc1c0837b140d0cf66e8861b18f600e46128e55067a12142458f371b950cf601c8c2500aa096c626833d1ade00bc6b6433d9ba20bac30d8039184a2ed413982b9008e095c11a833d00ee181c6da8cf91b8606a4734c031012939566e882eb0c362ed472a8d6f04e6095c12a800b0c9e193421a85d30c6608d411b82b71cf539566e882eb0c3617d47228dcb08fa01ec7234e538b0e392e0a385049c8f374470985090c9d391676b87d3007230942458eb29c8337b412dc02b00aa096a71fc14306a205925aecb5d012538b613f8e1186a608da6fdc5191bef013c794453d8a7a14dc2c34ded9dae3bda6f0c039187230926b6c92d012535ae2488d629ad317cc6b04d678a3618ba66dc27f19b636d23dec04d0f79358e02480609ac3383c730858f0a06357e25d87510e1d35761a882369a0b0cec6824d598bf63982682c5f9044518de25786368ebb0ca41ca43b18eba0ec266dc039184a32960d88d4e946f08ec6da8cf9072e0da451b4c69812639c411f4c398356353a5aec1191a9d29c674d8dd284630adc1a682309427188412b4a07846e08d41a682af07fd24b608b8d4e918700e461287e5834a353a19ec33d057208d475c85d10ba60d1439582e1002a095414f838107fd1f8e7348090867b0d3419e47cb80da02da031c06306d2171a01cc0391b3902be05787ce8dab284c05a449580d6070405b434f867219943ae83b4867b0b0411842cf80ba353a164c4cb1b9904967818257046e19fc11a4039807235f43ea8dd0817b181c11a40a9989a353c08a889480731f8c05e8039047602a463d8efb1b6a049405c81c31a9e33e41cb81db06d2281c46181eb086e03c453841259df636d401c8125198e09741408d6f0c1e017e33285f51c5d00e60548c7b00be049466384851b9a04c477d8db50592370c01c82cf1ade17ec12f833904461c7432882ed090e33e46e585470c323742167c2c91b8612146e6813100820a0405a806f090e372a164c4851b9a04c477d8db5047602a463d82c91ade038c14084cb0b9a313467c83971a9e0da408a889c8593049466384851b9a04c477d8db51dca374c19e80a918f6017c01b85f904be088c38e86510daa0bb40358cf8824b04946e5806f093602f47964125817a071c01f81251afa1f8c79680b91df601ac12e82811b6a0e5c67c8d6f0efa17d43948e290592121c6e68dc30f7a146c6e984690676) (ReplayFast.packedGroup 6 0x2212090cd0506760ec2054c0711bb500e630a823e800f001c01c8c25024235bc054805903cd02a6054821f1b9502a601c8c250c1a122c0a88029006200b40158dc3198e31340ab80a90392059a0abc60d007230942458151005200c46e1802d198e00ac626815708f204846b787cd0fa6194410c815882cf04846b78039184a122c30680a90a360d440b14157824235bc01c8c250916183400387610fa6066c054c1211ade181c00381670152374401c8bb50fbe374c1ac851f04720ae40b1828d00e6055a13aced70fa61f7a0acc2cf1b99055e061860708ae0844013814502ae056411c833d05820acc06e83ff05ea04220f4c07316b105460908d6f000e05440f3c2751af9054601c8c25091604846b782950dc20544328800702ce1df40cd8db482a3183401c8c25091604846b782950dc2397c23c852319f219441518d7d09be1b8c37e8ed70fa608640a88db5000e066e13f8d9c82a30b440b386511afa1ba41b380a900e200e4612848b0c1a04846b780071ba20e6c3ef828d1ba6181432781510336079c0f486bc82a302a4038800702ce0074007813f02862d6c663830f02a208e2151c1211ade001c13ac2731b39086629181211ade001c01c8c2505460a9467c821904ea14a210cc1211ade00e410c800702ce35f414686e906ce1a141da42a5800e059c01c8c25035205c46da86e904ea35f2151c167015201cc0388d7d19f205c4374429582ce00e461280951b3a086666d80068243059c05480eb007230945d98bb7005e08646e5805b091604840398d7d052a0a8c04a42958bea00bc37186e11c521944368822309be101c1498294854702a403888c319f1048601c8c250432372c245860d00b600bc0b380a9024231341528d7d05461c7439186511cbe3b5c3748479000a024c291819d02e204443f08cf8854b00e4612816709163674017800704f236d41528ca500090a962fa81671c8904860548dd10242367210cc219000e02a46e880390c3201d470982a5189a030c090828f05122d6417982c90702043c2db81ee85932d64179818f021d087e6e8821f01510a966e88619015201d479c8039184a00bc00381671b3a0a943918ed7000a0b246da82791afa01645ae42c9815201d46e886191c2600e461281a90a8233e2152cdd10152367430c80751e720a8c1528d7c800b02540028000854b02a46e8807516b20bbc30c8e46854700e4612802f02ce1b4415182a50bea088c05480eb17662edc02c82950e5a3b5c5ae42958c1e016426f85c70646107434040079ba202a4003821f8182125c6e640078b8a00e461280071ade00bc0b3821f0e3a088415082950222374416480a8843f0a540888dcb1ba202a410f8d7d0c2a00e4612805902ce194411f82d10216193c373c43b1dfd0a566e585c51ba202a410f8d7d0c2a0a5401c8c25000e35bc017805902ce03ac5d98bb701261b8c3708e290ca2088411186e9047e1b2e2038323083a0a4c340c6c90e7e0b722fbced70fa63aca2e2c0070bea35ba1a4c5b10d790b266ce82ef06310a560548dd1007230942428295018301d413e40079ba200e461280c1000e121413e82958916372a003c0c11ba2001c6e5861904fa15547094151866a05420bec50d0bed001e01c8c2502ce05f41648007198e012c72a83511ba608dc2f88294800f0b240be8dd10152087c6be861508a200e4612805902ce00b404a86e30dc2194472f823f08f20b4400383531ba617c43c240078b4a00e4612802d1c1629c40608dd10152087c6be80eb17662edc11b800d009e011c0848dc3189a04442f98e0f0d02140c00380ce859305f46e880a9043e35f430a80c10072309402c8167176a0b242e28cc7005a025437186e11dae382c37e86511cbe1f4c53886e908f20d9c29187df1ba61b2c2f98dc3009e08dc19a86e7003a0d240f3819a8dcf00e4612802d06ae04fc0a846cb82ce00e4612817d05921714663802d0f090d2600680c7069208da2e2c0c102ce02a401c8c251caa050c6e985f10f0a00c40158dc3189a030c1ab417d807230940be8529994a36d20bec039184a05f41a88c39198d05f60ce88c319f205f41dacde1198d05f60608039184a3744054821f1afa01640b3804b028608dc2f7817c818300e461280a900e233e43f280c11b990a563038dc300621e12060c039184a02a403a8dcb0916374410f8d7d0c2a11440388cf900b2059c0758bb3176e0b3c39686e90182000437186e11cbe11e4294852702ea05dc0678dc3093a22e407d89e2819f382c02c820b006217cc3668e0f1cc212b42c784eb0db61c3a060cdd10152087c6be80751b9600e4612805902ce01c467c848b059e1cb437480c1019e00c424e8dc2819f00e4612848b0c2a114402c820b02ce2ecc5db80950dc61b847058e5f08f214a40ba849d0d9a370c25685f31ac2033c73040c19ba202a410f8d7d00ea372c30a8039184a01640b3807119f2122c167872d047e1ba4228820b01d62ecc1da80950dc61b8472f84790a5205d43668d4f095a0a5408c80c0876b00e461280310056370c62686071ac50b3e0b38039184a3b5c04a80310056370c6268607093a358a164cdd10152087c6be8cf90072309402c81671b6a28dc3be81a90e5a3b5c04a80311b8612746e641678152374412e8167043f01cc3c940a9843e02a212bced70fa6)))) (q (q (ReplayFast.packedGroup 6 0x1f4c3718e2901ae2dec2f98b7f0c52183441540d7809e01345a88665162d014602d805900ae2df45b38b270c42151c5bf4005806a00a4008801315ee2e041fe83f103ae074c2f785d10bfe18042fe8b7b058a2d445c2827504222b74028848d000a141c0ad8e0f0efe1bac1738d0516ee3c34049805900ae3c4a002cadd091a2d440028cf90e46088c682833501ae2dda67cced71c562dfc67c809300b6015c5be8547164d33e60bf8966800b2b745a881d3051e0a240e48cf902c62c9c19a82230e463b5c00281a5167108465c28b5116f60fc42bc83fb0b06084213acb5116f62e141f8857907f6160c1378add042300fc58b852106c6143419f899e806b07540eb8211004e175c0eb81d50422009c22c8b7d16fe2e0478d8b7b090e3c3c56e805b0be62bdc01a85790b0609d42838e0f0efe1bac77b825d04e209bc6ae8b7716a238442904ef783ae074c12d80931dee2c226aec25d04e209bc5bb8d5d16a109d65bf8b811e362dec0eb81d50422009c22c8b7d090e3c3c56e8f1515ee3c745c2827504ba09c4137826916ee2d445b38f01046d09d622c8b7d090e3c3c56e805b0c1a00d459c811904ea024a108cb8116fe3c6c5bd8211090e20ae5be8f05170508461088b5104262d9c1318f0f051220aa78ecf1b16f617cc57b803503aa11645be84870d4a2ddc7878add04e21e140ce81af02c22c5a787c1d309463c3a78dc5ff093a3c66264846a9e2f146c28c8b17067e2e1278ac1d503ae3c5a789cb2719f22d9a787c3e916713bfe2a386d7164e2c240898efe9e1b046459c4f0b83a63c1e1f48b409e0b125c13e4f0187763c0a77fc0570342023a77ec1d703a60bcc0874ef78222041a77ac3831d9d3bce0ea81d3033a06bc0d08b5316460e0c0c84eef8a460d9c02b81a11e353bb60ea81d71dd931a60eb81d3021e381c168811118d139c673880929ddb08d410885d7004d3b9e0938e069dc705bc0ef46798b2e104433c41258c4201ec0924bb7840e2eda770c35304653b763aa87729db718c42c34ed9842a084c17b4ed3840a220a0f5c087023d063e21985b7031e07ba0c2c433030a07aa768c4e71d971b6c3d641878b6e061c0f743dd886606340f542ad8df61f22154c2ad07ba0aa272ec89f176f07f44ac49438d86250a1f4cbb707d23972764c62d09652ede1f48bb712b53b1e30282389d8b10e417fc68f0b6a1af217dc2ff07ea0bea761c5030e113b0612183969d6b03ac0f24eaf8b623ab621c86be9d5716547984ea7885e391a5aac5950d610b5e5aa82d69d37187c12a4a37881a165451b86ae9d2310340ac4e8588563a06206892c9cab103435847f58b5a109c33e87f49c8f10241e584469c8b01cc1294e3b8526378607a82dc8a7f14fc3c783929bb710bc22343e987d2376c6f04e2d88560c2c2224de187ae378470cc42f1c2710342234de19bc2271a6fdc6010469378636089c49bb7158c1f442a3884616ac25480f50545374e07a829585ba0a5427546538bba194a6e8c65d0a0933e61c180771c3126a620484468feb05dc35b87f503c9221e6e682dc8eef0f34223474180ee094a398c40706460e7c10d834119f20ab2381c60104650fa64ad88870e621d0405d83c113520f344cd832307aa25b41cd870312fe101c41f8841081a1ddc17a89c7131a1aa414983e88e83221c3818313061625b420685c50e8226a41cd83cd13360c8c4bf8841107e26342038293047a0b5c3548777138d221e46f81f913891d062068703062625b418585c5088e26a420a842f11be07e40b683a7138a25fc4c689c7052608f416c87410eaa0de433e88868f0f1a4435e47038f0e237a1f4c23d05af107c0e883e90e061d543a182d69b9b1c643a24dcb84360a9c1f283429b8708cc30286010d6536d618384489b3b1a942234d7d8b2e10341d84d6f8b1a331a6a7c293055533e63a5873499b713dc0014cc7895212ea2b4c5af0b85143e2b4850e8e631cc44ad4ca589e6086263dc31108912d6e2ca84130b6210d435886bd0d7e18ec5ad40db89521c2206cc0db01b2009a626c57d09b52d6626b87df8bfe3ca2398c7310fbe2d623acc75906e930e62098c258b2a1aba5dbc56316b12ece3aa871496bb186c12a4b5b8c2e112a5acc9b503fe271216bc37103b60b5a3e6c5ab0f9929c61888792946f10bc2d884470d421af2496c3d7088d1cc63ef873101760c444e281fd1141230e113835c8e630f5c39842cf88160c0c1674373847a0dca443c55113851f9625484ea82bb05741af47e186e2076c16f47df8ac61cc23c9c3d701751cc639888de8eaf0b7c3a187568e6306740fc87310f0e39743c989c5062206742ca8449017610a42a886af135206543ee89c30d4219f467047cd81ea07923c9c31107a6271a3c3c1f511411df671084ea8ed710a43b0c3c108891cc62058e5c8dfb0c8c11e87030d0b1d0c16c43598d5219f419183588b8b10a42e2461d885210342e2c3c1088d14a620682f4858310dc160451f8c3a11ea151c2a309d50f4e2178448877f0f3405d43b58ce61aba1d8c6710d5d0d663b586b685eb0c2c167c42b08910b262898586858303fc3d742b387a60c4c05d42a586263a4a151ce2103c90a563a387a0843f181411942198966161a0f3c3c10175066e12182f682cf01e4713415988520efc22341578dee1c5a0a8c88701ea) (q (ReplayFast.packedGroup 6 0x182165ce8d110503562b088c8817b1a94050c3f10af21aba04ec1d503ae3842048c0a116cd023e30b864c80c30aec6fd405d974e017405e80911742016c0308b99011e2d7c01d805d090a074c137809d012a024c06a877b168103562b0805c813b023c5af805d04de02445d08061173217ec24285f68123017424b8ba6811f01745d3809d011e012c58e804115ca00a40308b9900ba121402d82cb02fa2ec404886e11cbe03543088bb481ab023c0308b9900ba17cc242804115ca183404886e11cbe17bc2918ed70fa6002c0ea81d3165a064c0e28b8d04e218a2048c05d01aa023c0208ae500b6012c58e8029090a074c04980911e1a09c40ce81a1171a3bd459642cb80ba0354306808f00822b9402d804b163a00a4005848503aa074c3bc877f1cbe1bac2f78523012206740d0819316590356047804115ca002c0238b010222044c378408f80ba2e9c04780bd89462b92047c05d174e023c04ec4971741023e047825d1e1a09c45c08b8d03922c745d7806117321e7c30d82eb00ee09541c28b2d06ce001c0a081a11dd1023e3068061173217cc02e8485011e39043068ba7161e02740948b80813b016c0308b9900620174242809d0dc23c74049409d80b6074c3288e07021601cc168823f16e1023e02d8061173200c402e8485174e075c0e98b01011e2c3c09180e1172612d40398e6102162dc43bc82d10ddd023e5808061173201742428ac9039e075c047811101be0ae45c0408f80b600c404986e30dc2138c2708e0b1cbe35842f7406180ba12745d3405d81aa3c2c02e8b0f00ea01a438f405d9e16035402e8b2d00d601e438f405d8dca2e6406a800b174e01740478ae5005e00ac5af8b010c0e0182047c05d0dca2e6406a800b174e0ff41f8808f013a04b40988b01059600cc05e408f9e0e397202ec6e517322e9c7378e5d1056202c3728b9901aa002c5d3809d00ba018409786070511017606a80531056097404e8ae51682069404786e11e42202c0b580eb00fa1b945cc800b02660c245d7861908f6193429185d300ba05043ec8b1c90572e9c4158ae51e0e39740988b809cbb074c72e8b409e0f1b945cc8ba71cdf044478f8b01022a2d02415c80b1e1a074c5a081db129d202e78580d500f601b438fcba109162b92377c651047d1b960e98f070dca123457246e581aa01bc2438ba081ab03545cc8f0b090e3cba06ac6e515ca2e0437780d5016a0a145c680b3033a075c0ea8457004e084c5b88ee51e5a1eac5d88b1d0a162cb2372c6ef0dca1bc67038b0e8dcb075c0ea80d50dde39bc58081131016122c79740d59cde2c040eb81d506ae2d7c01986ef008601345728b1d04de20ac25a8e07161e02fc0898055168206ac04780d50de21b92332c71f0cc920ae0268b1d00862b9473783f103ae07541ab8b5f0dde2c041fd8e07161e044c415860317620d8c19f889a9057075c0ea835716be010c572804d163a39bc58086ef174e0fc41fd882b17620d8c19f8b410232226a377ce6f17022c045d381d503ae074c088813102522b945a08b0f1a0a0fa405f8055091612345d08b9906ae2d7c2fa826f1e26013458e81ab011e1b8c3778e2901aa088c25a833f17623c9e301882a9cdf2e9c1fe81d507e2075c0e98f27025a04bc5728b4107d212345cc83570092132c7374f279e4e3cbe5d0827d175d3c9e0e98f271e0d3c7e0248f1e9e4f2e9c245848715ca2e6401e8f1f89963a2a78ec11916812ed634f8bb49e3307540eb821300f6009a737c2c701cd08862fd803b1cde088278bc26101253c5603b838304a53c4e78a8e249e1b09a45b84ef78016043a05ec0bd16bd23260e98ef703a62322780c48b16f902960ea81d703a60fa405280ad004e20e440b8205109d284e03d8a129dff09bc5b14ef7912607fc4544ef183aa3bc2776c6a50d5d22de45b80f516113b9e30c8e3c9cbb076c4494e339672001457b8119022a2b740348b089c3b158c27e48c99cba2322708c5d70bb2009a24fc5ff0086127c78c4d5d80823bb2682c1d503ae2e141ab8bb88cc319ac3304cf98cd61aba0e4c1d500960d440e4815e905712744154bb9805600c457c4b9389e2381a5c2c02f00562bca582c3f10af2151e34f86ae80af015402b854716092dd67828b928fcf3b5c3e987e68fc717fc3f1482b8a32119a3f1c4c9012d182e305861b0c2e2dd2305cbb90c3e2dca2f7c05b08f10b9e0ea804b02c1035e3158e748143098c5a840518bfe3c6201ac62b0d7d001657b8035000a01445be80a115ba010c5bd848701ad028612e802904de09c4245826900b62d445bb8b67009611b458b8b87014206740e28b39164e04643f186108143016c01481d31e1a3bd4593861103421f8a028c0050142014456e40a1800a00d4020849b16a2098c70e8b6680a309a45b386211c662dfa002c035042200140148af717020ff41f88051090a028456e848d09162dec5bf8b7d009e013426482c516a22c5c2338f1704461c8c76b8eff04eb176c32240a1808600fc5bd8b17090e2df459c82751612045417380a701422252173c1d302b62c9c0cf81db11a109d67738b7e82b707540e985410325014602880d79e1e2dfa028c035042200a457b8add00a209d406b815b16ed09d67868092842317cc2fa8b7b009e2d420adc15b0d462e1a0adced70fa6182c31440d79dae) (ReplayFast.packedGroup 6 0x6002800900e62d9c004800101423c0403b802b15ed01de00280530122183c71980930dc219442e38e5f0dc60ff41fb807305f201c4075800b00fe01740e781d317462cbc565845108f216942938175021604f478d80cf173500060508f0100120174315800500e201cc05080531c6602440008afb16da2cac01580930dc2194426f8edf05a2023c5d240019c660014029800900e601c4000800b15ee017431580eb012200ac04986e30dc23b5c3288e5f0fa601dc59284df05a2023c599879901322cc43528b2880ef183423c85a508a201743158091039e18442938b6709be1ba41688175011e2b340678f1b17390006050807d000a014c0058e33012201dc3968ed7012600045dc802b005a06747788aec80ef0244050800900fa04dc02e862b000a01c4039808f00ee2db45958edf174901de002800900e201cc0298e33012201dc01580930dc2397c5938611170d04de002807305a200140298e3315fa2dbc0158e7109bd01f62458b9e80ef2bbc57a8b0309161e02004c0a116fa0024050800500a6002c7198091091601f403b81370056024c3708ed71cbe1f4c0028077164e014c02e86010032184409c81730476182c048805d172e2ea45d6862b0cae1e645d541738476182c005801b00ba3c6c5cd8b9d0c56192c3438e74827302443c841378c1a122c048805d039e2b0c57581390dc61b847058e5f08f213842718afd1e362ee46b48af880fb0014005805d00fa2ee40158f1b15f901f6245860d000a014c719809101261b8472f84790a4619441fb83fd05ee01fc03e805d03a62e0c5b3862b0dd20d9c0478195170e02640e28b7681ef17cc7304009814200141fe83f71e022df409b82d105ee093403b824508a238cc002805301222e1404986e10de6397c306847903222c1c5798b23017e03dc0b9817710da00220c8ce33000a014c04880930dc2397c306847908a21bcc371820916122bdc59380bf0d9a05cc07b4137800a04dc03f828904962e0c71e805c826f2e0c03f80a1026e2e1473c800500a638cc048805d0c561f8c7808b7b012617cc3718e0b1cc2193425a85d1012d04de719809103a604dc45b88ac80a31244028417d891a2dea09cc00104b60eda050cb8307ee001403a83fd00f60bdc773805c813f1864326409180ba027c048825d02fa02b40028601001604e411b8353014105f61378b508123024456e413984e22dda087c3bb07a20652056c0470159027e04f805c817b0afc26680e4813f024405e809f04262b6c1338ade813f027c087825d00c2002c05e80910f3e05f4571410f813e02442a78ae2817b027c04880bd04ba072205ecae304de000a052c10f0269027e09c809f04e202f42a4409f814a027c278813904ba0fc42bc86010576025c0c8817d84e22e3a04fc5ef02720294097825d070a180403082bb00960974119833503ae07541ab8d05013e2cf458a826904e2123459b8b3b08da3b845a48b450caa05f47188668870b17bc09c825d070a1e7c77f45ef8272097400580610a9f0e1477f84458c360bac71e43b795e206945774139814a024409c84f1076e2b641318adb088a0bac573444581222b9c30d8e3c876f024430082bb012e2b9a09cc091013e2b5a052c091014a2b5c052825d0272180415d8233063e0f341388b3a842709c41094139814a09bc59a40a584ba0fc40e980a5076e04e4005807300ee17dc030844504de2c1c5b18b2305d62d740d281db063a05644424139876e029412e879f02723bfa2a4c26f16a5111608b811915d50ede052825d070a04e615d831f039204e21c2c26904de2d32109c26916d1072615d860107e215e40c8cee10d5d029604f849d012209740ea85790b06074c57080a515b6099c1318adf15b2180403082bb03923b840058233063e2b4c2908ae9076e0f2c28681911626238a052c09104ba074c052800b00e601dc2fb8ad115aa2b3c0ed8115112502963cf8ae6813f074c04dc62707d1024612e8091070a029404d809f0262387405c40a58122026c12e8385014904e61f883f7088d0296251809f84da000a04dc091017a026c3ea8b8e813702f412e8091070a1bba048c0bd16ee0294048809b017a0fec1fb854f00da0e44034800b0dd60fc422286f11612074c0ed809f1c6603562fb8b7e813f22cc1d188b08123029403680bd01222ddc1338b72812318ac04886eb07ee074c052806907fa01b417b806f0a9e15fc2c1808f0a92027c25183e8813f02940348b090122127c03780bd013e2e2c2438b88813f0294037806d0a9e1bac0e98b7d0de211cc0ed81a711f10246052806900da002c12e809f017204e404880ad8c020b0c11a409f8dd60fdc05e83f1088a02940e98e8d013e0352052c6eb07ee02f41f8844504ba001401e80ad016e02c42428561014a1de438f40ad800a00f412e85ef03aa075c056802704260242056c6eb07ee02f41f8844503a6116437287ff015a0fa45be84730e3e21342a98779907a07fc42946e583a61b922a7c6eb07ee02f41f8844504ba07540eb806b000a00f42f780910426009c0e1806b03aa074c0c980b71036153c38f81f903ee21f238fc1d310511bc612e8b2504be2c9c1c28b228ddf1bbc136826716991bbe5a9826316d11bae05e825d167609b459a838516711b9641481fb107917de2668e8a8bdf0b0c6ae43858082))) (q (q (ReplayFast.packedGroup 6 0x103c194843106ba0b9c15d8e368cff24f456c8a43012219fa565cae715ba2b2a574c06900da0bda573c67300ca2b9608884fb1a3d00d656e8035137921f637380e90b72185c43e4add879a2b72571cbf304c62fe2237c46f067a0124162464b8bbe17943254ae1802600940b04adf822630c233bc40f0cee18fc3564add8176103c22383f315b7103c33981c905760d72231c23d08c52b661d38a9895ab107c24887170dee03bc08e4ad3890e3062278c06b09e12b460f780711bb100f601e80b284bf097c135826519f5097e5ef825f17b92b3e133827117bd2b3671e8e989597044418e4ac98a0a3b6a3ecc06b032d118e07684630fb21c5a3abc75706e52b1e5ae8e9b0d752b160368f0295871c9c38548c988722322523c6910dcd28f60b581f2941b15fc35e49fd93fa0ebc1d28a3c93fb24c41d18908925b0cac1ae48f98b721b9c0f78dd90cf605ac0758de2916f10441da48b1880a261201ac6c3116e276c208867307a20674088843903921abc2ba85991d5a1af432384fb116200d432286010aca071c16a8ebb000634f40508be6916319cc20886af0aea3ab432381c907a218fc45848c98c92191c37748c38d223afc35748b793b6104433981110d5e166445b831b0aca13fc68f403586c20d7c30083f3006a191245bc67303920f4431f863b1163214c42781370d4d22b624880ef0df1221e048897290fb2034225486d89f634b2415c3f5059907160e281ee88db27cc2d5846c901705ac1ca46758aea31322f7c29b07fd08b6207822d0cea0d72231c5ad0bdd060e0c184628fb31d0c16f47b988e634f23ccc43b01d61fa237cc6f90e2d040e21181e28203040c08047918b72377a3c7c5ab1c9911b623689f28f0b0084083478190a604da3bfc5d11e490b9e1af835d05ce0ffa3bdc94b02ee23ea3b4c3f907de0d72080c101004d1cb60f78df5032d1c7e4988aa302de2832383c0ef13e51bce01681af04e21e12378c35d06be012c11a466d865a19b404246ef881e37ac6ff832d0bd91bae3418423110d1b9639786f48dc7000c1318d128dc337fc52383fe8d9b106c20b8a0c8c17106430545f787a217da236c41b08d919a60398f028caf03bc630461198aa09bc1318bbd09be315a305c41714e917ee21c8e148bef09642c245ef81da078a2c2c10b18b2153e07880ef13f915260f78dd900e20422293cdd7088509662dc843b0dce07bc6ec868f00e20962285c01d032d13c6034810489c704dc32486ba89bf01b412944cd852e103c0008def0589124607785ab03c511f6373808f01d111e632485ec88e3034408d446d81de078a20ac76f08850f7e0bb85a903c1093e2f683c3049e0e4a1e1c68b0d2a17b21dbc0d103d50e162168c7a86fb16746f8405d83ea017202bc5f900ad0de61038ed286ef16a47714357881e230a1a8c12917ed0d2e0a4837c85f3068c28541c98822072205ec12f0179019e01d8d588073019c01c415b80f2056a118c27f04610b5622c8706851310b43d7424b83a61da204cc34b013108ee2068b54844701ec3c74213885a061a0ccc5b103310846202844282af078c0ab811c841316a40b781e0833710c40cd41cf8952163c2b941c98ce61ab20c8c40d085a24b20becdd907d105d60398e9c82e7190c22641398b561af420a877d03c504de3468f08820b10ec3dc40e180820a0403040d58bfa035a067c37907be0dda056c5a50a063b4429740a1805e17d43c24099828a39aa03ec03b0bf6383a03bcbbf04d231b202ec1f91151015e19f8222808f0a843684001808e0004037849b00ae3c4a000c00115ba2dfc02e849f16fa2dec2438f0e80af002c01e8004808f000456e402b83fe2342014c57f07ee1afa004c89b029e220a000c05d00020024242846502f90026000807f012201740eb800908b200ac0148031005e00b478c80770132039c03e82c3020900ae004800100ba011c02b80a10056015c22c84711e3201245ba8b9681430004004804700ba2dec5d4807d8bfe35aa02bc05d00ee033404881cf03ae002c029807b00ea039c7458b7f058604440288b5701262b1c5b582d51615011e000809100ba075c023800b00a62dfc26685f701ce044415082c304422d42023c0470012000402e8b83005700ac5b7805900ad00ae1fe83f71dce00ac17b40578c1e024402e83fd07ee3b9c63482f6808f0024023811100f6381c58481171671011e000800908b23c640228b170122002422c8f190002011c2f9807b00fe017402b86e31c1638a403e8e0f01423bf478280030da20a8473640a180f6116478c80470be6028403f83fd07ee02b417e8a1308fa0a3c1e18b7f092e237a02bc62100f6024c02a80571dfa033a02bc05500ae2c32067c5850afe15e42c18b11015b00ac5d440a19de6053c111409996ae2c6430080ad058608e41a8828c80130024000407d896a03dc03b4009812201740eb8b7d00b6026400480930dc63b5c71487d3014201f407382111d650286048805d05420b0c3688b508013075c004409980b601740eb8111013200a401880e109a62dea04cc11100ba0354088860d158a033404881cf0092011c1088b7b16a2026407282a10da21c743918e5f1c5611e473084a90b4a35a204cc05d00fb13345bf4077899a134c5cb400980520022015c1231c0d0026018802f16f62d4426982c301cd) (ReplayFast.packedGroup 6 0x244161840b05ba1e4c01a81630686323a161c09106060cdc1618191077a0ad40b989931362118c4b143bd88160564161c40b05ba0c0c0b9803502c60d0c58b83bd178a26c4161823d19362d7464643bd82e6137c6468993047a26c21a1caeb11cd0a4671087e481231b0c04841eb843e1c0c35640b185521ce436e81ea812300d44d183bd066e16144de8985081a0b742158173006a044410d84071362274c0488323073e11c47508afd0b3208cc357866306861d3439b82a705220ffc7358099001e005c70983d70c0a239c058814f178d11c61cf8323081a0b744e98407043611c415487310e061cd40a7874b11ce0d0c1eb866309aa30da2c2c61d137911c6206844d0d5a039410f8c3a877b00d44d1833702220c6435483bd0b0a10340f382b502e600d423843bd866e044418c86a9077a0ad42fd89bc8df70a4c37e45fb82e600d4206847188e21c0c4c28993080e086c1498b4f0dfa26c2238c111089a0dec0728c40877b10cc4de840d0ec10cde12e8172848b053c6f942298526101c364419b88520ef4223418d8e661b2419b82a682e725cc0b9818d15ea2cac21c8111060217ec0cd82290df61af42ba829708e2091457dc41319f11e161ce85268df70a5c21c830108e21a1c122422988721aec34382288bf7007c00c86fa88e300d459c8b28848b0c0423c811115f508a6088819b08720c0414b80350bf63ab4702857f048a041c00e83331645066e1808439052e090c0cd8b0b0d220f142388397042e01c43c2830108720a5c121819b078a11c41cb83ed066201c423c8e8904520b12595c173031a2bd401a843903a62cac07486470dce0c0414b8a4716521fac09b82f304521a8c1434b2b882637fa594cb071647104c1ff4afb9a3e13ec3208d2082f308dc0bc4173831a104c0b94acb8296161a47cc39d159505ce08888f902e6153c08584fb18c123e65918af5006a268c4c989bd15f6291c4d884030832110c3b787270e7a10ec47c417382e6063243ec43b03a637fc43e86b0964f39ac592c01d002e04223fbc40b0fed2c8e57a818d162225ca58ec3a106e921f631d887c962f102c2e24b1188160c342178e8e961f0c8c1a14b0b8602090c2188e04960f17a4012833295eb25cc4ed818d1d2e2bd237cc5a70df12bae0a789d28763104c0b942dd8b2e0ec20c6c18d130908460b781b4831b25cc58382dd137a08440c648ad8ede1db61ce8aea8c870444321418d92c600d44d1876d13620e740c68aea8edb106c4278853048610c436189db115a0f143488ebd0726192475083ed153911c61e28392842326f401a89a3109e214c58589b1082e0e74108876f0eea1c9c37b8af513b603a437386470cf61db40b5810501d611c44e68b0d95fa04da585c9bd0d86291c4ed4afd8b322bf2570c28715c20a32584c0e905de1faa583c2dd081a25cc581c42b1b690b7616e8984960310343574afd8c7a2bb633786aa8b0b044418d8584953b166422686af0c7218f454e42dd95da0b744c24af987da0e5253ac6710d550b7653a803515f2268c4c989bd0526106457d82110ede1fac39e80eb05b92bee1ce8a4713612be653a8af793b62bd636189bc95e71b0c55f4a7594ea1034216844915df04441ea831894eb10b470942b5856a29d42108a7e95db258c4c9854f06552bae20b821095cf0bc40634ae3877a02ea1acc41d0b4e0d62570c0411d8d2b76213849085bf180416f43e1865e0ffa16fc041046d0b6e16f83e105b52b2e3b68edd08850f7e20f83de8ca7194c1994a9982ee16a41ba8bb303c12a1e5658a8707522a62565c39f07462a32436c11110d900d65658035022222dc2cc837b15b313ec6194aa58d862a92565c111006a19fc0724a43885628f620887769433101415344798c8e11e2155c405055527f60058160868f39441a3493d86be012c1ae4915859a1ab206fc0210026037a0c6c18d0edd221e4fe8a99127a0e9c52147db882e110a3c3c17102da28623b4cbb306e11bee0838ed8868f0d6c1a382348df319f435b46f181de1be4377418d9baa1bba0c5c18d0316009a377c41f092119fe2cc88b68ccf2f7c1318bdc8cab002c084464381ca0dec61744d58d5e135407242c38586247a1bdcea11309031e063837a8c0b239c04389728bf324540438a248bef1664226863910f913c60758a3c89c713c405944cd8e2a02040da4357886a1e1a1a3c35b0c0a0d7a196c6fb023d0cae14986ea859b0d7430086f08587021c51542b5883a1094552406597f609b45f84045959e2f841348d0c806b19e4022863b0c7e19cc01a8065079e089c1ab8361042e0cb41958ae102c217b401f828b0c3e1a9a022c673006a019420786b30b2e0f3c113840f06ae0d843b4832b059a01140b0422581e2046a032cadd02220194112831d110e26f415a83471bd610e41a942b582222b7411281c9063a221c15d8673137a18ec31f840f06c6085c1f988530dde1b0c27189da844b0ad40328add058626f411283538d86276a112c6731a4a190c31f840f066a10e4266867904490b0e15a829700ca103c16383530d590ad656e89bd00ca04441dd86c30bee276a112c2a1056a0b0c2378cfd1a3617e401d82250e421f6c33386550d46349a173cae304d209bc6aa406595ba2b9c565803505ce0444339806510d90b9e17389fd0cfe290a173c673052e)) (q (ReplayFast.packedGroup 6 0xdfe068895c80cb0e1c1bf826304de01921c3c27104ce01921bfcbf504d2355a1bcc5bb06f21f4444f437b86f635c41388bf886f709a41338bfe86e717742824337976e227c0ff8892863f3754726431d802a142a0eec42303a20772176c5a902ee07920b4c43b02d10b9e2cb8a7485b310bc2058c7a8307074c0c181f285af1ccc15342d38842101c35486fa85870a4c16c425984363282128c2d719fd07766ea87270ec607741698370845f16b40e8832308421aa411482930fde1c4c39f86b703c20dbc16c42278bfa1a9a0bcc1790e3d07a603881928307029c1ff41798f0e1dea080c43b148e0bfc0cb40c7964a0bb2053c38b04a1024620b88f8806b024408880c7006a09643e883bd10a6213c053822712e616e46ef80e90fd607a4373843b03de2b443438101001a152411784788203060430b818302020cdc74380c31c7a174c6f38178845f08bc0e182e6844f029c01a8259077a1f4404885b91bbe03a43f581e907b20b0c14640a784b2044401a83bd01222c2418e80c7014e1b9c07486170b7210ec56887eb081e089c56640a784b2044401a83bd01222c2418e87d107b2214c21d85b903de06046ef80e90fd607a437380c704a2029c15b828b0587024401a8259077a1f4412fc5b90876070c0f740a787b210ec0e98dff0bde0ffc19b82af014e0a2a12cc035018e0244217840b088e0b3c224830d07360f041eb83cd134626c44c98d0312e60c8c20e823d0dce1fac33d80eb0ead00d601a80c707622b920e0c00d0ca905ce006800b020d00d6088817304ba070418e8091087200d435e8575018e096415b82bb0d610966088817304ba070418e8091087200d435d82eb018e0ec412c40358d4600d212cc11109f61b8a01ac091022205cc12e81c1063a10e401a80c705861aec17582ef04b2024437382ff07260e5c197831f04be0ae45678c5b15be2f8212fc25f1a1a33fc1308be1063f01ac0e18192858702440b981c1006a031c3488259950e0ec443641c1818e0444181825903820aec2a7810b18c5070612c81c10782031c181817304ba04442a7810b0c210ad631f866f0d59096604880c70606044452381c107ae09620e0c091018e102c6ed40c7818e0ad418f8973022202441de82c30fd603a43e885b91bbe07a421d81ef06e607041e882e71d7208cc1a18afd09f50dce06382b5063e25cc0888091077a0b0c3e885b91bbe10ec074837306f610440e481690c56387a1bdc973150e1c0c6c14373877a1fac07487d10b72377c0f4843b03de26141b9867306c206ec173437393462a1c10d8d5a8687396c60243378202023a18fc1110122031c15a83bd05861fac07487d10b72377c0f4843b03de1f4408883d9051a159405387aa85872c2418d42b5818e044401a817304ba0c7c16183370c862bf41198cfd02e600d454382b514be11b445886cd0a4d0cde0b980c70586044412e831f01221b9c0748617066e05cc12e80350c862bf41198d0a866f10ec33487e885cb087c38186aa85870b94063811102e6097418f82c30c8600d40488afd06ae0f1c119859b19fa0cdc10d89a2866f297c4f987070bf2106c0ab42e58222031c0b9825d063e3464321803515fa08cc1368cfc8587291c048416983a637fc2fb40c7812210bc06381691d02340a0b4c091085e10340b48448856b05cc10d82c282d30ad40b9825d018e0244217816913e6297456a8e810bf105a6048811102e6097418c82b5006a10340f5842f0586086c59a8dff066e1aec35e82e50c92191c2ba83ff1caa1abc583865b02d10cde048840d085e00d40b9825d03d60b0c10d8b351bfe0cdc6158ea1089a18e431e8780866f0244206842f006a05cc12e81eb166a37fc08880df01ca1134178c63916190ad6048842f081a11241e08091022205cc12e8319081a10bc15a87010d7a3afc175857f1caa1abc1c98dff0bfa196c4298478856b1a4404840c7812210bc206811103a61b9c07485b91c321fac22481ef018e2b9c15a83ff066e09460a482ec818f094406342ed8cbe0cca16dc323057f107c54c42b596120c62128c37f070e0ffc1788104818f0dfc1c383ff018e0412048c9db0d860242115c4210cfa1be474a8372831306241e38afb078617b41288396812326f4048840d0686056411582cf056a0b3c4c9840d02b226c41eb8e8101760fcc1868adb12e6268c11e839f05da0afc1bd811505b61d0c3f986f90793155c4eb437b987a2d7462242ed9b662d746ba422b81220d0c2318e8508e210344c2815913621084354811113260a4c17689a30796391c05d83f3063204441e486730d5e0d742b28599045613fc1bd80e50c8a18ac62442ed85260c8c2038681022a0bb2238c1d112c50f264c28111089a07241bd80e513462bfc1e4446383220d0e0488471059e118c2068d031326074c2168449061a25cc26a89b1047a0f3416e89a302c60d0c2c282b107fe1a94357857515a207bc12981490ca632b22c2ccab16ba331226ac4d5012111c60488463081a340c4c2842d089211c4183897309aa26c41e682dd134607ac0b1834304361cc408a8c4f05de329a26ac3c108c511c6048840d1a0610b42248aef08c71034223842d1a050f26203832305d90ef64de81fb12c50d661498358866f0f244d440918122276a058c21b0161024604882c3806a268a048c6c3137a) (ReplayFast.packedGroup 6 0xbc600982f08313004c0c4418b8026062a23cc0131539112e00984788787004c464435580261b8209bc013026d035600980d4849f004c127426b80260f0a06cc01301b1034e0098b5a815f004c2254095802617b2013c013004d00be30780590bea09ac01783550b8e193404a83a1015e034a326c5f51bd90d5630785f504d60d52092c2730249192e6f289b48bf7010c23440b586020c1405a45f780b21a022f2c0211309177e0958efa8acf0a1439b41bb807e01ac0dd80b288af115c6668be10342324222bce591792067c5ea444d8bf625a206bc0130c02035a0afc00f1d99046622689cc804b25440ff897c804325440fc88d4802700842b18013004a057c42940258026009408c8456804b00942df8566804b16540128b4310190bf614b830505f9175e2d886b88acf00946a3434b8a5634720e2c1c51d450bce2dc8e34823b021c08e40138026008642986c100422162117c427041105661a583fe81bf0fb40ac401b881a3a3a009c595023217dc00985630ac21e1c17983e880271d8435280250bee103408c823b1c72177c00d80130176111c21584291c36037c03085630ac21e1c2b38065062222dc11740df8bca175c186831301be19122fbc761081a16fc40683f71b3917a606e84d684c3098411045678036004c2b086d500ca0bcc439445d8a4e040a22dcd89090e364207fc0ff0ef5116611c828a88af1df441440258c96115c2ca802488af192c22b88530b62116222bc0210c95037e22d845701be041e2cc84d6804b214c010c021020e10ec2dc8025003611722a3c0ff0fd5077e1e28ec0804300840afc6c7107900860ef842f00420c2c2ae81df00420c2c05d842f020e009400d82ff03261d8c2fb815f1036167c414883710661b8c4244021885e28f40ef8107085e0bfc012801b03261d8c2f285df0c9a1afc2bf85e9066610342f2802108920ffc188829e83bf1b1c41485a3020e151c012801b03be202421782ff0326204c3b1880707be37543df85bd0b1635f440741df8d8e20a4077883d003620a40838547004a10bc17f81930ec61dac2b3882102de077a2b3c5a30ace0f7a3b5c82310f205b40ef4763885e1a441e0839507da1d8a0efc5a303be159e38b8dd50db61efc2de856709d51d8e2f285df0d223af41e0876b1cfe0e5a2a3c547103e080c401454783fa07e43fd4459901a0fdc1f885470d79041e08387d10b7611643b184fd885e3a0222cc1070fa2155c426855f08b2167c2de87bf1baa17942ef882907be13f43268ebd10d113f62af84590b3e16f43df8dd50f3a20a41ef8565106e1a441e38841109211cc281852f02d63b04313882c88b3162c42442f388ae1ee2083c10708b2008400d87eb021210ec2dc81c50aca16ec27e81ef03860bca3dcc867090e195e2458c1285e7195c0748b0905e60dec14688728caf11cc43344598aae2132083c5650b7613f42ab801b0042041c22c881310c607f432b44598aca16ec27e882908b207f43ff44598aca210422c87b890cf116422b820f1b6d117608081ee82bf0094009845708ba0f3435286a302be219a435c43b05fd21a6341887690cf14842ba86f890b715d445b46e3829e1b8a388c7110b7908be433886b10d2216c437822f10e91f462f285df0fd61f4407448f9819a331a3f4c4090fd1061e21d81868a931524245848d1b3d21b6695848b17c11fbe2168e468fd310b43bb47d181fe19323bec83d03ee206a08cc59508b611743be411782322eec08b8c268233046408a8bc08f4f03bc632477d83a61df23c3c01b002602cc15280b68eb710b473d44d986d21d6a1e5c3cb09b11e0617981088efb16cc2c3477b886e3762107c48d15a50836106820f0d911de621b81ee8abb102422443818702157213ac5d104e917ee0a7896e8a2f17ec28b41418282398a231c46312e51d8e3bc88288ec3165458047578f4e16f2016c05b005a06bc04a474d840616f23a1c1110ac212d427d4737826202e2398cd0300ba22a238fc7d106f222a2025c04b1c7d1c4e2468e68857b0af437d43bd866e0ef445447078056239c2a0c96303ee26f20b3c54102cd09de036804104ee02d2380c1ed07d11bf62e0853c8df717cc2438eb28ccf199c137826919f5077620d84030646110c0ee876e865703d419543b5882216541da46f9885e1af2375c5b3085a07ba371c16d1c9a0e8426646dd822213e235dc06901651a060178f168c2b185473e466986ce2b1232fc2c10c99196e00b89fc87731034356415d86520ee40ae46558d8a22aa178c2e705e21b9a329c6c7113d190e21c86ba8c6f18e431b463f81ea1df2308c0f50dd5181621381e48bf712342458d868bf3095412985d11ce5028613780a0820707dc08142b588260ad2176c41f05d9015e01b8056870b102c1c2453f880e372a03cc0790a7d17de41481f9103516164a781f911a5039e00a800b01cd153e2d085a30b3a286a081c41b041103b607681028a9330242438c0a8a2f30042438c0286bb0fcc1f5835c8a17051c0b044d988123a0a02ec5bb00b90ae66fb82b909b113562c6858b155911b62c6858b13910176681805d0b76340c449405d80ba220a1a1c3431a3d0b2628b82c888c725ac0ff894e889b26dc0ff895c805700ac226895900570814015444d83f223721c5c5ff08cd044e6308c3302262f9a1c3c71103c1))))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc0708d08809f349c12e8b49009e01443ea8d0904de2fba029c4a31a95013e69884c70c0900e601c8bef009e2d2412e8d2704e234c41348d1704de342400380518c020aec0308233001a002c1a683450e560b842ed829f0702094a027c04f1a96014461a802d1a7600e45f780310f9e382c07b84b51a4e04bc27c4051805a34ec01c8bef00621f3c70580f7096a1f4c76b80511a86096c6a58c670dae188468b80590dba024a028c02d1a7600e45f7803100b61bec3e787d31c163b5c07b8093096a0444029404f805a34ec2f98eb30c52350c30788168073349c01c8d17009e350c0288d0904f618340368f35193a019c02f8d3080cf00e468b827b0e6d01460288276809f205c01cc007007234240708d26807300e46a18d4b007706346a84039805a34ec13182bd1a4e014430a85231a4e098c0168d3b00720a14698803b009e1ca470580f7096a014e27c8d4a809f1ba4483836719ae011e0e182fc8073349c0168d3b0076098c03f8b471696352c09888b900a61854033872900720b4418c804f008d019e2d2803b0be6382c71480f700fa1b44254858f0a0605fc196857280a700ec13187830f1238a42e586d1128200e2027c7231c560904033402d876600b4026851b0c5e00be57e8f28805b349c0278d31076600b412e827104da099c5f78d091a2e010c77282f70c0e37dc11a823700da0adc05a815d09bd00b60178d430766014c66b807b009e34c46938c9d005a354c37982f917de345c3ea8d50805b0ecc0178d43009e34c464e8ee50a322fbc6fb848b005a1994684405380a601ee2fa85f11a121a046a94053809e34c464e802f1a86349c3798bef0086014a017c04f1a62349c64e8b49092600bc68481251bee345c28c8d5305f2059c66b402f8926013c6988d27193a00dc136802f17de010c7728d5300a6335c17c81a31a2e0484310827b0cd1014e3d580518262352a017c04f1a62014c68b8051005d014e2498eea809f349c027860d00f6350a027cd271692014c68b8279017e34240278607046208d415782551aa102fe69380531a2e09e40848bef04de02fa084c0430942072c3e540bf817e1a946a940bf9a4e014c68b8279193a015c38e8f21017e04243cf8bee8213121413c848b1a86120c79582231dde335a029cc9d041609fc68482631036014c5f78059028200340058049186a1a946a980570e3a1c8c3288ed7047e17dc12d82d102220424633414184fe342440d81411aa6180c28c8f29076712746a5414184c602fe2fa8c9d1c5e015a029cc9d006e349c02184a11dca0a141d981cb0b9a02dc2ef88711aa6319c66b8053186a015c05f81409037349c0288bef050a1e7a028c48b1a86352c028800b1e0a3542028c051000d1e7e242873783961cdc6a5427f9a4e013c13f8061000d01ee3078d171aa201ec13c879e80bf09b402f48179dd6345a340c5191bed18161388bee898f34c41368d0901c2001a262c68b06620e5224cc00b1c4d0f862358f29098e12f42888586832f003c005819685ef01043e5424d91a6253c0fb896a81af10c414b82f7049a104c06b80d903aa0f8206bc41308620a5c0008e4301ad06f62dc8680809706f402543998b5a1812054c4c50151063624c83988313101c0c6401980320622396cad10e59093e218824e86b3101c1ac42b985760ae2048c4030121204e209887c8d3316d434b86bc8bcf16d42ecc40d085e085e34c8e34842b10bc17f40118022204c41c85e70bb2085410b840d1c3210bc38983ff0d422832008c0110d822152409c6c700230044427478588361e141ef42db8cf60b6a407c50504312036288853a80230ed400848098d461a7c1b0436f8b4639321b5c6a30dcd0da6404836906d6337a1b4c36f06d235c2404cd8506d233823fac0f50fe91ff62d181fd01d917ae0d68bc28bc307bc21b81088903158427c42bf883607ec248411b81de046a011c67d057d007e33e87fe8023158c40b85630ab615442b088090ffa20fc2ec80111e5217ac011850502ca165400f814f105d007e00c85e10902203c58d8cbb0bce007c406480f8bce007c2438b19196e20362df8ca48f0316a40b787808ffb158441f85630046156c2b08011003202cc40485e10aa212042ec8f2902ca205c417814f101a02243fe480d979a121c5e548098ab62112403c1d10b5612a46af480387d60e423ffc32316390b6e1ce82da8ff703444c346eb8dd62f5c67281af190d1bae3758bcf035232ca375c1a3034230320bdc42d0b662b44375828903a6103411d8797088e05ec0ac47d18b660e1a3dcc4370f5d18de2d2847309d90a7614e86368f4b1a34324864281b7140c06d4699815e1af234bc6990d2e025217ec7d9001e1eaa06bc29705fa0c1417b8dfd01ae0b123c3c5b10df11ae62da86b8802716cc3d7801303dd1e060fb841b099b13340f0477d8b62165435e80af0d7d18fe31f86828ef71e9438a476b8b62193a1b4c36d06d235ca1b5cce106d63372389c6af0aea15e435e8dff026d095e2f9805904d2095c389407380e61e023b1c4110ce62452370c41315f60ad4358863b012902be30b86b10c5602ba0ccc69103311b5603a8e268d0310ec6fa464d83fa0baa2f6c5030b3a14ba1c3c59309e6170a175c5a3070e16f212ac61b05d60e0412a45c78c061aca054c62d018a12ca009c0130151) (q (ReplayFast.packedGroup 6 0xdc2241c3dd0b760ef40fe86c1042a25921eec3dd06f2061c241820709231b044df448387ba0de40c384518caa227a1eec213042a0f74225c6c111550f7610183c38d8223a2199c48f0b760ec427d83c3148e0cca1e1c0ed114e0b3c241810b18c10cce076842f081a074c25085b90dce03a472484ef05e218cc1994165802e002c0b240838106094a076c4c901da229c2b189bb040223920e2c63900f503b64dd8491038a26ec45380ed09920ec41da81990786260c22889a1135e375445641c59376124407684c90dce03a430b8595102616cc0e98afd0ac2034c2638687012638f42578edb038a141478884dc81db26ec24884c9114e26ec0768595092e11540cc83b50a6a0f740cc84df0a32112c2214535882e26ba225c7750dee112c2b089c281db12440cc83b50b2a03b41eec56311c903b61ee84df0a32110c3b787751baa1bdc07689611322204c22a8224882b375420183ab082914661d283ab150913c620982dc852303bc2d5829115b913be15a809289cf024c32144c9914e132401a44df88062682264c6c71375131e07486e715fa113a250c2b501d2113c3734497856a03dc57d80950d1a190a249c0d10de1124636189d8889f1a1c04a4419829e06d20a5c65d029614121eec41907b909461cf825087970c0c1e540c1889e0302247c6c113b1120e07780f113f511e615782b707fd11564e580d11305114e318872c88a312444b043c388360f0a0e2c1c51e51030606085ce889f030436940ed8b5603b47268a728897022408f43dd882e29ca199c5ef03062c9419943c3882e282a1d9c42f0eed0d9e0b682ea818710cc10b80c30f5d0d362178796868b10ac3cb43318b560be2196c41301b10bf62d082f9895218fa0e2c00f0a0905ee2d9842d081a07140bd42f78cee0f0c178c6171c7a072213bc4130762119c1c586030d5909561858792848303541cb412186621982084c6930d12017a07dc2751c79037e2118e3a813f042409086b90872027a060c0c110a20bc406f884b01f6085442b40fb81821b0442840df84aa03ec41d80df0322209a06fc0fb10760bdc06088510b3a09540e882f910ae1aa413b824107ae05ac0bb867b106a10a406f839485f303ec41d842f1d02095217bc2f701f620ea17bc0c110a2162c6be884681f70304363885081f303ec07c802684ab095440c429f81f60f7212ac29f04aa211c6be82f18d8e20ea15ec597026d0a7e060885084ab030442886c104aa209c42b86e70cf6115422884530b4a14b43d686db0f3213ba067c23d019d0956060845508a607442d4816f04aa1ec436c871b053e07841f187250b16214214fc0c103f22142060c55110960a7c42b80c1057a1e1a168c29305290a7e14f85a708a2114c168825b84b61eb2168c29f0b4e030422a84510a5a19f420685c510690af633d82bc8183030441d42bd88aa114422985a509ca3b2c296424188aa1144120429f8aa2212a13bc6a90b4e1154228827681830304361829f1086164c2798f3110ad078e688852e8183158c06087f90d8620540cc880503c6200422a845108a610ec4358349102219ec2d2817109ca3b2c29a41e388a2114c2d5805b04b61c5a060c6c30ac2158c06082f70b620d5c2a882bd032a078c0fd82011039078e20b82f903c620744308089074a05c45e98ccb1df6333215ec85d03f60bc2060c5610ac616cc15e82d103320302168c82510f621fc0c784331102169416842bd8ac60d9c42b80c18b661584227845108761fac77c80e90dce2b4406082bd0b26170c2a1872d063a12f41a88d8685f30bc442f42f785ee07ec43242d188aa114422982d10f161d3c3ce84e709e214ba17bc86505e3106c0f1c0ef03c509061208d6c85c33be4396831d02190b4622784510112123a14fc6c310ae0a7c2b18818853f0a7c0fb85b10b2a22dc1ab8551106220d4028884a853f209c25a8561053e1b0c42b429f9d5603a43738617053e13e215ec0e90dce185c143829f8582197c71e80e90c62178c21d8ef90dce16cc0e985951db61aac6fa85430a261412143c56109f23aaa13fc49908d109e621c80d8812305c4048427784821ea4297426b8b66098e2ca85c283c7114422985ab1c46078a06bc30501ad096e36d84e484ab1154228816f0a5d094e04383ad0371093e20886731185090622984550e0908fe31c805e846f34a42438d2a846b165435286a30d5e0fac1a442318b2a1aca10bc5b3017e07ba105c1cb15da119a0e5c4c907150506217840d0b3205020c5c3cd1afa058a0bfcc9102bb266c46f814f138100ee2fe862d00bd0046008803a81af004406b41418022085a09bc0110bb1049600885e68243004434c410980221a5a057c011015d03de00886e08027004400940d980221df2069c01105e102fe008818a816b004423c40958022112a049c011026d01f6008824e80f70044135406d80220362033c01101a5017e0088094804f0044013405b83ee3932029c3d10ec501462018784809f14ec2c3403b881a11e201cc5990d6500c61468041050d00b60168d3b006212345f78d4b090e00ec6a140319a9600b469d804f0be6014c6a1860d1c1201445f780531a86016c027802d1a7600c402f809300721d0c07b405f80a6350c306802d1a76013c3f34053892e00e2028c0530071013e0038d511a4e013c68b826904c6) (ReplayFast.packedGroup 6 0x163419485bc881f10341ab88c31d7a15d433780971ca902fe2178e19073602fc4b082990b1a16742de87c3010213c458b895702e206d41f2c955029e257a05fce19073610bc2c685a307ca05bc2de82eb0f86107c04080bf162e0a642788997029e26b21f2c2d904ed04e6092854f0b1a1b0409c85bd137e259420685c50aa90dc620485c485af05c4108418b83a216742c684a90b7a0bac3df83e30e9e062a108c2930646101c10d821105ae1d4a179c3ad19450b3616681c882b316e421d8ad11df21fac0e9840d05e63864573815886df26840a789d086531efc6ea896106de26ba108c41d04210a66207867303920ad431d871280f70ca421981d316460a6420785ef00f508b6201821b14320f941a04211874e0dc2041c2030b1a26940418d7d13a902fe0fc821080f70eec339822d127a01ec05f875c8317062c272452583f225820c5c5250e110496363812500121534762818a8a9b002427fc21509fd0ede2a689c881ff086c15340b18406228a004c0b1001203fc43582138d8e3a7a07fc009042a0f0a004c5bb01fe084c004812509f63b141db85bb01ca1c7c61980d10be103fe09280b10b6e03fc00485bb09f60854072844b040615cc360898688330e8420c457381a230ca264c21b112911463e0872f1add084e05885b701fe0492058c1251d8a0f0c09285b5016207e41018ec5099102c60928ec5042615cc10985b5001204942158d7d081a28f45818451099203443608a05016227a2228c58d0b4222ba109c1251d8a16d400485bb08a2084c1db80d109ab039456c43b78d821b1c530421388a2168c2da80090b1a04942158d7d081a2c0c30e8a3d09aa1b041098a33149a0ab451f421381a2084c1db44d58d82299452c8083144d11462da84d508a117c61de86c5113d13562d185b5001217c4092840d160610ac30e8d7d0b1a28f426a45f18d8222f22f3c243051516864fa89eb13ba27bc2d080828b9f2274068897a8b6b16d42e745738d8e15ca2e7c1250d8e3b1424845b5824a08541a7842b0616157410a85a303f235f40f386c11366269437189d4855b07e415645558f7e375472689b283131d2439981890a7d04e60fc8964824b04e410a8124898f23840fc895c87bb10742cf84a905a10b0e20e82c2824b1b0409289ce858708f41614125824a0cca0c7c293084612a46e94125824a04e41e18203089607e41a7875b01d610b42db81ef02d6063c20686c1136610742cf87e50f361d5415287e9088e0e6c263434f8d822592092c139042a0494199c6c113290ab62d186e2824b04e41568589024a0ab409c8d7d0d820f72156c139042a1b044e786c106660d3c1568009130d0d3e360833311550ab62cf82ac86670d3c19984ff8d82273a199c139042a1b0409c833106661fa44b243339afa1034474896502c610b419984ff192d131e4d284c712e915364ce86e31355135644d889d114a225420383230742086c2f840cf874e033a236cd7d08d91126068895088430c4c57143b3876612ca166c3f305990ef63fd88aa876718d41ff434f842a04e2199c44902521d6a17ec1fd0bed085e2198216803f108400f427780120cca090c68b024109b620483b283bb0e740ee4019856a006200fc171003d095e136834e82731b1c09c827704ae29dc48d89f90b1a0ef42848a6f083e0d9a09cc6c70272062c12b855502720bf41988ab082731554211825704ee153428482ff07d60b7426a813906ce2a5a09cc68f0b6a04e22b9c6c1141d155613b89588a9b23d449b854d05fa24fa2a6c5b511ea1a3c09c450f85320a6c25944ff8b9e053c4d242778d8e09da156c5bd055a08960688224877b1b0453d427790d6124212bc277040a095c36288e884ef124412bc86b0055084e2c686f50dee1cbc3e284bb0ad616f20c5c6c11561022e6e284871b79011624682568013179c16782770bce00241098045077a0ec40454009801235f42f340098bce0854022840b077a16ec1d884fb011615cc21687e90012111c0c58c9682131c3404086130f86143c2de408b82121b040454277842a179a084c6c11181022e45a8331119901162f382cf0b76179c2ab8e97008a284c2aa83b1011613fc05c854d04ee0ad410a820f021202e40b185f302ba32cc1388bce808b022c15a804502130724339863b02121a9a022c5550762179c2dd8557011613fc74b80b90a9a08541de80450be7058c05c860d179e11342f9408b8aae15542dd85e71d2e02e41d8821508160ef41e686a503161ab427f86070b7613fc05c860f180a021c04588de8c1f02e4602860d8d8217cc0448a488c0f0aec6a48c9717ce000c19f826f12d118160d48bc48bef168c38887fc8beb24844778291123917ce360890a8107053c04185bc8be3053c2de83410dbe1f222f3c5e707620ef436388c50d82232c4358ec511660cc445f4139895203d409c45e7876216ec27d86c709220ef44358ec50bc7042c63085df81de03c44fc435f8ce60d7c49e8e508bb33b3c72845cf90d627522e5c58b137115ce36088ce8a6b14d42a1c487091a2f9229acd3309162f8a28cc86d008608da26fc009114913762cf87e486c718c406484b286b70d8c350835a841f083c32b8db687bb162c1ee448381661eac03481ec87bb163455c43bd8b760f741de8483042a112a264c6c11169131e1918371847a))) (q (ReplayFast.packedGroup 6 0x19451589e708c60be20e7c0f50fc9061e03b8985030e276c2a38ec512c6275c11689a3039e033411384a90b1e140c25d88070f2a0f9c39d82aa845b3b1421c88b7039219b42ba82751d5a1af404a86010bfe159440484f7138a11ec0e3820e839f02844d8854712c63b144eb84710d9a073c113c55f13a5073e1ce81770b5612a4281822712e60c241ec80ab16f203ac14881ce844f163c1ce8323080a086c11687350e721d2c3b28b0f044e0d02116c21b0b1e101415383e70e4a1c3c3a58751045a14fc113c50d097102ae05583090265061e4ed84a9044e16e40c387eb1bbe03ac30589d7130a264c2d282d0844f26144c9829712c5048624b85751d5a1af432384ee81430d5c3488ebd078e15ec2ba86490c8e048402f866f044e1aaa03bc0a111ce09e40c7855100ed0aa607880ef11dd0a4638d81e4840b23440bb88da80ef23846be823b02f61d8451b840d11d219cc2e28291059e238c154810b0c9e0b5c3cb80bb07ea0e6c1ea88d311ca081406682c505be17e408b815100ed0b5e11d830d0576234c2df856101720bc2148c761047617f432280e5053618ac15485bf18910816281858f0d52201c148418f91ce154413c88e7031e0c44205820501750a4647788f311e20a44475418f85ae09e447380a102f60a942b083e9031e189c482418f881a14a42e2818f122623b448687f51221063e46b88d10b5a063a16bc27911ce028416b82d90ac20e1415283e90c4e242a16bc27911ce05ec13c88e705ae28dc4a342d7946e23f44a689170b5214a40c7892085531654170427991ba0aa447380a104f20b5c473843b06590b6e2d28ec284f309e416542bd8d86224213cc8dd05ae104c2ca80671d5609e435784f50d623c9c1f488db0882154407b8afb1dda1a7c0ca82bd0bae0da477381310a910aa647382db055216542d982e18902170a154c8dd05820aa416b42db91c2239c05088dd0d86234446e8595088223a47558551033215842ad823511ca236c0ca83e911c6082c0bb846119c50aa62d882a907d61a6c35e86170d3e38f449342a98b2a1ac435782750d3e38f42eb42978b56063a148c32304550a1e14383a311fd0a1e48083a91245008e1918022823f03a437381d305ed028647380a1050e0ed46be840d0b8a15440bd8291023e0b3c51b810b0bea03c43278c64852306540b184df111e31f2143c11f059e28dc188864f1a4508162ca8eec823f047c46a88d705261844102411f91c228dc4748529023e081646881f38aa205ea08fc2911105028614b88dd11aa028416b81990b2a235c149861111a221ac0f980e881432374050811f0d860a1c4a3411f876a24a416088f70d86251c0cc8ec508720d2449782db1289028610288d5076a0b5c0cc8ec501da028446c876d11b5028614d876f0ee21dd43a787330dee0aa444184a90b4a047c05084e4840b1b0c16083b5040a23b4487891703323b1448880511225081616088d1080a1b0c1da841b040a110c16b819911b20e7446d42d78d8623a2102c76f1baa23a40cc8204852f0a5c47042b191ea1b0c47e429785620a5c2b0841305ba165435886af0bfa119c16b82f508c2193c69c42978562158414b841305ba165435886af0bfa119c776832905760c0405c8ebb05c10a5e14b859508260b7435886af0bfa0c14237856106530b5c17a84611a350bd649c86c312910bc6001826f18410b8648586c312050b5e4a189348563104c2ca881304f20ac215ec0d50c3e175a158c8d70662234214dc88301a22352102c8db07be3b1447241f38b7210ec17040b1828a01ec09282050162131c04181f2840b01ec09b81398d8e26da09bc14500f6049410285b90dce04dc15e867b0b12272c2ce8a470eae04e2102c40d028a10bc03d8125139625742ce8a3d1afa17141db401b8626006a09cc9ab027227220f9c205136d062e0b8816f1411030623a84770181051636089cf00f71b1c03d413982e237c208ec3ab0806110a03dc07b017e049408e86c102720de44be89bf148e1fac2a389a701d60f744c541398d8216344df86e70cf626ec523859d134e16f40b887bf0f821f0c3ce872f010237c429889b90ade140433c85970ce212e44cc845f074237a4290411d80f602fc0e984130d8226fc053c4a1087603a43738ef905e2023c05385ee80f7049403d80bf02b2020c06dc0e90dce185c2dc840d085a074c523829909de128471e829b0bde0ee4593818281070e140ac407b881a02fc216812500f6080c223848f079a0f041ea844b070a0bd43608987134a26cc4ba82d7132901ee092858d00f61b04041848f077a22ac2ce84510e99020e360840d0b1a0a9417a85c5091e16742de87bf0e7a26544d98987058625d203dc125017e10b40e9858d070a09dc2ce86c10b7a1f1437b8d7d0fee020c03d83cd116e19cc0e4855d0aea0ac415d8b2306c205140b0819703e603ac455811d12e9020e455808312e902fe09c8125017e00ac4ac858d137605bc175841f134e1a440c5802c817f04942dd80bf03f21cc4292834d0a520c4418989530bca1614207826d12ae0b5c4aa40bf8b1a049405f80db12c216746be840f0b7a257c4ab87bf0f86140c0b8879d010214c420c867b12aa216c37c40db824a02fc2c681d10b460ca40b785bd05d61efc1f1841f1afa103c06d89ac8653049405f840f0b46) (q (ReplayFast.packedGroup 6 0x68c302402b81f60114015826d03ca0f0a030c3cd01a9011600480fb04b2079433f8d7d039219cc1e68409147a02ec1f9842906ba24f41af8061067a0384102827317a633240228cce84f317542e8869c82a30aa40a842598cfe082605886c711b902fe4b081f911c9002607d82090012096405f86c11d4e276205fc4b5087a02fc47242598412002412c867f0d8213f455e4259801219fc0f28944848b0cac4c14009848a12d42ab8008848b091410440d581760c4406a42458cfe13fa116c58b06cd082636389bb0cfe155c092407b841201ec3638a6707ae1b0470c8a6c842705dc175420984120cca06ac2a501a9082613686c71315079e2c5898e80f701ec0f3891901f627dc6be8a690d8229b410a8a6b031f140c0b7858b03f2168c0e885bd05d61efc3e083e31baa1e74382818f06ed079e03d86c714cd01ee03d81e5079a1b0470c892083cb19fc058407b8d8e19fc03d41418a5600b203dc91b00f629da047c5b903a6023a07dc14101f61b1c0c88998828303ec46c81e50b7202c40a080fb0d8e26620f2c0fb02d100c614680310f5506d60e086ba82d31b044d240fb81f605a20c7c4e10bd905a60b486c70fde12420b4c7e9116e16640c7408f8b32023a07dc411087619cc14c86ad01d205a407d418f8162084a082cb250209048620d8120830f108c3e64179864608f41ef81770ed104860fb845c823f306c2438c14815f04a43f540a5801a002c052406d801a3bda029c1431ced006602983b10032014c1c2805300da006408f8af68033014c00c8311077e01b200cc01915ee01940294019803206743838120805315e42bf80af005101b6029806d06220d14029806d062200641c281e7069a276c4c989b1139a258c0b685ad01ea1f947108398824327344c9833112c501b64de805300da01941a9406d937a01b44d140938a1e161a036c01900a6024c2a0806d06a5024e00c83ab02f2067402984f102420f6c187809282f326f4361817913b6291c4b141798032014c2098179156e29e45468aaf05ba1424461842315662ad42d586630b1e05bc07a82450ef607920bcc01903ee061c2848178830f29fc1988abe8243067409089a282f307dc0c3401980a60ec4029818f14e200620a6c3ed100504860b18aeb1921024e0b18aeb191d016e2128de080a7016c04982550126016c09080530126016c1eb805b1c320484049840d03221714327814d14ae293c5128a5d13e60e7c11e80f518ea39146bb414d88e206d2049c09300b6048406ac3cd081a28f433982cc814f029c0d881a717b5029e60781a519cd024e02d8529130a016c049842d014e1664206814c8127024c02d840d08e2268c0bc834d13b635f4152816303d60354116417980b6029c4d184710126166420683131b8635f40b18179042a276c327822d041225ca116c909123e0b4c4984179832a05e4116897315d6086c63f422d91f6247c4a58931044f107c120418983121cfa053c05b0a52261409080a700b6193c473861d1afa058c4d18aeb163e06d2104caeb0436329a0dac99312e6268c4ed82d313610486152805a814f016c09089631326029c4e6414d9dda111a090c21502b1014e51e83f300a503564b98aeb04b1024e30e805b80b626f2048c6850fe5023e37380e90d0e023c2af8ac880b726141a980910b32016c21d85b901aa024c0ce886b044d024604889cc81ab0d4c523805b8126024421e8541029a06d436680d515e61664090876f1baa08b42d5805a81ab22c404286cd087a150450b80d5154106d60a6809301220d4c1278085087a150450b8a8f083604743b78dd50412142455d414d812610f42a081b512c5024e1a9814d148e21ac77c85b903a610f400c859904f206042af8afd0dce03a43438ac9012509e621d85b90b32089e39684af15fa024c373414d92c60d4c0a68227087a07642ab8706829b10f400c822713ae05344d88279010a264a13cc41b048303d41768dcd1d61053604289d70b5210f40ec87070836264c21a85990d220f1c07a8eb10e8a1c640a681e4844f10f400c8085036b0cac4c9414d82d62be40a6408588722bf40da80b507da021404a829d00bd02163358084836b176c32484e6829b10d434888c3098a3af412086b08243047436188b7152903561d284430ede37543c74091930a0d4c21e84b5003209e406a886b08761b9c0748091087e151c3f589d7132603ac1498120812319ec202809103921044339862b0e26180433d89d7136205c420b83a508861dbc3b9872701020dd40da8321029a0d6a048c9a313ae02444d840d592c610f425a801904f2089c76280d4844f10f425a8019033a15043668405032a05e46658291052e0c2411388870a4d0a5e21e8541062e0f3c66683a513610a46366840503ee089c6ea876f088604743db42278412089a13cc43d148e093c284854112c6061e20d89a3030e275a116c6c31439016e02d8aa4815f02bc35e42278f1e2a8a0c3c415041100664e689bd0d8600644de40ab91f202aa090c5a509520a5206ac993014f0a5c4c24019830e276c00c80658872048200cc077003201b44c9807700ca258a036c41303a6029a032c9b10b5603d43f287a10e360bb41e44019882610d41e38a470d22230c75e83571d7e19ac2cd86b10c76035400c8393072e0cbc2b281c300da13dc09e830f0576) (ReplayFast.packedGroup 6 0xcd4150821b03d6322a063ce850d8200846be80a10b160644041899505fa2592050c0210d822752047c0210d822992041c0210012112a014c6ef057e2a6a00dc39d0035008600485bb005200840418065010a0cdc1bc84fb01ca2c2404c825f0685020e0108083040e00a4004833706f221ac148808f05a203b2041c6c7010500863638021001202142dd84fb01422c2468f40a18052008400480851d8a03b410480a10abe009204cc0090ca500863638029066a020c0048095148e10ec07486e70b72074c23e82910c66023c01084131646031c0c1408f81d211f43188a4710d610ec2dc8599011e1cb2010c0211315023e074847d0c621b9c3468e3d052221ac2dc81d30b32023c35582e30209025600485bb0216177c15484fb07620c6c62c408380520176004889e8053002410a802901b60562014c42f0012017404180090b7600a42058b1104ee0f4c18183b1026e042c27d8b17012a0f5c0a88c60812b02544a98957129e0e7c0788c72812b11b417e8094805300242dd840d07a600a470c83d50632021409b80e509f630cc14d88e0805316ec004840d085e00a40418215066a0f5c05f87a501420214581846d01ca13ec0f580030132096422a8299083e05dc326409998860ce419d8c29189619bc335809906a902566be81e70129020e08c8b110816002410a842f00ba0f4c1818893162e020a02ece8100b9046e03581928233002419a85bb017e10340428b0309f607ac00184c9112d02fe004840d07a60c641ea8e18815707f42c680d1198e1b9408d409581562622041c8a7113222740bc88948043172c2cf85bd0f8a1bdc4be8225136d006e20187da801300841528021012a02ec01081190106006c185800902d10256010840d012a02fc0c28124823300842068095017e04942cc86af066a0ec457e82331afa020c35283350d820462069c6c112e902fe2ab80958036123c041c021003608540698095010602141d88991017e0606122896081a7008410a801b012a02c4472409589fa00863638491012a008400d8ec500120bfc1f582dd151621ac5008509150207942ab8924812b1244010850910d60bfc1f582dd012a23744ac89a7055a26e204ac55700431b1c4dd801b803614a4010802b8d8e1242010c0210a52006a010c01b0056157c00d802b0d8e008400d854701420254012c5cb0b3a00944ac4095810a10e42dd81ff116e0724339866d07a215d475686bd012a17fc30083610aca0b540e383e909ee083a055c41f042500ae0428208804b0b7c2de402180361b1c010852911ba0214058402180360954363801b0042157c4dc40218a8e256405089a702ee107c04289b70b1a167401080250bda11cc2b289b4804b25643d487b10e5e1c6c75a80aa804302844d3832300ca021419a84390b7625ac170839f004219ec32186bd0c8e15d401280950c8a19ac35540258cde1aac381856519b500863ac837c80370084069802b02d2009420685c5003504660b188e913aa25d414b814f05e5006e069802500421b046be88e9132a26cc4ea80b102e20ab41d88965130e10b4108801b12e90086010861d0049008601080fb004a034c0158d7d11b225540c7899e804300940698119004226246be8953131e0ab446b4021804a10bc00d8ac701a600ac6be8163023238641a683110042148c0ca8957135a236c0b7814f03f231f2010c025081a034c01581eb1afa058c0108181016206162cc8eec8303234c0bc88d08043148c0ca85bb058a008411e821b193e33640cf82048233009406985230105034e0128e9101a61b04012811900c2269208cc0250f260c441eb80d30d820acc19a8191081a07ac4ca86c112ca0cd44c38297136625d42038293064608f412840d389fa009601281190d8e1b0401588dd131626fc4cc80b1076225f41958959148e1b9c06989a70cf626e40b8841d08322b0c3ff4119804a148c2dd87070d8e1b0446e89bf0162291c2dc80e9087611f42cc8452804b1b1c248898b004a06044ac8331065604e41d8897c804b1b1c2dd81190d8206144df83570d223af41e380250aea157c1d882b501ee1594233861b0c320fa427b82eb072d00964c58025078e167421a8691049e07fc149895903a2108c07a80df052a1cfc3a2857104521c64190880b030d061636081190a461e440c2829f0c9e15945558e2708e637140948d94823316742dd82f103b2262c4d3817704820ec408c81cf1c42061a120c9a71316108c0ec824100490bc64ac86c1137e06062918ef90abe060404782d19df205ac3f580eb0dce19ec2b282d082f30e7c211817885d7070c10742e7829e26e2170c97d1332086c4b542df8f7e37541ef89a685b301d409942d7828a3a92168c59d05a21eb436d84dd09da11cc55342d18b3a14cc1be847315510b362b784e4852f0a5c4c3422b864608aa162c58512e505660c88158855716ac31f41e583f2079209bc19d026d00a61f8802880570cd40154009866a00220a2c19d028902c60ce80b0855304442f141098b160422105c49d04150a7624e83e08533173c4d54297934a086c4ba41ff83fe26620e2c5990d3e2bf40e286aa83ff07fc4aa429181d211f431582e684570e7c115425988920dfc4f64045866a0114521825884e71b0c499422d8836107c49541e99cce07a20f2c41f045903862598aca81ab)))) (q (q (ReplayFast.packedGroup 6 0x4c40948beb18ca123402a82a11a9a0aec683826f0441012e53e80f5142101160368089060a193c025857d0b5e16cc022805d0b7e351a02ec31100ba022a022c4f300890176188830500ba026e0fb89bb131605bc151405d80ba2562045c12512b9012e182864f00da01941878311014a012c6de8131013501662a887ba8097012c09880a5060a193c03685510ac204243dd808a80970294182864f00da022402580dd00b213d4084405981f6029a025c305061e0224036864f014a0364150810f1842031c6bd81ab1982012c242848902ce3712025c059022204242ac804b04c2000a087c0a5060a193c0368065061e0c4404dc12909ea026c07d810981620fa207dc5c901f5026e0f6809b0499036650980fb01b23c54063812909ea1c0206cc0a70e820e3406c80dd984206c46d740d9825213d40be40a5860a193c036830f0542044469c8b43014a03646978d47026204a427a8beb18ca059c02a8d410912037468a874107120e3423c8ebb0442341a06ec2a100b209941108d070576353206cc0a500da0c143278065061e0c446a3864f026204a427a80dd0b9214d406c855b0aa2326c087815c81b3036408783bb0a96176206ec7af08660ed41ed40a5860a193c0448cd5021234bc05280dd02521f1a084c1a917d604c46a340dd860a193c66a806d1a72022403280a5026213d45f58135091a156c2a8816307761f72052c3050c9e351a047c49b0f7501b62b0855b01ba01b40958043021211a2036c0dd011e0c142ad806d08d2281c05240dd89e617042ad820a811f1f442ad808f012b1584233408f8ba2023a029c51b00a50226032800909e6164c06e809500ca02240a74159850e3adc492414f829e019400484f301ba0c142ad85611cca0294794414f80ca0024279859301ba190408c84da828b0fac415413982be3b5209bccd3026e2fa2069c15b01a504de0d08c98826b33540d08c9a824b07dc4db411f831605b450a411d8c0608c2036c4f301ba1f4409a806d0211024e1fe809280731f7c2348ddd007104662bb87d68213164c1c386750afa2d62082c47b0a3e18642eb40998cfa026207dc11f091612346dc40b1820a03ec00c806501620022082c01901f606640ce801901f61fac2d9843b10d61f4435f83630b2a1cb207dc0fb0d86271a07dc019019e26d207bc7d1003103c62a8801881b3156c0b140cf885a0a242d987970252098a058c4f30f4502263e8800880c3164c2798568803f16cc2ca85c30aa21a941e28eed124e0fac0f8872d019212fc764401b803e261c058801b12a207cc361897c803f02c451b897d016206644bd8417003625444358983003e23540b886e70cf603a430b843b0b6616541da80d912f210043ff87550ee6018444b84530cbd018620b83a50402110a00dc01b11aa007e2b180b0803702c42a880f7130e02c400d897d130605bc0448897054a15844b3897f011a03c400f870b036e033c4c0814f00c225e2067c55b0161007e39380cf12f2007c30e897a819f0a944b38409079a0dc4716897b12ee19f406740f1875a0e9c0784089930605bc07b89870b5a109c00d897d03ea078438a8081016235f41da898112f2053c0d980890ac225fa07bc01b12fa085407d89828037006c3618986803702c42d8835701ee25ec4c18ec512ee006c1da8978803705b40fb801b03ba1dbc2b6831e82070eac0a7878081f702c407b8a3712f903de05885b106ae25ec20f81f7020637543b783b5023a25e2078c97906e225ea072c5630011036e22b80db0bd62f4a06dc1af1cb231f205fca2909ea02fa069cb13162a2b5c0d08b2081a3029c69740c79842069467a407784460a32004c00900ed02fe0048a2a816300244c240ab80122712050c009115102662d286b70fe21fcc36c86db059a14b204ac7d709ad020e0418084811f165407b408588720d22041c44f1d5d01ee6bf84871b010066004801880cb00242b1801880bb1b0c4b240458b2617a201ac4cb140d00ae0048034804b053c4ea402183022642004c6c700f61244363807b004a0024032897c801300ac03d8021001203ec19b8094804b00ac012807b004200242dd82a1008a19fc072813912b2034407d80e90fd60bbc27d8c3e808b01ec0108998805701ec02e40258d8e009403d8490804b1b1c0158009010a07f402281d900f6093c33c8557004a03b2015c6c700f6008404281fd0056076404a8a8900ca294c0688082810b01ec04c402b8cfe076403d8085005607f43638094810700242dd81fd0542135203dc083011e01ec33f80a10fd20b5a050c07b011e06441a7407b810619fc05081fd008a01ec1e5808f0d82261c05589ce80f7020c050802100f622dc2c482fc81430024225808f84da020e041808f0042028404280b112aa064446c40a1811e008407d8954811f00ac04783b1004211b417e82cf00f5023e0108169011e00ac010861d010a25e40fe899709262672047cd7d0056008403d80bf0d822a4c2c582fc810700840b4402b8042002444d4021804200ac6be80f10142020c101808f07aa0cd406381630042187464883a10d8226ca047c0831afa103401080d301e2051410180a10762166404786af0cc6042412986c1144d034e04180f1040600840788d7d01420cd4063816301a6103406d40f1818e03c2050c14f014103c601083c281b7) (q (ReplayFast.packedGroup 6 0x2232028c05500122bf41d880b70c2e154402882470bb617740ef83c500fa05240af811b08b1014630c85510ac202f405b805105960654076810319a234ac62f888f01de3aa2028c0bd0aa203b42b080090762015405b86a5050a249c16580d109a61f8c089888d11122214028888a8097032400483b100aa02dc025824701be30943528ae081bf0fac791404b8012015406480df1c0602f402582cb1a41037e17d8247016a0fac70b40c980120ec405e831b0c9e05440858c70817b015405b823b1afa10340f98a3707aa0a945818e930c9e10f4085815102c6314463a825709be31e463580bd0502045c63240558056234c2b08054811302a40448a35074228ba044ceb70111031606280c881a3034406f4093851a0a3c111809281bf2f8c07f8be481a304140888d328193130425940c18a9600aa05fc4f50055029e2b0802a812b1eec36a813a8123029c0688beb03523352019c045062603240158561146e07cc2a8830b0c9e02dc3b0821f0ab6187409a8033012202540e885ab01ea026405f84eb0ae21b2c02a8a22817f03d4191841d0f361e843aa871b0e8e1a0c75880bf144502662d5850302ee040c0f182ec812b107404a809913e204944f24095883a27d44f4829304360b0c1cf8b6116ca0622048c09513be2814501809113d5025604a8a590fea295204ac22700aa28c2019c03313fe2a1452880f50206049c06f4033806601544f040338066015450f403381ea16ac21181d10526101c06f82950e7e1d142b884ab095a1ccc10686c90ece353c07082a7064e0c9404a8033147608740604135808a0c4c0158761043e28dc185864f03e603244af813514b628e454180f5043631ac0948002826b07440a581350fea2a420a5cac1044e299209ac135144208ac531413586b20b4c52540c9805628dc1858995019200ac2b0830b12a6154430e84271322262404cc103013104c62b1802a825f156c2b087de80b70a4c0c38dcd00b50246149823d012104ae06e895e824f1d143b38094824b0b4c10d8b608123169433e8090823f03fc6df411d8d86256202ac62700a904462468054820b122c02a40ff890e0152078c62500a900a656e802881c3101c07f40d980be237206bc09b020901960ce806480a706fc02940cf8a8a052a064c0cf003102de1da802a815f0ebc1d583a5145902a614381591205028651b80ec81371544015409589da15ac27440939bee03ea043c55b005501ee2ad85c10b7e394a03bc3b30b0d019e31b805480cb074c02ece8d01b2227a02cc01900ba13d404a80590032158c209806500ba006435785bf012a04b427a84f3008a019c28e865b00ed019e20982dd00320ed4209801900ba13cc04a8009016e13d4050812700aa0114054806701ae15440ca809b00f5019e054801900ba13cc00480b700ca104c358863b0d5e13d404a80a10126015402280c900ce13bc2a88195010e026e07081ad034e32142438c82810f015405780870116026c230895e81c303546498487192903560d18cca8193193c0648d23035a32ba064c07b00a902de032841300ba0064358863b0b7e13cc04a80450002049c3d781ed0866070c2a880c7063a038203bc03f00ee02da050c0430141031e03587d90f66064a04ac0f10152006402e84f300ca011420985bf0d621abc31d8001012a161c1648e570a7614140a381cd01620022054c065018d025605484b3019204ca049c065008a104c77680ba80ef058c28580931bf1017620980651dda00641da84f10ac60ec400484130aa20ad4022805d008a02540ce816300ee09242b080550f76044406a407788b6158402a405d803201942a8856100aa017422d87bb00ed009601289a482230dec22640a18f6a0474235402b80560064050410f8a2e0152084c5ff1cc9040e2398054811b023402a40fb894a083c02a40dd88c2015206dce0d02c5005623d85dd0bb6005206acbcf091a32da00ace27002a005c40740b188ae036c0d380d4815705bc0b68a3a81130e9c54040879b4a32c46cf8ce30a560dba02ac0ab076a266c2ad80b1114202244ad81f30ac626d432588df02c60eac02a86a5003e249c61c896d0e0602e40438bec811302ac2ad8088816302ac2ad80b112b602262b188df015615444e183b51336270404481031369022605583b502c6237c2a8861d02f6022206cc1f71125032e16080188123109404886b6817f08f41cf87e080e33be403887ea815f08dc28c8ddc814b032c1ff409f823e062c54f4089832a05741f487dd18f901b60d28bd080cb165400c405f85ce266202ec4670716171a02ac64b02fd012e31e823e808b00642b0804b021201147558065061e0c4405786270499012e02285b100da0c3c1828055167a34e469a877f026204a427984f5015e2f8c62e805d009614d437685370b823b6c04f404b80be012a02ecb3d04de09c41348d011a5202fc6874055808a3aac182805502aa1dfc022830f026204a427984f5015e017404480a5148a012c1388c5b0b2a031e2098eec814b015427984f5008a02bc182877f02aa04c4187812f00ba022402f826f04e209a40528c2b15e230b461880bf855e0adc1c08b5c814b13d425b895b05562632044c305061e04a40988bbd00962fa415d84450cce017e05f833113c50176246854315ae1bb430c86fd0c62017a02ac1111a8e) (ReplayFast.packedGroup 6 0x16404b4021817e006c010803f018a043a010c01b1b35000600d80011c02174405f801d9b36072c6c6811101fe301c23f8d94800b058c05840018002008400280bf01d2052400c809b02620d943518061003a17ec31780b0803b006c0398d22800b02fc16a40018242006c3bf800501fa00640108017087204a42ea800102662ba41fc83ef07fa01dc29c8504800b02fc13e8001003602bc3bf80cb0ba60064010852901361a8c098836500c200142c084b300da00740b0808a800b1754000801b000a02fc13e80210d461dfc065813106ca018404d8529015e01ec045c08b0106035404e408b80c2006405f80a10116046c06e80f2815f04a40008019017e006c234800d0016043400280af0242161a057c0bf003211a400785d5015d031600080bf01bd027664a80ff192501b609d8121001a002c25980050b0d017e1e28196800304ec09080bf000203142ed805f013611ea02fc01b025a027405f810e80771b3c0a84001813600ec000806d0d56160c02f406d8262018401d8001025a01b428a80da807700ec00d80bb081a3bb201dc059007502be04d850480bf144c171403b817e006408b80e71c4a04b404e80d1013a048c0668019017e04c404d808700c200ec02f80a10236022c2c780dd198e12a45ca8b91015d00ee0a5803b03d901ce0308019017e028408d80730115000600d80010b0d027600c80bf0036358c50380e3009211942e98135018a04ec288858707e20ff404e82c701cd046e081805e81a7034c00440f9835a2f3a063c0c701f2046a0bdcd9101fe362208fc11f1b8d05de6e480ff1b8103ce674819f196901d60e9814f03de01d436a843701e614f2019c009035a05dc0194179997605de07f8cb680bb0174165407381ba36e2015c073005500ee01d802a80430084015412f825e00aa063c0c7005501ee03d802a82e330940154119823200aa00fc01f0055030e061802a82db085c0154169846a00aa0aec9270055056e3c3802a8027004c01541598f7200aa0abc76100550556144802a82a31ebc015414f8f8e00aa0a5c1f10055052671c802a827716fc01541378aa600aa09ac591005504a62d8802a824f16cc01541258b8600aa090c5c1005504762c9802a822f016413a410b84e624aa030c02b0ac200ac004806100560024279801b012a00ac00484f30036364408188e481eb37040888c2281df041461140e5890200aa054cceb01fe33ba044c0890151037e30c8e25003601bc16c40b58036010c05a40c997ce069c60640b5809204f2057c2db0f19029666880ff199d023600d80ba80ef029403b4089815e0222042ca41040222ea040cd81020a2ffa039c593096100662798018807f063401f40459a6e03fc69f403f8946006c039801b1b1500ce00481b1035a306465d803f0d7500862eb80850efd006e04380450136006c06480df0066017c040830900410206072801b0192026c4b0841b008a02d406f803300be00ac4b883af08861dcc0408561011a02dc1b781b881cb006c04d80331375017e4dd81f712c1016e6d081111819006e05b801a806300ac01885d10ac2126479440318ac211ea00dc08701ca03d401580df01de05bc01980450ac200c4184801b00b6262a018c03301be017c0ce8163084e00ac2ca816f0b52148c064804505ca045c266810b0a0600c208bc19d049a0b840468c7f02722f1a018c03301be0324018819d049a0eb44cc403182de16a411787150db200c2085ca8b075a2902072c0f50a4600ac06f80ef02de067406480330216045c0cc8087032a058c02f80e4822f03d401989be821703d40858033137e037c1d08033005606644d3410b8066266207ac0ef01be011405a8121074a0eac36180f5005606644cb40f587562692077c0b70a46037c0ce80c9006600ac4ac8955075603bc4b28199010e06544ab816307ca05c407240ef8066032408e40e5846a320206fc02b0ac6038401580df09e600cc2ad8055016e0c2406c816304c61dac66040e18d86008a06fc0e50055035e60f81111b7502960528586819300ac02280bd09e604a43e381f1013600ee2d981d30b2a0b7435886af04ea19ac01d82e2817b09ac015406d826e01b40d5819f17b101b60368c88816b101400d40a192be07dc4dc4099940e17ec09e40839a5603fc694407f9b4203fc6d3407d9cae1a9a039c0ff1b25014669e80ff1a6900a605e802a804723a401480230055012e49588f5127203bc04c40238b6200241c38022805323a4015843b0b722b440f787eb013600242c981990ac23cc40748197063a1f441a4836b06a201cc271802906f6234a018c1030a5d00a63518030804700241d880bd15fa008c2b080830136028406b831b02a2042c0818c6e8047032400483b1017a2bf402a80b7009603ac0b9823900a2154407685a5016a1004165807d056208b401481571baa01fc3b780230736037c174828e81bf0e6c1454023845a110c49f8925004624aa05ac0bd0012012c0b9855101da02dc02a80c900a2169457e83b1047203ac61280b5048e0b2c03e82b1045a055c03f86a5051501461e28243086201442a881e880a30e441cb83ed0d2a02d2025c0c9001202f402a804b016a0fb41f5855100a20f1412181c50725014607682cb032a01f415880ef040a314a025c04b019202f402882cb00fa1e9c158407d857a))) (q (q (ReplayFast.packedGroup 6 0x1fc01980a9006a014c051802f0286031a01dc1bb005d00d6098809b014e003404780510046001401a893b0b4e021c49c8503006602a403581030a5e1eb436d8061007a2234623811500cd00d6053800d00fe11040284033806a01bc03480a7001a04c4019802302d6001404d8051029e018407686c311ea040c0ed8c76806b04c401980a7006a018401e40358026003408c810680670034053809b011e01fc0d3805080270034053809b026200240198013007600d4090808f0087016c0d480c8806b00cc04d808f006a04ec0008013007600cc0988009000a029c04d8087002a019403681a915ad00d601980a70136147c009803b014e026c0198223026200240068005010e00d402181d3024e0052021c05b03520e5c04f804301da304c0b7812a8087006c049837b00f100ee019813100120034053809b010e00d405f80010276048401d8014807f01ec0a38dd100f900ee0368b20806b00cc04d808e8067024400680a700a2029c006809100fe004c0988009034e02a2018c1a30149004e04880128057048409d809b010e0302009c131014e026c009802b0f5602f40af402f82f206b4028402b800a0066053803e802704c404b80118262021c00c400f820a33ba006c031014e026c0988087002601cc0068011001e00242fd80b0801f004c090813b0062026c04384bd0b0e00ac00785051ba21964353402b810e029c0174011824204ec0af8f2908d2175425e804e801b004c090813b0062029c04d8087001a10cc0f78077097a0302006c131014e004c000813b0066021c01a81cb002237dc002809b005600ec021800d0016065c2f0404380260484053809b0262021c7948ddd08d21a9c25e8279037a3be40388100807737640a7814b02b20fcc0a28197068e0c5404480808067010c241402b8026029c0438df7013604c4145828f005600cc0a78197071e02ba019c001014e021c0ba86a703823772015c2e902b1004e098809b006600ac09380490026065c0f681ef086e0702009c0870262026c05380310066004c0158127009200446fb80051e5237743ef84690ba20d84046803b15a2092c0a2831b1b3100ee059808b01120a2c1478e1b05d200ea046c11d0baa049c26184d10e5a14ec2828437164a07b2009c1271bee01343de862f1e521f7c2ea80131c961342009c11d0962004c1ae8162805700cc02480a7010e00ac0218127086607bc0a88df700a6179c0e0402b8fbe11a40b680c300550126019801b014e021c07b80988073008c33e888a806704c4002803300ba026c01c8049008601340af81730226227c09886eb01c100e605380871e522bf423440338036029c04380b50fbe3662018c09b03a604c401881950afe15e40088005160a04940e9800101da01745908141167d00c61f881d3014e021c04d81310062057c01c403187e20fdc1fd83950d3e05c2008c09b010e00c2002c0ab011a00cc00880050262026c01480a7010e02dc37581651c4d02ae0468033000a03ec05380871bee02340198011000a04c401486eb0f7a058c73b8409125901e602d80bf072e03d4055836d13c100ce05d8033014e04c405c8011000a026c0148087060e02dc065808f00f100ce0988011014e00cc05c407982c605e403f81a3015100ce05d827b0189004600281310136029c04380cd0022058c067812702aa10b405d8125088e006c08e83ed008e17ec03c8051006601fa067c15f032a04e421087aa819b04c4002809b010e00440b18097023a0494093861d032900162068005013604c422385c5085a0652048c00101c9004604d81310fd20dc40ca4005826200a40538087002202ec000842b060e111c05c840900090046008869f02ad0046098802902b6004432780908023056c3278001014e13e405d8131013602e413d808f0c460042065c09b010e399477285d50ba21dfc35381490d3903160a6819a815f3774353408b981a04146d340538136021c0988059015e014c352815c80a704c402c80530b9a022c02a40978012022e0458096815f04bc26780ae8183161c17180cf0d4d007600e8cba80431194010405982ce01643af816701f502fe5eb811119d501960328b3a815f057c09381248127000400d80928143000405a8f28812f303407c8be68117022c65981b1192d022e0d581af1a5901ce090813b1ace013428d84bd053a161c2ea8073028e04dc2824077824204ec2348467001a17542e9880d043101ce026850a802f389c23d801706e5018e6d180ff1b5100de0d384d900c5001e0038177000e022c0ce8001005a00dc07f80731b5a159c6cb4073834e06b403b40378002067401b8da5034e06b403940378ace363a003c08b008600dc3ef800680af006c77d4037805a025c28d8cc30182141c045819d033e06b477280431b62373c67b849505061eac12e8003018e0cfc01b8057027e1c8437f8152812f022c24f80068117025c04580d701fe041460b409781de3722045c0870396001a03bccf3037632fa039cced037632e2036c3f707e2111c032403f800201b401f80b5025e3512036c0010036026c04a813100c201b407b811b1b2101b604d800100360254043809900b3000400d817a807f026c000801b012a0142010c01b1c02366a00ec105179d00060438000803302dc0b14001817e006400084670036008408b801d0032) (ReplayFast.packedGroup 5 0x1b0c012401580020014053809b02621fb4029400f801e2f5a009c11f067e05e2003c13100461ad4030809b005203b400286a3005a19f402a83c50215000600286a502ba021c098809b014e04ec0908007011e004c713800b08f617447948017000212fc2c3865b006600c2009ce27001600540eb81d501a6196c01340078002001405381310056001c05c83d500ba00040538131000e003409d8779036a053a003c0050d4a029c0438013000a00ac0008131000e00a402e801f00a9001e008802b0276000400286a50d46029c04d8131010e001c01b805d06d600ec1dd83c5086607bc1c1803d006a32a401c8bcd04d2021201ec0d90402137a01dc0ed007608044df867d134d00ee455867d113900d60828034807300e45e68111196900e60d58c1d0a1a304201bc0050d4a055a01ac0ff179500ce002809b0262074c02e802907820654589402f800a029c098808701720f3c019402b800a1a8c0168001014e026c098802b005e015c05c83d501da0d2c665402f800a1a94053808700260342015c001010e029c002800d01a21a94009c1cb02b9003600280a7013604c405c83c5008d0016053809b001a004c0178035006200ac25f8045005e004c04d80a7006a001400080ed0276047409880870446023c0b380751c4e147c32d8397005a02c401c80230d86012a018cb3d01fe044459f808f15ad00ae009802f02760474053809b010e161c0158037002e02dc01a800d000a029c09880870106027406c803101c100de017813b002604742c3809b010e00fa01ac03500760804017800100da00dc002809b01da04ec0538131010e01744dc8e4f0b4a040c281803c807700bc000803500da00dc002809b01da04ec0538131010e00ec46385a50206140c02e8e4f007b05ac015852f094e096a01dc035002600bc000806d006e04c40538005008204ec006844100c612fc0158e4f00b900d601780370262008c35a864f000a026c00080ed0276029c043803d127200ec0e98e4f02b205ac01580eb094e00d201ec13101c100de002809b005e000407680a7020604c404d80a7000a004c01780410002003401e8036808304ec000811d02ce01d402e403d822236e201bc03d183636ac05c8441006e33c40dd87ab197a01040d682571ac900de12e8d9501e209ec01b8d78807b088c047816708f62ff46078bdb0c12099c22080368077000402e4035820602b2019c1651e5900be00680a7005e03ec0b380bf0086029c04d800d005e03ec11180330516004c043828d0572389c23d800b0ba202dc11c403382620152017c03500660034053809b011e02a403f803b0262026c053800d011e)) (q (ReplayFast.packedGroup 3 0x389c007c01d033e003a00bc01b027a008405040138006000400280a7010e003602b81091b31000e0038001000a1a94053809b0262021c00b8019005e02e400683cf078a0f54141801f01da002408e808f024a02a4093888f0096000c0fd801311e1006609880610032005c0038001000a029c04d8131010e0f341ea805902c6007e04780a9033e05e200bc001014e026c07d8017012a00143528157003e000405e4017800203ec00b801b014e026c00286a50daa053c0ab801f800e04c402e4017800203ec05381668023000400280a7013604c402f8052800f000400286a50262021c0038157016e05a40088c9701b2) (ReplayFast.packedGroup 2 0x21c05380050002000c0068007000204c40058009023a049409380230d6a00a405380870006005c02e400b8006001c00080a70136021c009800b04fe11a43178011001d002e0098003014e000400380050d4a026c043811d024a049c00a800b0fbe0572005c00b009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24843 : (runProg 6 (evenMask 217) (s24843,get4 s24843 0) p24843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h39 h52 h56 h64 h78 h80 h103 h108 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u55 := (R u64 (R u56 (R u52 Z2845 52) 56) 64)
  have u54 := (R u64 (R u56 (R u52 Z2851 52) 56) 64)
  have u40 := (R u64 (R u56 (R u52 Z2857 52) 56) 64)
  have u24 := (R u64 (R u56 (R u52 Z2858 52) 56) 64)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z794,Z5236,Z794,Z794⟩,⟨Z1500,(R Z6819 u24 24),Z1500,Z1500⟩,(R u113 Z2555 113)⟩,⟨⟨Z146,Z4691,Z146,Z146⟩,⟨Z1027,Z5587,Z1027,Z1027⟩,⟨Z1815,Z7177,Z1815,Z1815⟩,(R Z3022 u60 60)⟩,⟨⟨Z340,Z4940,Z340,Z340⟩,⟨Z1228,(R Z6082 u54 54),Z1228,Z1228⟩,⟨Z2083,(R Z7401 u80 80),Z2083,Z2083⟩,Z3418⟩,⟨⟨Z539,(R (R Z5095 u14 14) u78 78),Z539,Z539⟩,⟨Z1391,(R (R Z6474 u24 24) u54 54),Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R Z7634 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4076,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z906,Z5320,Z906,Z906⟩,⟨(R u29 Z1566 29),(R (R Z6859 u40 40) u55 55),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2617 113)⟩,⟨⟨Z178,(R (R Z4758 u14 14) u78 78),Z178,Z178⟩,⟨Z1095,Z5675,Z1095,Z1095⟩,⟨(R u108 Z1859 108),(R Z7203 u24 24),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u124 Z3082 124)⟩,⟨⟨Z382,Z4978,Z382,Z382⟩,⟨Z1254,(R Z6234 u80 80),Z1254,Z1254⟩,⟨Z2187,(R (R (R Z7429 u24 24) u54 54) u80 80),Z2187,Z2187⟩,Z3493⟩,⟨⟨Z567,(R (R Z5121 u14 14) u78 78),Z567,Z567⟩,⟨Z1416,(R Z6582 u54 54),Z1416,Z1416⟩,⟨(R u45 Z2385 45),(R Z7689 u40 40),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4152 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,Z5366,Z960,Z960⟩,⟨(R u64 Z1625 64),(R (R Z6977 u24 24) u54 54),(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2779⟩,⟨⟨Z218,Z4825,Z218,Z218⟩,⟨Z1138,Z5842,Z1138,Z1138⟩,⟨Z1954,(R (R Z7268 u40 40) u55 55),Z1954,Z1954⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u1 Z408 1),Z5015,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,(R (R Z6330 u54 54) u80 80),Z1328,Z1328⟩,⟨(R u108 Z2224 108),(R (R Z7457 u55 55) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3539⟩,⟨⟨Z599,(R (R Z5150 u14 14) u78 78),Z599,Z599⟩,⟨(R u124 Z1446 124),(R Z6744 u55 55),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2472 108),(R Z7746 u40 40),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4231,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,Z5463,Z992,Z992⟩,⟨Z1723,(R (R Z7074 u40 40) u80 80),Z1723,Z1723⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z295 u78 78),(R (R Z4912 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1175,Z5990,Z1175,Z1175⟩,⟨(R u39 Z1990 39),(R Z7341 u24 24),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3351⟩,⟨⟨(R Z507 u78 78),(R (R Z5067 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1357,(R Z6385 u55 55),Z1357,Z1357⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z7523 u40 40),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3586⟩,⟨⟨Z747,Z5196,Z747,Z747⟩,⟨(R u29 Z1474 29),(R Z6782 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2514 113),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4008,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5249,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z6829,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2575⟩,⟨⟨Z159,Z4738,Z159,Z159⟩,⟨(R Z1038 u116 116),Z5599,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1822,(R Z7183 u54 54),Z1822,Z1822⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z349 u103 103),Z4947,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1233,(R Z6122 u24 24),Z1233,Z1233⟩,⟨Z2145,(R Z7409 u80 80),Z2145,Z2145⟩,Z3430⟩,⟨⟨Z546,(R (R Z5103 u14 14) u78 78),Z546,Z546⟩,⟨Z1400,Z6494,Z1400,Z1400⟩,⟨Z2329,(R (R Z7644 u24 24) u40 40),Z2329,Z2329⟩,Z3651⟩⟩,⟨⟨⟨Z35,(R (R Z4124 u14 14) u78 78),Z35,Z35⟩,⟨Z922,Z5330,Z922,Z922⟩,⟨(R u93 Z1580 93),(R Z6909 u40 40),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R u52 Z2652 52) u60 60)⟩,⟨⟨Z183,(R (R Z4763 u14 14) u78 78),Z183,Z183⟩,⟨(R (R Z1118 u24 24) u54 54),Z5710,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7218,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z389,Z4982,Z389,Z389⟩,⟨(R u93 Z1281 93),Z6250,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2207,(R Z7434 u80 80),Z2207,Z2207⟩,Z3500⟩,⟨⟨Z573,(R (R Z5128 u14 14) u78 78),Z573,Z573⟩,⟨Z1424,(R (R Z6614 u40 40) u55 55),Z1424,Z1424⟩,⟨(R u45 Z2395 45),(R Z7700 u54 54),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4164 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z5381,Z971,Z971⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7012 u40 40) u55 55),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2831⟩,⟨⟨(R u65 Z233 65),Z4854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1144,(R Z5935 u54 54),Z1144,Z1144⟩,⟨Z1962,(R Z7294 u80 80),Z1962,Z1962⟩,Z3317⟩,⟨⟨(R u65 Z446 65),Z5041,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,(R Z6342 u80 80),Z1342,Z1342⟩,⟨Z2241,(R (R Z7465 u40 40) u80 80),Z2241,Z2241⟩,Z3564⟩,⟨⟨(R u108 Z607 108),(R (R Z5158 u14 14) u78 78),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1450,Z6753,Z1450,Z1450⟩,⟨(R u49 Z2493 49),(R Z7774 u40 40),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4260,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u52 Z999 52),Z5514,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1760,(R Z7087 u40 40),Z1760,Z1760⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z299 u78 78),(R (R Z4920 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1180,Z6018,Z1180,Z1180⟩,⟨(R (R (R u39 Z2000 39) u40 40) u55 55),Z7353,(R (R (R u39 Z2000 39) u40 40) u55 55),(R (R (R u39 Z2000 39) u40 40) u55 55)⟩,Z3357⟩,⟨⟨(R Z511 u78 78),(R (R Z5075 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1368,Z6406,Z1368,Z1368⟩,⟨(R u45 Z2302 45),(R (R Z7542 u40 40) u55 55),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3594⟩,⟨⟨Z768,Z5207,Z768,Z768⟩,⟨(R u29 Z1483 29),(R (R Z6788 u54 54) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2518 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5268,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6839,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2589 49)⟩,⟨⟨Z163,Z4750,Z163,Z163⟩,⟨Z1042,Z5632,Z1042,Z1042⟩,⟨Z1845,(R Z7191 u80 80),Z1845,Z1845⟩,(R u124 Z3032 124)⟩,⟨⟨Z353,Z4954,Z353,Z353⟩,⟨Z1241,(R Z6154 u55 55),Z1241,Z1241⟩,⟨(R u108 Z2164 108),(R Z7414 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3460⟩,⟨⟨Z559,(R (R Z5109 u14 14) u78 78),Z559,Z559⟩,⟨Z1407,Z6533,Z1407,Z1407⟩,⟨(R u109 Z2356 109),(R (R Z7652 u24 24) u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4139 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z5346,Z930,Z930⟩,⟨(R u93 Z1590 93),(R Z6935 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2719 113)⟩,⟨⟨Z188,Z4772,Z188,Z188⟩,⟨Z1125,Z5724,Z1125,Z1125⟩,⟨(R u109 Z1906 109),Z7238,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z398,Z4997,Z398,Z398⟩,⟨(R u93 Z1293 93),Z6282,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2212 u44 44),(R Z7442 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3527⟩,⟨⟨Z582,(R (R Z5133 u14 14) u78 78),Z582,Z582⟩,⟨(R Z1437 u60 60),(R Z6678 u54 54),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2411 109),(R Z7710 u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3724⟩⟩,⟨⟨⟨Z87,(R (R Z4171 u14 14) u78 78),Z87,Z87⟩,⟨Z982,Z5431,Z982,Z982⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7049 u55 55),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z263,(R (R Z4904 u14 14) u78 78),Z263,Z263⟩,⟨Z1148,Z5958,Z1148,Z1148⟩,⟨Z1968,(R Z7298 u80 80),Z1968,Z1968⟩,Z3324⟩,⟨⟨(R Z480 u14 14),(R (R Z5058 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1347,(R Z6354 u24 24),Z1347,Z1347⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7484 u55 55) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3572⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5172 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1455 124),(R Z6759 u54 54),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2506 113),(R (R Z7844 u54 54) u55 55),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4275,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u52 Z1009 52),Z5522,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1765,(R (R Z7114 u24 24) u55 55),Z1765,Z1765⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R u39 Z310 39),Z4924,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1190,(R Z6042 u80 80),Z1190,Z1190⟩,⟨Z2069,(R Z7366 u55 55),Z2069,Z2069⟩,Z3375⟩,⟨⟨Z522,(R (R Z5082 u14 14) u78 78),Z522,Z522⟩,⟨Z1381,(R Z6430 u54 54),Z1381,Z1381⟩,⟨(R u45 Z2309 45),(R Z7567 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3615⟩,⟨⟨(R Z774 u80 80),Z5216,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),Z6793,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u52 (R u49 Z2524 49) 52),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4051 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z5298,Z883,Z883⟩,⟨(R u29 Z1555 29),(R Z6848 u40 40),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2613 113)⟩,⟨⟨Z167,(R (R Z4754 u14 14) u78 78),Z167,Z167⟩,⟨(R u93 Z1076 93),Z5658,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,(R (R Z7197 u54 54) u80 80),Z1851,Z1851⟩,Z3042⟩,⟨⟨Z364,Z4966,Z364,Z364⟩,⟨(R Z1250 u120 120),Z6194,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2176 108),(R (R Z7423 u24 24) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3465⟩,⟨⟨Z563,(R (R Z5116 u14 14) u78 78),Z563,Z563⟩,⟨Z1411,(R Z6550 u54 54),Z1411,Z1411⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R Z7662 u24 24) u40 40) u54 54),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4146 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z5356,Z934,Z934⟩,⟨(R u93 Z1594 93),(R Z6951 u40 40),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u126 Z2768 126)⟩,⟨⟨Z192,Z4789,Z192,Z192⟩,⟨Z1133,Z5801,Z1133,Z1133⟩,⟨(R (R Z1945 u40 40) u54 54),Z7255,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z403 u80 80),Z5005,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1321,(R (R Z6302 u24 24) u80 80),Z1321,Z1321⟩,⟨(R u108 Z2218 108),(R (R Z7449 u55 55) u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3533⟩,⟨⟨(R Z591 u44 44),(R (R Z5141 u14 14) u78 78),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1442,(R Z6694 u55 55),Z1442,Z1442⟩,⟨(R u109 Z2424 109),(R Z7737 u55 55),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4188 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,Z5442,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7070 u24 24) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2927 113)⟩,⟨⟨Z276,(R (R Z4908 u14 14) u78 78),Z276,Z276⟩,⟨(R (R Z1170 u24 24) u55 55),Z5974,(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨Z1973,Z7307,Z1973,Z1973⟩,Z3333⟩,⟨⟨Z489,(R (R Z5062 u14 14) u78 78),Z489,Z489⟩,⟨Z1353,(R Z6369 u40 40),Z1353,Z1353⟩,⟨(R u108 Z2279 108),(R Z7493 u40 40),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3578⟩,⟨⟨Z724,(R (R Z5182 u14 14) u78 78),Z724,Z724⟩,⟨(R u124 Z1459 124),(R Z6774 u54 54),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u113 Z2510 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4492,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1020,Z5537,Z1020,Z1020⟩,⟨Z1789,(R (R Z7148 u40 40) u55 55),Z1789,Z1789⟩,(R u126 Z2991 126)⟩,⟨⟨Z328,Z4931,Z328,Z328⟩,⟨Z1196,Z6062,Z1196,Z1196⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7390 u54 54),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3397⟩,⟨⟨Z533,(R (R Z5089 u14 14) u78 78),Z533,Z533⟩,⟨Z1385,(R Z6451 u24 24),Z1385,Z1385⟩,⟨(R u109 Z2317 109),(R Z7601 u55 55),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3632⟩,⟨⟨Z784,Z5224,Z784,Z784⟩,⟨(R u93 Z1493 93),(R Z6806 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2531 49),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,Z5241,Z795,Z795⟩,⟨(R u29 Z1501 29),(R Z6820 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2556 113)⟩,⟨⟨Z147,(R (R Z4733 u14 14) u78 78),Z147,Z147⟩,⟨Z1029,Z5591,Z1029,Z1029⟩,⟨(R Z1817 u103 103),Z7178,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z3023 u60 60)⟩,⟨⟨Z343,Z4941,Z343,Z343⟩,⟨Z1229,Z6094,Z1229,Z1229⟩,⟨(R u45 Z2084 45),(R Z7402 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3422⟩,⟨⟨Z543,(R (R Z5096 u14 14) u78 78),Z543,Z543⟩,⟨Z1394,(R (R Z6478 u24 24) u55 55),Z1394,Z1394⟩,⟨(R u109 Z2324 109),(R (R Z7638 u24 24) u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z5321,Z907,Z907⟩,⟨(R u29 Z1567 29),(R Z6861 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2626 u116 116)⟩,⟨⟨Z179,(R (R Z4759 u14 14) u78 78),Z179,Z179⟩,⟨Z1101,Z5693,Z1101,Z1101⟩,⟨(R u108 Z1862 108),Z7204,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z383,Z4979,Z383,Z383⟩,⟨(R u29 Z1255 29),Z6238,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R (R (R Z7430 u24 24) u55 55) u80 80),Z2189,Z2189⟩,Z3495⟩,⟨⟨Z568,(R (R Z5122 u14 14) u78 78),Z568,Z568⟩,⟨Z1418,(R Z6586 u55 55),Z1418,Z1418⟩,⟨(R u45 Z2386 45),(R Z7692 u54 54),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4155 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,Z5368,Z967,Z967⟩,⟨(R Z1627 u24 24),(R Z6984 u40 40),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u126 Z2780 126)⟩,⟨⟨(R u65 Z221 65),Z4839,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z5879,Z1140,Z1140⟩,⟨Z1957,(R Z7270 u40 40),Z1957,Z1957⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R u65 Z434 65),Z5020,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z6334 u55 55) u80 80),Z1329,Z1329⟩,⟨(R u108 Z2225 108),(R Z7459 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3540⟩,⟨⟨(R u108 Z600 108),(R (R Z5151 u14 14) u78 78),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1447,Z6748,Z1447,Z1447⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7761 u54 54),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4232,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u52 Z993 52),Z5488,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1735,(R (R Z7077 u54 54) u80 80),Z1735,Z1735⟩,Z2946⟩,⟨⟨Z296,(R (R Z4914 u14 14) u78 78),Z296,Z296⟩,⟨Z1177,(R Z5998 u40 40),Z1177,Z1177⟩,⟨(R u39 Z1995 39),Z7343,(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z3352⟩,⟨⟨(R Z508 u78 78),(R (R Z5068 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1358,(R Z6386 u55 55),Z1358,Z1358⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7531 u40 40),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3589⟩,⟨⟨Z748,Z5198,Z748,Z748⟩,⟨(R u29 Z1476 29),(R Z6783 u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2515 113),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5252,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z6830,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u52 (R u49 Z2577 49) 52)⟩,⟨⟨Z160,Z4739,Z160,Z160⟩,⟨(R Z1039 u116 116),Z5601,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1828 52),(R Z7188 u80 80),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z350 u103 103),Z4951,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1235,Z6130,Z1235,Z1235⟩,⟨Z2154,(R (R Z7411 u24 24) u80 80),Z2154,Z2154⟩,Z3432⟩,⟨⟨Z550,(R (R Z5104 u14 14) u78 78),Z550,Z550⟩,⟨Z1402,Z6498,Z1402,Z1402⟩,⟨(R u45 Z2330 45),(R (R Z7647 u24 24) u54 54),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4126 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z5335,Z924,Z924⟩,⟨(R u93 Z1581 93),(R Z6932 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2708 113)⟩,⟨⟨Z184,(R (R Z4767 u14 14) u78 78),Z184,Z184⟩,⟨(R (R Z1119 u24 24) u54 54),Z5716,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z7222 u54 54),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z391,Z4991,Z391,Z391⟩,⟨(R u93 Z1286 93),Z6258,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R Z7435 u80 80),Z2209,Z2209⟩,Z3503⟩,⟨⟨Z576,(R (R Z5129 u14 14) u78 78),Z576,Z576⟩,⟨Z1425,(R Z6618 u40 40),Z1425,Z1425⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7701 u55 55),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4167 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,Z5397,Z972,Z972⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7013 u40 40),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u65 Z239 65),Z4858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1145,(R Z5939 u55 55),Z1145,Z1145⟩,⟨Z1963,(R (R Z7295 u24 24) u80 80),Z1963,Z1963⟩,Z3319⟩,⟨⟨(R u65 Z447 65),Z5042,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R Z6343 u80 80),Z1343,Z1343⟩,⟨(R u108 Z2269 108),(R (R Z7466 u40 40) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3566⟩,⟨⟨(R u108 Z611 108),(R (R Z5159 u14 14) u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1451,Z6754,Z1451,Z1451⟩,⟨(R u49 Z2496 49),(R Z7789 u54 54),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4264,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,Z5515,Z1003,Z1003⟩,⟨Z1761,(R Z7091 u55 55),Z1761,Z1761⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z300,Z4921,Z300,Z300⟩,⟨Z1181,Z6030,Z1181,Z1181⟩,⟨(R (R (R u39 Z2001 39) u40 40) u55 55),(R Z7354 u40 40),(R (R (R u39 Z2001 39) u40 40) u55 55),(R (R (R u39 Z2001 39) u40 40) u55 55)⟩,Z3359⟩,⟨⟨Z512,(R (R Z5077 u14 14) u78 78),Z512,Z512⟩,⟨Z1369,Z6410,Z1369,Z1369⟩,⟨(R u45 Z2303 45),(R Z7543 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3596⟩,⟨⟨(R Z771 u80 80),Z5209,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z6789 u55 55) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2519 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5271,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6840 u40 40),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2590 49)⟩,⟨⟨Z164,(R (R Z4751 u14 14) u78 78),Z164,Z164⟩,⟨(R u29 Z1044 29),Z5637,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1846 108),(R Z7192 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u124 Z3033 124)⟩,⟨⟨Z354,Z4960,Z354,Z354⟩,⟨Z1244,Z6170,Z1244,Z1244⟩,⟨(R u108 Z2165 108),(R (R Z7415 u40 40) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3462⟩,⟨⟨Z560,(R (R Z5110 u14 14) u78 78),Z560,Z560⟩,⟨Z1408,Z6534,Z1408,Z1408⟩,⟨(R u109 Z2357 109),(R (R Z7655 u24 24) u54 54),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4140 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,Z5351,Z931,Z931⟩,⟨(R u93 Z1591 93),(R (R Z6938 u40 40) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2720 113)⟩,⟨⟨Z189,Z4773,Z189,Z189⟩,⟨Z1127,Z5733,Z1127,Z1127⟩,⟨(R Z1920 u103 103),(R Z7240 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z400 u80 80),Z5001,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1304,Z6286,Z1304,Z1304⟩,⟨(R Z2214 u44 44),(R Z7444 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3528⟩,⟨⟨(R Z587 u44 44),(R (R Z5137 u14 14) u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1438 u60 60),(R Z6681 u54 54),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2412 109),(R (R Z7723 u54 54) u55 55),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R (R Z4172 u14 14) u78 78),Z88,Z88⟩,⟨Z983,Z5432,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7053 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2839 u103 103)⟩,⟨⟨(R Z268 u14 14),(R (R Z4905 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1160,Z5962,Z1160,Z1160⟩,⟨Z1969,(R (R Z7302 u54 54) u80 80),Z1969,Z1969⟩,Z3325⟩,⟨⟨(R Z484 u14 14),(R (R Z5059 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1348,Z6358,Z1348,Z1348⟩,⟨(R u108 Z2275 108),(R Z7486 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3574⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5173 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1456,(R Z6764 u80 80),Z1456,Z1456⟩,⟨(R u113 Z2507 113),(R Z7846 u54 54),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4276,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,Z5526,Z1016,Z1016⟩,⟨(R u39 Z1770 39),(R Z7120 u40 40),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R u39 Z315 39),Z4925,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1193,Z6046,Z1193,Z1193⟩,⟨Z2071,Z7368,Z2071,Z2071⟩,Z3382⟩,⟨⟨Z525,(R (R Z5083 u14 14) u78 78),Z525,Z525⟩,⟨Z1382,(R Z6434 u55 55),Z1382,Z1382⟩,⟨(R u45 Z2312 45),(R Z7576 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3616⟩,⟨⟨Z776,Z5217,Z776,Z776⟩,⟨(R u93 Z1489 93),(R Z6794 u24 24),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u52 (R u49 Z2525 49) 52),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4052 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z5302,Z894,Z894⟩,⟨(R u29 Z1556 29),(R Z6852 u55 55),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2614 113)⟩,⟨⟨Z172,(R (R Z4755 u14 14) u78 78),Z172,Z172⟩,⟨(R u93 Z1077 93),Z5662,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1853 108),(R (R Z7198 u55 55) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3044⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4968,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1251 u120 120),Z6198,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2177 108),(R (R Z7424 u24 24) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3467⟩,⟨⟨Z564,(R (R Z5117 u14 14) u78 78),Z564,Z564⟩,⟨Z1413,(R Z6554 u55 55),Z1413,Z1413⟩,⟨Z2382,(R (R (R Z7678 u24 24) u54 54) u55 55),Z2382,Z2382⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4147 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z5357,Z936,Z936⟩,⟨(R u93 Z1595 93),(R Z6954 u54 54),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u126 Z2769 126)⟩,⟨⟨Z193,Z4792,Z193,Z193⟩,⟨Z1134,Z5802,Z1134,Z1134⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z7257 u40 40),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z404 u80 80),Z5006,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1322,(R Z6306 u80 80),Z1322,Z1322⟩,⟨(R u108 Z2219 108),(R Z7451 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3534⟩,⟨⟨Z593,(R (R Z5142 u14 14) u78 78),Z593,Z593⟩,⟨(R u124 Z1443 124),(R Z6727 u55 55),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2435,Z7739,Z2435,Z2435⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4192,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z988,Z5447,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7071 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2928 113)⟩,⟨⟨Z285,(R (R Z4909 u14 14) u78 78),Z285,Z285⟩,⟨(R (R Z1171 u24 24) u55 55),Z5978,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨Z1974,(R Z7312 u40 40),Z1974,Z1974⟩,Z3335⟩,⟨⟨Z500,(R (R Z5063 u14 14) u78 78),Z500,Z500⟩,⟨Z1354,(R Z6370 u40 40),Z1354,Z1354⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7501 u24 24),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3581⟩,⟨⟨Z729,(R (R Z5186 u14 14) u78 78),Z729,Z729⟩,⟨Z1460,(R Z6775 u55 55),Z1460,Z1460⟩,(R u113 Z2511 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4511,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,Z5541,Z1021,Z1021⟩,⟨(R Z1812 u103 103),(R Z7165 u54 54),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2999⟩,⟨⟨Z331,Z4932,Z331,Z331⟩,⟨Z1197,Z6066,Z1197,Z1197⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7398 u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3399⟩,⟨⟨Z534,(R (R Z5090 u14 14) u78 78),Z534,Z534⟩,⟨Z1388,(R Z6454 u24 24),Z1388,Z1388⟩,⟨(R u109 Z2318 109),(R (R Z7608 u40 40) u55 55),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3633⟩,⟨⟨Z785,Z5229,Z785,Z785⟩,⟨(R u93 Z1494 93),Z6807,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2532 49),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4003,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z796,Z5246,Z796,Z796⟩,⟨(R u29 Z1502 29),(R (R Z6821 u24 24) u40 40),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2557 113)⟩,⟨⟨Z148,Z4734,Z148,Z148⟩,⟨Z1032,Z5592,Z1032,Z1032⟩,⟨Z1818,Z7179,Z1818,Z1818⟩,(R Z3024 u60 60)⟩,⟨⟨Z347,Z4943,Z347,Z347⟩,⟨Z1230,Z6106,Z1230,Z1230⟩,⟨Z2133,(R (R Z7403 u40 40) u80 80),Z2133,Z2133⟩,Z3427⟩,⟨⟨Z544,(R (R Z5097 u14 14) u78 78),Z544,Z544⟩,⟨Z1395,(R Z6482 u24 24),Z1395,Z1395⟩,⟨(R u109 Z2326 109),(R Z7641 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,Z5322,Z908,Z908⟩,⟨(R u29 Z1568 29),(R Z6876 u54 54),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u56 (R u52 Z2634 52) 56)⟩,⟨⟨Z180,(R (R Z4761 u14 14) u78 78),Z180,Z180⟩,⟨Z1112,Z5701,Z1112,Z1112⟩,⟨(R Z1867 u116 116),(R Z7207 u40 40),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z385,Z4980,Z385,Z385⟩,⟨(R u29 Z1260 29),Z6242,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2203,(R (R Z7431 u24 24) u80 80),Z2203,Z2203⟩,Z3496⟩,⟨⟨Z570,(R (R Z5126 u14 14) u78 78),Z570,Z570⟩,⟨Z1419,Z6594,Z1419,Z1419⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7695,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4162 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z968,Z5373,Z968,Z968⟩,⟨(R Z1653 u80 80),(R Z6988 u55 55),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z227 65),Z4850,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,(R Z5907 u24 24),Z1142,Z1142⟩,⟨Z1960,(R (R Z7283 u54 54) u55 55),Z1960,Z1960⟩,(R u64 Z3274 64)⟩,⟨⟨(R u65 Z440 65),Z5023,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R Z6338 u80 80),Z1335,Z1335⟩,⟨Z2231,(R (R (R Z7463 u40 40) u54 54) u80 80),Z2231,Z2231⟩,Z3542⟩,⟨⟨(R u108 Z601 108),(R (R Z5152 u14 14) u78 78),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 Z1448 124),(R Z6749 u80 80),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2490 49),(R (R Z7772 u40 40) u55 55),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4251,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z997,Z5493,Z997,Z997⟩,⟨Z1736,(R (R Z7078 u55 55) u80 80),Z1736,Z1736⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R Z297 u78 78),(R (R Z4915 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1178,(R Z6010 u54 54),Z1178,Z1178⟩,⟨(R (R (R u39 Z1998 39) u40 40) u55 55),(R Z7345 u40 40),(R (R (R u39 Z1998 39) u40 40) u55 55),(R (R (R u39 Z1998 39) u40 40) u55 55)⟩,Z3353⟩,⟨⟨Z509,(R (R Z5072 u14 14) u78 78),Z509,Z509⟩,⟨Z1359,(R Z6387 u55 55),Z1359,Z1359⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z7535 u55 55),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3591⟩,⟨⟨Z750,Z5202,Z750,Z750⟩,⟨(R u29 Z1477 29),(R Z6784 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2516 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4012,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5253,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6831 u40 40),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u52 (R u49 Z2578 49) 52)⟩,⟨⟨Z161,Z4740,Z161,Z161⟩,⟨(R Z1040 u116 116),Z5603,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1834 52),(R Z7189 u80 80),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z351 u103 103),Z4952,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1238,(R Z6138 u40 40),Z1238,Z1238⟩,⟨Z2156,(R Z7412 u80 80),Z2156,Z2156⟩,Z3433⟩,⟨⟨Z555,(R (R Z5105 u14 14) u78 78),Z555,Z555⟩,⟨Z1403,(R Z6514 u54 54),Z1403,Z1403⟩,⟨(R u45 Z2331 45),(R (R Z7648 u24 24) u55 55),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4128 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,Z5340,Z927,Z927⟩,⟨(R u93 Z1582 93),(R Z6933 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2713 113)⟩,⟨⟨Z185,Z4768,Z185,Z185⟩,⟨(R (R Z1121 u24 24) u54 54),Z5718,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7223 u55 55),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z392,Z4992,Z392,Z392⟩,⟨(R u93 Z1287 93),(R Z6274 u54 54),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u44 44),(R (R Z7436 u40 40) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3505⟩,⟨⟨Z577,(R (R Z5131 u14 14) u78 78),Z577,Z577⟩,⟨Z1427,(R Z6622 u40 40),Z1427,Z1427⟩,⟨(R u45 Z2398 45),Z7703,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4168 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z5402,Z979,Z979⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z7029 u54 54),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z247,Z4875,Z247,Z247⟩,⟨Z1146,Z5947,Z1146,Z1146⟩,⟨Z1966,(R Z7296 u80 80),Z1966,Z1966⟩,Z3320⟩,⟨⟨Z459,Z5046,Z459,Z459⟩,⟨Z1344,Z6350,Z1344,Z1344⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R (R Z7479 u54 54) u55 55) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3568⟩,⟨⟨(R Z612 u80 80),(R (R Z5160 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1452 124),Z6755,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2498 49),(R (R Z7810 u40 40) u54 54),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4265,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u52 Z1004 52),Z5520,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1762,(R Z7095 u24 24),Z1762,Z1762⟩,(R u124 Z2976 124)⟩,⟨⟨Z308,Z4922,Z308,Z308⟩,⟨Z1182,Z6034,Z1182,Z1182⟩,⟨(R (R (R u39 Z2002 39) u40 40) u55 55),Z7360,(R (R (R u39 Z2002 39) u40 40) u55 55),(R (R (R u39 Z2002 39) u40 40) u55 55)⟩,Z3363⟩,⟨⟨Z518,(R (R Z5078 u14 14) u78 78),Z518,Z518⟩,⟨Z1370,Z6414,Z1370,Z1370⟩,⟨(R u45 Z2304 45),(R Z7544 u40 40),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3613⟩,⟨⟨(R Z772 u80 80),Z5213,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),(R Z6790 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2521 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5279,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R Z6844 u55 55),Z1553,Z1553⟩,(R u49 Z2591 49)⟩,⟨⟨Z165,(R (R Z4752 u14 14) u78 78),Z165,Z165⟩,⟨(R u29 Z1056 29),Z5646,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1848,(R Z7193 u80 80),Z1848,Z1848⟩,(R u124 Z3034 124)⟩,⟨⟨Z355,Z4961,Z355,Z355⟩,⟨Z1248,(R Z6174 u80 80),Z1248,Z1248⟩,⟨(R u108 Z2166 108),(R (R Z7419 u55 55) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3463⟩,⟨⟨Z561,(R (R Z5114 u14 14) u78 78),Z561,Z561⟩,⟨Z1409,Z6535,Z1409,Z1409⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7656 u24 24) u55 55),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4143 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,Z5352,Z932,Z932⟩,⟨(R u93 Z1592 93),(R Z6944 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2726 113)⟩,⟨⟨Z190,Z4783,Z190,Z190⟩,⟨Z1131,Z5738,Z1131,Z1131⟩,⟨Z1924,Z7248,Z1924,Z1924⟩,Z3211⟩,⟨⟨(R Z401 u80 80),Z5002,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1307,(R Z6294 u80 80),Z1307,Z1307⟩,⟨Z2215,(R (R Z7445 u40 40) u80 80),Z2215,Z2215⟩,Z3530⟩,⟨⟨(R Z588 u44 44),(R (R Z5138 u14 14) u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1439 u60 60),(R Z6682 u54 54),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2420 109),(R Z7725 u54 54),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4186 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z984,Z5437,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7068 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z269 u14 14),(R (R Z4906 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1165,Z5966,Z1165,Z1165⟩,⟨Z1970,(R (R Z7303 u55 55) u80 80),Z1970,Z1970⟩,Z3326⟩,⟨⟨(R Z485 u14 14),(R (R Z5060 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1349,Z6359,Z1349,Z1349⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7489 u24 24),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5177 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1457 124),Z6768,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u113 Z2508 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4312,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,Z5527,Z1017,Z1017⟩,⟨(R u39 Z1782 39),(R Z7124 u55 55),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u39 Z320 39),Z4926,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1194,Z6050,Z1194,Z1194⟩,⟨Z2074,(R (R Z7373 u40 40) u55 55),Z2074,Z2074⟩,Z3393⟩,⟨⟨Z528,(R (R Z5087 u14 14) u78 78),Z528,Z528⟩,⟨Z1383,Z6442,Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R Z7583 u54 54),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3617⟩,⟨⟨Z782,Z5221,Z782,Z782⟩,⟨(R u93 Z1490 93),Z6795,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u52 (R u49 Z2526 49) 52),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,Z5306,Z901,Z901⟩,⟨(R u29 Z1564 29),Z6853,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2615 113)⟩,⟨⟨Z173,(R (R Z4756 u14 14) u78 78),Z173,Z173⟩,⟨(R u93 Z1083 93),Z5666,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1855 108),(R Z7200 u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3051⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4970,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1252 u120 120),(R Z6214 u54 54),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2178 108),(R (R Z7425 u24 24) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3488⟩,⟨⟨Z565,(R (R Z5118 u14 14) u78 78),Z565,Z565⟩,⟨Z1414,Z6562,Z1414,Z1414⟩,⟨(R u45 Z2383 45),(R (R Z7680 u24 24) u54 54),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4148 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z5358,Z941,Z941⟩,⟨Z1606,Z6960,Z1606,Z1606⟩,(R u126 Z2777 126)⟩,⟨⟨Z194,Z4812,Z194,Z194⟩,⟨Z1135,Z5806,Z1135,Z1135⟩,⟨Z1951,(R Z7261 u55 55),Z1951,Z1951⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z405 u80 80),Z5007,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1323,(R Z6310 u80 80),Z1323,Z1323⟩,⟨(R u108 Z2220 108),(R (R Z7453 u40 40) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3536⟩,⟨⟨Z594,(R (R Z5143 u14 14) u78 78),Z594,Z594⟩,⟨Z1444,(R Z6733 u80 80),Z1444,Z1444⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z7744 u40 40) u55 55),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4207,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,Z5449,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7072 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2933 113)⟩,⟨⟨Z289,(R (R Z4910 u14 14) u78 78),Z289,Z289⟩,⟨(R (R Z1172 u24 24) u55 55),(R Z5982 u24 24),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z1975,(R Z7320 u24 24),Z1975,Z1975⟩,Z3337⟩,⟨⟨Z501,(R (R Z5064 u14 14) u78 78),Z501,Z501⟩,⟨Z1355,(R Z6371 u40 40),Z1355,Z1355⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z7504 u24 24) u40 40),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3582⟩,⟨⟨Z745,Z5193,Z745,Z745⟩,⟨(R u29 Z1470 29),(R Z6779 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2512 113),Z3848⟩⟩,⟨⟨⟨Z139,Z4536,Z139,Z139⟩,⟨Z1023,Z5542,Z1023,Z1023⟩,⟨(R Z1813 u103 103),(R Z7173 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3018⟩,⟨⟨Z332,Z4936,Z332,Z332⟩,⟨Z1198,(R Z6070 u40 40),Z1198,Z1198⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7399 u24 24) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3413⟩,⟨⟨Z536,(R (R Z5091 u14 14) u78 78),Z536,Z536⟩,⟨Z1389,(R Z6458 u24 24),Z1389,Z1389⟩,⟨(R u109 Z2319 109),(R Z7625 u54 54),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3639⟩,⟨⟨Z786,Z5230,Z786,Z786⟩,⟨(R u93 Z1496 93),(R Z6814 u55 55),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2553 113),(R (R Z3978 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4004,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z797,Z5248,Z797,Z797⟩,⟨(R u29 Z1505 29),(R (R Z6825 u24 24) u55 55),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2558 113)⟩,⟨⟨Z158,Z4737,Z158,Z158⟩,⟨(R Z1037 u116 116),Z5593,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u52 Z1821 52),(R Z7180 u40 40),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z348 u103 103),Z4946,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1232,Z6114,Z1232,Z1232⟩,⟨Z2136,(R (R Z7407 u55 55) u80 80),Z2136,Z2136⟩,Z3428⟩,⟨⟨Z545,(R (R Z5101 u14 14) u78 78),Z545,Z545⟩,⟨Z1396,(R Z6486 u24 24),Z1396,Z1396⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7643 u24 24),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4123 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,Z5326,Z920,Z920⟩,⟨(R u29 Z1569 29),(R Z6897 u55 55),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u56 (R u52 Z2647 52) 56)⟩,⟨⟨Z181,(R (R Z4762 u14 14) u78 78),Z181,Z181⟩,⟨(R (R Z1117 u24 24) u54 54),Z5708,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,⟨Z1871,(R Z7211 u55 55),Z1871,Z1871⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩,⟨⟨Z386,Z4981,Z386,Z386⟩,⟨(R u29 Z1261 29),(R Z6246 u24 24),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2204,(R (R Z7432 u24 24) u80 80),Z2204,Z2204⟩,Z3498⟩,⟨⟨Z571,(R (R Z5127 u14 14) u78 78),Z571,Z571⟩,⟨Z1421,(R (R Z6610 u40 40) u54 54),Z1421,Z1421⟩,⟨(R u45 Z2394 45),(R Z7697 u40 40),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4163 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z5376,Z969,Z969⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7001 u40 40),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2828⟩,⟨⟨(R u65 Z232 65),Z4852,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,Z5915,Z1143,Z1143⟩,⟨Z1961,(R Z7285 u54 54),Z1961,Z1961⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u65 Z441 65),Z5028,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,(R Z6341 u80 80),Z1336,Z1336⟩,⟨Z2235,(R (R (R Z7464 u40 40) u55 55) u80 80),Z2235,Z2235⟩,Z3543⟩,⟨⟨(R u108 Z606 108),(R (R Z5156 u14 14) u78 78),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 Z1449 124),Z6750,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2492 49),(R Z7773 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4256,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u52 Z998 52),Z5510,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z1759,(R Z7080 u80 80),Z1759,Z1759⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R Z298 u78 78),(R (R Z4916 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1179,(R Z6014 u55 55),Z1179,Z1179⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z7349 u55 55),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,Z3355⟩,⟨⟨(R Z510 u78 78),(R (R Z5073 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1360,(R Z6402 u24 24),Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R (R Z7541 u40 40) u54 54),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3593⟩,⟨⟨Z767,Z5203,Z767,Z767⟩,⟨(R u29 Z1481 29),(R (R Z6785 u40 40) u80 80),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u113 Z2517 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5267,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),(R Z6835 u55 55),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u52 (R u49 Z2579 49) 52)⟩,⟨⟨Z162,Z4745,Z162,Z162⟩,⟨(R Z1041 u116 116),Z5620,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z7190 u24 24) u80 80),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z352 u103 103),Z4953,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1239,(R Z6150 u54 54),Z1239,Z1239⟩,⟨(R Z2159 u44 44),(R Z7413 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3434⟩,⟨⟨Z557,(R (R Z5108 u14 14) u78 78),Z557,Z557⟩,⟨Z1406,(R Z6518 u55 55),Z1406,Z1406⟩,⟨(R u45 Z2334 45),(R Z7650 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4138 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,Z5341,Z928,Z928⟩,⟨(R u93 Z1583 93),(R (R Z6934 u24 24) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2714 113)⟩,⟨⟨Z187,Z4769,Z187,Z187⟩,⟨Z1122,Z5720,Z1122,Z1122⟩,⟨(R u109 Z1905 109),(R (R Z7234 u24 24) u55 55),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z395,Z4993,Z395,Z395⟩,⟨(R u93 Z1292 93),(R Z6278 u55 55),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2211 u44 44),(R (R Z7440 u55 55) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3506⟩,⟨⟨Z579,(R (R Z5132 u14 14) u78 78),Z579,Z579⟩,⟨Z1430,(R (R Z6674 u54 54) u55 55),Z1430,Z1430⟩,⟨(R u109 Z2409 109),(R (R Z7708 u40 40) u55 55),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4170 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,Z5426,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7039,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z251,Z4888,Z251,Z251⟩,⟨Z1147,Z5954,Z1147,Z1147⟩,⟨Z1967,(R Z7297 u80 80),Z1967,Z1967⟩,Z3323⟩,⟨⟨Z475,(R (R Z5057 u14 14) u78 78),Z475,Z475⟩,⟨Z1345,(R Z6353 u24 24),Z1345,Z1345⟩,⟨(R u108 Z2273 108),(R (R Z7481 u54 54) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3570⟩,⟨⟨Z618,(R (R Z5164 u14 14) u78 78),Z618,Z618⟩,⟨(R u124 Z1454 124),(R Z6756 u40 40),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2505 49),(R Z7815 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4268,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u52 Z1005 52),Z5521,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1763,(R Z7109 u24 24),Z1763,Z1763⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨(R u39 Z309 39),Z4923,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1184,Z6038,Z1184,Z1184⟩,⟨(R (R u39 Z2003 39) u55 55),(R Z7362 u40 40),(R (R u39 Z2003 39) u55 55),(R (R u39 Z2003 39) u55 55)⟩,Z3373⟩,⟨⟨Z519,(R (R Z5081 u14 14) u78 78),Z519,Z519⟩,⟨Z1380,(R Z6418 u40 40),Z1380,Z1380⟩,⟨(R u45 Z2306 45),(R Z7559 u54 54),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3614⟩,⟨⟨(R Z773 u80 80),Z5215,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),(R Z6791 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2522,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4050 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5280,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z6846,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2612 113)⟩,⟨⟨Z166,(R (R Z4753 u14 14) u78 78),Z166,Z166⟩,⟨(R u93 Z1070 93),Z5654,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1849 108),(R (R Z7194 u40 40) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3037⟩,⟨⟨Z358,Z4965,Z358,Z358⟩,⟨(R Z1249 u120 120),(R Z6186 u24 24),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2174 108),(R Z7421 u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3464⟩,⟨⟨Z562,(R (R Z5115 u14 14) u78 78),Z562,Z562⟩,⟨Z1410,(R Z6538 u40 40),Z1410,Z1410⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7658 u24 24),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4144 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,Z5353,Z933,Z933⟩,⟨(R u93 Z1593 93),Z6948,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2731 u125 125)⟩,⟨⟨Z191,Z4785,Z191,Z191⟩,⟨Z1132,Z5746,Z1132,Z1132⟩,⟨Z1931,(R Z7249 u40 40),Z1931,Z1931⟩,(R Z3237 u55 55)⟩,⟨⟨Z402,Z5003,Z402,Z402⟩,⟨Z1316,(R Z6298 u80 80),Z1316,Z1316⟩,⟨(R u108 Z2217 108),(R (R Z7448 u54 54) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3531⟩,⟨⟨(R Z589 u44 44),(R (R Z5139 u14 14) u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1440,(R Z6683 u54 54),Z1440,Z1440⟩,⟨(R u109 Z2421 109),(R Z7733 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4187 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,Z5438,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7069 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2921 113)⟩,⟨⟨Z270,(R (R Z4907 u14 14) u78 78),Z270,Z270⟩,⟨(R Z1169 u24 24),(R Z5970 u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1972,(R Z7305 u80 80),Z1972,Z1972⟩,Z3328⟩,⟨⟨Z488,(R (R Z5061 u14 14) u78 78),Z488,Z488⟩,⟨Z1351,Z6362,Z1351,Z1351⟩,⟨(R u124 (R u108 Z2278 108) 124),Z7490,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3577⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5178 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1458 124),(R Z6771 u40 40),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2509 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4376,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,Z5533,Z1018,Z1018⟩,⟨(R u39 Z1783 39),(R Z7137 u40 40),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u126 Z2990 126)⟩,⟨⟨Z321,Z4928,Z321,Z321⟩,⟨Z1195,(R Z6054 u24 24),Z1195,Z1195⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7375 u40 40),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3395⟩,⟨⟨Z531,(R (R Z5088 u14 14) u78 78),Z531,Z531⟩,⟨Z1384,(R Z6450 u24 24),Z1384,Z1384⟩,⟨(R u109 Z2315 109),(R Z7584 u55 55),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3620⟩,⟨⟨Z783,Z5222,Z783,Z783⟩,⟨(R u93 Z1491 93),(R Z6798 u40 40),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2530 49),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,Z5315,Z904,Z904⟩,⟨(R u29 Z1565 29),Z6854,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2616 113)⟩,⟨⟨Z174,(R (R Z4757 u14 14) u78 78),Z174,Z174⟩,⟨Z1091,Z5674,Z1091,Z1091⟩,⟨Z1857,Z7202,Z1857,Z1857⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4974,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1253 u120 120),(R Z6217 u55 55),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2182,(R (R (R Z7426 u24 24) u40 40) u80 80),Z2182,Z2182⟩,Z3489⟩,⟨⟨Z566,(R (R Z5120 u14 14) u78 78),Z566,Z566⟩,⟨Z1415,(R Z6570 u40 40),Z1415,Z1415⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7688,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4150 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,Z5362,Z959,Z959⟩,⟨(R u64 Z1616 64),(R (R Z6974 u24 24) u40 40),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u126 Z2778 126)⟩,⟨⟨(R u1 Z195 1),Z4815,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,Z5810,Z1137,Z1137⟩,⟨Z1953,Z7263,Z1953,Z1953⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z406,Z5011,Z406,Z406⟩,⟨Z1327,(R Z6314 u80 80),Z1327,Z1327⟩,⟨(R u108 Z2223 108),(R (R Z7456 u54 54) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3538⟩,⟨⟨(R u108 Z595 108),(R (R Z5147 u14 14) u78 78),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1445,(R Z6736 u24 24),Z1445,Z1445⟩,⟨(R u108 Z2466 108),(R Z7745 u40 40),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4215,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,Z5459,Z991,Z991⟩,⟨Z1712,(R Z7073 u80 80),Z1712,Z1712⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4911 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1173 u24 24) u55 55),Z5986,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z1976,(R Z7332 u24 24),Z1976,Z1976⟩,Z3339⟩,⟨⟨(R Z506 u78 78),(R (R Z5066 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1356,(R Z6382 u54 54),Z1356,Z1356⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z7514 u40 40),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3585⟩,⟨⟨Z746,Z5195,Z746,Z746⟩,⟨(R u29 Z1473 29),(R Z6780 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2513 113),Z3854⟩⟩,⟨⟨⟨Z141,Z4587,Z141,Z141⟩,⟨Z1026,Z5580,Z1026,Z1026⟩,⟨(R Z1814 u103 103),Z7174,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z3020 u60 60)⟩,⟨⟨Z334,Z4939,Z334,Z334⟩,⟨Z1199,(R Z6081 u54 54),Z1199,Z1199⟩,⟨(R Z2082 u120 120),(R Z7400 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3417⟩,⟨⟨Z537,(R (R Z5092 u14 14) u78 78),Z537,Z537⟩,⟨Z1390,(R (R Z6462 u24 24) u40 40),Z1390,Z1390⟩,⟨(R u109 Z2321 109),(R Z7633 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3641⟩,⟨⟨Z787,Z5235,Z787,Z787⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6818 u24 24),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2554 113),(R (R Z3980 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24843 ok24843)
