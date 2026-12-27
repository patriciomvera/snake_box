import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s15007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130538759688732742) (lf 57349) (lf 57349)) (lf 44535120453641) (lf 2007157) (lf 819754099167117364)) (node (node (lf 5033287691) (lf 8559964868217642598414) (lf 5033287691) (lf 5033287691)) (lf 1728659) (lf 114852565098911132447113276) (lf 14362001454)) (node (node (lf 352291) (lf 130851950936086) (lf 352291) (lf 352291)) (lf 1826911) (lf 3211577) (lf 1008906378532012078)) (node (lf 65424633258023) (lf 7449944167) (lf 3539325) (lf 1130531059751780372))) (node (node (node (lf 1597579) (lf 1130534363923857512) (lf 1597579) (lf 1597579)) (lf 128106595147973) (lf 2023543) (lf 360464)) (node (node (lf 44531361898509) (lf 972855590743638030) (lf 44531361898509) (lf 44531361898509)) (lf 65426915254343) (lf 3293443) (lf 139650191573046)) (node (node (lf 15503515783) (lf 13153894456) (lf 15503515783) (lf 15503515783)) (lf 1585320401457348696) (lf 3342663) (lf 1008906379606097974)) (node (lf 417835) (lf 16577781959) (lf 100066497314832) (lf 1130538756467507222))) (node (node (node (lf 10000375941) (lf 76974940848136) (lf 10000375941) (lf 10000375941)) (lf 15906513093) (lf 9372063017957968363702) (lf 10469359644)) (node (node (lf 118209782210711) (lf 129751902421006) (lf 118209782210711) (lf 118209782210711)) (lf 9076798002144061571270) (lf 3375389) (lf 16912449648)) (node (node (lf 11068316684945203691532) (lf 129755526299716) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1876163) (lf 3440993) (lf 1130517864806744072)) (node (lf 8523341871) (lf 7449976939) (lf 12215148598) (lf 1130537658029604902))) (node (node (node (lf 13355786375) (lf 114358336749576) (lf 13355786375) (lf 13355786375)) (lf 122059750949006) (lf 136905775554777) (lf 10604118046)) (node (node (lf 10478164998020038606860) (lf 107762206408726) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 16711885001) (lf 3211559) (lf 8265105202209998159902)) (node (node (lf 31339638579237) (lf 127557845188696) (lf 31339638579237) (lf 31339638579237)) (lf 7047258149) (lf 3408241) (lf 16845471756)) (node (lf 1613957) (lf 69826438291503) (lf 89620667007004) (lf 1130517868833275972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130533262801600592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 48933703852101) (lf 13724918087124272316468) (lf 1116991674574110772)) (node (node (lf 24740957921293) (lf 7305649321597894688782) (lf 24740957921293) (lf 24740957921293)) (lf 16443400389) (lf 2089087) (lf 16912449582)) (node (node (lf 1400995) (lf 11006312484) (lf 1400995) (lf 1400995)) (lf 8523604055) (lf 3473723) (lf 1117015860944044078)) (node (lf 135801968418983) (lf 7986864231) (lf 3473791) (lf 1130538756333289492))) (node (node (node (lf 1089541) (lf 16846225512) (lf 1089541) (lf 1089541)) (lf 128107668906183) (lf 69826975162455) (lf 13422362640)) (node (node (lf 1543675923) (lf 7674728318260832927758) (lf 1543675923) (lf 1543675923)) (lf 65426780905495) (lf 3514795) (lf 136352864600136)) (node (node (lf 1368201) (lf 1107999865461932088) (lf 1368201) (lf 1368201)) (lf 15101321433) (lf 3424599) (lf 9371954913417183887446)) (node (lf 2056371) (lf 1908841) (lf 138549404860432) (lf 747687708499165220))) (node (node (node (lf 13221666949) (lf 90169080578056) (lf 13221666949) (lf 13221666949)) (lf 13960249484) (lf 9372058511608756486326) (lf 117658213859356)) (node (node (lf 963870386419851410) (lf 9932570644) (lf 963870386419851410) (lf 963870386419851410)) (lf 1777753) (lf 3522845) (lf 139654889193596)) (node (node (lf 61026049777679) (lf 114362497499206) (lf 61026049777679) (lf 61026049777679)) (lf 1892547) (lf 3539297) (lf 1130534357481406472)) (node (lf 614467) (lf 1126030764565946538) (lf 14362001475) (lf 138001863180344))) (node (node (node (lf 11208417415) (lf 135249057988616) (lf 11208417415) (lf 11208417415)) (lf 62128917192777) (lf 1121531563521933528) (lf 376876)) (node (node (lf 10551960982613777399830) (lf 8781541974282720559126) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1007711) (lf 3375405) (lf 1008893185466564638)) (node (node (lf 64325255864357) (lf 135255903092846) (lf 64325255864357) (lf 64325255864357)) (lf 7852564517) (lf 3277173) (lf 1107970730014720014)) (node (lf 12027736550504384708614) (lf 62129856946281) (lf 1134996726765027356) (lf 1130534361507938372)))) (node (node (node (node (lf 1335429) (lf 1130533263338471512) (lf 1335429) (lf 1335429)) (lf 48933166948361) (lf 139104933028021) (lf 109964249923656)) (node (node (lf 25839664226311) (lf 7305658328797149446158) (lf 25839664226311) (lf 25839664226311)) (lf 16443449493) (lf 115457101795695841518534718) (lf 123157382692916)) (node (node (lf 10773348927598900822020) (lf 118758262374436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1843423) (lf 3547567) (lf 9150404814656219037748)) (node (lf 135252212596886) (lf 6912794663) (lf 548880) (lf 137998776074262))) (node (node (node (lf 4630585349) (lf 1130537662861443182) (lf 4630585349) (lf 4630585349)) (lf 128107668906181) (lf 140204444672231) (lf 16643981328)) (node (node (lf 14161207443) (lf 8781541969884674048014) (lf 14161207443) (lf 14161207443)) (lf 122610110881991) (lf 3260681) (lf 14362214486)) (node (node (lf 1908901) (lf 16375513144) (lf 1908901) (lf 1908901)) (lf 843877) (lf 3359067) (lf 9298276029010826690656)) (node (lf 8389107765) (lf 13282196222757368004680) (lf 13087506460) (lf 1130511269750145062))) (node (node (node (lf 1543577607) (lf 7305793433487435923464) (lf 1543577607) (lf 1543577607)) (lf 14966988999) (lf 66528440295513) (lf 138548935098396)) (node (node (lf 253979) (lf 90170020102166) (lf 253979) (lf 253979)) (lf 66526963769417) (lf 3473695) (lf 1134992876326748188)) (node (node (lf 11142328850567594852366) (lf 135253218738246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1925283) (lf 3178857) (lf 16845438984)) (node (lf 1728707) (lf 68726792429613) (lf 917571) (lf 138004279394360))) (node (node (node (lf 40133315338247) (lf 108861046964236) (lf 40133315338247) (lf 40133315338247)) (lf 1513271053890756680) (lf 1040507) (lf 15033172012)) (node (node (lf 999886538786652302) (lf 8560226081394077073430) (lf 999886538786652302) (lf 999886538786652302)) (lf 2056415) (lf 3359023) (lf 123151745138732)) (node (lf 134152566751396) (lf 15638241477) (lf 3449251) (lf 698140415546802196)) (node (lf 8486466154191170060422) (lf 1657386792662171728) (lf 1008913529518686238) (lf 16845930564)))) (node (node (node (node (lf 1335431) (lf 14496784472) (lf 1335431) (lf 1335431)) (lf 57729796874249) (lf 139104664461493) (lf 1008923970718318659)) (node (node (lf 10671480971) (lf 8781397854696597929998) (lf 10671480971) (lf 10671480971)) (lf 134154915823764) (lf 140204511707358) (lf 109963377180726)) (node (node (lf 1368103) (lf 108862791794726) (lf 1368103) (lf 1368103)) (lf 2089183) (lf 3342661) (lf 9371954894725486215220)) (node (lf 1405189058262908980) (lf 15638257831) (lf 10939105296) (lf 1130531059885998102))) (node (node (node (lf 4630814725) (lf 16375832692) (lf 4630814725) (lf 4630814725)) (lf 8560262142083443769540) (lf 140204310421687) (lf 138546787516432)) (node (node (lf 1237015) (lf 9076734911060837531662) (lf 1237015) (lf 1237015)) (lf 135804116164807) (lf 3408145) (lf 15033303136)) (node (node (lf 3154485291) (lf 8560226106682844512324) (lf 3154485291) (lf 3154485291)) (lf 106994141370981130044981282) (lf 3539291) (lf 1130494775062216712)) (node (lf 4228309039) (lf 16712016103) (lf 548910) (lf 1130522264866586662))) (node (node (node (lf 4764917767) (lf 7674737322161552801800) (lf 4764917767) (lf 4764917767)) (lf 16040730767) (lf 66528306077753) (lf 98966650126366)) (node (node (lf 1269899) (lf 936831191234314262) (lf 1269899) (lf 1269899)) (lf 16711885015) (lf 3195173) (lf 963857187447619614)) (node (node (lf 12282405043) (lf 9076843033735778336848) (lf 12282405043) (lf 12282405043)) (lf 1876069) (lf 3342697) (lf 1130533258238197772)) (node (lf 1459221259480481796) (lf 138554371817700) (lf 16913031292) (lf 138005219033144))) (node (node (node (lf 1188989885118226438) (lf 6124994650483552600078) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 15101206729) (lf 2056427) (lf 17046683692)) (node (node (lf 1843357) (lf 114359276273686) (lf 1843357) (lf 1843357)) (lf 137453853360282) (lf 3277107) (lf 1144037459110920236)) (node (lf 31339772796967) (lf 16443547845) (lf 3391869) (lf 137998641856532)) (node (lf 57729259987013) (lf 16443662547) (lf 138549404860460) (lf 1130531063107223622))))) (node (node (node (node (node (lf 155653) (lf 13288824902) (lf 155653) (lf 155653)) (lf 57730333745223) (lf 68727329415221) (lf 900818892459933748)) (node (node (lf 9597722763) (lf 8781325797102559870990) (lf 9597722763) (lf 9597722763)) (lf 14564352197) (lf 16980590836) (lf 15033172014)) (node (node (lf 417827) (lf 134150485868566) (lf 417827) (lf 417827)) (lf 6510338135) (lf 3277113) (lf 1008916274136809518)) (node (lf 65424633159703) (lf 7986815079) (lf 3359103) (lf 1130533258775068692))) (node (node (node (lf 1335443) (lf 1130537662458789992) (lf 1335443) (lf 1335443)) (lf 110514274869385) (lf 69827109511255) (lf 376848)) (node (node (lf 44531361898505) (lf 1044913185855307790) (lf 44531361898505) (lf 44531361898505)) (lf 48934106488855) (lf 3416479) (lf 117661166649416)) (node (node (lf 1035927981061849222) (lf 13288128568) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1585320401457348688) (lf 3244363) (lf 9371954895824997842998)) (node (lf 94905178124558540946620442) (lf 16577781927) (lf 109964249595920) (lf 10403102742))) (node (node (node (lf 11074117765) (lf 6124994647185017716744) (lf 11074117765) (lf 11074117765)) (lf 14027366541) (lf 9372063017957968232630) (lf 98966515908636)) (node (node (lf 118209782145159) (lf 130851414065166) (lf 118209782145159) (lf 118209782145159)) (lf 8191327264458147414166) (lf 3391773) (lf 17046683760)) (node (node (lf 11068532865973856059428) (lf 134153572876356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1876131) (lf 3473761) (lf 1130522262853320712)) (node (lf 8523341855) (lf 16040960235) (lf 12214362166) (lf 1130538757541249062))) (node (node (node (lf 10134610055) (lf 118756383326216) (lf 10134610055) (lf 10134610055)) (lf 130856783577230) (lf 136905775456473) (lf 136350046027806)) (node (node (lf 10537312397) (lf 7674737329858134196246) (lf 10537312397) (lf 10537312397)) (lf 1117015867454570696) (lf 3260711) (lf 963857189192777758)) (node (node (lf 29140480991253) (lf 134154915053656) (lf 29140480991253) (lf 29140480991253)) (lf 7852630117) (lf 3457393) (lf 747682759824424974)) (node (lf 1630279) (lf 17114718443) (lf 89620667023388) (lf 1130522266879852612)))) (node (node (node (node (lf 1106053) (lf 13959913552) (lf 1106053) (lf 1106053)) (lf 57729796874309) (lf 16980549875) (lf 1116999922052169780)) (node (node (lf 85771370446980) (lf 7674584203072756809742) (lf 85771370446980) (lf 85771370446980)) (lf 14161584277) (lf 14093884496544902529086) (lf 17046683694)) (node (node (lf 1466531) (lf 107763145932836) (lf 1466531) (lf 1466531)) (lf 6376054815) (lf 3506491) (lf 1135030259721961518)) (node (lf 135801968320663) (lf 7449927751) (lf 3506559) (lf 16845537300))) (node (node (node (lf 872488965) (lf 1130534364192292972) (lf 872488965) (lf 872488965)) (lf 119310502125705) (lf 69826975031351) (lf 14362001424)) (node (node (lf 3422724115) (lf 7674737325460087685134) (lf 3422724115) (lf 3422724115)) (lf 103367511432038939215151174) (lf 3383707) (lf 138551887888456)) (node (node (lf 1908903) (lf 13959299128) (lf 1908903) (lf 1908903)) (lf 15101321425) (lf 3490135) (lf 1117015860944175200)) (node (lf 2056347) (lf 66528037642313) (lf 138551552344080) (lf 11007123492))) (node (node (node (lf 13221798021) (lf 7305658325498614562824) (lf 13221798021) (lf 13221798021)) (lf 129756332327052) (lf 2039929) (lf 123155772080156)) (node (node (lf 963870385950048390) (lf 114359142055956) (lf 963870385950048390) (lf 963870385950048390)) (lf 53332287348809) (lf 3359007) (lf 711654506118758428)) (node (node (lf 11142112669538808283150) (lf 118760544075846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1892515) (lf 3195235) (lf 1130537656016338952)) (node (lf 680003) (lf 1941613) (lf 15033172035) (lf 138001997414456))) (node (node (node (lf 13355901063) (lf 82472767504396) (lf 13355901063) (lf 13355901063)) (lf 53331750363153) (lf 136905708339416) (lf 12080021548)) (node (node (lf 10551960982613777399822) (lf 9076689879462610255894) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 778267) (lf 3391789) (lf 9150593953745941037086)) (node (lf 64325255864341) (lf 6778560549) (lf 3342709) (lf 1130538755930636302)) (node (lf 14430052551) (lf 62129856913489) (lf 1144003926019784732) (lf 1130538759554515012)))) (node (node (node (node (lf 1597573) (lf 1130534362850115672) (lf 1597573) (lf 1597573)) (lf 57729259970569) (lf 136905641205941) (lf 1135017065582231619)) (node (node (lf 25840603766799) (lf 7674593210272011567118) (lf 25840603766799) (lf 25840603766799)) (lf 16443285653) (lf 140204310388959) (lf 12080513076)) (node (node (lf 12148056197) (lf 11140530214) (lf 12148056197) (lf 12148056197)) (lf 17114603743) (lf 3178821) (lf 9150485879449511854132)) (node (lf 1107986125593821334) (lf 16040927463) (lf 1597456) (lf 1130511268676403222))) (node (node (node (lf 2483134469) (lf 1130538762373087342) (lf 2483134469) (lf 2483134469)) (lf 119310502109321) (lf 140204444672215) (lf 16912449552)) (node (node (lf 1220629) (lf 9076689875064563744782) (lf 1220629) (lf 1220629)) (lf 135804250415303) (lf 3293449) (lf 136353804124246)) (node (node (lf 15637717129) (lf 7674737355146901635140) (lf 15637717129) (lf 15637717129)) (lf 942181) (lf 3391835) (lf 9372081019704308629600)) (node (lf 4094009373) (lf 13282196226605860044872) (lf 10603749406) (lf 1130512369261789222))) (node (node (node (lf 2617319431) (lf 7674728314962298044424) (lf 2617319431) (lf 2617319431)) (lf 16040730823) (lf 66528440295481) (lf 139648446742556)) (node (node (lf 1286299) (lf 7305658333195195957270) (lf 1286299) (lf 1286299)) (lf 1549304248486510664) (lf 3490079) (lf 86864505962526)) (node (node (lf 1466419) (lf 8560262142076933308496) (lf 1466419) (lf 1466419)) (lf 1990851) (lf 3211625) (lf 1130484879725854732)) (node (lf 1613893) (lf 13429734148749317144620) (lf 1597552) (lf 138004547862584))) (node (node (node (lf 1188959098322862084) (lf 118756651761676) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1513262256791027728) (lf 2072827) (lf 917548)) (node (node (lf 1302685) (lf 8781587010278994346006) (lf 1302685) (lf 1302685)) (lf 1826971) (lf 3408175) (lf 1008906378532012076)) (node (lf 134152566751380) (lf 16443613413) (lf 3187075) (lf 1130485979774369812)) (node (lf 1646665) (lf 1657386792662138960) (lf 10939121708) (lf 936857584546742342)))) (node (node (node (node (lf 1597575) (lf 14496522328) (lf 1597575) (lf 1597575)) (lf 57730333745161) (lf 16980549813) (lf 1135024762163740739)) (node (node (lf 10671480967) (lf 9076545759876487626766) (lf 10671480967) (lf 10671480967)) (lf 134154513055892) (lf 1148555360443678942) (lf 123157516910646)) (node (node (lf 10847144907794593103878) (lf 114360350015526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1826975) (lf 3162439) (lf 7896107283534492270646)) (node (lf 171531867463734) (lf 16577847527) (lf 13086588944) (lf 1130533258909286422))) (node (node (node (lf 9463472261) (lf 16846323828) (lf 9463472261) (lf 9463472261)) (lf 7969930299079227113608) (lf 140204310323383) (lf 139646433361936)) (node (node (lf 47830836371475) (lf 8560262105793049591822) (lf 47830836371475) (lf 47830836371475)) (lf 118211661586583) (lf 3457297) (lf 138553498501216)) (node (node (lf 128654337392778) (lf 114362363281476) (lf 128654337392778) (lf 128654337392778)) (lf 1892581) (lf 3318163) (lf 137997836550152)) (node (lf 4228309023) (lf 16712016101) (lf 1597486) (lf 1130531060959739942))) (node (node (node (lf 4765048839) (lf 8560181037701221892104) (lf 4765048839) (lf 4765048839)) (lf 14966907023) (lf 66528305946681) (lf 109961766567966)) (node (node (lf 1286173) (lf 10066788374) (lf 1286173) (lf 1286173)) (lf 123709622509769) (lf 3260709) (lf 8264961087021922041886)) (node (node (lf 16308936883) (lf 127557308317776) (lf 16308936883) (lf 16308936883)) (lf 7315726437) (lf 3244397) (lf 1130537656284774412)) (node (lf 1646789) (lf 1957999) (lf 17046683715) (lf 1269816))) (node (node (node (lf 1188989885118226436) (lf 675618013189423118) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 15101206729) (lf 14020088513050675347516) (lf 12080021550)) (node (node (lf 15033680028) (lf 118757322850326) (lf 15033680028) (lf 15033680028)) (lf 8389402717) (lf 3424567) (lf 138546787516460)) (node (lf 31339772698647) (lf 16443547813) (lf 3416479) (lf 1130512368053829652)) (node (lf 40136939708425) (lf 16577880275) (lf 100060054863918) (lf 1130533262130511942))))) (node (node (node (node (node (lf 286727) (lf 16845946950) (lf 286727) (lf 286727)) (lf 48933166964745) (lf 68727597867061) (lf 900827139937992756)) (node (node (lf 11476787339) (lf 9076473702282449567758) (lf 11476787339) (lf 11476787339)) (lf 16443449555) (lf 16980590828) (lf 917550)) (node (node (lf 1351843) (lf 135249997512726) (lf 1351843) (lf 1351843)) (lf 8523620447) (lf 3359035) (lf 1008923970718318638)) (node (lf 93696104730989123407855638) (lf 7047274567) (lf 3383707) (lf 1130534358286712852))) (node (node (node (lf 1597587) (lf 1130538761970434152) (lf 1597587) (lf 1597587)) (lf 119311039013063) (lf 66528440148023) (lf 12080021520)) (node (node (lf 44531361882121) (lf 9529917454) (lf 44531361882121) (lf 44531361882121)) (lf 65426915254295) (lf 3449251) (lf 123158724870216)) (node (node (lf 1368229) (lf 972891874627551288) (lf 1368229) (lf 1368229)) (lf 1585320401457315920) (lf 3178833) (lf 963880278936961096)) (node (lf 1466539) (lf 15503777959) (lf 123156241842192) (lf 10067337238))) (node (node (node (lf 13221601413) (lf 7305586267904576503816) (lf 13221601413) (lf 13221601413)) (lf 15906414733) (lf 9150697582724241866934) (lf 100066027552796)) (node (node (lf 819742003734659206) (lf 134149948997646) (lf 819742003734659206) (lf 819742003734659206)) (lf 9076798002144061571222) (lf 3473693) (lf 138555109113976)) (node (node (lf 11068532865973856059404) (lf 8560226107782356140102) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1925351) (lf 3490145) (lf 1130531058946473992)) (node (lf 565315) (lf 15906726059) (lf 13422362691) (lf 11141341222))) (node (node (node (lf 11208351879) (lf 127552476479496) (lf 11208351879) (lf 11208351879)) (lf 130856783495310) (lf 136905641238745) (lf 138549069316126)) (node (node (lf 86321998758028) (lf 8560181045397803286550) (lf 86321998758028) (lf 86321998758028)) (lf 778333) (lf 3309863) (lf 9150548917749667250206)) (node (node (lf 64324987412517) (lf 135255500439656) (lf 64324987412517) (lf 64324987412517)) (lf 7315693605) (lf 3482023) (lf 1130494775464869902)) (node (lf 12027736542807803314182) (lf 17114718439) (lf 1008895937198424092) (lf 1130531062973005892)))) (node (node (node (node (lf 1138821) (lf 16846028880) (lf 1138821) (lf 1138821)) (lf 44535120437257) (lf 139104664576181) (lf 1144021519816441908)) (node (node (lf 1171471) (lf 747675607227482126) (lf 1171471) (lf 1171471)) (lf 16443449541) (lf 14093884496544902398014) (lf 100067638165556)) (node (node (lf 1351717) (lf 108862657576996) (lf 1351717) (lf 1351717)) (lf 8523603999) (lf 3522875) (lf 1144037459110920238)) (node (lf 100617260679318) (lf 7986798663) (lf 3539327) (lf 738675561106538518))) (node (node (node (lf 1409359877) (lf 1130537662727225452) (lf 1409359877) (lf 1409359877)) (lf 128106595147913) (lf 113038991888536552793096246) (lf 15033171984)) (node (node (lf 10134659219) (lf 8560181040999756775438) (lf 10134659219) (lf 10134659219)) (lf 119311441748167) (lf 3178761) (lf 139651399532616)) (node (node (lf 15637733513) (lf 14496235576) (lf 15637733513) (lf 15637733513)) (lf 15101272273) (lf 3539287) (lf 1135030259722092640)) (node (lf 137450900242586) (lf 13282196226605860044900) (lf 139648916504592) (lf 16845668388))) (node (node (node (lf 1105927) (lf 91268592222216) (lf 1105927) (lf 1105927)) (lf 15839395980) (lf 66528440393833) (lf 10469900316)) (node (node (lf 963870386419851398) (lf 7305649325995941199894) (lf 963870386419851398) (lf 963870386419851398)) (lf 66526963769431) (lf 3408159) (lf 900805694897848348)) (node (node (lf 11142328850567594852390) (lf 127556637229126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1990891) (lf 3228003) (lf 1130538755527983112)) (node (lf 1614019) (lf 68727060930661) (lf 15033983072) (lf 138002668585016))) (node (node (node (lf 13356032135) (lf 91268860657676) (lf 13356032135) (lf 13356032135)) (lf 62127843385361) (lf 136905574121688) (lf 13422362668)) (node (node (lf 10671546511) (lf 108861718052886) (lf 10671546511) (lf 10671546511)) (lf 104576584825608356753915930) (lf 3457325) (lf 9298167906335885885470)) (node (lf 134702322458773) (lf 15906709733) (lf 3252619) (lf 10403037198)) (node (lf 15503794375) (lf 62129722695761) (lf 89620801224734) (lf 13154607172)))) (node (node (node (node (lf 1138823) (lf 1130537661385048152) (lf 1138823) (lf 1138823)) (lf 57730333810761) (lf 16712114357) (lf 1135017070347386952)) (node (node (lf 25840603750407) (lf 7969741115451901263886) (lf 25840603750407) (lf 25840603750407)) (lf 134154915823812) (lf 140204511772910) (lf 138550545711156)) (node (node (lf 15369412773) (lf 107763280150566) (lf 15369412773) (lf 15369412773)) (lf 1827031) (lf 3195205) (lf 1008905280094470196)) (node (lf 66524279136309) (lf 16577798375) (lf 89620666875920) (lf 1130512368188047382))) (node (node (node (lf 4630618117) (lf 16846274670) (lf 4630618117) (lf 4630618117)) (lf 128107668971721) (lf 140204444672183) (lf 17046683664)) (node (node (lf 12147990677) (lf 8560226076996030562318) (lf 12147990677) (lf 12147990677)) (lf 119311441649815) (lf 3326217) (lf 138552827412566)) (node (node (lf 1908873) (lf 8560181070686570725444) (lf 1908873) (lf 1908873)) (lf 827427) (lf 3440987) (lf 1130484879457419272)) (node (lf 8389107757) (lf 13282196226605860028488) (lf 1335340) (lf 936839992360697894))) (node (node (node (lf 4764803079) (lf 8560172030501967134728) (lf 4764803079) (lf 4764803079)) (lf 14027382927) (lf 66528440164409) (lf 10603560990)) (node (node (lf 1302683) (lf 7674593214670058078230) (lf 1302683) (lf 1302683)) (lf 15101272279) (lf 3522847) (lf 1008893184392396830)) (node (node (lf 3691421747) (lf 9076770976141740277840) (lf 3691421747) (lf 3691421747)) (lf 1990819) (lf 3260777) (lf 1130494775330652172)) (node (lf 11953940559313576148996) (lf 16980484331) (lf 16643981379) (lf 138004682096696))) (node (node (node (lf 9740205138888510980100) (lf 7674512145478718750734) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1712329) (lf 2089211) (lf 16643981356)) (node (node (lf 15100797085) (lf 9002947939163911618582) (lf 15100797085) (lf 15100797085)) (lf 2056403) (lf 3457327) (lf 123152819290156)) (node (lf 134152566636692) (lf 15906676933) (lf 3219847) (lf 747682760227078164)) (node (lf 44535120453701) (lf 7986913395) (lf 109964249595948) (lf 1130517868967493702)))) (node (node (node (node (lf 1204363) (lf 16846094424) (lf 1204363) (lf 1204363)) (lf 114912455614661) (lf 16443547829) (lf 10469212176)) (node (node (lf 86871016292486) (lf 891790796243009550) (lf 86871016292486) (lf 86871016292486)) (lf 134154915709076) (lf 3219847) (lf 12214730806)) (node (node (lf 10847144912192639614982) (lf 118758396592166) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 17114587295) (lf 3211591) (lf 8265105215404137693238)) (node (lf 171531867463732) (lf 16040911047) (lf 10939121680) (lf 1130534358420930582))) (node (node (node (lf 10000343173) (lf 16510050422) (lf 10000343173) (lf 10000343173)) (lf 8560226109437932765320) (lf 140204310192311) (lf 86871887822876)) (node (node (lf 47832447049751) (lf 118756785979406) (lf 47832447049751) (lf 47832447049751)) (lf 122609976533143) (lf 3522833) (lf 139653010145376)) (node (node (lf 24741897609229) (lf 118760409858116) (lf 24741897609229) (lf 24741897609229)) (lf 1925349) (lf 3375457) (lf 1130511267736879112)) (node (lf 8523341879) (lf 15638241481) (lf 12080930868) (lf 1130533259983028262))) (node (node (node (lf 9597689991) (lf 108860778528776) (lf 9597689991) (lf 9597689991)) (lf 16040648847) (lf 66527500640313) (lf 117658348077086)) (node (node (lf 10478020865789331144716) (lf 7305793441184017317910) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 15101272265) (lf 3309861) (lf 7896107270340352737310)) (node (node (lf 8929043885775664726162) (lf 134154378182736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7852597349) (lf 3285391) (lf 1130538755796418572)) (node (lf 15369576645) (lf 69826572574767) (lf 17047249022) (lf 2056248))) (node (node (node (lf 109960357789828) (lf 7674521152677973508110) (lf 109960357789828) (lf 109960357789828)) (lf 1761491) (lf 14020088513050675216444) (lf 12214255662)) (node (node (lf 303139) (lf 127553416003606) (lf 303139) (lf 303139)) (lf 6510321693) (lf 3522871) (lf 1008905279020367918)) (node (lf 65424767508519) (lf 15369543845) (lf 3473789) (lf 1130517865612050452)) (node (lf 48933703852103) (lf 16577880243) (lf 10939662382) (lf 1130534361642156102))))) (node (node (node (node (node (lf 548871) (lf 1130531063778312272) (lf 548871) (lf 548871)) (lf 57729259986953) (lf 68727329300533) (lf 963877534721294388)) (node (node (lf 1155085) (lf 82472901722126) (lf 1155085) (lf 1155085)) (lf 14564352149) (lf 139105000128748) (lf 16643981358)) (node (node (lf 1368227) (lf 91270471270436) (lf 1368227) (lf 1368227)) (lf 6510338079) (lf 3391803) (lf 123152819290158)) (node (lf 100617327796375) (lf 7047274535) (lf 3408255) (lf 1130537656821645332))) (node (node (node (lf 7158066364012550996100) (lf 15570526312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 128107132035271) (lf 69826975260759) (lf 12214255632)) (node (node (lf 1225023080250851340) (lf 7305793436785970806798) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 65426781003799) (lf 3482023) (lf 13422690376)) (node (node (lf 15637733541) (lf 1044949469739221048) (lf 15637733541) (lf 15637733541)) (lf 1585320401323098192) (lf 3408215) (lf 1008923971792142422)) (node (lf 1466523) (lf 9076870068535266164902) (lf 13087146000) (lf 16845553686))) (node (node (node (lf 11074183301) (lf 82472499068936) (lf 11074183301) (lf 11074183301)) (lf 15839396036) (lf 9372063017957162926262) (lf 109961632350236)) (node (node (lf 963857191810515078) (lf 7674521155976508391444) (lf 963857191810515078) (lf 963857191810515078)) (lf 9076798001593970114710) (lf 3490077) (lf 139654620758136)) (node (node (lf 25841409253391) (lf 8781587036667273412678) (lf 25841409253391) (lf 25841409253391)) (lf 1990887) (lf 3514795) (lf 1130533257969762312)) (node (lf 581699) (lf 16040943787) (lf 13423370312) (lf 16845684774))) (node (node (node (lf 13355835527) (lf 134149546344456) (lf 13355835527) (lf 13355835527)) (lf 1712209) (lf 136905708437720) (lf 139648580960286)) (node (node (lf 1302559) (lf 8707754997987748134934) (lf 1302559) (lf 1302559)) (lf 761939) (lf 3326247) (lf 9371909846634584522782)) (node (node (lf 31339638464533) (lf 135255768875116) (lf 31339638464533) (lf 31339638464533)) (lf 7852564549) (lf 3195253) (lf 1130531059349127182)) (node (lf 98531217821732469624815622) (lf 139654017663206) (lf 89620667564060) (lf 1130533261996294212)))) (node (node (node (node (lf 1204357) (lf 1130531064315183192) (lf 1204357) (lf 1204357)) (lf 57730333745221) (lf 16980582645) (lf 900819991971561526)) (node (node (lf 17043571204107) (lf 7231871352502177021966) (lf 17043571204107) (lf 17043571204107)) (lf 14564237461) (lf 14093884496544365527102) (lf 117659824472116)) (node (node (lf 10773348923200854310916) (lf 114360215797796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15101321431) (lf 3350935) (lf 7896026217641687826484)) (node (lf 135252212596902) (lf 7986798631) (lf 1335312) (lf 1130494776001740822))) (node (node (node (lf 2483101701) (lf 16846258284) (lf 2483101701) (lf 2483101701)) (lf 119311039013061) (lf 140204444672243) (lf 917520)) (node (node (lf 12013707411) (lf 8707754993589701623822) (lf 12013707411) (lf 12013707411)) (lf 119311441748119) (lf 3211529) (lf 123159664394326)) (node (node (lf 1351817) (lf 15838576696) (lf 1351817) (lf 1351817)) (lf 123709958062288) (lf 3178841) (lf 1144037459111051360)) (node (lf 4094074925) (lf 13282160193960349040712) (lf 10469531676) (lf 137999849816102))) (node (node (node (lf 1006706695) (lf 9127264264) (lf 1006706695) (lf 1006706695)) (lf 15839297676) (lf 66528440393785) (lf 136349911810076)) (node (node (lf 237595) (lf 7674584207470803320854) (lf 237595) (lf 237595)) (lf 66526426882121) (lf 3440927) (lf 963856089681149980)) (node (node (lf 11142328842320922066958) (lf 134153707094086) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1925315) (lf 3260771) (lf 10402988040)) (node (lf 1630403) (lf 68727060930605) (lf 917539) (lf 138003205521464))) (node (node (node (lf 1122313) (lf 9395699724) (lf 1122313) (lf 1122313)) (lf 62128917192721) (lf 1024123) (lf 14362001452)) (node (node (lf 14966579351) (lf 7969930271034297679894) (lf 14966579351) (lf 14966579351)) (lf 1827027) (lf 3506477) (lf 9371954882630858309662)) (node (lf 99517749035156) (lf 16443580645) (lf 3277175) (lf 16845488142)) (node (lf 14430036103) (lf 1657386792662171752) (lf 963857187447791646) (lf 13154345028)))) (node (node (node (node (lf 1204359) (lf 1130538760896692312) (lf 1204359) (lf 1204359)) (lf 48933703852041) (lf 16980549861) (lf 1144024269602144328)) (node (node (lf 9961376916589078724614) (lf 8560036925811680657422) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 118761350267028) (lf 140204511772894) (lf 139650057355316)) (node (node (lf 1026919682161262724) (lf 7674737338654227218470) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 17114587351) (lf 3293509) (lf 9150593965840568942644)) (node (lf 171527639580724) (lf 15638257863) (lf 89620801110032) (lf 1130522263792844822))) (node (node (node (lf 2483200005) (lf 1130538762775740532) (lf 2483200005) (lf 2483200005)) (lf 128107668906121) (lf 136905775308983) (lf 86864505847824)) (node (node (lf 810733704834072708) (lf 9002947934765865107470) (lf 810733704834072708) (lf 810733704834072708)) (lf 135804250415255) (lf 3162383) (lf 139652339056726)) (node (node (lf 127554490237064) (lf 108864805060676) (lf 127554490237064) (lf 127554490237064)) (lf 942183) (lf 3490139) (lf 1130485978969063432)) (node (lf 8389107741) (lf 136904835915977) (lf 1597484) (lf 1130517866820010022))) (node (node (node (lf 2617434119) (lf 107761266884616) (lf 2617434119) (lf 2617434119)) (lf 16040845521) (lf 66528306077785) (lf 10603577374)) (node (node (lf 1269907) (lf 891795194289520662) (lf 1269907) (lf 1269907)) (lf 14564384969) (lf 3178789) (lf 819741997224280094)) (node (node (lf 92487031301390908245950482) (lf 118761215164496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8929278100447367282850) (lf 3309929) (lf 1130531059214909452)) (node (lf 11953940559313576148996) (lf 16980484325) (lf 16912449603) (lf 138005084799032))) (node (node (node (lf 1188989884648439812) (lf 6051207674188580175886) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1843409) (lf 2056435) (lf 16912449580)) (node (node (lf 1843359) (lf 9076734915458884042774) (lf 1843359) (lf 1843359)) (lf 1728667) (lf 3506479) (lf 1117015860944044076)) (node (lf 1499191) (lf 15906676901) (lf 3375485) (lf 1130494775867523092)) (node (lf 48933166964805) (lf 16577896691) (lf 123156241842220) (lf 1130522267014070342)))) (node (node (node (node (lf 1335435) (lf 1130533264412213352) (lf 1335435) (lf 1335435)) (lf 119310502125765) (lf 9298276040563618513076) (lf 10603446288)) (node (node (lf 9346855575561) (lf 936826793187803150) (lf 9346855575561) (lf 9346855575561)) (lf 1761367) (lf 3285391) (lf 138550679928886)) (node (node (lf 12282290311) (lf 134151559610406) (lf 12282290311) (lf 12282290311)) (lf 1843297) (lf 3293511) (lf 9298122883533751631926)) (node (lf 516123) (lf 16040911015) (lf 98966985670672) (lf 1130537656955863062))) (node (node (node (lf 13221568645) (lf 16846340214) (lf 13221568645) (lf 13221568645)) (lf 1486246156182241290) (lf 9372063017957968363734) (lf 10469343260)) (node (node (lf 10256777044238822162438) (lf 127552879132686) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 135804116066455) (lf 3277079) (lf 16643981424)) (node (node (lf 59926403915789) (lf 127556503011396) (lf 59926403915789) (lf 59926403915789)) (lf 1990885) (lf 3408225) (lf 1130512367248523272)) (node (lf 4228243487) (lf 1117020816129425608) (lf 12080144436) (lf 1130534359494672422))) (node (node (node (lf 10134560903) (lf 8560226073697495678984) (lf 10134560903) (lf 10134560903)) (lf 130856783577286) (lf 136905775554793) (lf 123155906297886)) (node (node (lf 10478164998020038606868) (lf 7674728322658879438870) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 16711950553) (lf 3162407) (lf 8265042151815214858270)) (node (node (lf 1482805) (lf 135253889826896) (lf 1482805) (lf 1482805)) (lf 7047258181) (lf 3375473) (lf 10403020812)) (node (lf 1876165) (lf 69826438324271) (lf 734173611149213724) (lf 1130512371275055172))) (node (node (node (lf 1006739467) (lf 7969669057857863204878) (lf 1006739467) (lf 1006739467)) (lf 1990867) (lf 14020088513050138345532) (lf 13422362670)) (node (node (lf 319523) (lf 129752439291926) (lf 319523) (lf 319523)) (lf 8389369885) (lf 3178809) (lf 963870381587218478)) (node (lf 65424767508503) (lf 1892455) (lf 3506557) (lf 1130522263658627092)) (node (lf 57729796874311) (lf 9224480056519836713138) (lf 138549404860462) (lf 1130537660177088582))))))
set_option maxRecDepth 524288 in
private def p15007 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14fc1904763838a075234cc5730a3511ee237847a8aab017c03e44df88ee137a281c1c506be082c0ea44df87f20be201bc16706c200dc08844d986be083c1d8449f8332137c2b984fe893b106c2414499863a1262242c1db049111a623a8317087a125a12dc41708160d5a112c4750626125c1cd8485078602c210ec31301df11d424c40b188e6120c24283f706e60d5a038c323091e001e263853c800b02c4028800500aa23b2002c0b1014a01c40288053009e03bc43e88d5074a04ac4788125119e2364003800504ba23ca003c1cf009a117422c845311de23d447b82b303e2087c46f80070522231a002c8f107020d8446c80050002266c1d888df0aa6127426c811102ce05a4463829311e903be058805100a6013c43c80ef01620144027825504a6220a077c3a501620144027804d025603bc12a8881043a21ea077c125025602c4077807100a2013c12a888110ee21ec1c08468843b073c22e845310fe22141128187856607c2058c0a500a60154027804d0162096c45587f30fea245c0768107043a027400e849f128e0e7c09181870359127e02683db04be0c54063425b80a60154058891901620154027804d020e096c28188b1073e04ac09188ad03162274459838308a6127a281c0b100aa013c12d850303162274459855508a604ac45645558162096c02a804f0a06062c4598389093d140e077807104ea1a6224fc055009e04ac45680ef00e20494444889d08d30d841d88555057b127c281819a84b70134076821d0162015404e80d91352061c40281ac843b021404e40b1814a014c027804d0ed208743da88930f6e0af407680c70162096c17c42bd8f6e1ed415e421d8ed2014c027804d04aa08742258469044e225c3b18895065a0894171476388ba2232234c2b5057e225444d84551119087602780530ed209543b1876500e2013443a8227112e094c12888990702087444a898b111e0a2614182f8843b0954027876900a6094c44c8251009a21d411388970ec61d940e780710592227c447821d03e21aa41d0846905120be244fc38100e2262a43ac04f00a61da412a87630eca0af615e8990844f073c113839703e11da60e780a500e2013c02683a50ed2229c0c5812b10ea0ad40f8821f1116227c45c88b51152114c4d3488b81da228404e4875809a049409588a703161da40528071009e001400088bb119a227c45c88b511160e0c1b083b10aa6127426c811102d2059c45b887513160a4c45448cd81da027400e80c703d611ae23586a8917722ec492892708a224a245dc8bb12a611544ac48bb88ba114c4aa48a3935e1402450c01d018d1da61d281cf00e2013c0268255133a062c095825104ea07c415a82bb08d61aa4450876b0ed20be2450c8a31176114c45048a388aa1144451449b88ea126a448c55d0a0503be0bb80a500e201440298055009a001400080ef112226b447188dd11a6041c091837f07460e6409288eb11ca233446b836108a60ec42a9849d09b2043c09f824111cd26b60bb805100a601344d6899d11a926b60bb805100a6013c43c88a7809a2672448c177014a0154027804d135a22444d488aa912326b40bb805300aa013c02688a713522242457c27d05f1229e4d680ef02ee01c402a804f009a0014000810702460dfc1d183991362229c45988ad024a222444e836108a60ec42a9849d09b2043c09f8241115d26c602689a8935b05dc0528053009e01344ce89ad1352224a4d6c177133a09543b2876304a20be415d80b1019523a618a826281df05dc038805100a6015402680ef11d202940288053009e01344ce887911a9145e29d851681df05dc038805300aa013c02689a901de2244083812307460e7c1cc88b3116222b44d6889c81df01340bb89a9014a014c027899d01de224a4d4c0ed018a007404e40ef809a05dc4ce81cf00e2014c02782550eca26a415a8225019a1a8c0f880ef04a60e8424d889b08561ab228ac49d0a2a075a474c8d3020e048c1d1839f073223ac47488e5135a235a43cc25510f126be2ba84d8935b114c4cd49a980e2014c027804d039e267412a825304a222543b28763111a22644d48897044e26b2057c0af035926b61cb81f113230aec17c44cb9322132a4d5c2770491001e0b380069343268426544ab899612ac29e8322935311744cd49a78706262a4d2c47502460e7c1d1849a9347041c09140ad815a03124d0c5850a79267e4c98322933b041c1d2812293370e044c5455b8ada156a4ccc4730909265e2ba8514932b130c29f44eb8af613aa4c9c96f0a7d26462c285768a57151c29544a5894a14a24c7c667131b03cc3294007800e0014000836b03aa044428b853b09b9125623a84949317001c000835f03aa0ec428a85750aa5262620281b108f9261e1e183d88abf157c1f84985872a0efa2c1c4a90afd158e1cd84408abf160c2c2855e894f129c2b1497d836625f24c1c109021606b24bbc46f12ed12ee25384bb014d130e2bd84c29303074417c497f879e05124bec2ff079e11fa4bdc0cf05fe037a4bcc155030925de17f847c92eb15cc26f44f58aca13d2278c58509e125ce056802692e309f414c456187e211fc2b0896f8af615e24b6c585099525ae2c584d38a8e134a263c5850b0512a625484c68973033c04480e1064f029c261857b09710c9619382e50649) (q (ReplayFast.packedGroup 6 0x108c246455f87ba157c24748d5859a0c92469c1c3091a25ac0754285850a0be2425c42b091921160aa85048a5714ac2c54843817210840c8405791a6015c02d80591085015e469884b00ae2112469c05100a6015446947f380a608141c880770fe6079a116c22d11a9228e4dd8169114525ce031897293830e4408d439f80ca0e7a002c00500ed13e60a884f509f126fe28284e902890f1e1e3813a937b00bc03b49598056013c4ac4005800a0002156c2b1055a0be22b7c56f011525fe1c0897e937705a41b48110937307ec43d48a39146066247bc8f7095926de02b817b131526d613e88ea8b1b163424549b380ba01f24d1c0530ae10e7e1cf89a28a37016428d49a78642141c29f49a585e60982463c38506be231a04bc6bf059a1ac203fc31f01f500d603f8097006923ce02b88f2933b142c26048ab86be22aa4c8c2cd0c5526264be833092ff21ec1f5899092fb154447bc69910f923d61af845d0239140e1ae8459076100d601a850286370c6c07848f1807e26ca1dac17b111d0ece1ca845f11ed0cc61da83310765237e1ba824c8af3114c2bc48d580c2161225bc31d01e1025e25b809691630b3435148ad86be0eba454c39d03e1223e43e88d5112d0ffe1dd846308ca0ffc1ab488b86220982441c3a503e116161cb81f08af70e8c4414579870e22a22b9c207115915be082888e897306cc25c456d870e269a24fc053093d1576031888a8a9f041c4d2454d836a25fa22bc20308ad151e0298572866b015c19a40bf839a02fa2a2c05b11e114ee0e388b08a73016c47a449d88e61272112c225043914de1b8857881bf033c06f40eb81a203aa240c46f0901044607e811081c3033c07040dd819e03720ecc1c503b103a606880e883cf071c0f3411b81fe046a245c471091512462388490891b11c4246453388de25f2288c46f131111f6237847c83d3071c0f4447f88de11fa247c471091d13f628884fc89ab144426a44c98a22132225ec511097914262a385088a1f151c2a244b58a1e12d2004c53b0011147e29d851e8a0f15ec28344a18af61282285c5850a15055e2ae81568a6315742b7423f8ada08fa19cc54f0671148e2a6833885db14e4176450b8a620bb2284c53705d9141e29982ec847f148c11f41a38a16068a27cc5090345128628381a282af13e40ab4009894200221a6c34d07b1225e02d88de8aeb08142ba4365820a225a087c365021d21f602d887c87ff11dc1ff413b821204ea24bc475092d039606980e4822f041408b43c988f20f22241c473090507c60e781f081e30354078448788e6121a4bbc1b712ed254e1d08952893311d424c499b80da267225bc4b70a2504761c380ff133604724d9c06100f926c600e808a91570e0c4cd88b2845708ac0e782b31155139e28784e68feb1fd41d749ad8786097a4d4c39b07860d5a4d3c45300f2266e3fa83b0932322e41d74535820e04da28dc1c70a690b4e169851a83ab07141af81d4931703fc08e48f381fe0e1c47941e5838e05dc46f84e70a1e07924acc09f00e9079629081e4824701a4083818b024525561c2887a88af0d7422b889a8ae300b403b45358546079a294c2ab05da14a42b8853491770e1445d4287850e0be24a9c1cf00d60afc0f8489d80ae227215cc2b905f101c618280708ae705ac227849e897f0d9c204449f82fa127c03c44b78ae612da054c0550152060c15484bf11bd251e18a825e8ad7139c204850f0ad524a601f807c924f0c644c045058b0a14140d14925867e0efa48bc311065d23de1fb843e91eb05ec46f48dd807a01f2297c05b11b900ee01d807c85a715cc29782d2866b0cd419888f382f6047246ec8dd11aa01e607f807887a70f041e948f1838e060c45888df11ab235428f48ef80a601da475c31505f1239e076844691cb014c46cc8d910f9220619482e2830f073c1ca8229030d15d602a88dc831306240d6454b8aea152c19c407b81fe014c03cc38f1101000603c800100f5075e01881d691c707140ea48df81fe0e4408e48dd838e0e3415081e68ab31564273489f82f611640b5849f113d236628d8573095a01da46bc9970a39145603b81c50a2a12ba46ac53b09c9233e1a683e683ab00c40ea48cd86b60ec2463c3b1117721ec45cc6990aa1075e0e2836703ad22de13e82c4817f0fdc1bc83568007014405f800300ed22d601880769167060c44f45598a1e15641d648b1871a0aa40f348ad913601542ab8077096714ec25948ab874201840f8403781fa00da44fc0ff113d22a607f817d023a1fd41d948a7801e002c06248a18016031a44fc38700ae047244ec0ff015205ec08e84bf817e138c066c55d097d03260668017019115962be84ed8aca13b244dc3850761226609c8150912f0df408b428b85160be244ac0830115224e1fb841e911f0df405a8116911b0cec19e83e691130dd44c3410f81fa00cc09f810e910b02d40b94447810602720aec983035a0ff40ae444388860d1c22341238746048a2c6c58d0a1b068c288850c89f715c427d4883888210fc0c582c28acf15d42b3488182fa047243fc01906ad21f61c8887b838e079243cc049053121de0e3805b03cd21d626d85698aba15a23fac9750aa1149634c85248fe7146c2b984ac8ac311bc2b047b5813a09823b4c35708ee0fec17c457984620efa251c5790946) (ReplayFast.packedGroup 6 0x7440e68294924f0d8408848c380ba08f2460c0210026022a44ac30d038603a2421c41b090d1be60e189e88de30f3c41746ed84c6099413a89528be31ae4338855f0c9515be20a856e8abb076c14b449b862e126a248c37707b10f1e2158490868b0d141ec415b88ee056a042c085078d0e7e4cc83d5073d137e29582aa881b13ec35c43f1823206320c0c105021605c20a7c0d31301043637786ec817f03440498a2911a6133426884a109ea06040a54091861a070c4b684c7108500d644a80d3006a11cc24186f1130611cc493840c806b1aec3418671112a1bc401a80f30cbe1ae40498319021900d635d889501e61bc433880d308ea260c0da868302721be437489ff079e00d404884f302a2053c0dc81190db611a452c855d1182230c1b98986812313ac51e8087143d00d62f889ff0dd21004048831901de125c26f847b07360f8c2be8357017e13b42538373128228f41f7803507e11be609c80930e5a15dc0da84010df21ae2378c89501e61a0c3778a4e8dab1b5437841a389a6068a240c2e50901225624e8894947704640c7448b86ee261a0bcc1c109e2122a086c1bf01a211bc0da81390e5a03bc27483db0286054408684f302f205c244ac64b0d761a0c5258671011204e451d81591129299603180c4912b06cc0b88173021a02cc44a4a3b827202240d980cf08de27d426084c509da05042a6810d0e4205c40dc8a3a85b30b644b8489594ca0372022c247008a2252533c44700162252525c41b0c9619c420085830d751cce1d084408e4706e40e087228e5b06fc4b684f101d605441808a4a881b10344e546f9879e11ea376c7330e5a1bb236ac6f90daa163437a45838b0627d2532ca350281295e2648a568ddf06fc0e086ee94c70bd414b4a61863a260252ac39314a910361f1840c94bf014c4c5439f88e6282424c831d07360e7a527ca4f0d05297618c80ef092e0f8c21c440d87ca10324bdc1b712f529060e1830d1482233a52dc1f910b129660ac818c940706dc17f8a0294af1604240431b81320c6a52ac395093505e60a984a0828f05e40a3494783d6251a381c70310dd25ae0e0896b0cbd294e1ca844094a3003404e43f384da0eac1f94a4d949a1c02527c6b90cbe25ac35e49ff87b6272a218c319086227fc077484b8616070c42580bd1481293639086db0e4616360df896a828f06e40be81470b19292e1ed80ee9493017c0654a47831e1084248472d8e5a25ae1ee8a2912d6233a522c4351411290e18484fa80cb0c740324703813e213a209c413022a05d21cfc98101610196032839f14411b7e38180930dbd29064b580e89087284442180e894530c34514448b8916053251fc435146128f6374854d0da9050e1e781390285048e0918706897712ec26840998136026251dc1530a0928e60df80ea946f0bfc0db858301bd286604981bf1431160e2c18976946b13b4262454f89e21302091c0930dd1026604c802680cb048c2a78065096d0e7e1cf854f00d203c2519c087138128c618c8496945f1abc05e865e939b06fc4e64a01836a0bfc50089f4945b130c4fa4439887610e20adc15b035928ae0e681cf047128a604980ea944f1c2404986ea944b00740654a2387f60d5a510c31d0935287e05a80e4887310e41ab4a1d84ea092a50dc29d01c6093a50cc30b01d5285e13a8484942b076c1234a13817a0c2c074456f85c202d42b749f585fe27522b7c1db0539157e29982ff0b062752050c1c10abd012e025856e806b028401a407188e201c23fac1ff0fe9278e10289e292ff07fc4bf48f5841e23d2463c1f9118d221620a888489f7070427d49ef93de27d2226c35d089926e602a89b89347086c4d148b185a222c20abc10302ad08fe0e4823e94230c34509484b837a212a506c3111421281e1888a0c938306dc5034431863210c229dc05b1381075e10881d680b3016429d49ef839e27ba441c06d11050d960258364935303bc4d48496910b05644424a1383861232425c3091095284613b826291bf237c1244a0f86060bf41904a0d84ee0cba245c4c7091e122c17581810a09282e19080070919282618e8496940f0bfc070443187ca10c424d4a0584ee0932501c0e1140313242c0847e93f727ec13149ff87c60d5a4fec4ab01d527ee223806704bd27e601783610ae527de4da822c93eb088403689b50b0911361c1844d07611fd602d897e82371fd408d49f384ea09824f8c17b023921fe00d887e933f267c23f436b86d600e43b1c1f30ec5178e2f180890be527be06b80d9020e01b401349ed81b2035404e49eb84ce09324f4c30d01d5279e17f81b708fd279606980d501f51fce15187f293b7073c12f48d3861a234a023c04713b50016015800493c7015403b41e989ca147c0f442a185421fca4f0c36f08ca0efa4ebc30713ad277e0e7826493bb0c1423880cf05fa141a4edc16d139d10660e68246881b103420c835693b30bf44ea499585fa27544ca8320897b0bf44ea89950645029e19280a7097a15224ebc0eb1343268419049d583660224070485f9272217c0fd894493a70b4416786ae93a3103c24149cf86f6045a219c433062e125a467c1c3061a123a1a3c347119d27364e4815093970c6407749c989a613da4e3c13902891046208848293870c244e144fb87ba123a267c4fb099d2716263848e9387))) (q (ReplayFast.packedGroup 6 0x20d4082810704821eb43e3882f027e05242f9400b81da00cc0f98953003a117c231844b001620e43d1804f13de1f1408c81350e9d04660bd802b114604c43d5404f85ee21e2005c1f3006609441ca804f00160ae40f8404f93de013a076c24301da04ac43640ed848607cc019875f0ec20464027c25112a60eec22f839508c6090414582d9044e0064129804e806704d4019846304860884225845f003a0694015813101da05a40ce89ba844321cc10288708067118c22f81a5089600741218841026203b40b48369006604440cec4db112206720d2c96310ce08144a7410f821e06944a5820112ad069610282171291043e431886103fa2172076c84912220814486406f80de252449b8209129502b649b8211129501d603a886303f624f203ac1f7040a215a037c06f127a07d44ab406f83c607f4240404f85320b6417782f504fe0f141e481a5031a03bc224401d80de122c231892d026a213c10b82051256248c121824104aa21bc00e892f114a00ac0278073095e26bc08784a880df121c231892d00ea236c03789230546112c095891305a6124a037c48b0fb61f741ca8221015a0074121892b0146229403389b503e10076037886f003a029412a892a815b122c110862880eb122c03a89230442254a03ac12b1226122c47b80750a4221f203ac055015a2294076892b014601d4254c131121101d6017807481db090c4ac886e815b018c27380ed00aa15c444b88c902ee02b2245c92108c624b422f8931026a213c0eb8519096a00c4245812b11de244a249c39110ed122e4908463125a0844243c135109d120649d81f712910cde2048337136d11ee43a811088d30b544b843b785c20edc11c441785fa18721ebc3d7082e121a22dc1c31385111e18182cd0641107e0e0825a87ff00bc4f143b987720ffa20ec2fb133d0e7e182839f06410ef615a83bc881b0c1418383030dcd0ff614681728247024c09143f7812628e21e3c31505850ef603581f0802b0054005808a87570e941ab4287850e18a21cfc9c50a790dce0e7833d85e2097a143c2cb0c55044e089804902e9096e1828a0a84b3041429a41bd883a05c2006c00d001602720dcc9910c6103a618389a101d1062623a8159035906161818320824706fc4eb410d91621acc16586a881d70c0c15540dd802a289205fc25b090500d601a80bf146202fc06e80d31332120c1b9847513060fdc18c8475130226a201ac035146202fa02ec37b083d00d602e803502460e7c0c2810d07b603ac0dc80bf03120ef444981bd092608a411a8260837304342064189821a0f6c07580bf092603740c480d3017e11d445f88a508b20a144624123806a01740c2810d03720e7c1ed839b01d6048c06e80d3017e077623a89b48247111449281228373037405f803508ea034c4c1810d08d210ec171839f07b6124c0758123077e0cf40dc41bd917a229422d88c48373034c1e281df06de0db450d412385c604340c481230dbe0eac4e98960831322f445f845d114903ae51380ea80bb02fc086831901ba034c23a80ef07c60e6c04281ad07fa06840c48035077a01720c4c0bf063203bc1cd8259030a00d40c4805c834306e40de835683130efc0aec36d06e2091a02ec0dd017e034c086815d08ea0c640778085031206b41fe825d073609641f181b900ba0a1c0d08a2b03ba0d5a143c0d3050e0be407282831186111a02ec10d00ba04dc2458365048d03ae39587170dee1bac3848731037e03aa02ec05d14a201f200bc01714c9061608680dd01a602fc2198035030a057418c80ef07b610340648887145e0f1c2f886f2881b197c0498682878f1b6c38e8701139a28620aec475002e0c640778497010a057200ec7031149005e00e801701390f164c08a2305f10e7e4e580be837b21fc010809c8343097412c8238830b28fc05f4163837606120b0c1bd02c504f60d7813d02d2058423d4165886e031a0a8c0d31369052e1d08768828b04e40d784a0817f02fc08680dd0296266406986bd08e6054438381230dd2051437786f902a613440d684f5078a04ec0d08015003a26d4063414b8d7a052c0a8c96b0d05052e01a87150e4205540a2c471006a1bd438381230e2a1ba40d781390dde1be406881a2821b03cc06e40bf81ba03cc05f810d0e1502fe36a846f036a02fc341896b0d79050e4c383c3028902fe397870702461ba40e18a2911a604e40688421017e052c52640eb879e04e40da846f01a213e40a884f309ee13ac4b784d3028603ac0b284808297133426884a109ea054c51d814a8373007c00c809c834306840a983f1029505e60dc884482c70c241e3414586760f9a0a0c39706ad037607d858101ba03542398983073d0376338864b02821a0c0a280350d221af409c8089036611c435c80dd07ba161c24782e513aa13040bc869a828b1c8c38081bd0e1905062c081410d7a07043414141811206cc067803502c61c5438c86fd07ba11c409c8141028a26fc27484ef02a6131c27884a9029a275408c82e5148d058e35e868308e202240d9813901ba161c0b189d505ca10320b1c4c509da05140a0c3cb133103760d980cf098613ac25080dd02c6050221ac435092d17c609c87008b0317c435d447b8a1a160423d44cf8376284a0c2c0bd0616061426780e893ff0dbc20f49e985fe06dc52b89c09283) (q (ReplayFast.packedGroup 6 0x4cc2298383019a014c03d84e512ea12cc2a881d9093e057c1b281990fcd01663db87b104821ef2014c003019a06a40c680590266049c1ad879b00521ef2093c45307060eb42a88975024e086403d819b0f7d049e09380530ad9049e3c7817f0d3901662298383026606043de878f0f7e0d6c1f6805103360ec42a885570d3212cc02c8199024d066e1098207024f049c3d941818266114c1c1805300f225d42a880290f3a1e6c46683ed0426081c0938794826711e423984908053014c03c84e50966114c24f815f026615b403b83590052045a099c453093e057c029807909ca12cc0cc82190436081c0b58133024e1fa4147828d0f0a227c4184127873a0464093413388420bc417a82c70fbe0a3c146813282d71fdc3f18813073a0462066c131025e1d1439c8737070e114c066816b01da1d241ce873f0a8a0aa40f882030e8505ae45989750aa2138c298817d08a60e1c09783ad06660d7c1ae842d0e7a1d2c152828d0e8503b623c847307d212443a340cd916625d42a88387025e11e423b810502321cf41af88ab01da0eb4105873f0e82073c1ab83770e8e0fa41298748800704c40d4818d025e11dc23a8003019a1d1439c87370e9a0e1c47983a112ea046422484410aa21cf4159844b09b21d0a066c1cf08f211dc0d582f108ea041406687bb0f1e1f0c02883a102960464224837b0f620acc3e081990f72060425740cd80a603341bf83a1104a1e8447984e512ea12cc2a881990fd6088410d8817051e0a340b54199842622d2066c053039e11e423b8475020a04641ab835906f603340cc819d08920acc0cd419d8f4220dc22c89f083370e1c029847705e211d417a82c50882112c4f883b10f261e7c3cb81810aa50666066847708ea20943f28823089200c403b82b3095e203c0c0c99703ad033623b8475019a20943f2844904220acc40740cd88ee11d410d82130fd61f8c02bc2b30891000e09881a9031a04bc23b847503360464001819d0332043c0c0844902260a7c02b820704261f7a02bc12f03e21cfa001c05708ee11d406680030e8a1ce43a6873d02f611041af844b0239000e06680030459033623b84750f321e843ca879302261124220829f0896079c45c80ec800705ec001853911e61fe2001c47708ea138c27280cd0966000c03b829f006211243f5422d88ee11d43dd87b30f861ec4220835f0062112c2b9419b825e015c09881a9031a11d41bf819b0f761ce43c787b30f86081c1cd87bf045a12b425986990aae079c28d8503053e1ee43e08461088508b6103800500ee1d54018802d0f621ddc02387c106ba089e4bf82430f6d066e1bf812f00ae04c40cd839b104a1d343d08801040e23cc272897509661544110c0770a0600b441b80470f11066e0978057026206a40c683a7033605ec3d3419b86fe04c409782f105ea262c27184e5019a12cc28f819b053e0b0c11087f90f2a1cfc44e877b0006084c14787de844304bc0f381f1040e1e64087889d051e1e020f8c12f0e8a1cdc0fc889d0e7a0a3c39a41d986b60fa41d6419b86fe262c271889108ea110c225819a834b1fc40fd8750833b1d3440081fb0fd5066639c87b303f61ec20c0c1810e861fdc0fd87e28303060439e82050fbd06060fb82110e7d05ae3c4889f106d04ce08981330f1e1ecc3bb87c102fe0aa40b5870e8267114c0be81330f3e1dcc3ca835d02d60fd42b588968267114c47984e30a6204cc15487ff113e1dea099c17d08e6227438f870f085a100c3c3412d8fba114c41f412784a61f8208dc45108ba1f6208cc47908ee04140e6837d06ad044e1c283870f65043e3fc87e503f61d12076c35f03f2226a056c387076101d61c3811a80e30f74038403384de024c0194049836a0f3c20e4033860e0bec4fe401d860e1072005c01d08be002c0198049026604b448a891f120e0d9c01c89bb09ba145c0ec404988c6002c019804902562474108884c809f01d4056885c809304ac48a40338896118c22f801d001607cc0198943026a04c403a8857121624dc0178953114605ec47040338896118c22f801d001600cc0f9821103ee01244a9813510b9012602781310091013e225846308be00740058033042204d443340498896118c22f801d001600cc108804902d2046409a8846809304d4424403383e624f44b1813500ea218c4a5803112a623ec0bd88a30339002e00e845f08c6002c01980ed009204ac48e4049833207f410b804f0302012409981271099013e087812d12310126024812d0f8a27da024c21703e62134424888313de05a4089804908d2013a0ccc12b123503b6005846301da04d408740ed8066002c22f8463030203b40cc880b10321eac10b81330e9d0666231845f001600cc0c080ed0332067609889108333118c22f800b006606040768199042e04c44874199806627dc231845f001606040768131109104660bd819909fe04644ba83348303258c4ae8839042e27dc43340ed803a118c005803303e6254c076817b089605a41b481990233140427f856712ea0cda076c8f911f61e8c10b89f7108d013e34982690d2100ce00581cd03e600741dd845f072a118c23b8479103a20ec4068357042e07f4082810703021d4440287ad0f8e08b44a98169086e1e9c0bd8600801707341dd839500660954076800b08ee11e43b7825306ae) (ReplayFast.packedGroup 6 0x5640b940ed83820e7a002c0051302120c06980578b62015c2ec4005928203fc00081a902e2043c00282d701da1812002c4750c1a182c1a48353087e0014303410f80021eb40b487dc81ff0b842e380ed839e20140e6801b002601f40d2409f83a220e441d82f880df171c027c01303e6006c03e81cd039e013a02ec5a70b560f3c2cd40598622276a02bc05900ae01740e781d100de01dc19481f51006201417c406f80ba073c04f806f103207dc401409f80ba073c40e81f7100901be0e781cd03a201bc19582f880bb073c0e6805d04ce01bc0e683290fe21fb44c04057839a073c04f80ed01fe0164087820900ae085409a8934821f015c0e781cd1266083c09a894481ff016402b81cd03fa07dc10181351271015e02b81cf039a043a076c059039e044c07f820d03ea21740f980ec81ff027c07f85cc822f084c52d40ff839a0c9407f853e8227027c0e6893b039e073449b8059039a08040ff8857026a24fa087c10f10a207f4429410f841207dc42c40578422015a04fc5cd04ce027a081c301064503b600d801300f9027e076809f059214fc19241018202040c2504033837e00ca03bc32d0652202c406898080b3171c02c82dd01d901662e680770b8e043c19282c904ea0162087c5c7039a14fc261896f1382279c04383cb1439017602e81cd127503fe261896f01fd01de133807681ff27044f380870796092a076c1cd03a2250414b80cd880202cc51b409f839a0744261896f12f625dc0598401053501de0e6841904920f2c03ac087140501760e687ed0fe20cac4c04059839a074414a8247049210041e5808713d1015e0e781cd042e0814499403986d200e423d84be80a301444de4053836a0f3c17d847e8097116445140478fba1174414404388ee11d41d0805680030494000402d88f211dc0e783aa805711dc23a8732800300040988828800b108c41f400388f211dc0e7814080030004097875080030004002800300aa231c1038385008e081c02a88ba8007001400087dd0006041401687b10fbe014c1c3802b00f625d42a8804b04321f8412987e903b2010a025c387008f2334021c1330fcd00ae3ef847708ea1fac01582bf0742254c1ac844903e605dc08e402d800a0d7c1098029132e154c19883b1015a0e0408981330f7e1ef412983ed0f6d00a610981d4800b00043ee800308ee11cc23a81050896114c22c883b06f601740b68a6300520014015821311c6144c28c8975096a00b415b8443087e05dc1bf83a114be1eca016c7c300a60662015c47903560bc43f587df039e052a014c35f0fe1001610380550006000422587dd08b220ec23b847300ba05b400287770f6200b428a4005840e01545318385089611d409682b703ca110a000c7dd000200a400280430056117422c881480571f740008029000a010c023802b06b60d74099882c805700ac2b940438526010a023c04706b60d743ad82451059011e3ee8001005200140218047040e25f4056404780aa04643dc804b00561d5402387c106ba115c2a886990aea1f0c1cd82270f7d012e2b9835d008e1f02021c0430f721ddc22e802d02660162021c20700aa046402588d9040e00b4021877f0efa091429787830f120d6c1cd87f50f09012e0258243008501663de835b0ae5012e10388e4808700ac01687528053000409787dd0e72001409781190e86080c22e852f0e9a0e6c3a480ed131100060978751000200a409987fa805300043ee802906fa073423c81ab05e204140a5800502661ef44b3881100a6086c2bc4005835201da000c7dd0052000c0d4880500ee04641ce82f106fa04140e684790356052c035835b06fe012c2298043075a1ee42ab821b09660014000875504861edc05188e70ec9012e1ad811906fe1f0c419881700a6086c08d88cd00ea155c0a484b30ed6268c00287890eba020c025404388a6156403d40298232074c09980290f661fec029835b07d21ff41cd88010ada086c0b5828f051a1dec2a387fe805304641be81cd08f206ac178810502960e74014883307d2259a014c119073a074c014882b0f7e0d6c029856d043605ac147828d0f0a151c418402983a60fa41f58059101201ec12184e50eb212cc015802910220a3c14687830a8e20b2014c21b11dd000e09781a9031a04c4001873b0f5e1f443c88053070e010c3ec809f019a1f2407f835f08ee11d445683b1089604cc2b180290fa503fe2ab84b303310336097873b02621f4404f805308f206ac1788105039a0df40a587cb117604641cd87d505e204140e6847903560df40a587cb025e1cec09887d1013e03fc06687d681ff0e1c1ae87f5075e1f341f482410fa503361788105039a11e40d5837d02961f2c0238779005a1fcc14687ce813f084c10387c90f960e8408c4043825e000c39d87af00a61e4409887d1035222cc272897509661544021821b04261f3c3e48077851e0ff41b24043889a1f5c02385710ef100a61f487d4800704c40978003019a00a43dd805300f6138427284b3024e1f940e2803100ee01cc087820d100e06040af8043071e03fc4e7811710460d641bb83f5103e152c1e082531041010e0218757013e09543b3418180f6138c448817d032d049e09887bb06ca057c24f844f08aa208c146880e8053000c0d4818d005204cc093878f0f7a05fc1f4869c824f)))) (q (q (ReplayFast.packedGroup 6 0x14218402d800a0c6a015c00514b900a60028098804f001421c401b800a0892007c0050161002e002835680130014013400385f60c1402c4001800620a40048029001e1d4400087ad13f220144cd8001026d000e00480290fba00043d6800f0ea206a400d881d001620fc001883b02e2119c0b483f50e26182424f8039040a1f1c3f8880506e200b2001c005001620fc00787510036207400087ad005e11e423b836f00560d5c0018399100a0a843e3402b801620fc00787510fba006c40e8009005200043d681070f8e05f424f860f02ce08443c582930fe1002e00280090fba00043d6847908ee06a41ca805f0776117c0058357107605c40b486028037002400d883f08c6017a00dc0050fba00043d6800f0ea200bc23c81a905ea006c232883b1376135c4ba807b0f8e041c1dc401b800a1f7403780090052003c000847908ee06a400d81710e261c44304817d02fe1f1c3d38399077a0d5c4028371034900a63ee844b0052017c41f844f08aa20ec00d881c8053112c3ee800108ee11cc23a81a91052011c22c812d103a20ec220833b00b90026014802b100a220c0048829006e011c09682b3103900de0078751001220a401481070056201401680010f5a1f740178177009620ec1bc87f104260e9401b87a700a20af4258403792a60ef423540098052041c0158805005a0e9400487dd00021eb40078751005e06a41b7837110761fc44dd84dd0a2e075c40e8187077a0642015c029005604ac414402b83c600a43ee80010f5a003c3a8802f08ee0bc423a81a905ea081c1b0802b0f4e064402889f9095e112c4d7857b006e0442015c0010f5a003c3a88029031604b44fc402982ee1f7400087ad001e1d44017847503521f1c0c7818d12a6201444b84e109ca26bc25989bb07fe20ec40e8037056e04441d98361105100263ee80010f5a003c3a8802f08ea06a40048177005200ac3e3818d018601ac402889709c213944d784b313760ffc41d881d076600dc49388288057047c00440298352063c034819080131f74007875108f211dc17882f5001201b403488050f4e00a441f82c702fe0aa438d8121034a081c43f8371105100a603688050ea200043d6847908ee11d41d1887f08820eec22589f910510026002804d00321f7423c81ab05e21f1c004883f0052201403580430056052c3d3881d077611b41bc817b105223d43f84029801220fc3e387dd08f211d41c8802909ca14ec4db87a700c61dbc0a4883507360f9a014c7c70722002441f87dd00021eb40078751005e11dc23a84b30a2e0ffc40e8029107626ec26b89750a7626dc3d38063056e1dbc2248149073620d2014c461051a017c3f88029105100263e3804d0fba00043d6800f0ea200bc0be807909c213944d7851f137620ec004806b100a01dc44740098fba00043d6800f0ea200bc3e3804d00f213844d789bb1076139428f84b302fa1e9c028807300ee20140f7800880ef1d442ba81a5051a2072004c7a70f8e013400087ad005e03f417880670ede03c4051880d04a620d40a485fb0dae1bfc05d808f0011006e000847708e606a400d406f80021eb423b847302be05a441d846513fd006e00d89fe80bf11dc23a8a5280bb006c449403780021eb40b4816710760a443c5400f80ba04d4414805f001e207410789290fe1003e02f8135105204a43e3805d0fba00043d681a911ba1e2c01b84d712ea23cc3d38555001e00fc3f881f9100a08ac15a818f0195017e09a882902521f1c02e87dd00021eb4030805f100a1e9c0fc82030a721fc440e84e1135e00dc147878a80bb01740378135105101be3ee80010f5a0d841c3806f103a11741d885530aa226bc4ba803711e61e2c3d3803d0aa901be1c380010f5a0d843ee847708e611d40d4806f0f1605bc01b84d7135e25d42a988f30a0602b43d3883b089604b415b8893067610fa037c7dd007a23742aa80610f4e0ed4402405d82521f1a02bc00f1141013e18284fa804309bc009c1c100e1001601085cd00ae099c0028013039e16dc2d8859305fa275425c84c3011a14fc0818264800b034c002898100ae008403789d100ee0c54171804f00b901de13a805680df034c002898100ae00842e68267060216dc2e980490bb1017613a85c680af04bc1a78341039a091c1ec8021021d001600981cf067a11cc23a8021000a013c2e6826704ea17d430a8617060a0124308400585e20d2402b805d046a2784002405d80de023402b8267059211cc01085cd039e073402e809f014e093c3fd87e7103e021c0fc8076814f0d3c1a083d8813f09d402b405d80de015c0468267059211cc01085cd039a0f2c1278087014e017203bc0a70b4501be178801313bd0166251847e80af004c1b9402583fe086442840218026008402c4005800a027a010c32d140d006e148816e802704cc009811b0035004e0098077004204ca009c06f004a004c02b8113093a02da02bc05700df01bc099c34f06920f9a037c47501a601bc12b898080df073c0e6806f047604d411c412f839a230412440218b9a0c6423a831f13ca260200dc2670632073c00d80210f69049610388528237035408d410f9332173408785bb0ba6164c13783cb0249049e4b683f6824b0c0405083190bb9046e23a8a60823305540ca842502c5044e0e681d1052d043e239814e81ff) (q (ReplayFast.packedGroup 6 0x16ca02fc02701760bf403e805f014e11bc2eb405f80be11bc070405f804e033c0e481cb01760bf418385090afe017c047840112ee038603e85d680bf02ec183807d0166017c2eb408f804e01f407882c9053a009c06781c9039602ec17e83070a1215fc03e808f0796279c0ed82990c2609f4165861a811f009c05d82fd060e07240e580cf05da13240708087018a14fc4f5832280fb023c03e806f0bb5023e08b802701760bf407f808f014d03fe08280ba811f071424187ef051a206a037c02700de274404780f1836e175a047c02701760bf404784c901c2021c0378305039607244ee853f0646099c23880cf0a1215fc4e885d7020611fa037c06f038216e2037c02701760bf40e581c908e2033c18289a70baa0b442e289dd0a7e111c2e4832304ce161c037409f882a03fa047c02701760bf406781cb039211c418282ec80bf009c06781cb0392043a014c1df03c20164014802d0dda2882013c05f004e172a039c2751429001613e80730aba00142424027804e16ba037c0f1091d009e088806f004e175c164808f0b920b2c2e281db07ae09d404f81ed076d044603785d7004e023c2ea8105859a1722037c113060e11bc17d80d10392072c285853d0646164413785d0804f16bc01380bb020a0bec23880a70225009e01385af00de04162eb8105011e16ba082c0270b9101be02f81050c3201bc08d41058bb603ae06981dc8177017c2e540a7839607240688307134d01be18380d10392072c23782fb0a0e14fc053402780be172c2d7810505f6175c08b805f0b96041417d85d707ae07140e38999090612741ea840b0b7e002c07985b30176176c03784250b86009c1ce894b051a24da037c05f0b96072c0e380eb0a5a13f403785c30876009c1ce8950820b017c2e581c70396041421080eb094a15040c241058222175c0828a310bb50416082811793a21752089c0f30b65044602f85cb08de0c0c0e581c901e616cc06889a6815b0bec056851080530be41408028820f0c6400741058226067c082405f822203e42ed80f70b66006c2eb80190b9211bc068805f08420c4c02e81cb038e072418585c50b5e0bfc17680c509aa149c26782ab0b8610d40834111822e044208dc0f30bdd045e08b85d505be281a08bc11b00ba03dc08b85b3038e033c05d8112823700642e44117859e1712089c4710396071c0e48309084614a2088c0f90b5d043e4bd82ff1339012e52a83be8087010c025410b854a2842084c0d51369041e16785d4820b072c0e383090846137c4e140fd898628ca03aca15079601d424240ef88fe0f2c50a40bb817614ac22d40c58392072c28340bf84ee222a05dc2e705ca108c15540b1836e107204fc40f052a091c13f83d50015019e033858481170c4413b825e802309bc25e400f8022003a03ec011017500160088004804f0044013404d8022013202cc01100b101e600883c4806f004401b402f802200ba016c011005900ae008802a80530044014401b8022006a005c01100150026008800880ef0bcc0774071879e158200fc1c105f601c200cc2d5140d004600c835106960d0c083835500ee068407e81090b5216642cb859d08de06d406881bf002201f403c89830b5a1f1c05f81490b42027c520401188de16640088105003e034c3d587db011616543af80b1018a167a084c0190022007c084810b1306034c04585e30ebd042e2f985ff06a20d0c1ec86f10bf9042603b835506860d441a581a101fa024c084807d13060bc4000827507ce098a084c5ed0022007c069808b0bbe02243af40fd8eda1dbc4c1407780ee03f2081c3cb049903f606a8011003e03cc07b8983011617942d280fd0bed01de03b80d50032004400f85a90bf203cc4c1808b0bd203f6044876080ef01dc07e80f30b2903f603b80d501e601f42f585e1060a01242f340778b1e0354008801f01b6022c4c180770ec10126137804881e30f6c4a340cd84fe0be2065c20b022d031609f813c817f05240a340bb862e003a031c27d05ae018a047c47302a1001e46a800708b5020e28788d480fb04240858475035901ee454826080470c140504019803201ec04180fa803303e4047802306960d0c008801904f60efc03e8258811f0424239810b011e06b41798483065e0a34124407b81aa01ea038c26f00e102de0348093097502c6085810502e203340b740ad9326111a053c2fb0641028e0da83cf04d2107202ec2dd00b9027e05c809e804703e4011409f820e042c0c6409985be0cba047c011003e022a03cc7dd1305008e0118011011e02dc03c898305ea0004170855c80f3004401180d3011e02dc04c85bd0046006406a8079018a1f6c0838105013e059c3c6817b0f51027e3ba817b0ee102662e0807981aa041c00c8023021601e2047c10b020a10540b8408381a601ee239898280f306340b2818e80ef02242da4027804e1252039c31503d627ca037c0bd032a10940dd897880db0b2c135832480d30c1c1fb406383d60f1a02fc313092d017613c8916801f125c00780ee80b30f941f1800a80a327b44d2404183fe09c42928954800b020c0208004801f0e6c4cc83c3001d01361e1839d0015010e1868042809713042bb89c113ce011e04383cb1409010e0e1896d098e1be4247808d07b6283201cc445031210fa002c00512e500de00280be805f) (ReplayFast.packedGroup 6 0x7c086846f01fa0f3c02981390aee021c500826f009201c4175830307b605e4324849b087a1912043c46f063a035423a861d019e05e44578627008e291405a4085803e0434339864d0c5e033c09c846f0b06276420284c10d7e05e4522869c805b01fc00186c10cee1a243288633019e04e40d7802d0022276404682e90606130425b86b502f2030434f407f80fe00bc1ac8a3f0866112c00f80af010a19ac34a86590d261a3c056868c810b03244e583db011e199432a86610cba06c41e780850606107404382670225023e04f808f0ce600cc310408f836211bc0df830701a204e404783cf00a6028c2bb857d09e21cb40bc84a7029a025408e83ee815f1a1432b86890cfa1a0433480ad821e014a047c6b1011e1a7204fc1bf0cee1ad434f8139035e02f43d2808e80ff272c1ed807f01d6007c057807d013e02d405b80ad0d7e00cc33140af807219ac31280af0cb102de33b80af0cc902d631980ad0c61028618180a08167005401d40af80d2024c0df8110811f0344047409f8d021a24056868680b30c6402c40918c6e0044365408f82aa068c267408192da131c085889480e306d4038403d8cba0b2c32d402781a20c8429e896d0a7e070c1cf825b0df2225408083c10712109c1538027134e020411f401f82be000c01c80af017600f41818411003e023c0ac8091098214f404f8885016603f4191810912f61874032864c811f007c181829f01c203fc4b682fb0a7a03a419182cb04ce02d405b808f00e902d650f856f010e1a9c042866c803f198430f8665003e199a01ec31f147e0c0c20880fb01ba03844b6853d022a0b2420a80b5007a11b206ec41101b902464b68091143218d205dc0af0072000c24e80ba81fb0bec17e8650817703f405d80dc81fb0c0c14f8115020603f208ac321064a0bec08440bb8a7a14fc4b6896f143218bc05d863281d306fc181832101d214f405e84c70d3a290c35041098d8209bc3194103812e09bc0dc40fd8606235419182fb0d89038626780690c4d037618186610c3e1994024865481a711d418c82f8816f194c32680dd0c8902be00180af016d02c618f89e500c502be001800f00fd021609c810300a5019613780f0807300e433d403d826205d201cc003093a195c18386230d0a19a40248688801f034c03140038006003c311868b0d0a0c1413780f30c8212f4334400f8d0a188c18e800f01e61a24320855f0cd100b617e802c8007000c079803d063a003c01c403d800603cc34b8625060a1a4c33580110c8500e631286930cd61a542af8642805b09bc25c402b85f609bc0588323079614fc07e824e8007000c24c83e3141200b423a80d5005626d401c402b82b200ac08a81bc805b0c7423a8433086a019424c802f07c602141dd8413022a04dc0578a49007a00b201cc39b01aa00e2037c2cd022d000e00180e7131e01bc079861d0c9a0424011406f931a03cc03740bb80a61882037c6510c9a0bec010861c800702ac001849d015601bc0238a0f0a7e130c4b786790d922764029863a80df127402382cb0d921ab413a8074800701bc24e81c1060a11c417e80cf008e023c1cf841f06420f7c1f083dd0846109c29f896f0df606dc001847d02020382047c04705fa0b2c047802100260a1c05d8632811f1b0404786a680df12740e0830505fa011c08d839f00de26541ee86388237011c165811b050e023c319411b860a0bf401084bd0d82037e05d86a681570354031c9b50002001613a800500c501d616580750d5901be0e08471027206cc17e80cf141e0e7c20f80030a7a14fc2a483df08560f4428284c3020201bc05580de822f108c12d40ef92de03bc3534113849a2224124411193922262087c4cb099d04360d881b70c85037626783dd01b904261e5884281ff1b24425869e80df11c40e0841f0a1a109c214806e81bb134c2c58160807300e4042c0850276037425b406f82ae01ba002c2d7000901361a3804c8053035401440ed844623c2026c88d009903961ee80ec815f035c057406b84fa0b0403588b6804709bc011405984be237c02c40e390be032c0928932816f0c7c03e80fa81430c1435b407d808e038c31580f9006a03cc07f899907960394043807d014202dc34040ff820e011a071c0e301f203cc023862b020e27440878a17021a0444192853d0a8625b4253810901fd0446137826b0e49043e39487270e0a163437040a1881a1b8c36c80a10dcd04260348680819b0cfc1a640a7814e0f4a014c475063a0be414080cd0051041629981038aca1532078c307095601a2023c0470d6903861b184090ad201ba053c55b004f009c291406f804e0ce2023c62b014e1a0407c86490d6203dc32e806f0d6e08741ed804701e21a8a023c093036e0bfc1368561008e0382063c9b1018d03fe36c86e50dc61b9c36e83dd07e503c613d807481c30c9c4e0404b86da012a062c32d1279029e35a80c5014d00e60ad8038818b18ac07986490d62157c33740bb84ce01d2053c6af0c561ad432e868100661ac203ec26f0d6101be340858d0d6100be18c8497085e00ba02fc26700ea0a1a013c06f0bb6009c03e85d7036e11bc05d82fd019e072c0e4805f05da142406284c90afe14fc4e0847f0646021c1e589ea811f09d403a405f88ea02ec181805f0b9204242d9407d80de176c02f800f063a))) (q (q (ReplayFast.packedGroup 6 0xa0c003404b929a013442e40478726007a022c8e1009e23e2021c9b3005500d601a804100ea2532020c05b00a6258201ac93700820046035893e801300d4008800911d5004606c82f8800f001c0084041818a004201ec08b002100e602e8010806f281c0084035861e0042019c2df002100be16d8010805b0c44008402b817e0042014c32d0021009e4d58010803f007c1df4021804201e2004c0d70011006600f8984802b006400a40258156003200fc15d003b09dc0084015802a24ea00dc2b11101006600c804f00d2215a00cc85d00e624da00ac86100be2522006c011062209dc04c80f900ba00e41e5800d0c9e18c433a8089002a280c36240158032281a006c0f900ba00e407b8a07001a120c00d828d003a00d2006c0f900ba00e4015804701f2017401c80f7140e09dc00a821d001a00b40894015819a00540008a0704ee007c0a18035087e108c045807d107a019a00cc0f701f2120c00c828d003b299c4d54019803600d44cc4015803a281c00e8329003a0174013801d01f20094020801d01f2009c00c8661007209dc358847313a2120c1ea86bf051a0a1401b841b1356069c349801500ae02cc08c8051008a1a741d08192804b007407b801d01f2193400f801b0d820bfc012402781ee0072012c01d043a0f6c31780f90c9a198433980270d09006600c801c801b00cc16e800d0052034a006c00d136609dc244802f0626006c03b825d00962224012403381f200ca014c489005e00a417b8277001a0c4c23a82dd051200f44d9824913f609740214029862611d406a82f90932282412e83fb062609dc04d805905ba00ec014803d0087012c01240418cc21b04021864c805f007c020801101f20874189805d086600bc13b88df14ce005403d4041803e004424c805d086603d401782770072237c1dd8375002a02cc4548024803f1b0c34586790c6a007c07c86530366022403f86c9133203dc1e58667138e28d4020407f82720412033c2ad00cd000e1f6800280930e4402440218a4a008203ec96512be0fac4b4405780ae0054063402183e6008203cc1f310f5004e109801280eb083c0094073841a004a038c20b002501be10b801280db081c009406b8406004a034c201002501960ff801280c707f4009405f83f6004a02dc1f90025014e0fb8012809f07d4009404d8432004a007c00f00f1008e10480128023008c008404980b607a2022c3a50732009611e8025002500f614182468027004c07b803c808306cc04489d5138e0b9409384e8807b004c32d803d0c8e010402286ad00361aac31489f50cd9011631486a70b1a19fa020c01301ee196c260896d0026010400c86a2808318a450c867e807b03e4009403984ee00cc126802d1419009601c80e30196009201cc0e3007208340fa885a807321541008934806b09dc18880bf009a098a019c277008a2812016c015115202fa015c33b0689009e04981bf13aa153c44c400380060102011c003006900860018272803f000c35e401d80061ae2009c0030d490046001862c801f11dc23c800a800f0c4417c4003801e0c14001801d000e19a434280110c81001e31180038046004c00e800f060a001c00180d500c6274407e80470042173c32686c1004e14fc516801e804f01b406f83228047004c00781c1000e035401182fd00421afc031806f0d61008e003800f003a004c06a864d0c9e013c13780630b16020c3244013803a003c0e0800701aa105c30e80630c5601bc31889d10c6618bc072805f0025007e0d881c10a7a14fc263896f091e123423e847f07c20f7c2138407014d00760798006801f001c06a802b004600ac00e800f0ca618d41818679097a007c4ca402380c61ada00fc26700e90076015800f0d9211cc329800701aa1b0c33c8635005600444da80a0801f001c06d80e70056263a003c0070cc20074182800f000e007c01180910da5008e01082fd0c79007e024800f000e007432b829f04de013c011858b0796143c192807300790076003802b0ccd003e30f8007803e003c342831f01f60124038826f005a11c40078039060e001c34482fb0362007419183cd0a7a02040134007805a01c41378007001e2744343402d80a6003e03880330b1a00b417e82fb00fe0194023800f0da1019603f807100d2134c2c580330b1a00b417e809311a6108446783db12da14f42398065016201f2032c32504ce09ac03286cf0d9a0b5c035407f80e200cc2c6802d05f61b040df807100d2134c2c58033138616344e886be805b01c403484d30b1600cc46783db0126234c210858d024603c4164826704d600b403f806b008d01fe13382c900fa01ae18a806311d201ac06c809c80fb274404b406582a201f2016c2c9053e00b404b86a70d82103c0ed8485052a0bbc4fd4033806600ac361403380e201a44b6853d00ca00cc13782fd00fe0124015865280ff00ac46a86c913a21b1a038c6230c4a01c418f89e500c618aa038c0710c5e212c23881bf060e034427d83dd0b0e162452084f50172189c3108139028a05340a983f080e300ac31a405380561a2a024c00f00f900ae083802a805b0bec349862f03621984078806904ce09ac07784cc805701fc079802d00561a1432086690abe188a015c07f000600b404280d5009218fc310802900c6011c181802a809301fc001802d010a) (ReplayFast.packedGroup 4 0x219401b80330006007c1cc8397072a213442e805703060aa4020400b806e000c005895b002a0a3c465800f129200644af8023073202a448d40198066006200ac015006d002e00e800a802b003c00a401d806e003c01980470079002e039804f104e00dc00080528007000c00e88f88007002c47087a30f4e000c01088ed00c6014c47d402180420e5c00588e100061e9c3d189f7108e01bc47d8023806614da010c0030016238447e804d00ca211c47888ec8007002c4708003006d002e005802103a6099c011804511f6003e1cb8033003d002e01081d304ce1e8c3d38035108e00c401b822911da00e44808393005a091c003836d135a002c00783f9120a240c1c683671372235c3b1403980420e2c4dc851d132e04c41b588d0806b008411b80368043099c01c8058800708cc423821f11da015411788f9046223f401080a510d6091400188fe8043087c1198231045e211c476805511fa0e1401088f8802304d401d8029007600d400840418092225a008c94b0082004449e405792a2257c0348868809f215c026893e8077013c02b40278076009a02cc8f900e223f2022c04511d9013e02c804f00e2253202bc93b00ae256a025c05d0096016c034886480bb256c4a4806d10c1016e032804a80b324ec49b8065127d015e02d894880a7)) (q (ReplayFast.packedGroup 2 0xabc0288006800b00940068005114e002c0f581ef05760004004400b802e00aa002c0050007002c001800f00c2009a007c00b0022000a005c003007e03b40214003806e00a401b80030752012c005886100e2215c3a783a9001e012a005c0010026013449d880b0015003e000800b8066006c14440038016) (ReplayFast.packedGroup 0 0xa003401b802f000200a400180c3056a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15007 : (runProg 6 (evenMask 217) (s15007,get4 s15007 0) p15007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h88 h96 h102 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u84 Z1232 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1238 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1245 84) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u92 := (R u96 (R u88 (R u80 Z1649 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s15007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6596,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1825,Z2946,Z4422⟩,⟨⟨(R u1 Z207 1),Z7062,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u109 (R u106 Z2116 106) 109),Z3183,(R (R (R Z4973 u12 12) u76 76) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7394 u64 64) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2382,Z3582,(R Z5527 u87 87)⟩,⟨Z1375,(R u49 Z2576 49),Z3879,Z6212⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6660,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1847,Z2999,(R (R (R (R Z4736 u12 12) u72 72) u76 76) u86 86)⟩,⟨⟨Z357,(R Z7121 u92 92),Z357,Z357⟩,Z2197,Z3325,(R (R Z5001 u12 12) u76 76)⟩,⟨⟨(R u84 Z972 84),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u84 Z972 84),(R u84 Z972 84)⟩,(R (R Z2458 u16 16) u64 64),Z3651,(R Z5698 u120 120)⟩,⟨(R u29 Z1477 29),(R u113 Z2615 113),(R Z4002 u72 72),Z6288⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6730 u64 64) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u102 Z1962 102),Z3047,(R (R (R Z4907 u12 12) u76 76) u87 87)⟩,⟨⟨Z557,(R (R Z7166 u64 64) u128 128),Z557,Z557⟩,Z2236,Z3451,(R (R (R Z5052 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z1116 u24 24),(R (R Z7762 u64 64) u128 128),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u113 Z2509 113),Z3760,Z6000⟩,⟨(R u29 Z1568 29),(R u49 Z2682 49),(R (R Z4074 u12 12) u76 76),Z6440⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6862 u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u103 (R Z2025 u101 101) 103),Z3081,(R (R (R Z4933 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z695 u16 16),(R (R Z7361 u64 64) u128 128),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u106 Z2282 106),Z3500,Z5298⟩,⟨⟨Z1309,(R (R Z7822 u64 64) u128 128),Z1309,Z1309⟩,(R u49 Z2526 49),Z3827,(R (R Z6100 u64 64) u128 128)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z2805,(R Z4130 u86 86),Z6540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6612,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1829,(R Z2970 u42 42),Z4458⟩,⟨⟨Z261,Z7086,Z261,Z261⟩,(R u106 Z2170 106),Z3211,(R (R (R Z4977 u12 12) u76 76) u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 Z2394 45),Z3594,(R Z5578 u87 87)⟩,⟨Z1401,(R u49 Z2586 49),Z3884,Z6228⟩⟩,⟨⟨⟨Z35,(R (R Z6672 u64 64) u128 128),Z35,Z35⟩,Z1852,Z3016,(R (R (R Z4741 u12 12) u72 72) u76 76)⟩,⟨⟨(R u1 Z408 1),Z7129,(R u1 Z408 1),(R u1 Z408 1)⟩,Z2209,Z3337,(R (R Z5018 u12 12) u76 76)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z7710 u92 92),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,(R u80 Z2468 80),Z3719,Z5856⟩,⟨(R u93 Z1495 93),Z2628,(R Z4042 u72 72),Z6350⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6805 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u102 (R Z1972 u101 101) 102) u110 110),Z3051,(R (R Z4915 u12 12) u76 76)⟩,⟨⟨(R Z561 u76 76),(R (R (R Z7247 u64 64) u92 92) u128 128),(R Z561 u76 76),(R Z561 u76 76)⟩,Z2242,Z3458,(R (R Z5056 u12 12) u76 76)⟩,⟨⟨Z1167,(R (R Z7775 u64 64) u128 128),Z1167,Z1167⟩,(R u113 Z2513 113),Z3764,Z6016⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z2731 u101 101),(R (R Z4099 u12 12) u76 76),(R Z6496 u92 92)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6883 u64 64) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,Z2047,(R Z3102 u92 92),(R (R (R (R Z4952 u12 12) u76 76) u86 86) u87 87)⟩,⟨⟨(R Z747 u16 16),Z7366,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u45 Z2304 45),Z3527,(R Z5303 u120 120)⟩,⟨⟨Z1322,(R (R Z7851 u64 64) u128 128),Z1322,Z1322⟩,(R u49 Z2531 49),Z3847,Z6162⟩,⟨(R Z1791 u39 39),Z2841,Z4182,Z6556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6636,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1833,Z2985,(R Z4576 u120 120)⟩,⟨⟨Z306,Z7098,Z306,Z306⟩,(R u106 Z2178 106),Z3237,(R (R Z4986 u12 12) u76 76)⟩,⟨⟨(R Z907 u20 20),(R (R Z7551 u64 64) u128 128),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u109 (R u103 Z2410 103) 109),Z3620,Z5595⟩,⟨(R (R Z1409 u92 92) u95 95),(R u49 Z2591 49),(R (R (R Z3975 u12 12) u72 72) u76 76),(R Z6252 u92 92)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6692,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1858,Z3030,(R (R (R Z4748 u12 12) u72 72) u76 76)⟩,⟨⟨(R u65 Z447 65),Z7141,(R u65 Z447 65),(R u65 Z447 65)⟩,Z2220,Z3355,(R (R (R Z5043 u12 12) u76 76) u120 120)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,(R u49 Z2490 49),Z3733,Z5866⟩,⟨(R u29 Z1507 29),(R Z2652 u20 20),(R (R Z4052 u12 12) u76 76),Z6412⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6839,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u103 Z2008 103),Z3060,(R (R Z4919 u12 12) u76 76)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z7319 u64 64) u128 128),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2259,Z3464,(R Z5188 u120 120)⟩,⟨⟨(R Z1172 u24 24),(R (R Z7796 u64 64) u128 128),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u113 Z2517 113),Z3793,(R (R Z6028 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z2752,(R (R (R Z4107 u12 12) u76 76) u120 120),(R Z6512 u92 92)⟩⟩,⟨⟨⟨Z148,(R (R Z7008 u64 64) u128 128),Z148,Z148⟩,(R (R Z2051 u38 38) u39 39),(R u45 (R u29 Z3121 29) 45),(R (R (R Z4961 u12 12) u76 76) u86 86)⟩,⟨⟨(R Z776 u95 95),Z7371,(R Z776 u95 95),(R Z776 u95 95)⟩,(R u109 Z2320 109),Z3536,(R (R Z5426 u86 86) u87 87)⟩,⟨(R (R Z1355 u92 92) u94 94),(R u113 Z2551 113),Z3861,Z6170⟩,⟨Z1815,(R (R Z2864 u24 24) u64 64),Z4236,(R (R Z6568 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6650 u64 64) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1837,Z2990,Z4675⟩,⟨⟨(R u103 Z341 103),Z7103,(R u103 Z341 103),(R u103 Z341 103)⟩,(R (R u106 Z2185 106) u110 110),(R (R Z3261 u95 95) u128 128),(R (R Z4992 u12 12) u76 76)⟩,⟨⟨Z936,(R (R Z7604 u64 64) u128 128),Z936,Z936⟩,(R u109 (R u103 Z2422 103) 109),Z3641,Z5646⟩,⟨(R (R Z1437 u12 12) u20 20),(R u113 Z2605 113),(R (R Z3990 u72 72) u86 86),Z6272⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6706 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1865,Z3038,(R (R Z4899 u72 72) u120 120)⟩,⟨⟨Z512,Z7150,Z512,Z512⟩,Z2229,Z3393,(R (R (R Z5047 u12 12) u76 76) u120 120)⟩,⟨⟨(R u29 Z1044 29),Z7742,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u49 Z2505 49),Z3741,Z5980⟩,⟨(R u29 Z1564 29),(R u84 Z2663 84),(R (R (R Z4067 u12 12) u76 76) u87 87),Z6424⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6848,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u103 Z2013 103),Z3067,(R (R Z4924 u12 12) u76 76)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7345 u92 92),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u106 Z2271 106),Z3489,(R Z5229 u87 87)⟩,⟨⟨(R u93 Z1281 93),Z7806,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2522,Z3800,Z6084⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z2782 u86 86) u120 120),(R (R Z4116 u12 12) u76 76),(R Z6528 u92 92)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z7055,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R u103 Z2061 103),(R u109 (R u93 Z3151 93) 109),(R (R (R Z4965 u12 12) u76 76) u86 86)⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R (R Z7376 u64 64) u128 128),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,(R (R u109 (R Z2328 u101 101) 109) u110 110),Z3559,(R Z5502 u86 86)⟩,⟨Z1362,(R u113 Z2556 113),Z3874,(R Z6192 u92 92)⟩,⟨Z1821,(R u113 Z2927 113),(R Z4362 u86 86),Z6580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6598 u64 64) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1826,Z2953,Z4430⟩,⟨⟨(R u65 Z221 65),Z7064,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u106 Z2164 106),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z4974 u12 12) u76 76) u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7396 u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 Z2383 45),Z3585,(R Z5546 u87 87)⟩,⟨Z1380,(R u49 Z2577 49),Z3880,Z6216⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6664,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1848,Z3005,(R (R (R (R Z4737 u12 12) u72 72) u76 76) u87 87)⟩,⟨⟨Z360,(R Z7122 u92 92),Z360,Z360⟩,Z2198,Z3331,(R (R Z5015 u12 12) u76 76)⟩,⟨⟨(R Z988 u87 87),(R (R (R Z7704 u64 64) u92 92) u128 128),(R Z988 u87 87),(R Z988 u87 87)⟩,(R (R Z2459 u16 16) u64 64),Z3665,Z5701⟩,⟨(R u29 Z1483 29),(R u113 Z2616 113),(R Z4012 u72 72),(R (R Z6290 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6766,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u102 Z1963 102),Z3048,(R (R Z4908 u12 12) u76 76)⟩,⟨⟨Z558,(R (R Z7169 u64 64) u128 128),Z558,Z558⟩,Z2237,Z3452,(R (R (R Z5053 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z1117 u24 24),(R (R Z7767 u64 64) u128 128),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u113 Z2510 113),Z3761,Z6004⟩,⟨(R u29 Z1569 29),(R u113 Z2708 113),(R (R Z4075 u12 12) u76 76),Z6444⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6868 u64 64) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u103 (R Z2027 u101 101) 103),Z3086,(R (R Z4934 u12 12) u76 76)⟩,⟨⟨(R u80 Z708 80),Z7362,(R u80 Z708 80),(R u80 Z708 80)⟩,(R Z2293 u76 76),Z3503,(R Z5299 u120 120)⟩,⟨⟨Z1315,(R (R Z7831 u64 64) u128 128),Z1315,Z1315⟩,(R u49 Z2527 49),Z3829,Z6118⟩,⟨Z1765,(R u103 Z2827 103),(R Z4134 u87 87),Z6544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6626 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1830,(R u106 Z2978 106),Z4460⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z7087,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,(R u106 Z2171 106),(R Z3233 u64 64),(R (R (R Z4978 u12 12) u76 76) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7530 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2395 45),Z3595,(R Z5579 u87 87)⟩,⟨Z1406,(R u49 Z2587 49),Z3885,(R (R Z6232 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6676,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1853,Z3018,(R (R (R Z4745 u12 12) u72 72) u76 76)⟩,⟨⟨(R u1 Z414 1),Z7137,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2210,Z3341,(R (R Z5019 u12 12) u76 76)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z7711 u64 64) u92 92) u128 128),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,(R u80 Z2470 80),Z3722,(R Z5863 u120 120)⟩,⟨(R u93 Z1498 93),Z2645,(R Z4044 u72 72),(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6809,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u102 (R Z1973 u101 101) 102),Z3052,(R (R Z4916 u12 12) u76 76)⟩,⟨⟨(R Z562 u76 76),(R (R Z7271 u64 64) u128 128),(R Z562 u76 76),(R Z562 u76 76)⟩,Z2247,Z3460,(R Z5059 u87 87)⟩,⟨⟨(R Z1169 u24 24),(R (R Z7781 u64 64) u128 128),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u113 Z2514 113),Z3767,Z6020⟩,⟨(R u49 (R u1 Z1679 1) 49),Z2734,(R (R Z4103 u12 12) u76 76),(R Z6500 u92 92)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6931 u64 64) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,Z2048,(R (R Z3103 u92 92) u128 128),(R (R (R Z4953 u12 12) u76 76) u86 86)⟩,⟨⟨(R Z748 u16 16),Z7368,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u45 Z2305 45),Z3528,Z5304⟩,⟨Z1323,(R u49 Z2532 49),Z3849,Z6164⟩,⟨(R u103 Z1796 103),Z2846,Z4186,Z6564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6640,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1834,Z2987,Z4583⟩,⟨⟨Z308,Z7099,Z308,Z308⟩,(R u106 Z2182 106),Z3254,(R (R (R Z4987 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z923 84),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u109 Z2411 109),Z3632,Z5614⟩,⟨(R Z1412 u95 95),(R u113 Z2602 113),(R (R (R Z3976 u12 12) u72 72) u76 76),Z6256⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6696,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1859,Z3031,(R (R (R Z4749 u12 12) u72 72) u76 76)⟩,⟨⟨Z459,Z7143,Z459,Z459⟩,Z2223,Z3357,(R (R Z5044 u12 12) u76 76)⟩,⟨⟨(R u84 Z1031 84),Z7733,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u49 Z2492 49),Z3735,Z5868⟩,⟨(R u29 Z1508 29),(R Z2653 u20 20),(R (R Z4055 u12 12) u76 76),Z6416⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6840,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u103 Z2009 103),Z3061,(R (R Z4920 u12 12) u76 76)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z7323,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R Z2266 u12 12) u42 42),Z3465,(R (R Z5208 u86 86) u87 87)⟩,⟨⟨Z1254,Z7797,Z1254,Z1254⟩,(R u113 Z2518 113),Z3794,Z6036⟩,⟨Z1712,(R Z2757 u38 38),(R (R (R Z4108 u12 12) u76 76) u120 120),(R Z6516 u92 92)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z7021 u64 64) u128 128),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R Z2052 u38 38) u39 39),(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z4962 u12 12) u76 76) u86 86) u120 120)⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z7373,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,(R u109 Z2321 109),Z3538,(R Z5449 u86 86)⟩,⟨(R (R Z1356 u92 92) u94 94),(R u113 Z2553 113),Z3866,Z6172⟩,⟨Z1818,(R (R Z2865 u24 24) u64 64),(R (R Z4314 u86 86) u87 87),Z6570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6651 u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1838,(R u106 Z2991 106),Z4687⟩,⟨⟨(R u103 Z344 103),Z7105,(R u103 Z344 103),(R u103 Z344 103)⟩,(R (R u106 Z2187 106) u110 110),(R Z3263 u95 95),(R (R Z4997 u12 12) u76 76)⟩,⟨⟨(R Z959 u20 20),(R (R Z7611 u64 64) u128 128),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 (R u103 Z2423 103) 109),Z3642,Z5666⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R u113 Z2612 113),(R (R Z3992 u72 72) u86 86),Z6276⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6708 u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1866,Z3043,(R (R Z4900 u72 72) u120 120)⟩,⟨⟨Z525,Z7152,Z525,Z525⟩,Z2230,Z3395,(R (R Z5049 u12 12) u76 76)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z7747 u64 64) u128 128),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u113 Z2506 113),Z3756,(R Z5988 u92 92)⟩,⟨(R u29 Z1565 29),(R u84 Z2669 84),(R (R (R Z4068 u12 12) u76 76) u87 87),Z6428⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6850,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u103 Z2021 103),Z3068,(R (R Z4927 u12 12) u76 76)⟩,⟨⟨Z671,(R (R (R Z7352 u64 64) u92 92) u128 128),Z671,Z671⟩,Z2273,Z3493,Z5253⟩,⟨⟨(R u93 Z1287 93),(R (R Z7807 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2523 49),Z3813,Z6092⟩,⟨(R u106 (R u102 Z1749 102) 106),Z2787,(R (R Z4119 u12 12) u76 76),(R (R (R Z6530 u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z7057 u92 92),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,(R u102 Z2067 102),(R Z3180 u64 64),(R (R (R Z4966 u12 12) u76 76) u87 87)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z7382 u64 64) u128 128),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,(R u45 Z2332 45),Z3575,(R (R Z5504 u86 86) u120 120)⟩,⟨Z1368,(R u113 Z2557 113),Z3875,Z6200⟩,⟨Z1822,(R u113 Z2933 113),(R Z4375 u87 87),Z6584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6600 u64 64) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1827,Z2959,Z4432⟩,⟨⟨(R u65 Z232 65),Z7066,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u106 Z2165 106),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R (R Z4975 u12 12) u76 76) u87 87) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7397 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2385 45),Z3589,(R Z5572 u87 87)⟩,⟨Z1383,(R u49 Z2578 49),Z3881,Z6220⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6668,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1849,Z3009,(R (R (R Z4738 u12 12) u72 72) u76 76)⟩,⟨⟨Z366,(R (R (R Z7127 u64 64) u92 92) u128 128),Z366,Z366⟩,Z2199,Z3333,(R (R Z5016 u12 12) u76 76)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z7705 u92 92),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R (R Z2460 u16 16) u64 64),Z3689,(R Z5775 u120 120)⟩,⟨(R u93 Z1493 93),(R u113 Z2617 113),(R Z4030 u72 72),(R (R Z6291 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6770,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u102 Z1969 102),Z3049,(R (R Z4909 u12 12) u76 76)⟩,⟨⟨(R Z559 u76 76),(R (R Z7171 u64 64) u128 128),(R Z559 u76 76),(R Z559 u76 76)⟩,Z2238,Z3455,(R (R Z5054 u12 12) u76 76)⟩,⟨⟨(R Z1119 u24 24),Z7770,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u113 Z2511 113),Z3762,Z6008⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u113 Z2714 113),(R (R Z4083 u12 12) u76 76),(R (R Z6446 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6873 u64 64) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u103 (R Z2029 u101 101) 103),Z3092,(R (R Z4935 u12 12) u76 76)⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z7364,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,(R u45 Z2297 45),Z3505,Z5300⟩,⟨⟨Z1316,(R (R Z7842 u64 64) u128 128),Z1316,Z1316⟩,(R u49 Z2529 49),Z3830,Z6120⟩,⟨(R Z1788 u39 39),(R u103 Z2830 103),Z4170,Z6548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6628 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1831,Z2979,Z4468⟩,⟨⟨Z300,(R Z7096 u92 92),Z300,Z300⟩,(R u106 Z2176 106),(R Z3234 u64 64),(R (R Z4979 u12 12) u76 76)⟩,⟨⟨Z883,(R (R Z7538 u64 64) u128 128),Z883,Z883⟩,(R u45 Z2398 45),Z3596,(R Z5580 u87 87)⟩,⟨(R (R Z1407 u92 92) u95 95),(R u49 Z2589 49),Z3886,Z6238⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6680,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1854,Z3023,(R (R (R Z4746 u12 12) u72 72) u76 76)⟩,⟨⟨(R u65 Z434 65),Z7139,(R u65 Z434 65),(R u65 Z434 65)⟩,Z2217,Z3351,(R (R Z5020 u12 12) u76 76)⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z7717 u64 64) u92 92) u128 128),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u80 Z2479 80),Z3724,(R Z5864 u120 120)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R Z2650 u20 20),(R Z4046 u72 72),(R (R Z6400 u64 64) u128 128)⟩⟩,⟨⟨⟨Z88,(R (R Z6817 u64 64) u128 128),Z88,Z88⟩,(R (R u102 (R Z1974 u101 101) 102) u110 110),Z3054,(R (R (R Z4917 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z563 u76 76),Z7311,(R Z563 u76 76),(R Z563 u76 76)⟩,Z2248,Z3462,(R Z5153 u120 120)⟩,⟨⟨(R Z1170 u24 24),(R (R Z7786 u64 64) u128 128),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u113 Z2515 113),Z3769,Z6024⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2745,(R (R Z4104 u12 12) u76 76),(R Z6504 u92 92)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6970 u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,Z2049,(R (R Z3104 u92 92) u128 128),(R (R (R Z4956 u12 12) u76 76) u86 86)⟩,⟨⟨(R u80 Z755 80),(R (R Z7369 u64 64) u128 128),(R u80 Z755 80),(R u80 Z755 80)⟩,(R u45 Z2312 45),Z3531,Z5305⟩,⟨Z1353,(R u113 Z2549 113),Z3854,(R (R Z6166 u64 64) u128 128)⟩,⟨(R u103 Z1797 103),Z2852,(R Z4194 u86 86),(R (R Z6566 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6644,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1835,(R u106 Z2988 106),Z4584⟩,⟨⟨Z317,Z7100,Z317,Z317⟩,(R (R u106 Z2183 106) u110 110),(R (R Z3259 u95 95) u128 128),(R (R Z4989 u12 12) u76 76)⟩,⟨⟨(R u84 Z924 84),(R (R Z7596 u64 64) u128 128),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u109 (R u103 Z2419 103) 109),Z3633,(R Z5643 u120 120)⟩,⟨Z1417,(R u113 Z2603 113),(R Z3978 u72 72),Z6260⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6700 u64 64) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1861,Z3032,(R (R (R Z4750 u12 12) u72 72) u76 76)⟩,⟨⟨(R u106 Z504 106),Z7146,(R u106 Z504 106),(R u106 Z504 106)⟩,Z2224,Z3359,(R (R Z5045 u12 12) u76 76)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z7735,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,(R u49 Z2494 49),Z3737,Z5964⟩,⟨(R u29 Z1509 29),(R Z2654 u20 20),(R (R (R Z4062 u12 12) u76 76) u86 86),Z6418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6842,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u103 Z2010 103),Z3062,(R (R (R Z4922 u12 12) u76 76) u86 86)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z7324,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u106 Z2269 106),Z3467,(R Z5217 u86 86)⟩,⟨⟨(R u29 Z1255 29),Z7801,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2519 113),Z3797,Z6052⟩,⟨(R Z1735 u38 38),(R u102 Z2768 102),(R (R Z4111 u12 12) u76 76),(R Z6520 u92 92)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7045,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u103 (R u102 Z2057 102) 103),(R u109 (R u93 Z3147 93) 109),(R (R (R Z4963 u12 12) u76 76) u86 86)⟩,⟨⟨(R u80 Z807 80),Z7374,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u109 Z2323 109),Z3540,(R (R Z5499 u86 86) u120 120)⟩,⟨(R (R Z1359 u92 92) u94 94),(R u113 Z2554 113),Z3868,Z6182⟩,⟨Z1819,(R u49 Z2895 49),(R Z4332 u86 86),Z6572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6652 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1845,(R u106 Z2992 106),(R (R (R Z4733 u12 12) u72 72) u76 76)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z7119 u92 92),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,(R (R u106 Z2188 106) u110 110),Z3320,(R (R (R Z4998 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z960 u20 20),(R (R Z7617 u64 64) u128 128),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2424 109),Z3644,Z5693⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R u113 Z2613 113),(R (R Z3994 u72 72) u87 87),Z6280⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6710 u64 64) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1867,Z3044,(R (R Z4904 u12 12) u76 76)⟩,⟨⟨Z531,(R (R Z7157 u64 64) u128 128),Z531,Z531⟩,Z2233,Z3399,(R (R Z5050 u12 12) u76 76)⟩,⟨⟨Z1101,(R (R Z7753 u64 64) u128 128),Z1101,Z1101⟩,(R u113 Z2507 113),Z3758,Z5992⟩,⟨(R u29 Z1566 29),(R u84 Z2670 84),(R (R Z4070 u12 12) u76 76),Z6432⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6855 u64 64) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u103 Z2022 103),Z3072,(R (R Z4931 u12 12) u76 76)⟩,⟨⟨(R Z692 u16 16),Z7353,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u106 Z2279 106),Z3495,Z5271⟩,⟨⟨Z1304,(R (R Z7816 u64 64) u128 128),Z1304,Z1304⟩,(R u49 Z2524 49),Z3823,Z6096⟩,⟨(R u102 Z1750 102),Z2796,(R (R Z4120 u12 12) u76 76),(R (R (R Z6532 u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z7060,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u109 (R u106 Z2110 106) 109),(R Z3181 u64 64),(R (R (R Z4967 u12 12) u76 76) u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7387 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z2333 45),Z3579,(R Z5516 u87 87)⟩,⟨Z1369,(R u113 Z2558 113),Z3877,Z6204⟩,⟨Z1823,(R u113 Z2934 113),(R (R Z4406 u87 87) u120 120),Z6588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z6608,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1828,Z2964,Z4448⟩,⟨⟨Z247,(R (R Z7067 u64 64) u128 128),Z247,Z247⟩,(R u106 Z2166 106),(R (R Z3209 u94 94) u110 110),(R (R (R Z4976 u12 12) u76 76) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7500 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z2386 45),Z3591,(R (R Z5577 u87 87) u120 120)⟩,⟨Z1400,(R u49 Z2579 49),Z3882,Z6224⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6670 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1850,Z3011,(R (R (R Z4739 u12 12) u72 72) u76 76)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z7128,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z2205,Z3335,(R (R (R Z5017 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z1019 84),(R Z7706 u92 92),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R (R Z2461 u16 16) u64 64),Z3718,(R Z5853 u120 120)⟩,⟨(R u93 Z1494 93),Z2626,(R (R Z4036 u72 72) u120 120),(R (R Z6292 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6778 u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u102 (R Z1971 u101 101) 102) u110 110),Z3050,(R (R Z4911 u12 12) u76 76)⟩,⟨⟨(R Z560 u76 76),Z7180,(R Z560 u76 76),(R Z560 u76 76)⟩,Z2241,Z3456,(R (R Z5055 u12 12) u76 76)⟩,⟨⟨Z1160,Z7772,Z1160,Z1160⟩,(R u113 Z2512 113),Z3763,Z6012⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u113 Z2720 113),(R (R Z4084 u12 12) u76 76),(R (R Z6448 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6882 u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,Z2030,(R (R Z3101 u92 92) u128 128),(R (R Z4936 u12 12) u76 76)⟩,⟨⟨Z724,Z7365,Z724,Z724⟩,(R u45 Z2298 45),Z3506,Z5302⟩,⟨⟨Z1321,(R (R Z7848 u64 64) u128 128),Z1321,Z1321⟩,(R u49 Z2530 49),Z3843,Z6148⟩,⟨Z1789,(R (R Z2835 u87 87) u120 120),(R Z4174 u120 120),Z6552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6632,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1832,(R u106 Z2984 106),Z4474⟩,⟨⟨Z302,Z7097,Z302,Z302⟩,(R u106 Z2177 106),(R Z3235 u64 64),(R (R Z4985 u12 12) u76 76)⟩,⟨⟨(R Z906 u20 20),(R (R Z7545 u64 64) u128 128),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u109 Z2409 109),Z3613,Z5592⟩,⟨(R (R Z1408 u92 92) u95 95),(R u49 Z2590 49),(R (R (R Z3974 u12 12) u72 72) u76 76),Z6244⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6688 u64 64) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1855,Z3026,(R (R (R (R Z4747 u12 12) u72 72) u76 76) u120 120)⟩,⟨⟨(R u65 Z440 65),Z7140,(R u65 Z440 65),(R u65 Z440 65)⟩,Z2219,Z3352,(R (R Z5042 u12 12) u76 76)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,(R (R Z2482 u110 110) u128 128),Z3725,(R Z5865 u120 120)⟩,⟨(R u29 Z1505 29),(R Z2651 u20 20),(R (R Z4051 u12 12) u76 76),(R Z6408 u92 92)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R u102 (R Z1975 u101 101) 102) u110 110),Z3056,(R (R Z4918 u12 12) u76 76)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z7312,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2250,Z3463,(R Z5179 u120 120)⟩,⟨⟨(R Z1171 u24 24),(R (R Z7795 u64 64) u128 128),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u113 Z2516 113),Z3771,(R (R Z6026 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2749,(R (R (R Z4105 u12 12) u76 76) u120 120),(R Z6508 u92 92)⟩⟩,⟨⟨⟨Z141,(R (R (R Z6991 u64 64) u92 92) u128 128),Z141,Z141⟩,Z2050,(R u45 (R u29 Z3115 29) 45),(R (R (R Z4960 u12 12) u76 76) u86 86)⟩,⟨⟨(R u80 Z757 80),Z7370,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u109 Z2318 109),Z3533,Z5306⟩,⟨(R (R Z1354 u92 92) u94 94),(R u113 Z2550 113),Z3855,(R (R Z6168 u64 64) u128 128)⟩,⟨(R u103 Z1809 103),(R (R Z2862 u24 24) u64 64),Z4231,(R (R Z6567 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6648,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1836,(R u106 Z2989 106),Z4588⟩,⟨⟨(R Z322 u39 39),Z7101,(R Z322 u39 39),(R Z322 u39 39)⟩,(R (R u106 Z2184 106) u110 110),(R (R Z3260 u95 95) u128 128),(R (R Z4990 u12 12) u76 76)⟩,⟨⟨(R Z934 u86 86),Z7597,(R Z934 u86 86),(R Z934 u86 86)⟩,(R u109 Z2420 109),Z3639,Z5644⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R u113 Z2604 113),(R Z3982 u72 72),Z6268⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6704,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1864,Z3035,(R (R Z4770 u72 72) u87 87)⟩,⟨⟨(R Z506 u76 76),Z7149,(R Z506 u76 76),(R Z506 u76 76)⟩,Z2225,Z3382,(R (R Z5046 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R Z7740 u64 64) u128 128),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,(R u49 Z2496 49),Z3739,Z5968⟩,⟨(R u29 Z1510 29),Z2662,(R (R (R Z4064 u12 12) u76 76) u86 86),Z6420⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6847 u64 64) u128 128),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u103 Z2011 103),Z3066,(R (R (R Z4923 u12 12) u76 76) u87 87)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7344 u92 92),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u106 Z2270 106),Z3488,(R Z5223 u87 87)⟩,⟨⟨Z1278,(R (R Z7802 u64 64) u128 128),Z1278,Z1278⟩,(R u113 Z2521 113),Z3799,Z6080⟩,⟨(R Z1736 u42 42),(R u102 Z2777 102),(R (R Z4115 u12 12) u76 76),(R Z6524 u92 92)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z7054,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u103 (R u102 Z2058 102) 103),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4964 u12 12) u76 76) u86 86)⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z7375,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,(R u109 Z2324 109),Z3542,(R Z5500 u86 86)⟩,⟨Z1360,(R u113 Z2555 113),Z3873,Z6184⟩,⟨Z1820,(R u113 Z2921 113),(R Z4350 u86 86),Z6576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6656,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1846,Z2994,(R (R (R Z4734 u12 12) u72 72) u76 76)⟩,⟨⟨Z354,(R Z7120 u92 92),Z354,Z354⟩,Z2189,Z3324,(R (R Z5000 u12 12) u76 76)⟩,⟨⟨(R u84 Z970 84),(R (R Z7631 u64 64) u128 128),(R u84 Z970 84),(R u84 Z970 84)⟩,Z2435,Z3649,Z5696⟩,⟨(R u29 Z1475 29),(R u113 Z2614 113),(R Z3998 u72 72),Z6284⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6712 u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1894 u38 38) u39 39),Z3046,(R (R (R Z4906 u12 12) u76 76) u86 86)⟩,⟨⟨(R Z536 u12 12),(R (R Z7162 u64 64) u128 128),(R Z536 u12 12),(R Z536 u12 12)⟩,Z2235,Z3427,(R (R (R Z5051 u12 12) u76 76) u120 120)⟩,⟨⟨Z1114,(R (R Z7758 u64 64) u128 128),Z1114,Z1114⟩,(R u113 Z2508 113),Z3759,Z5996⟩,⟨(R u29 Z1567 29),(R Z2675 u120 120),(R (R Z4071 u12 12) u76 76),Z6436⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6857,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u103 (R Z2024 u101 101) 103),Z3080,(R (R Z4932 u12 12) u76 76)⟩,⟨⟨(R Z694 u16 16),Z7354,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u106 Z2280 106),Z3498,Z5272⟩,⟨⟨Z1307,(R (R Z7817 u64 64) u128 128),Z1307,Z1307⟩,(R u49 Z2525 49),Z3826,(R (R Z6098 u64 64) u128 128)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z2802,Z4122,Z6536⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7061,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u109 (R u106 Z2115 106) 109),(R Z3182 u64 64),(R (R (R Z4969 u12 12) u76 76) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7391 u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z2339 45),Z3581,(R Z5526 u87 87)⟩,⟨Z1370,Z2575,Z3878,Z6208⟩,⟨Z1824,Z2942,(R Z4414 u87 87),Z6592⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15007 ok15007)
