import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s27484 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 783715955963707422) (lf 548869) (lf 548869)) (node (lf 134702859460773) (lf 9150666016837537234984) (lf 134702859460773) (lf 134702859460773)) (node (lf 972895731106496662) (lf 129754721378412) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712114357) (lf 1108004263508508752) (lf 16712114357) (lf 16712114357))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 1400987) (lf 9297978763947629002798) (lf 1400987) (lf 1400987)) (node (lf 15101305049) (lf 140748628738056) (lf 15101305049) (lf 15101305049)) (lf 141304224719085)) (node (node (lf 88255274414894044026257412) (lf 1008923975214694486) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940559313576148996) (lf 8855301946572114755638) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 1108004263508508686) (lf 16040911015) (lf 16040911015)) (lf 3440925)) (node (node (lf 11611234469) (lf 7896071241543333707806) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947084) (lf 9150666036628746534988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1062950678270148646) (lf 1957999) (lf 1957999)) (lf 3539273))) (node (node (node (lf 1089541) (lf 1116982328389730334) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 8264952087519248678956) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384969) (lf 1071965571220619334) (lf 14564384969) (lf 14564384969)) (node (lf 136905775538359) (lf 9076897092324469669996) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532435) (lf 918834384642424867) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 8855355985369596788782) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 140750776483848) (lf 1990885) (lf 1990885)) (lf 17181819070)) (node (node (lf 30239321546759) (lf 1135039058432458864) (lf 30239321546759) (lf 30239321546759)) (node (lf 15503909063) (lf 8855446061760190873654) (lf 15503909063) (lf 15503909063)) (node (lf 136904835899561) (lf 828753600967917590) (lf 136904835899561) (lf 136904835899561)) (lf 3227943)) (node (node (lf 11745452199) (lf 8855401012569777553438) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 90170355646472) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1153055656166457382) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 1134999473396146216) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 7527172396562072010796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 140751984877656) (lf 680011) (lf 680011)) (lf 66528306077785)) (node (node (lf 153937533648904) (lf 918839888039215168) (lf 153937533648904) (lf 153937533648904)) (node (lf 1564855) (lf 8855256909476329340980) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 972858889278226444) (lf 7315693605) (lf 7315693605)) (lf 141303956250849)) (node (node (lf 57727112241189) (lf 7527046288075924013086) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 8265105220901695832128) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 8707610890496253411364) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3424565)) (node (node (lf 1581225) (lf 7084333443002902364200) (lf 1581225) (lf 1581225)) (node (lf 16443482329) (lf 12349300750) (lf 16443482329) (lf 16443482329)) (node (lf 17248952557) (lf 1062977067757174888) (lf 17248952557) (lf 17248952557)) (lf 3342703))) (node (node (node (lf 2885787659) (lf 1135001675037114412) (lf 2885787659) (lf 2885787659)) (node (lf 499755) (lf 9298167914032467279916) (lf 499755) (lf 499755)) (node (lf 1024093) (lf 118753161494536) (lf 1024093) (lf 1024093)) (lf 136905641238745)) (node (node (lf 1843359) (lf 1008916274136809539) (lf 1843359) (lf 1843359)) (node (lf 17248559293) (lf 8855355988668131672116) (lf 17248559293) (lf 17248559293)) (node (lf 7449944167) (lf 1071975465952673804) (lf 7449944167) (lf 7449944167)) (lf 3227913)) (node (node (lf 3154485291) (lf 7379508364282998194206) (lf 3154485291) (lf 3154485291)) (node (lf 127556839325892) (lf 8855401035659521736776) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127639725) (lf 1107975676206120996) (lf 139104127639725) (lf 139104127639725)) (lf 3506497)) (node (node (lf 64324987412517) (lf 9298023796645367906344) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 1107970730551590934) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329300533) (lf 1153040265016705092) (lf 68727329300533) (lf 68727329300533)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 819744752982736926) (lf 1106053) (lf 1106053)) (node (lf 9002857885867424759956) (lf 6715398563727063498796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 107762542051396) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 1108015258624950352) (lf 16443547829) (lf 16443547829))) (node (node (lf 434197) (lf 918833290969448500) (lf 434197) (lf 434197)) (node (lf 4362575917) (lf 8265006131814288850990) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 127555697704968) (lf 843877) (lf 843877)) (lf 1153060609204256988)) (node (node (lf 99517413499013) (lf 1117010363385823299) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 8265042165009354391606) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 828753600833699860) (lf 1908841) (lf 1908841)) (lf 3359007)) (node (node (lf 15906218149) (lf 9298023791147809767454) (lf 15906218149) (lf 15906218149)) (node (lf 129757137707210) (lf 9150593984532266614870) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175194347) (lf 972868784883367974) (lf 16175194347) (lf 16175194347)) (lf 3539277))) (node (node (node (lf 4630585349) (lf 774711505823563816) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 7379517379178834346028) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 118757658394704) (lf 136903762043081) (lf 136903762043081)) (lf 136905775440087)) (node (node (lf 819742003734659206) (lf 963870381587324982) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 8855401021365870575662) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 17180524552) (lf 1892547) (lf 1892547)) (lf 17249050849)) (node (node (lf 88858040197222780681601030) (lf 6420223629252828135454) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 9298239977124063477814) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052579048063144) (lf 7969876227838769135638) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457321)) (node (node (lf 131403384971431) (lf 9150593953745941037086) (lf 131403384971431) (lf 131403384971431)) (node (lf 7718232147) (lf 108862053597192) (lf 7718232147) (lf 7718232147)) (node (lf 62129722695761) (lf 972886383511928902) (lf 62129722695761) (lf 62129722695761)) (lf 3473761))) (node (node (node (lf 4764852231) (lf 819749694678155308) (lf 4764852231) (lf 4764852231)) (node (lf 136902151184567) (lf 9150485875051465343020) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810635) (lf 1108015261108060268) (lf 1810635) (lf 1810635)) (lf 1693419988130267224)) (node (node (lf 1269899) (lf 1008911880586788928) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 140748494503948) (lf 15906709733) (lf 15906709733)) (lf 3195139)) (node (node (lf 1333122667058085924) (lf 9150359766565317345310) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 57730333810761) (lf 8855446067257749012544) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792478797) (lf 1044936279626416164) (lf 68726792478797) (lf 68726792478797)) (lf 3473719)) (node (node (lf 1466419) (lf 7527082322370501181480) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 101165472841748) (lf 16443482309) (lf 16443482309)) (node (lf 7986913395) (lf 140753461772398) (lf 7986913395) (lf 7986913395)) (lf 3482023))) (node (node (node (lf 5167489035) (lf 864786796906020910) (lf 5167489035) (lf 5167489035)) (node (lf 1007679) (lf 6715425586424339398702) (lf 1007679) (lf 1007679)) (node (lf 1810637) (lf 101165136265224) (lf 1810637) (lf 1810637)) (lf 141303956054201)) (node (node (lf 319523) (lf 1135017068199903304) (lf 319523) (lf 319523)) (node (lf 2105537) (lf 8855401024664405458996) (lf 2105537) (lf 2105537)) (node (lf 7986864231) (lf 747687700647411726) (lf 7986864231) (lf 7986864231)) (lf 3178765)) (node (node (lf 15772000427) (lf 8855247890182446678046) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 9150593976835685220424) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 1153040262869221412) (lf 132507057823917) (lf 132507057823917)) (lf 3195205)) (node (node (lf 11363716799950764785700) (lf 9298059825442386935848) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215151126) (lf 1044925283906158628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781798452) (lf 972886377069412422) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 918821190502735902) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 1071964473856475204) (lf 5973401673) (lf 5973401673)) (node (lf 66528440148023) (lf 8781713147352444665944) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 98966046916740) (lf 1008905283517022260) (lf 98966046916740) (lf 98966046916740)) (node (lf 499765) (lf 7527172397661583638574) (lf 499765) (lf 499765)) (node (lf 843843) (lf 107757508788232) (lf 843843) (lf 843843)) (lf 1139544861982818492)) (node (node (lf 8412526040113757855906) (lf 1080987066810892384) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 140747421122580) (lf 66527500509225) (lf 66527500509225)) (lf 3490079)) (node (node (lf 1433647) (lf 9150485867354883948574) (lf 1433647) (lf 1433647)) (node (lf 15973564614) (lf 9298276023513268551766) (lf 15973564614) (lf 15973564614)) (node (lf 1974511) (lf 8560262118987189125158) (lf 1974511) (lf 1974511)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 864783498371137576) (lf 4630814725) (lf 4630814725)) (node (lf 135801968418967) (lf 9297978762848117375020) (lf 135801968418967) (lf 135801968418967)) (node (lf 136904298930377) (lf 17181139024) (lf 136904298930377) (lf 136904298930377)) (lf 16577781975)) (node (node (lf 963870386419851398) (lf 1080963973643788342) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309039) (lf 9150593962542034059310) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 140751984590856) (lf 1990819) (lf 1990819)) (lf 17249018049)) (node (node (lf 127005875314855) (lf 8264898036627138740254) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852103) (lf 8855337980866691924032) (lf 48933703852103) (lf 48933703852103)) (node (lf 9150666052578913616040) (lf 140747555340310) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457325)) (node (node (lf 1433773) (lf 9298275992726942973982) (lf 1433773) (lf 1433773)) (node (lf 1728659) (lf 129752774836232) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921232) (lf 127555697705040) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 918828887084392492) (lf 13355901063) (lf 13355901063)) (node (lf 136901614280873) (lf 9150503889449974857772) (lf 136901614280873) (lf 136901614280873)) (node (lf 1663131) (lf 140753863925876) (lf 1663131) (lf 1663131)) (lf 141303956300009)) (node (node (lf 1279072875734794252) (lf 1116998271643877440) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 175926223028284) (lf 9298023803242437673012) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 17181376524) (lf 16443613413) (lf 16443613413)) (lf 3318163)) (node (node (lf 15637749927) (lf 7527055295275178770462) (lf 15637749927) (lf 15637749927)) (node (lf 99135754527527676485877828) (lf 9298239982621621616704) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68727060930605) (lf 1153029267752779812) (lf 68727060930605) (lf 68727060930605)) (lf 3440955)) (node (node (lf 12282405043) (lf 7084369471799921393704) (lf 12282405043) (lf 12282405043)) (node (lf 990910679371776148) (lf 1062934734143586324) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577880243) (lf 8560181070686570725444) (lf 16577880243) (lf 16577880243)) (lf 3309941))) (node (node (node (lf 25840603750407) (lf 918829986596020270) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548467) (lf 8264952088618760306734) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 972867685371379720) (lf 6510338079) (lf 6510338079)) (lf 9187586568371679461560)) (node (node (lf 1368227) (lf 1008918473160097859) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 9150593965840568942644) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1044926379994693646) (lf 7986798631) (lf 7986798631)) (lf 3244303)) (node (node (lf 1417261) (lf 7379517371482252951582) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 9298276015816687157320) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 1153051257985663012) (lf 139104127590573) (lf 139104127590573)) (lf 3342661)) (node (node (lf 99517816152213) (lf 9298077839840896450600) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415315) (lf 101166211096614) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549875) (lf 8781623065464292442182) (lf 16980549875) (lf 16980549875)) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 1008893184392585246) (lf 1597575) (lf 1597575)) (node (lf 11437512784544503578662) (lf 7084360466799689891884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967257) (lf 108859906195526) (lf 8120967257) (lf 8120967257)) (node (lf 13798705064518622167094) (lf 9076870059731589120088) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 5838725143) (lf 1116991674574110772) (lf 5838725143) (lf 5838725143)) (node (lf 1024061) (lf 9150485876150976970798) (lf 1024061) (lf 1024061)) (node (lf 548899) (lf 108857020432392) (lf 548899) (lf 548899)) (lf 16577847487)) (node (node (lf 1368103) (lf 1117015865977405536) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8265105215404137693238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 1153049057888632852) (lf 136905372803303) (lf 136905372803303)) (lf 3260709)) (node (node (lf 11142112669538808283150) (lf 8855355976573503766558) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15973564614) (lf 9298276037806919712880) (lf 15973564614) (lf 15973564614)) (node (lf 16040943791) (lf 1153049059096592422) (lf 16040943791) (lf 16040943791)) (lf 3359067))) (node (node (node (lf 107763146588293) (lf 1008898686447255592) (lf 107763146588293) (lf 107763146588293)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 1071975468972752984) (lf 1007709) (lf 1007709)) (lf 2039929)) (node (node (lf 5972877321) (lf 900825483422728227) (lf 5972877321) (lf 5972877321)) (node (lf 12953575599) (lf 9298276001523035996206) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1108015258624950280) (lf 7047258181) (lf 7047258181)) (lf 141304224751857)) (node (node (lf 8486322021408760414342) (lf 6641602572536254922782) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 8265060184905422045248) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 9076861016248450646038) (lf 15906726091) (lf 15906726091)) (lf 3457327)) (node (node (lf 1974447) (lf 8264916056523206393896) (lf 1974447) (lf 1974447)) (node (lf 14564352197) (lf 12349300748) (lf 14564352197) (lf 14564352197)) (node (lf 16175194345) (lf 1062968271664152664) (lf 16175194345) (lf 16175194345)) (lf 3309929))) (node (node (node (lf 2751537157) (lf 1008900880973979692) (lf 2751537157) (lf 2751537157)) (node (lf 1116998273120780456) (lf 9150548925446248644652) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389402717) (lf 127550328242184) (lf 8389402717) (lf 8389402717)) (lf 136905775456441)) (node (node (lf 1288081174635470862) (lf 918844280247222307) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581247) (lf 9150485879449511854132) (lf 1581247) (lf 1581247)) (node (lf 16443547813) (lf 127550328799244) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 128105521160357) (lf 9150368773764572102686) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906183) (lf 8855355999663247949896) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091627) (lf 1044925280483409956) (lf 139104396091627) (lf 139104396091627)) (lf 3375425)) (node (node (lf 16308920467) (lf 7896071247040891846696) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269854576788) (lf 1044920335768289302) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 68727597867123) (lf 140750642348100) (lf 68727597867123) (lf 68727597867123)) (lf 3277175))) (node (node (node (lf 1543675923) (lf 1116988376039227438) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 7896026214343152943150) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348696) (lf 91264834125832) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675347516)) (node (node (lf 29140078370853) (lf 1117004868713644108) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 135247849717774) (lf 15638257863) (lf 15638257863)) (lf 3424537)) (node (node (lf 11068532865973856059428) (lf 9150404802561591132190) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 9298122895628379537484) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 882806693175001126) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293511)) (node (node (lf 101716973625493) (lf 9298122875837170237480) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1071947981182058534) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 1044953867785797712) (lf 16980582645) (lf 16980582645)) (lf 3383707))))) (node (node (node (node (node (lf 548871) (lf 783713201077731358) (lf 548871) (lf 548871)) (node (lf 134702322458773) (lf 9298239969427482083368) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 130854233006190) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549861) (lf 140751984590928) (lf 16980549861) (lf 16980549861))) (node (node (lf 172051) (lf 864790088998453300) (lf 172051) (lf 172051)) (node (lf 855787295240175770) (lf 7379562416274619760686) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 17248821469) (lf 107764488110088) (lf 17248821469) (lf 17248821469)) (lf 141304224719037)) (node (node (lf 99517413531813) (lf 1008923970718318659) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758963909) (lf 9150449851752004452406) (lf 13758963909) (lf 13758963909)) (node (lf 16577781959) (lf 1108015258624950286) (lf 16577781959) (lf 16577781959)) (lf 3473693)) (node (node (lf 15906218155) (lf 8265006123018195828766) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939107644646129676) (lf 9298239989218691383372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929839) (lf 140749837746214) (lf 62129856929839) (lf 62129856929839)) (lf 3391821))) (node (node (node (lf 872488965) (lf 1116979577060089886) (lf 872488965) (lf 872488965)) (node (lf 101717107957911) (lf 8855247897879028072492) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 1098987168984891462) (lf 16711885015) (lf 16711885015)) (node (lf 16712130791) (lf 1153056760375722092) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985488007) (lf 918834390481076278) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091061) (lf 9150503890549486485550) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 118753162035208) (lf 1876163) (lf 1876163)) (lf 16510730430)) (node (node (lf 30239724199943) (lf 1135039055815114819) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430036103) (lf 9150593966940080570422) (lf 14430036103) (lf 14430036103)) (node (lf 128108474212521) (lf 972878684648833046) (lf 128108474212521) (lf 128108474212521)) (lf 3309863)) (node (node (lf 16040452267) (lf 9150548917749667250206) (lf 16040452267) (lf 16040452267)) (node (lf 1513262256791060552) (lf 91269867290632) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856946281) (lf 1153056755678101542) (lf 62129856946281) (lf 62129856946281)) (lf 3375457))) (node (node (node (lf 4764803079) (lf 783720904101576748) (lf 4764803079) (lf 4764803079)) (node (lf 106115288719541) (lf 7896107278036934131756) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007699) (lf 1062977065811017832) (lf 1007699) (lf 1007699)) (lf 1693419988264583272)) (node (node (lf 153937533632520) (lf 918839882200670272) (lf 153937533632520) (lf 153937533632520)) (node (lf 12819226783) (lf 9297978767246163886132) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 747687700647411724) (lf 7852564549) (lf 7852564549)) (lf 9482761497348356702400)) (node (node (lf 57727112241161) (lf 7895981169550786134046) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 8855401031261475225664) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1153012775078117412) (lf 1941613) (lf 1941613)) (lf 3359031)) (node (node (lf 1974441) (lf 8264925063722461151272) (lf 1974441) (lf 1974441)) (node (lf 16443449541) (lf 129752774836238) (lf 16443449541) (lf 16443449541)) (node (lf 17248952553) (lf 140753059119208) (lf 17248952553) (lf 17248952553)) (lf 3408241))) (node (node (node (lf 13624500363) (lf 1135001672419401772) (lf 13624500363) (lf 13624500363)) (node (lf 1007677) (lf 9150666019036560490540) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 127550328258568) (lf 1843421) (lf 1843421)) (lf 136905641238713)) (node (node (lf 1843393) (lf 1080973869248479299) (lf 1843393) (lf 1843393)) (node (lf 1581241) (lf 9150503893848021368884) (lf 1581241) (lf 1581241)) (node (lf 7986815079) (lf 1108015258624950284) (lf 7986815079) (lf 7986815079)) (lf 3260681)) (node (node (lf 90068884478223274941366282) (lf 7527082316872943042590) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127557845983430) (lf 9150548940839411433544) (lf 127557845983430) (lf 127557845983430)) (node (lf 130307900154029) (lf 140748494864420) (lf 130307900154029) (lf 130307900154029)) (lf 3522881)) (node (node (lf 64324987412501) (lf 7527172394363048755240) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 747687708499165220) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936103172250681444) (lf 1153049061109858372) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 819741998096760862) (lf 1138821) (lf 1138821)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 972885279906660420) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298276040563618513076) (lf 140753326932048) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3556941829) (lf 918833285130903604) (lf 3556941829) (lf 3556941829)) (node (lf 532541) (lf 8855301942174068244526) (lf 532541) (lf 532541)) (node (lf 942181) (lf 129754720993288) (lf 942181) (lf 942181)) (lf 1153060609204256956)) (node (node (lf 125906229502117) (lf 1135024764781297750) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 8855337975369133785142) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642313) (lf 1044936278552674324) (lf 66528037642313) (lf 66528037642313)) (lf 3408159)) (node (node (lf 15906349229) (lf 7527172388865490616350) (lf 15906349229) (lf 15906349229)) (node (lf 1062970472097464516) (lf 9298167937122211463254) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194347) (lf 1044926379995037734) (lf 16175194347) (lf 16175194347)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 783718705078321192) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 118755510911056) (lf 15101272265) (lf 15101272265)) (lf 136905775308983)) (node (node (lf 963857191810515078) (lf 963877534855512118) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592311) (lf 9150548926545760272430) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 1044953867785797640) (lf 1892515) (lf 1892515)) (lf 17249050817)) (node (node (lf 88859811084653856798556166) (lf 6641584558137745408030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 7527172407557188288576) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855486620552901755048) (lf 972859988790345750) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162411)) (node (node (lf 1071961176664260774) (lf 9298167906335885885470) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151123) (lf 108859906113544) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662171752) (lf 1098987173078532166) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490145))) (node (node (node (lf 2617434119) (lf 864785697394393132) (lf 2617434119) (lf 2617434119)) (node (lf 136901614297257) (lf 9298059827641410191404) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810587) (lf 140753327317100) (lf 1810587) (lf 1810587)) (lf 136905775554793)) (node (node (lf 156134677839884) (lf 1008911876090257472) (lf 156134677839884) (lf 156134677839884)) (node (lf 175926223028284) (lf 8265006135112823734324) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 140748628738060) (lf 16443580645) (lf 16443580645)) (lf 3219847)) (node (node (lf 1333122667058085896) (lf 9297933719155262193694) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 48933703852041) (lf 9150593972437638709312) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792478765) (lf 1062950678135930916) (lf 68726792478765) (lf 68726792478765)) (lf 3522871)) (node (node (lf 3691421747) (lf 7896017203845363302440) (lf 3691421747) (lf 3691421747)) (node (lf 14832672917) (lf 101165002874900) (lf 14832672917) (lf 14832672917)) (node (lf 16577896691) (lf 140753864425588) (lf 16577896691) (lf 16577896691)) (lf 3178869))) (node (node (node (lf 5167751181) (lf 864786790463569966) (lf 5167751181) (lf 5167751181)) (node (lf 417835) (lf 7084360467899201519662) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 972859988789870600) (lf 2072797) (lf 2072797)) (lf 136904835801273)) (node (node (lf 352291) (lf 1135017065582231619) (lf 352291) (lf 352291)) (node (lf 565315) (lf 9150548929844295155764) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 90165322481678) (lf 7449927751) (lf 7449927751)) (lf 3244301)) (node (node (lf 11745452171) (lf 9150395795362336374814) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 9298167929425630068808) (lf 1925323) (lf 1925323)) (node (lf 139104396091597) (lf 8707908128071660404772) (lf 139104396091597) (lf 139104396091597)) (lf 3227973)) (node (node (lf 11363716799950764785684) (lf 7896125290236420390952) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511405016791359471638) (lf 1062939682415673380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13724936103172250566708) (lf 1044943972181082182) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 918821190502998046) (lf 1138823) (lf 1138823)) (node (lf 65424633258023) (lf 8855220876281263800364) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 1098986069473263684) (lf 8120901719) (lf 8120901719)) (node (lf 65428660084791) (lf 9076861052532334362712) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237015) (lf 1008905279020490804) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 7896107279136445759534) (lf 8389107765) (lf 8389107765)) (node (lf 942187) (lf 972885277557686280) (lf 942187) (lf 942187)) (lf 17249001711)) (node (node (lf 8412490009117514285188) (lf 1080987063388209219) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 8855355989767643299894) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 8560262109091584475156) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522847)) (node (node (lf 25841409253391) (lf 9298059819944828796958) (lf 25841409253391) (lf 25841409253391)) (node (lf 1654982) (lf 9150666047623862812768) (lf 1654982) (lf 1654982)) (node (lf 16175194287) (lf 8781623047872106397734) (lf 16175194287) (lf 16175194287)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 900812295390167080) (lf 11074183301) (lf 11074183301)) (node (lf 105015642742935) (lf 7379562415175108132908) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570696) (lf 1044953871208480856) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16577781943)) (node (node (lf 7896026205551422750854) (lf 1116992771199623222) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 9298167915131978907694) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1062977062656868360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17248952545)) (node (node (lf 6715398561535624495238) (lf 8855193846986918133790) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 9150485886046581620800) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 8560262110191096102934) (lf 1925227) (lf 1925227)) (lf 3506477)) (node (node (lf 1433769) (lf 6420241649148895789096) (lf 1433769) (lf 1433769)) (node (lf 16309215443) (lf 134150821412872) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 129754720993360) (lf 132507192107241) (lf 132507192107241)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 963864889196724268) (lf 13356032135) (lf 13356032135)) (node (lf 864792845495992488) (lf 9298077842039919706156) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 120960373571738) (lf 90162369495048) (lf 120960373571738) (lf 120960373571738)) (lf 141303956299993)) (node (node (lf 1302559) (lf 1116998268757762112) (lf 1302559) (lf 1302559)) (node (lf 21475369022) (lf 7527172400960118521908) (lf 21475369022) (lf 21475369022)) (node (lf 15906676933) (lf 972885277557686284) (lf 15906676933) (lf 15906676933)) (lf 3449251)) (node (node (lf 128105521160359) (lf 7895990176750040891422) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 9298276011418640646208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722466349) (lf 891802891542118436) (lf 62129722466349) (lf 62129722466349)) (lf 3506491)) (node (node (lf 12148170899) (lf 8264961092519480180776) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691476) (lf 101165472858134) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16309182643) (lf 1153030369411907652) (lf 16309182643) (lf 16309182643)) (lf 3342709))) (node (node (node (lf 1215988393071165446) (lf 963865983540813870) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1548459) (lf 8855247898978539700270) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1062939679260966920) (lf 6376054815) (lf 6376054815)) (lf 1024123)) (node (node (lf 1400995) (lf 1080976071694614604) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 9298167918430513791028) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 17181376526) (lf 6912794663) (lf 6912794663)) (lf 3326223)) (node (node (lf 24741897609229) (lf 7527091324072197799966) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 8265105227498765598796) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1153052357497307172) (lf 130307497500845) (lf 130307497500845)) (lf 3162439)) (node (node (lf 103916265447589) (lf 8265105207707556298792) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 972868789379727398) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1153040265150922822) (lf 139104664576181) (lf 139104664576181)) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 1008913529518686238) (lf 1204363) (lf 1204363)) (node (lf 11437512784544503578646) (lf 7379508371979579588652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901705) (lf 972886379418288198) (lf 8120901705) (lf 8120901705)) (node (lf 113038991888536552793096246) (lf 1153052360986968152) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838921751) (lf 1135006073083625524) (lf 5838921751) (lf 5838921751)) (node (lf 12953559221) (lf 9298059828740921819182) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 972886377069330440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17181884654)) (node (node (lf 30239724216359) (lf 1135030262339436640) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430052551) (lf 8855401025763917086774) (lf 14430052551) (lf 14430052551)) (node (lf 136904835915977) (lf 9076861015148939018260) (lf 136904835915977) (lf 136904835915977)) (lf 3309861)) (node (node (lf 11142328850567594852390) (lf 9150503881753393463326) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395977) (lf 17181139067) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958119) (lf 9076861025044543668262) (lf 1958119) (lf 1958119)) (lf 3391835))) (node (node (node (lf 1105927) (lf 1008898681950724136) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 8855301941074556616748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 1071975466825269336) (lf 778323) (lf 778323)) (lf 66528440393833)) (node (node (lf 5972860937) (lf 900825489529700416) (lf 5972860937) (lf 5972860937)) (node (lf 1581247) (lf 7084369478396991160372) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 140753326931976) (lf 7047258149) (lf 7047258149)) (lf 141304224751841)) (node (node (lf 8486322024707295297670) (lf 6715389548831227346974) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 8855355995265201438784) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 828753601907441700) (lf 15906726059) (lf 15906726059)) (lf 3195187)) (node (node (lf 1417385) (lf 8855211866882985787432) (lf 1417385) (lf 1417385)) (node (lf 16443449555) (lf 107762541953036) (lf 16443449555) (lf 16443449555)) (node (lf 17248952559) (lf 1071975470918910040) (lf 17248952559) (lf 17248952559)) (lf 3342697))) (node (node (node (lf 4899282953) (lf 1008913530458210348) (lf 4899282953) (lf 4899282953)) (node (lf 1116998273120764072) (lf 9298122878036193493036) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 794717) (lf 17179967496) (lf 794717) (lf 794717)) (lf 136905775325369)) (node (node (lf 12819095703) (lf 918844280247222339) (lf 12819095703) (lf 12819095703)) (node (lf 17248559295) (lf 9298059832039456702516) (lf 17248559295) (lf 17248559295)) (node (lf 15369543845) (lf 17180524556) (lf 15369543845) (lf 15369543845)) (lf 3383707)) (node (node (lf 15637881001) (lf 9297942726354516951070) (lf 15637881001) (lf 15637881001)) (node (lf 128107668906181) (lf 9150503904843137646664) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873101) (lf 1062939679261327396) (lf 132507057873101) (lf 132507057873101)) (lf 3408193)) (node (node (lf 8929043885775664726162) (lf 8265006128515753967656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 1062934734277804054) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 8560262135479863541828) (lf 68727329415221) (lf 68727329415221)) (lf 3309943))) (node (node (node (lf 10134659219) (lf 1135002771931029550) (lf 10134659219) (lf 10134659219)) (node (lf 1564827) (lf 8264961095818015064110) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 972868784883023880) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675216444)) (node (node (lf 29139809902597) (lf 1117004865827602499) (lf 29139809902597) (lf 29139809902597)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 17180524558) (lf 15638257831) (lf 15638257831)) (lf 3473689)) (node (node (lf 11068532857727317475340) (lf 9297978755151535980574) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 8855446073854818779212) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 101166210482214) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342663)) (node (node (lf 134702591025317) (lf 8855446054063609479208) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 140748629696550) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028021) (lf 1062968266563715152) (lf 139104933028021) (lf 139104933028021)) (lf 756694358199435294))))) (node (node (node (node (node (lf 548875) (lf 810737553727979550) (lf 548875) (lf 548875)) (node (lf 6936804533563976614036) (lf 9298275998224501112872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 17181376667) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461493) (lf 1062977062656868432) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3556941843) (lf 900818892459933748) (lf 3556941843) (lf 3556941843)) (node (lf 1548349) (lf 7527136368864564609070) (lf 1548349) (lf 1548349)) (node (lf 17248821465) (lf 12348686344) (lf 17248821465) (lf 17248821465)) (lf 141304224653501)) (node (node (lf 99517145063557) (lf 1080981569252753494) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 9298023804341949300790) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 140753326931982) (lf 16577781927) (lf 16577781927)) (lf 3490077)) (node (node (lf 130303739125925) (lf 8855301933377975222302) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 9298276018015710412876) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856897071) (lf 1153029267886997542) (lf 62129856897071) (lf 62129856897071)) (lf 3457357))) (node (node (node (lf 1409359877) (lf 1134996726899245086) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 9297969755648862617644) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 1107994368239648838) (lf 123709622509769) (lf 123709622509769)) (lf 16712130775)) (node (node (lf 118208171532423) (lf 918834384642531382) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091053) (lf 9298077843139431333934) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 127550328799240) (lf 1876131) (lf 1876131)) (lf 17249050873)) (node (node (lf 56628540203047) (lf 1135043456478969976) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 9298167919530025418806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835670185) (lf 140749837615126) (lf 136904835670185) (lf 136904835670185)) (lf 3326247)) (node (node (lf 12819226791) (lf 9298122870339612098590) (lf 12819226791) (lf 12819226791)) (node (lf 1513271052884082760) (lf 12349300744) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856946257) (lf 1062957276547874884) (lf 62129856946257) (lf 62129856946257)) (lf 3408225))) (node (node (node (lf 1543626759) (lf 810742501865848876) (lf 1543626759) (lf 1543626759)) (node (lf 101717107974313) (lf 8265042159511796252716) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765696389844770111562) (lf 140753058881640) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 1693419988264583256)) (node (node (lf 1302683) (lf 963875884313002048) (lf 1302683) (lf 1302683)) (node (lf 1564847) (lf 7379562419573154644020) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 90165322481676) (lf 7852564517) (lf 7852564517)) (lf 3162371)) (node (node (lf 57727112224777) (lf 8264916051025648255006) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 9150548936441364922432) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930667) (lf 101166076264484) (lf 68727060930667) (lf 68727060930667)) (lf 3408183)) (node (node (lf 1974465) (lf 9297942731852075089960) (lf 1974465) (lf 1974465)) (node (lf 14564237461) (lf 698140415546802196) (lf 14564237461) (lf 14564237461)) (node (lf 1153054011731837160) (lf 1108015263054217324) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3441009))) (node (node (node (lf 111062084173963) (lf 810743601377476654) (lf 111062084173963) (lf 111062084173963)) (node (lf 516147) (lf 9298239971626505338924) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 17179983880) (lf 15101305037) (lf 15101305037)) (lf 141303956185305)) (node (node (lf 15033958558) (lf 1117002666804314147) (lf 15033958558) (lf 15033958558)) (node (lf 17248559289) (lf 9298077846437966217268) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 140753326931980) (lf 7047274567) (lf 7047274567)) (lf 3293449)) (node (node (lf 11745468587) (lf 7896017198347805163550) (lf 11745468587) (lf 11745468587)) (node (lf 127557845983428) (lf 9298122893429356281928) (lf 127557845983428) (lf 127557845983428)) (node (lf 139104396091621) (lf 8560262117887677497380) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 64324987297813) (lf 8855337967672552390696) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 101166076878884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936103172250681396) (lf 9076861041537218084932) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 864777994370547742) (lf 1204357) (lf 1204357)) (node (lf 9002857884217955877012) (lf 7527055302971760164908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1044942873944719428) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 8707908156658962727000) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 963869287243235380) (lf 12147925139) (lf 12147925139)) (node (lf 8389140541) (lf 9150449847353957941294) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 17181376520) (lf 827459) (lf 827459)) (lf 1153060609204125884)) (node (node (lf 125905692565637) (lf 1135024762163740739) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931077) (lf 9298059833138968330294) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642281) (lf 140749837598740) (lf 66528037642281) (lf 66528037642281)) (lf 3440927)) (node (node (lf 130304812884133) (lf 8265042151815214858270) (lf 130304812884133) (lf 130304812884133)) (node (lf 129757137707204) (lf 9150666042126304673878) (lf 129757137707204) (lf 129757137707204)) (node (lf 16175194343) (lf 1098969576328790054) (lf 16175194343) (lf 16175194343)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 810740302842593320) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669463) (lf 8264961094718503436332) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950553) (lf 127553751547984) (lf 16711950553) (lf 16711950553)) (lf 16577880279)) (node (node (lf 963870386419851410) (lf 1008906378532118582) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592303) (lf 9298122879135705120814) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1062968266563715080) (lf 1990891) (lf 1990891)) (lf 17249018097)) (node (node (lf 88859811120682653817520134) (lf 7084306415907579953182) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150634525732254580904) (lf 1044917583902015510) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375405)) (node (node (lf 11745468585) (lf 9150666011339979096094) (lf 11745468585) (lf 11745468585)) (node (lf 1761491) (lf 118757658394632) (lf 1761491) (lf 1761491)) (node (lf 1657386792662171728) (lf 140750777417798) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 900814494413422636) (lf 4765048839) (lf 4765048839)) (node (lf 106115288703145) (lf 7896125292435443646508) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 1099009161364930670) (lf 1728715) (lf 1728715)) (lf 136905775554777)) (node (node (lf 156136825651220) (lf 1080969474624847936) (lf 156136825651220) (lf 156136825651220)) (node (lf 175926223028284) (lf 8855301945472603127860) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 127555697704972) (lf 15638241477) (lf 15638241477)) (lf 3227907)) (node (node (lf 1333122667058069512) (lf 7084333437505344225310) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729796874249) (lf 9298167925027583557696) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722662957) (lf 140749837729828) (lf 62129722662957) (lf 62129722662957)) (lf 3359035)) (node (node (lf 7717969971) (lf 8264952085320225423400) (lf 7717969971) (lf 7717969971)) (node (lf 16443285653) (lf 972862741596012564) (lf 16443285653) (lf 16443285653)) (node (lf 16443662547) (lf 891820483728162884) (lf 16443662547) (lf 16443662547)) (lf 3228021))) (node (node (node (lf 9887797121270128132100) (lf 900815593925050414) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11585104751533025017898) (lf 7527082325669036064814) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353229) (lf 101166075904008) (lf 16980353229) (lf 16980353229)) (lf 9445854497302812360920)) (node (node (lf 417827) (lf 963882476215304259) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9298122882434240004148) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1044925280483049486) (lf 7449927719) (lf 7449927719)) (lf 3326221)) (node (node (lf 15772016811) (lf 9297969747952281223198) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 9150666034429723279432) (lf 1663115) (lf 1663115)) (node (lf 139104396091565) (lf 1153049058962374692) (lf 139104396091565) (lf 139104396091565)) (lf 3260741)) (node (node (lf 101716973740197) (lf 8265060171711282511912) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215052822) (lf 1071946881670430756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114419) (lf 140750776565830) (lf 16712114419) (lf 16712114419)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 963857187447791646) (lf 1204359) (lf 1204359)) (node (lf 65424633159703) (lf 9150368781461153497132) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 1107993268728021060) (lf 66526963769417) (lf 66526963769417)) (node (lf 65427854778423) (lf 1153051261475323992) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 2080563219) (lf 1008913530995081268) (lf 2080563219) (lf 2080563219)) (node (lf 499757) (lf 8265042160611307880494) (lf 499757) (lf 499757)) (node (lf 876611) (lf 1044942872669356040) (lf 876611) (lf 876611)) (lf 17249001663)) (node (node (lf 8412526037914533249156) (lf 1117015863829921888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664485213765386246) (lf 9150503894947532996662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807456308923179341512744) (lf 8707836061681529323540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195173)) (node (node (lf 34637770711055) (lf 7896125284738862252062) (lf 34637770711055) (lf 34637770711055)) (node (lf 1949898) (lf 9298240000213807661152) (lf 1949898) (lf 1949898)) (node (lf 16175194287) (lf 1153040263003439142) (lf 16175194287) (lf 16175194287)) (lf 3539287))) (node (node (node (lf 13221666949) (lf 918826693899681832) (lf 13221666949) (lf 13221666949)) (node (lf 135801968320663) (lf 7527136367765052981292) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1044953869060997208) (lf 778333) (lf 778333)) (lf 16577650871)) (node (node (lf 1543675913) (lf 1135007172595253302) (lf 1543675913) (lf 1543675913)) (node (lf 4228243487) (lf 9150666020136072118318) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1071984262045827080) (lf 1876069) (lf 1876069)) (lf 17248952513)) (node (node (lf 8486322024707362447522) (lf 9150341752166807830558) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 9298059838636526469184) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 8707836062781040951318) (lf 7449976939) (lf 7449976939)) (lf 3359023)) (node (node (lf 1581231) (lf 7084324435803647606824) (lf 1581231) (lf 1581231)) (node (lf 14430134419) (lf 135250333057032) (lf 14430134419) (lf 14430134419)) (node (lf 16175194349) (lf 130854232637520) (lf 16175194349) (lf 16175194349)) (lf 3309923))) (node (node (node (lf 108862792450183) (lf 963864884029186092) (lf 108862792450183) (lf 108862792450183)) (node (lf 1116998273120780468) (lf 8265105209906579554348) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810525) (lf 5368807432) (lf 1810525) (lf 1810525)) (lf 141303956299961)) (node (node (lf 1288063580368977934) (lf 1135012670153392192) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 21475369020) (lf 8265042163909842763828) (lf 21475369020) (lf 21475369020)) (node (lf 15906676901) (lf 140750642249740) (lf 15906676901) (lf 15906676901)) (lf 3482023)) (node (node (lf 12416524453) (lf 8264925058224903012382) (lf 12416524453) (lf 12416524453)) (node (lf 119310502125765) (lf 7896125307828606435400) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 1153030367264423972) (lf 68726792233005) (lf 68726792233005)) (lf 3522875)) (node (node (lf 16308936883) (lf 7379562412976084877352) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070428668052) (lf 882790749182656534) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1108019665060905138) (lf 972885277557784644) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 3162487))) (node (node (node (lf 1215997189164187654) (lf 1008901984982138926) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548443) (lf 9297969756748374245422) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 140748494503944) (lf 1843297) (lf 1843297)) (lf 2072701)) (node (node (lf 1466531) (lf 1080976068271767619) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9150666023434607001652) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 140750642249742) (lf 16040927463) (lf 16040927463)) (lf 3375385)) (node (node (lf 59926403964941) (lf 8264961087021922041886) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 8855401037858544992332) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1153055656032239652) (lf 139104127393965) (lf 139104127393965)) (lf 3211591)) (node (node (lf 103916265447573) (lf 8855401018067335692328) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1044926383417786406) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662517) (lf 1153049061244076102) (lf 16443662517) (lf 16443662517)) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 1080953531370700830) (lf 1335443) (lf 1335443)) (node (lf 11437512780695877238806) (lf 7527082324569524437036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900407449987498056) (lf 1044943973456347206) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130803) (lf 9076861061328427384936) (lf 16712130803) (lf 16712130803))) (node (node (lf 47832447049751) (lf 1135006070465912884) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 7896125293534955274286) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 1044943972181000200) (lf 1892581) (lf 1892581)) (lf 140753999085758)) (node (node (lf 25841275035655) (lf 1135030259721961539) (lf 25841275035655) (lf 25841275035655)) (node (lf 15503794375) (lf 9150548930943806783542) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803301) (lf 828752501456273430) (lf 136905372803301) (lf 136905372803301)) (lf 3162407)) (node (node (lf 11142328842320922066958) (lf 9298077834343338311710) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843418185) (lf 85222083428360) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 1153051258119880742) (lf 16040911023) (lf 16040911023)) (lf 3490139))) (node (node (node (lf 1006706695) (lf 1080956280485314600) (lf 1006706695) (lf 1006706695)) (node (lf 9076626847213796245654) (lf 9150449846254446313516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 1098997064589541464) (lf 778315) (lf 778315)) (lf 66528440393817)) (node (node (lf 153933104447496) (lf 900825483422752832) (lf 153933104447496) (lf 153933104447496)) (node (lf 12819292335) (lf 7527091336166825705524) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 140753461166088) (lf 7852630117) (lf 7852630117)) (lf 141304224751809)) (node (node (lf 1384489) (lf 7084324430306089467934) (lf 1384489) (lf 1384489)) (node (lf 48933703852101) (lf 9150503900445091135552) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 747687703466000420) (lf 16040943819) (lf 16040943819)) (lf 3375413)) (node (node (lf 1581229) (lf 9150359772062875484200) (lf 1581229) (lf 1581229)) (node (lf 16443400389) (lf 10402529292) (lf 16443400389) (lf 16443400389)) (node (lf 141303419347177) (lf 1108004267937939544) (lf 141303419347177) (lf 141303419347177)) (lf 3244397))) (node (node (node (lf 9740205152082650513412) (lf 1080958479508570156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516157) (lf 8855446056262632734764) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 90162369511432) (lf 8389369933) (lf 8389369933)) (lf 141303956283625)) (node (node (lf 104464276209814) (lf 963880277192015939) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953559225) (lf 7896125296833490157620) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041038983332) (lf 1044953867785797644) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178761)) (node (node (lf 1044936279962468516) (lf 6715425577628246376478) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874296258756) (lf 9298077857433082495048) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873069) (lf 1071946878650286116) (lf 132507057873069) (lf 132507057873069)) (lf 3440961)) (node (node (lf 1482805) (lf 8855301938875533361192) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1071941933532561430) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727597867109) (lf 8707836088069808390212) (lf 68727597867109) (lf 68727597867109)) (lf 3342711))) (node (node (node (lf 12013723795) (lf 819754099167117364) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 8855256906177794457646) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 1044926379994693640) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050138345532)) (node (node (lf 88255274378863047984037892) (lf 1135019267223158860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 7896071254737473241142) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577847527) (lf 1044953867785797646) (lf 16577847527) (lf 16577847527)) (lf 3375389)) (node (node (lf 11068532865973856059404) (lf 7379562407478526738462) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947140) (lf 9150593979034708475980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368015970476) (lf 972878685722574886) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3424585)) (node (node (lf 134702591025301) (lf 9150593959243499175976) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 118759605100632) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114405) (lf 1071975465952673872) (lf 16712114405) (lf 16712114405)) (lf 774708756708950046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810734798842003486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857885867424759972) (lf 6641611587432091074604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 891820486613844036) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 140753058463824) (lf 16980549813) (lf 16980549813))) (node (node (lf 172037) (lf 918833285130780707) (lf 172037) (lf 172037)) (node (lf 4362575925) (lf 7896071250339426730030) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652184) (lf 118759604551688) (lf 140752589652184) (lf 140752589652184)) (lf 141304224522429)) (node (node (lf 125906229469349) (lf 1080981565829988419) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369576645) (lf 7896107283534492270646) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 738671708118220820) (lf 15503777959) (lf 15503777959)) (lf 3522845)) (node (node (lf 12684992677) (lf 9150449838557864919070) (lf 12684992677) (lf 12684992677)) (node (lf 120960038027460) (lf 8855446079352376918102) (lf 120960038027460) (lf 120960038027460)) (node (lf 13503521126143666995246) (lf 1153030367398641702) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3490125))) (node (node (node (lf 2483101701) (lf 1134993975838007326) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091735) (lf 7084369473998944649260) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930391) (lf 140750776918086) (lf 136904298930391) (lf 136904298930391)) (lf 16712130743)) (node (node (lf 118209782210711) (lf 963870386754863158) (lf 118209782210711) (lf 118209782210711)) (node (lf 1135012671898681516) (lf 8265105211006091182126) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 129749620490248) (lf 1925351) (lf 1925351)) (lf 17249050865)) (node (node (lf 56628003266567) (lf 1135043453861691459) (lf 56628003266567) (lf 56628003266567)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 882787995705966614) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408169)) (node (node (lf 16040452263) (lf 8855446048566051340318) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 107762541953032) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 140750643200068) (lf 62129856913489) (lf 62129856913489)) (lf 3440993))) (node (node (node (lf 2617368583) (lf 819749701120606252) (lf 2617368583) (lf 2617368583)) (node (lf 136901614297269) (lf 8855337969871575646252) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810643) (lf 1071986464089030764) (lf 1810643) (lf 1810643)) (lf 1693419988264484952)) (node (node (lf 1269907) (lf 963875879145463872) (lf 1269907) (lf 1269907)) (node (lf 1564831) (lf 7527136372163099492404) (lf 1564831) (lf 1564831)) (node (lf 6778560549) (lf 1044925280483049484) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 1333088032240467976) (lf 8855211861385427648542) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 57729259970569) (lf 9298122889031309770816) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722712141) (lf 972878685588357156) (lf 62129722712141) (lf 62129722712141)) (lf 3424567)) (node (node (lf 1080969475363537064) (lf 7084360464600666636328) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 16443449493) (lf 747682760227078164) (lf 16443449493) (lf 16443449493)) (node (lf 1990771) (lf 140753327554668) (lf 1990771) (lf 1990771)) (lf 3457393))) (node (node (node (lf 3020005387) (lf 819750800632234030) (lf 3020005387) (lf 3020005387)) (node (lf 516139) (lf 9298276000423524368428) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 972858889278226440) (lf 16980386013) (lf 16980386013)) (lf 141303956185273)) (node (node (lf 303139) (lf 1117002666804314179) (lf 303139) (lf 303139)) (node (lf 17248559289) (lf 8265105214304626065460) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 101165002031118) (lf 7047274535) (lf 7047274535)) (lf 3326217)) (node (node (lf 11611234443) (lf 8264952079822667284510) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 8855446071655795523656) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 8781623046772594769956) (lf 132507057823949) (lf 132507057823949)) (lf 3178821)) (node (node (lf 11363464594523139899412) (lf 9150485872852442087464) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103366625961301253300994070) (lf 90170356006948) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724918087124272316468) (lf 1153051260133146692) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 900806791725080606) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424645268) (lf 7895990184446622285868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882121) (lf 1062957274601717828) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440377399) (lf 8781695132953935151192) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 12147925125) (lf 963869282075697204) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 9298023799943902789678) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 891820483057057800) (lf 827427) (lf 827427)) (lf 1153060608667254972)) (node (node (lf 6641602578041397330052) (lf 1080987063388209187) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369543813) (lf 7896125297933001785398) (lf 15369543813) (lf 15369543813)) (node (lf 62129453998121) (lf 972858889278717972) (lf 62129453998121) (lf 62129453998121)) (lf 3473695)) (node (node (lf 1062952877763674276) (lf 8855337962174994251806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681671) (lf 9298239994716249522262) (lf 16040681671) (lf 16040681671)) (node (lf 16175194343) (lf 140748629082150) (lf 16175194343) (lf 16175194343)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 819747502097350696) (lf 4630618117) (lf 4630618117)) (node (lf 100617327796375) (lf 8855256905078282829868) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 129752774836304) (lf 16711885001) (lf 16711885001)) (lf 16577880247)) (node (node (lf 963870385950048390) (lf 1080963977066709046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 8855446057362144362542) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1071975465952673800) (lf 1925283) (lf 1925283)) (lf 17249018081)) (node (node (lf 88859811120685952352403462) (lf 7527028273677414498334) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579047833768) (lf 1107967979624726550) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391789)) (node (node (lf 12953444525) (lf 9298239963929923944478) (lf 12953444525) (lf 12953444525)) (node (lf 1990867) (lf 127553751547912) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138960) (lf 118759604551760) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 918828892922937388) (lf 11208417415) (lf 11208417415)) (node (lf 136902151184565) (lf 8265060173910305767468) (lf 136902151184565) (lf 136902151184565)) (node (lf 1728667) (lf 1108016360619688046) (lf 1728667) (lf 1728667)) (lf 136905775554745)) (node (node (lf 156136825651212) (lf 1080969471201927232) (lf 156136825651212) (lf 156136825651212)) (node (lf 175926223028284) (lf 9150449850652492824628) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 129754720993292) (lf 15638241445) (lf 15638241445)) (lf 3293443)) (node (node (lf 12416524455) (lf 7379481342685233922078) (lf 12416524455) (lf 12416524455)) (node (lf 57730333745161) (lf 9150666030031676768320) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930637) (lf 882795692287361060) (lf 68727060930637) (lf 68727060930637)) (lf 3391803)) (node (node (lf 92487031301390908245950482) (lf 9297969753449839362088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269854691524) (lf 1044920335634071572) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443662515) (lf 7969885260326791331908) (lf 16443662515) (lf 16443662515)) (lf 3277173))) (node (node (node (lf 25840603750411) (lf 918829992434565166) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564861) (lf 7896017207143898185774) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 90165322481672) (lf 6510338135) (lf 6510338135)) (lf 9445854497302812229816)) (node (node (lf 1351843) (lf 1008918477656555596) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 8855446060660679245876) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 140748494503950) (lf 7986798663) (lf 7986798663)) (lf 3162383)) (node (node (lf 8633859947400709554314) (lf 7084369466302363254814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 9298239987019668127816) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 9076861023945032040484) (lf 139104127590605) (lf 139104127590605)) (lf 3293509)) (node (node (lf 101716973740181) (lf 8855355982071061905448) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 140748495478820) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641320629) (lf 8560262136579375169606) (lf 136905641320629) (lf 136905641320629)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 1008895937332641822) (lf 1335431) (lf 1335431)) (node (lf 11437260579116744491030) (lf 9297942734051098345516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510288969) (lf 140750642700356) (lf 6510288969) (lf 6510288969)) (node (lf 13798705064518622167126) (lf 9003083083436616695896) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 3691241495) (lf 1080962877555081268) (lf 3691241495) (lf 3691241495)) (node (lf 8389107757) (lf 8855337970971087274030) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 140750642249736) (lf 942147) (lf 942147)) (lf 17248936127)) (node (node (lf 8412526040113556504708) (lf 1117015860944044099) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 9298077847537477845046) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751456828358694338600) (lf 1153040261795479572) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227941)) (node (node (lf 61026049777679) (lf 8265060166213724373022) (lf 61026049777679) (lf 61026049777679)) (node (lf 1949894) (lf 9298276029010826690656) (lf 1949894) (lf 1949894)) (node (lf 1958123) (lf 8707908129171172032550) (lf 1958123) (lf 1958123)) (lf 3211609))) (node (node (node (lf 13221798021) (lf 963862690173468712) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 7896071249239915102252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 1062968269717995608) (lf 761939) (lf 761939)) (lf 9150697582724241866934)) (node (node (lf 5972877333) (lf 1135007169977540662) (lf 5972877333) (lf 5972877333)) (node (lf 12953575607) (lf 9298239972726016966702) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 140753058463752) (lf 7852597349) (lf 7852597349)) (lf 17248821441)) (node (node (lf 8486285992611741450374) (lf 9297915704756752678942) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 7896125303430559924288) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1153049058022850582) (lf 16040960235) (lf 16040960235)) (lf 3408175)) (node (node (lf 16174817455) (lf 7527046293573482151976) (lf 16174817455) (lf 16174817455)) (node (lf 16309182611) (lf 17181138952) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 17181376592) (lf 141303419363561) (lf 141303419363561)) (lf 3211625))) (node (node (node (lf 2751537159) (lf 1008900885470511148) (lf 2751537159) (lf 2751537159)) (node (lf 1116994424628740264) (lf 8855401020266358947884) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510321741) (lf 118753161478152) (lf 6510321741) (lf 6510321741)) (lf 136905775456473)) (node (node (lf 1288081174635470870) (lf 1135012667535679552) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575609) (lf 8855337974269622157364) (lf 12953575609) (lf 12953575609)) (node (lf 16443547845) (lf 118753162035212) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 15637749925) (lf 8855220868584682405918) (lf 15637749925) (lf 15637749925)) (node (lf 128106595147973) (lf 8265060189303468556360) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824868412175078228012) (lf 972867685371740196) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3350935)) (node (node (lf 16308953267) (lf 7527136365566029725736) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269451923604) (lf 972862741730230294) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007157) (lf 1044942872669454404) (lf 2007157) (lf 2007157)) (lf 3252619))) (node (node (node (lf 1215997190170861574) (lf 1008901980485607470) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564851) (lf 7527091332868290822190) (lf 1564851) (lf 1564851)) (node (lf 53332690018385) (lf 101166210138120) (lf 53332690018385) (lf 53332690018385)) (lf 68727329366109)) (node (node (lf 1351717) (lf 1117004865827602467) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9298239976024551850036) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 118753162035214) (lf 16577798375) (lf 16577798375)) (lf 3408153)) (node (node (lf 59926403915789) (lf 8855256897381701435422) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132727140365) (lf 9150548943038434689100) (lf 51132727140365) (lf 51132727140365)) (node (lf 9298240007368016167116) (lf 1153056755543883812) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227975)) (node (node (lf 134702859493557) (lf 9150548923247225389096) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 1062940781927301158) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028069) (lf 9076861042636729712710) (lf 139104933028069) (lf 139104933028069)) (lf 3539325)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080950779504255006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512784544503480342) (lf 7896017206044386557996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272279) (lf 1062958374113345606) (lf 15101272279) (lf 15101272279)) (node (lf 136905775538391) (lf 9076870070726705397868) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488019) (lf 864791194952532022) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980123837) (lf 8265060175009817395246) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1062958370958917640) (lf 1925349) (lf 1925349)) (lf 17181884606)) (node (node (lf 56628003282983) (lf 1117024657037197379) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512007) (lf 9298122883533751631926) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899593) (lf 738672807629848598) (lf 136904835899593) (lf 136904835899593)) (lf 3211559)) (node (node (lf 11142328850567594819598) (lf 8265105202209998159902) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192781) (lf 85222217662472) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958063) (lf 1153052357631524902) (lf 1958063) (lf 1958063)) (lf 3539291))) (node (node (node (lf 1543577607) (lf 1134999476013858856) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651826838) (lf 9298023798844391161900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007711) (lf 1108004263844298840) (lf 1007711) (lf 1007711)) (lf 66528440295513)) (node (node (lf 153937533648916) (lf 918839882200645667) (lf 153937533648916) (lf 153937533648916)) (node (lf 12819292319) (lf 8264961099116549947444) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 140753998102536) (lf 7315693637) (lf 7315693637)) (lf 141304224686305)) (node (node (lf 22542605918217) (lf 7379472335485979164702) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 9298077853035035983936) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 7969741127546529169444) (lf 16040943787) (lf 16040943787)) (lf 3391797)) (node (node (lf 1974445) (lf 9297933724652820332584) (lf 1974445) (lf 1974445)) (node (lf 14161584277) (lf 129752774836236) (lf 14161584277) (lf 14161584277)) (node (lf 16175177961) (lf 140751985377368) (lf 16175177961) (lf 16175177961)) (lf 3285391))) (node (node (node (lf 1006739467) (lf 1116987276527599660) (lf 1006739467) (lf 1006739467)) (node (lf 499763) (lf 9150593961442522431532) (lf 499763) (lf 499763)) (node (lf 761933) (lf 91262015356936) (lf 761933) (lf 761933)) (lf 141303956283577)) (node (node (lf 1581215) (lf 1008916278633300040) (lf 1581215) (lf 1581215)) (node (lf 1581245) (lf 8265060178308352278580) (lf 1581245) (lf 1581245)) (node (lf 1892455) (lf 1062968266563715084) (lf 1892455) (lf 1892455)) (lf 3211529)) (node (node (lf 1400875) (lf 7084360459103108497438) (lf 1400875) (lf 1400875)) (node (lf 118760746303684) (lf 8265105225299742343240) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104127639757) (lf 1098968476817162276) (lf 139104127639757) (lf 139104127639757)) (lf 3473729)) (node (node (lf 29140480991253) (lf 9150449844055423057960) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 1098963531296833558) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867061) (lf 8781623064364780814404) (lf 68727597867061) (lf 68727597867061)) (lf 3408249))) (node (node (node (lf 14161207443) (lf 819754092724666420) (lf 14161207443) (lf 14161207443)) (node (lf 1466523) (lf 9150404811357684154414) (lf 1466523) (lf 1466523)) (node (lf 1585320401323098192) (lf 1062940778772611080) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 114852565098911132447113276)) (node (node (lf 88255274414891845003001860) (lf 1135019264605519939) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 1071975465952673806) (lf 16040911047) (lf 16040911047)) (lf 3391773)) (node (node (lf 11068532865973856010252) (lf 7527136360068471586846) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344237589254090412032012) (lf 9298167931624653324364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007367613317292) (lf 1044936279760633894) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3457353)) (node (node (lf 103915996881045) (lf 9298167911833444024360) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068102) (lf 127555698122856) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641205941) (lf 1098997064119550032) (lf 136905641205941) (lf 136905641205941)) (lf 774706001822973982))))))
set_option maxRecDepth 524288 in
private def p27484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13247a88d449eaf279c2934f5589e63b727a8c1531e9f14a44f3c5bd1ac51dce31b82351a3d13a66ac877309d234f40208d4507c63d2c7a886df0fd21da47a7815b13cd3d4e1fe8f2c9ea31b7c3f487691ea23d3e1ab8f4f1a9d3d4627c86391e9e353c266815b0a593d3e1758f4c87c70f8c02e4f4d80520c02274cd5b09d23cc66ab84f91e613d2e3338d629e7f1bfc3854edf9dbe1da279ac0291e2913a627c82f506b20c941fa83f31a3e358401f8f3f0dce1b943ab87a10f821c8c2748d3d01d213c410a812c89d313e417a8359064a0fcc6b084e91a8a19ac0a989e689d303c431c8d4502a604dc29781910b4216546ae853509d2161a3b9cd591aa61dcc79a8d589e9303a4279812c9e8f13ec74b4f359e7a3cd46b084ef1db93d161e28f418602353a79acf351a7a3d041158d449e873cf476e4f4189f603c40a881389e6b010c79e8f3500b93cf601480251e793cfe02e80b500523cf668383c51a9d3cee0128edc9e670bb407484f3025a0c6410883db0c6d1dce6ab8d451e5a355c7998d3d077e19641168f1704b202ec06f8e711a0d0efe6a984f301d2355c0218d611e561de43b987a10fce1c8c36e812d00ba084410a80bb0052347c6838d4f00f602bc1df83fe9e7308b47964f378ef23c6c0954f358dce1d5c3bd87189e67355c27d8f319a8a3cbe74b8f2d8172347a795c2ed09de0f7418c4f298ca2358a748c1a71d213c9e1d684049e4b12142194f238786357a78ccf1908653c8605d8d069e3f0f1c6834f1d85c6096278dc7a10e453c662428d629e2f056c6a24f1585d6130c1804f138d26358a18ac2ed06293c461d684029e1f172c26b84b29e1b08540254cc5864e0d5428b84b91a9d0f8e0138023198909de27783e3063108fe3d086e4847b08f413b823e9e17132c331852c809703a402547218e423c263eb86f09e0f0fd4192464f801202aa025c4e7009604b2107c5cb0c9e18da105c20f04e2082a782c31b07fd395e0298e569e07164434d4e67858a399a058c2c10d3d02b6058801501593a4e3138e929e030abc2388eae9dff0d9c1c9457f80f602422bec57f093e15f277ec26f0d521a8277dc17d0fe61cc63e487309df3139428b4ef78fce1dcc38c411789b6045a77ac3bf08a53bce04f807d041a09526dac07b0155168e6d88db50b4636ca778c7570f753bbe2698e4e81fb039c016817701f93bb672582830ba2076a09dc50502751d5613687650ea91d1e3f187469dd70ebc2ea4ee981e6059c00f4ee7976618f45d64edd80863b7238cc4f3062f0bb418b4101898a04042f487190f9f1efc3e74ee583a20a0a771c0f10a0212ca770c71d0db93b7e3f486de9dbb0bb418b805d0ee61f9c36e4edb86b6149a76cc4f50a513b5e21586c29dab0ab41664ed38a222772768c28b059d1f863f886450da71b4c3f04ecf85d60bfa766c7e70ee53b2e2258451070d3b2607380fc8cf319cc33c4ec785d612e419f82fe8e2f1bac38b4ec583060a0a2e6c5cd08a53b0e25c83430a2d3b06303868c9d7f0b1c3504eaf9d5e11e275ec46906060e1a75dc6350d3d3ae6159809701ad3ade1568e869d6b180c2f884b29d670a5c2aa867c9d6311ec757c2d11d5b1eac3d687609d570aec35b869f09fa0a7c233868f0a6e1b2a716c45d0a9e38b2754c6b71d4f0aec3504ea587d23a8e3c8870c9d4311b43474e9f86d6165c35082790a811b2e346868f0b96134425946c9800e1b2c3644e9d8c3a1a7a74dc7e30df13a6616286a29d2f03c4114815302713a56078814f045204e2749c2c10d390f261de83c908a53a4607884fb02a204da747c61b0916145a746c4cb0a513a2e23483889d13074411c4e87851a0b42742c07b015d3a0e17980ef006e007a740c3ad08a539fe23484528da31b443e8471589b600dc18841a58fd21c52032c0c900c906860d281a1050539f63db83009cf71194737c367070d1c2673787089cf313542bd4e778276140428286a29ceb141409c4e7380fa02a2738c07b015139be3fc87a29cdb12b43054e6b88d20f42734ce5308f5399e2cf86a09ccb03c4283813a9cc71abc35886a5169939861d683d69cbf1dac375c7d70dd5397635586b11709396e72d86a90d662e0a72dcb7b0d4e2dfa3dec7d70f7939663f487689caf141c09c478d8ff21e3272ac6ff0f491cbe3f7872e9ca71fb43d247938f5a1e4a3c8c6d30f211c6e3b787a10e351e5e3b487e90f2d1ede3b487e90f6d39462ef82930cf5393e29b85789c9b1d043f187f08a6313dc293452f8a5e127429847c78dae1fd236ac6d50f8d38fe14a8e3e9c8f0a447234e4b81e603d41414e498a1a16ba3b1c6730ec5391e33984610bbe19ea395c75b0dff1fbc37f46c79c660b320b1c6c70e56058a722c28d0512292a721c75b0e7f1fbc39f42f985ee0be422947c38f8616c2720c0810bae0f4a71fc4610aa219f271ec1d11c77059415082829c7311840664e37810202fa71ac6730bbe0b3433c8e338fda1d6a36dc6db0f1a0fa2718c1cb04351d8e230867a8e3b1f9c38e46d98db21d8a3d8c6c70f62126a39cc7c90e711cd63fc87349c5f0eb41e94e2d8b5a19f43e1c7c30fdb1fbc3f64e2b8eb21c463fc87088e0b1eb438846d78dae1c1216ac2d504ba0b4a714c45b0516033223fc471055e035a23ec47f086a11f2713c2ab05a538962a0828108a5) (q (ReplayFast.packedGroup 6 0x190477c4f679d86145c6a78f65896e3d861e68d5e9e8303c47a04f5b88c6121a7aac42f06493d2e0208f4b01e234f27a8c0550c76357c6b181fd05ce096a7a5c041007e34f468f8f418452395a79ec5051ea13c1e29c8452998b009402e444780aa138c1aa8d4f05d60c9c1e384471abe1dbc31d87a10f72331277bc055078a1dcc6a7851505d600a473e4ef18d0215da6acc6e71de214524f3cef10dcd1f162cf8e9880ab35646a28f4b00a91f060288ef68e9b0bd402883fd06491c7e23483d28df316e429546ef86ce114a2c3c4c30bcd015602a8d44871b1f9c37740559ab201541938f0685a7341c05a8d1e8573161c39287570f8106a63fc874d04d9036e234838c80ab356406d805500a2347c6378d45035219ac79441a99a8a31bc0288d1f1e520d64783412f89f2279a02acd591a8a3d2c6ac80db1aa606a469e84f318de351401d805502b604bc6ab82b901761de468387a105c61f6c12d82591e6207f41088d611abe0f742e4863d0c3506562538528825f35646378f3d080e036c6a281a91a7a354c279805502b633ac04980e905da00ec171825b04b23cc40e88211044e3d0404080bf0df21f8c3e2875d0f4e06540978f5b0e3d06562038d59032a065c6ae85b90d3e12142d782d308fa2d227a0c4f301d20bb47aa812f0e3e1c943f487570ed21dec1df8d5d09ea16e429484b5099a3d027aac191032e357427a85b90a52071c2658f1d8542083215ccd571aa63cac1df8d611aba13dc2dc8f1c80ab01540d4cc6f009e347c0d48f2884ef3d541df41a9809e347c6a2815309f6354c01d80171e7a19ac05a8d0703520bb411581ef9ac23d8413b41a985da2f9c12b8259026a07bc0fa82b9050606a46ae83bf1ec31dd47adc7e90ed2111e3b98f4481b7036c63743d981e2395a1eac3d5088e0f627acc6d10bcd3d5e18b8f5580ea3c243bb4f4f89ee14a27a1c44d07fd3ce63b487e9009a3d623b9c3c5078e1dcc6a74f3383ea096a798c22d04b13cbe0fa81ef05053c8e1b383949e3b14a429784cd06bd3c6e26685289e0f056c7914ef789f20bd41ac8f06895312a4255801e9daf088c1414e979e361de24f3c4cd1ea91f561758300891f35741dfc4eb062d036e6ac80db1dee0efc09e84b5091e13e47af89e70a51123e74b8d61077e1f5469e8d45008204f42448d53091e3cc427a8d5d1eca04f46a2848f0b7e14bc1ad8d4f0986357c6b182e51dad123e6b08041096a123c2448d5b097a12fc6af8d4f1e7213d46ae83c31aae3cac3bc87a10e463d841088f1c9e2f07f412b4e97877e351409e84b5091213dc79785290a5a356c2e185b9097e353c1ad83571aae354c7ad8ea704b11f561df813d096a13ec294852d1a8a3a5c68f87d513cf353c25f89e71ab51f561ad8f28877f3bdc1df47738986357a274c61d09650efe2748f570912354c3b984fb09ee34f47a183be8ee713a425a8f170fa913a66ad84bf1a9e13a478b8f5e89d3356c25f8d4f097a357c6a984e909f613dc69e83c3077d13a60218d5b097e353c25e8d5f0786355c1f186e70eae1dec7958d610b96123424486e70dca1d5c3d0877b0e460c6479983db07be1dcc69e40db9ab213a406d4ec586ae14aa274cef709d2132409e8ec509f23d3a762c4e91e5e358409e8d53008613bc79884a709f613d469e8d5d1a8a3b147b2cd571e561de43d087231e3a03a41088f61825e065c6754ec5827a351478e85bf0a5e0d6c6a78f3d01d23584277804305da13245f382111ec2064415e812f0e3e1c943f487570ed21dec17f827706de347c2bd822303163b127b0cf611ac53d8e3f487b309353d865f382e5038e096c0c581831ebb074416082829daf1a0476b4f31899204f47a74f2f899204f427b87d58b7e14a2274cef709d11f460148f150bc61b46368876e8c331f9c3ea44e989d213e409e8f5d1aae3d7c6a780291ec235847988d3d1a8a186479785290996357c31e85c91e2a1dbc3d087d10bce077412b46199ac213c46ab82111e5e14a42658d5f0c7a172478a876f0f421f6c30c4f3189d23d747984f61827a355c6a280b91a3e08b478e4f5f89f20d5c266852c9ebb13a409e83591e473cbc29744e989d23bde7a58d4489d3354c02182ed1ab604f46a284e91a7a03a42798ef709ea13dc6ae8d610a6a01647918d571e5602ec3ba8d070fd20b8c3d9825b093607f42e48d5e9e47356c27a8d5d0a6a13dc6b084f301d20bb438c87750fd21ecc3b4849b1e8217247914ef7827a13a469e84f31dee355c78e8f5b8086084405c80bb1a3e341c11682e31ac2096c79583dd03fa1de46af87a10c7a17243ed861a9def3cf42748d3d00863ce42668d4f1dee0bb41804f598eea1c6277bcef70ecd3ce62948f2f8b86358a274c04305da03c427d8e970272347c1158d6104ee1dd43f4876909d23ca605c8d5689d30bb479e80b51e8a341a06dcd5909d23ca479c8d571eae351433386591ac23cbc69e80e9008213c41f186e50f421c8c09680b90176084468f8d071ce2036c34f4f2f89f23cba7abcd450b7e13e4264815b0a513d561ab85269ea308ac09c4f3989f20d647aa84c91ead3ca66ac8f511a7a3ce47aa8f29077d3d563358d449e73354c6a28f55004a3cf46838d57077e3ce405c8d1f1e2e39c406f82589ea3356427d8f511a8a19ac74b8f2d1aad3d466ac84fb09d2) (ReplayFast.packedGroup 6 0x1daa3dfc31109ae0f4a3ddc4d300ed1ed62e1852e8f670dd476747ad8e22035a3d5c4ff06491b962e38e970dc91e861ba8ec68f3f134c188479d889a0e4a3cdc5bb038d1c8603a872102551e660d38501026d1e2e28383248f0f11241c9478580f63bca09cc14f02711e0e1a287d08203039c080477f8ce638b23bec0f11ced0bce1798f0e8ef319cc75947739d563aa23b7c4cd1db519fe339867e81ff039c07f42fd85d60bf2094c0e9025104ae074812a8ed319cc71f47658ce6394233dc6730cf519f6339867c8e971d943a547138eca1c4a383c7650e0d1c663d687188ec71eb43d547578f5a1e1a379c7570de51bb63ab86ec8dcf1d5c37346cf8f421b3a3a9c7c90f091d463e4877e8e531f24394474f8fc61df23a0c7e30e811c563f787148d9b1fbc366474d8fde1e0a391c7f90e451d0e3fc87428e771efc3ec47258fae1e2a0e7c7e9039d1b163f386c489371ed424d44458f3e1112391c79908891c663ce84448e2b1e6c222426d8ea609b2378c75104d91b363a7826c839f1cec0e740078d9a001a362c6c5000d1b3e3678006877f01241df46e5809a3d2208bc0ef022d03f626080fc8b8f013438c416f81e605ba09bc0f1026d04d60788134822b03bc08a411181de0442089c0ef022504ce0788132864b0bd419241db81ea076a087c0ef021d037606280dc8b070a643b1431185e60c4202cc04f00b1151e281874c89c7013c7a3448f85823aea223c0531cc90c66179871485bb09f413c8238845711241ca41ef8a6e15da096c2bd1c7901de1b3838880b303c411a8e7480ab1134202403b98de00ec09e8d4500aa010c7a58d5280ab00ec09e8c6f00aa35140a18d3d00b201dc7968d5680ef31bc02a803b1a8a2f9c09e81431a7a0164029850702720b747a08d1f05ea02d468381f504b6108c7aa405980aa31bc01d81431a7a03c46a2813d1aa60bb4272833b00b20f6c18c87770fae1bc40968d0703de355c05c8d1f0452013c738813301a633ac0c8807683df31bc02a803b1a8a04b46838d5309ca0bb419d805907b60c643bc87a10fb6050c69e813d05c608ac6b081ef078e357c2e4861b0422358c1f1c66904b107be01d8d45027a18e47a8412d98de015401d81431a7a35140968e951a3d016602a8c6f1aa60cec01d81431a7a03c46a2813d00b208a40278133091e1ddc3eb86f100aa31bc01d81431a7a04f402780f11a8a08a40998ceb032202b4069807680b331bc68f8f2900aa31bc01d81431a7a347c0968d071aa60cec1768d45027a016417181ef045708ac32d8258860303c411585050269025604a807285a70d9c1c8413981e204e409b8221034104b605a8c6e807f03c479e403b98de015401d83471a9e0d3c6ab83c51a8a31bc02a803b069e355c19d8d53064e00fc1fa8d630cd23c9201fc2d318dd00ee63783011a7a010402a83011a7a139c7b6803b007e355c63784470a8e341c2718d4f025a1ee43d086e507c5138e02a82eb097200a473e8ec2888f015431f8f531ac10c067b68d45007e355c637814f1e59083e17584b9060104b602a8f650a2d00ee01f8d5718de01546a2820f088e00ec6b084e30b8e1c8c02885831d0a34f410880e9008204b439287570f763d9a391c5c700aa00ec6b084e3041e00fc6ab8c6f1aa6010c79587790f421ee47618ef91ec2353a2e3cc6f007e3c846ab4583829e3d0201dc4471a8a31bc11685471a0e3a1401d80511ed2354a2a3c03f1aae02ec6374447888e347a299c72b0595111e01f8d57017231ba107cd45007e355c63780550c7e19046b08d5f1ac6111c69e84e7008202e468f822d041e1a4c2818d5d1aa63cdc67544478a0a08ac10742ff87963bd201fcc6f00aa3db417f83db07e60fd46b08d1f007e351429985471ed6111a2a3c211042a34f40a783d88a67015463782ff1eda0fcc6b083f50b8e347a223c4e30fb90bfe7b68c6f1a8a0bfc0208f4b029e34f217fcd451eda31bc02a84471a3e0bfc2a385331ac2138c2c18cc48c1f03a40cb812a8b07014402a8e85042208a469e80e9025a1c943ab87bb0ee6145a2a3c2ff18de01542998d610c76357c1e38cc48a670bfc7b684471a3e01446a28c6f045a3a1466242ff9eda111c68f80511a8a31bc02a86df0dce1b947a687e90eae1e8469e87b30ed21eec39180e909ce04b41088e851a0e00942c18d611cae0154307863b1ac6357c7b7805505d612e417f849b0a2a0dbc29985a10a8e356c2688ef08b070154281874d041e0d546af8d4f096e1f52223c055088e34f427385831ac23c3439287570f761dbc72bcf710a2d1dbe2c18d6118de01542e3c63b1abe02d478f4583888e34f46378d451eda02d468385030cb601542738f1906aa353c17584b900523bdc32d805509ce03a47a2876f0f421ed4391812b0096084431b8f130b8e35742c1849a888f31bc6a28f6d05ea03c40298507029e0c9472b8355016a08ac6a78d07088e35827a6c6df0fd21da47b682f518de01540298507064a0d546a782eb09723d32223c029088d3dce074812c9ee312dc7b84cc5998a341a74ac04f1d2a14041cb4f3781d20efc0cb8f369edb3db46a94f719abe12e47b7c3c31a9d3db663780431ed33da47b5c7570dce0f8a09dc04f01e208d409d448f834e123a7b4c77b00aa3a3e27283168fbb1eec3ee8e8e9e5b3d047964ef9896e))) (q (q (ReplayFast.packedGroup 6 0x50c6b78dc51cbe38720accce300ae04e46cd8d031972056470e814309ce0f3471084b703e6384c1a786411e12279c28b41f3878a015a0acccb90046015c01a81391b360f1470981591bee13cc19c8edd027e0b5c6b74159899a015c01a8e9706ce015c266803507960e2474b405780ae3712073c025068a1f5202bcd1b1972394465c80b51a06039c70e8cb9004a00f409c8d9b02863bc402e84e71e7637dc02b86df1cb234e402883f50f560d5410740e7997209dc6fb81391b3605646b7813f004a340c01e815b1cee017407380570b721b7476686df1cb204e46cd81f30b8e37da0f9ccb9004a0bf425a84cd03e50bf602b84f51db214ac33183571c423c546f2415980ae133c0ac85b905f90c560198e5e85fb3a5476c42258b9e076a0f9c7d51bc904e602b85011a0632e462481a7027204f409b81350026002417e85b91c3a05146e28d6f044a08840f98283030214fc0b742fd80ae069c280813d026e014c6fb813519720c54160869f07be387417e84cf099a35bc6f280271b8a0b940e381711c12338c1ba805f1ac2137a1efc057034e140409e8137001204d465c8c49028a37146b7822105ca07cc73e81c6862b015c0d38501027a04dc00481351972312418a8e1d028a37146b7822504423a1218ac13d00ae388c76c413980ae069c2808d030272387474881510b72014c02781351bee34e417e84e10dbe1b740d28ecd1c3e3b646fb8cb91a0600f418a83df1ce9387e02b85b9197212d42678d6f0582009c764869f02e2371417281c685fb32e4193832f05fa14aa09ccd03197204e476d84e199723c2467141399972340c01e8dc519721b747668057034e14040a7813700a637dc19d8e8e80af387c02b81391c3a3bcc7598d6f1d5612ec2708ec69d5732e43dc823f1d553c26011803d00b9083e1078de49d673c3411f87b91de6387c09c8e1d09c2015c7858de509b600dc7598515096e3c22759ce1f02723acc70e4f0d99723aae7558ef31972338c011805700b93c2e36f8e591de632e467180230272083c70e4f099b8a388477cc15503f6045277bc02300b93bd601184e10b4e35666ac805c9de704e470e8ef19db632e21f7c3ef08a53b6e1a68e089d8f1454759c5a71c113aa62668e96812b025465c4e5f82b2133c0fc811489d7132c32e8526827304e40ad8dc48343131c767412b89da008c095413999c6015c70f8cb91c120684709834b09d6371402b81391cbe3a547af41a18272068272fce0919c632e46f280db0682397a711ce951b8904e609c8d6f1c120c9c65c8ce300463acc02b8e1f00ba1b7c72c84df1d8e379226fc4c70f6504e665c8ce300ae3aa426f8e091db637947548139099e32e467180231d66015c1ba805d0dbe06fc72c85291d9e130c711865d1c413b6e7548139099e338c02b8e1f19723b6c7788ec786ae13ae6fb84eb1d8d3bc60df852a9db73aa467180571972137e26f84f91bee3b1e0118edc9d870da42a04d6389f214aa09cc4cf022600246b181391b353aee0e8823a9ac7133c08980331a3600dc6f281111972338c0118dc501ce07ec13b8e211bee130c6b14eb399723aae01e8d028fc71f8c36e47b589f20d5c78542fd899a3792095c19700ba3b8409541a18f6a388a02bce1f00ae068470e8eab05fa338a755c13d1d53039c6e24e759c2619ac6e242fd834238740108009027a32e409c8d9b027e35bc01b80331bca346c13b8df705fa3822728c0bb1c251dde27c866b06b214b213bccb9016a02ec69c87c11c2504e627d8cb91892394469c80b50172371468d8e1302720b8c3358f328343002409e8cb9028605146cd8dc51ade00dc0198de51a36338c1a381a11bee010c3bb8d39045204cc0c88d0300be09da3bbc0b51971068665c8dc50286366c09e8f41016a34e202bce1f19c6068402b40e799721ddc709866b01ce39d46fb477799720d2c70441a180b632e2073ccb91ebe379404ac3411c11015e65c8023027a312402b81a11c3a0b5c6b780e7027e366c6e284fb09c6340c69c805f016a02e468d8e13078a0b8c3358de504b60bac0fa813900a637dc1df87750eee1b24784809485af04f4267811502260a846e281811d5234e465c8c4903f207b468d828301760b5c1138e130cd60962754ccb9016a37140fc8d1a834332e409e8c49028605146cd8dc51ade068400a804f1a7202d468d81f9012106860f98139093a045408981ed030206841418225026507ce0c381f3021d3a5e1ab83109d2b199c71145078a0e04da742c115022607cc73ec181050539de65c8e75866a3822732c6c50dd201b272fc37513c5395e23480769ca3138c6e247d989ea1f6271fc4db022938f626d81129c5b03fc6b74d639e721f526b0ce5f00d9357e06980e48e77172478a861b0e761db26aec4790e2a1e926adc1d10409355e1e682069aa7075c7754d4f889a0e526a2c451072534f625385769a3f10642068b8c9a0f11d40724ceb89ea13242d985288f930dcc76343a58f920e9217ec3751e720bf2662c5b91db131be26584f70c9614a25f3c36707091fe623386888fdf1bfc71447e9844602ba0fec1fd079d1f9e39186fc8fc73b342e347dd88d239ba3edc3671d791e8601787a080eb0afc06e4007800e01d23dac6650f6904a638e81288fb316dc29340079e12001a3ebc3d10fa311341c347c98e4a) (ReplayFast.packedGroup 6 0x13c02c82291e820ffc05944a989522fa45d244a9832a04f438e8033174a2f2405d8bfc832b04f42288275089609fc25488ab09aa1c740c48033006e04441c38209032a2fb45ed41958b7e2ec4330819497b72f6c5d24bed88a222ac09e871d00121222455c4a9174a04f42548beb08a22fa4455835907252fae5f58ba4895304f42548bed09921ddc7718f4897db04f425480090e3a012e228804b17a11ece5fc813f17d9136e5f7813f17f512a609e80c704ea112c06487b3095206247418f2b1d963d842be84db0d1912a63d9813d04ea112c5fb85bf0cd614bc294835b094e12a476585770072136c600c3c70d192fde5e8813d0f323d5a3d9c13d093a127c26984c909aa3b2c5e881370372136c0d887b297a32f8c5e88bae97eb18d41204bf18da2161a5f5cbf1027e2f925f4cbff028a2f925f1cbe317ea04fc5f44be3828605145f14bdb97fe050c5f84bd1974605045d048ab8b7e13ec7aa48a7818e032445388ab003d2f0e19e834318592efe32c8f4e976316fc264857a8f6f16fc2648d628947031c06484a28f6709d4225857d0af61344346471d8312397a003c007185d136e0628f3a89131e641ca4007977e001c5e1414f827e0172003c0071761012e0298392800f3004003845100960e5202bc04f045204ca025c14f08a2069c2838392800f008c01e805f08a2112c1c48bf701d212245ed804b0f6e04fc6008beb062a133c5e88f6900f2001c17682eb183e136c607404b97ee00f402f8721188e015c7848ee10095015e228844b07120c9c19a834d06820d2c60f8c43181e30dc2668e9700121eac2dc8423025d012e02f803d17ee1c84623848917b6008c78486df0dba396476685c7183e1ecc7b9804b09e2310c02b871d18011ece10a80570d26312a26dc44b089e055418c803709b60d5477c811503f20f4a38ec4ff0b72056c32c80950a52303c25a87b289132fdc011803d1e723db478486df0dba396476685c7183e122438e8f7304223daa244c48909ce13c46218c490a8e0d5c3d98c0e9edb0cd41a6834b183e310c3e08c369ed71b7476680c7018a171c60f805101511c860cb84ed0e413ce65fb8451027a1edc09f8c0117d60c542678bd1072a16e476c866b1e713da609e8197188e16e476c866718951ede5fb81431885144e28987b70f413d9e23082990cf93d9671582ce8a0f014c2834f618b6a3d5e22883949dc7005c00c84f51e99188605b8b9c82a714dc280827b04fe13240a98ceb1dc6188411d4f55899214aa251c4a3094a007a7a9c2f507213c56352868c97bb30446018f151e563132271c4e317b9054e07881531e993d4606280e49e9b132413f844f0a6e33ac25986630cb21752736ce6d0af11c5e38b806c9e9719445db4f4988a20e427a3c0491ead3d1601a857e9e7b08b405441fd818e112c22781fd01213cee24282e701c91e0e2fc868c8953031c06484a88987130c3c14f39817630da79bc44b089e0f42799cecf1dbe0172796cba7006e2e82130c47104c12ef615782ce97772ef41bc837317752ef65de837b18113b0623582a31d813cae0fd81108acf01ac067455b8ab6159c2594f2989a613441e74f2588b23792790c2cf1e3f1d1c3ae453d8a7a114a78cc45b09c13c4e0478f0f8c020f52786c0a1014a007a785c3ad08420f42779c5650ab212ca2f9c5f30c0a12ca130c0d902ff1c2423c417b82fe09840bd405580aa0e62778cdd7194a0cbc6f54edb86820cfc65b4c979bb2325c1a68de29ad70c8c1cb4d418512387a639cc731ad6050c6a04ec78c4a1a7a762c6ad0c4a3c0a759c6250f893aae3598e958b2638b616286a08cf3177c14b85510cf21fc43f987410e6238b2282c50502693a1622c87649cef0a7c3474e7582c2154c035817c9cbf135408945cf8102173a728c45d0cf939363f085828e5b06a439681789c5b03e40bc826b03d1388e30686469c43151c1cb4e1f82c205f23bcc45d0ef116562ca83949c3b1aec709c5fb0d191b3e1b6806489371b3c24d45698c5e18cc2aec5690aba12ca1fac46107e9338e23382a50d520b04347869f0d4215846714517854a145a704c1d1041135862fc8d609bef1b1c33d4de5859a3716719867c9b370f4c6b7c44d0711358615286bb1a73119c346427784ee0df21efc29307be19ea68dc7470e19145e23385169a07140409a4ce389fa1b2a65cc6d90fc9145e35f851693cf040c103479f875a10023abc3210965173e2eb82088433046c10c45178ada1a3a270c08901990fd60e582930bbe1d9404483df9c9a07aa1e5c3ad079d0e0621e838087770eec22942fd8136086a16bc4fb026909de3ab87f4841f0bec1be41f387a60f3c01a879e82b3144420d8caa8273106c02d8caa81ff133c0884095899a3b1202bccb90272366c02b8095027e07cc0198d6e812b371404a8cb91a0600f40ac8de50052017411f87b90dba1c7409c8d9b04ee3dcc10880ff1c3a12e428b8639041e0b8c12a420f9b8a025465c8d03007a05646f2802900ba1b7c0d2805703ba07e471640ff8272366c65c8d03007a02540ac8de50052017436e871d04ee3dcc1088dc50dbe069472c8057062a083c0ad8d6f04ae131c0ee80fe84ef025465c8d03007a05646f2802900ba1b7c72c84890fa9083e65c80290cc63c54710409582b202546f241f380ae04e46cd8cb9027e)) (q (ReplayFast.packedGroup 6 0x1bf27a6c16917dd3d2e08d8c769e93074431382389e83153c59c4f3d8cba057279dcd030a0a1a7279cc62709b53cde0e4820c9c770b0c71d4f35812e086a796c2c10c6a3a92795c2c1189d3c9622e83790cf9015602780549e2f31d40a08cb69df30b1c3568c4e9deb0aac1674ee79c72160c5f0c08117c1366e2348d9a8333066413582168efb0b1c3be4ee3851a19ea770c6350d453a962c886a29d2f16047914e9185422e7c1024e838d4a39f631380b08bff17fc083820a843b3afc2c4821c9cd30c741af4e5f89aa0832728c16d17dd38f630686a29c6b0dac2cb85409ac70c6c1af42f985f21b2a6a0c6910bae190a675c279031d313e2c886a0989b1a9c7334c4b8ad63a82624c60d1789311e18d839697e3167c5f84c4382d20a0a61cc2a1021617fc1034c378aa205840bc4c338a6638e25d7c10b0bfe082a31fcbaf0c7d30be2308299019a30b63e38582983f3504608c7310e05303e027813689bb042c26e4c03855e3d942714bfd855a0abc4aa477d8efa013c06e4bfb813602fa5fcc27d04e6081a58ccb19013225d25fbc1d50ba9216e42b885b09652fce2a88a4e97e30b145e2816582ca1c740d6805903552fbe1b5854097db074c00f4be988d20c0c5d2cba5079d2f862eb820c976718cc5d9438588d20e125efc5030c6d29ee1568a7a97bb1cac16a45698b220b042b486a294f70aac53d4bdb83aa0a0a5ecc45d11dd1376183860909b92f56250849d0c6d2f3e5cf820c979b0a0c725816909652f2617b8f52978f013c3be41ed854207b473e401b803602ba5e2c2c70d452efe2ce84b2976b07b40c74bb38c5e12ca5d7c6270f892eb615586c697530afc1414ba7813a11cc06b4ba5889a0e125d1c54f1ca12e862c0819a973f09f40c741f183e2063a2c7c1c90411162e2c5858f09652e761a68ef48e43011c39049e7851a3c92095c04702551c6e1b3871a89c30a4427049798542279a26fc02d09bd1fa603e87e8839f03b40e7416381d6058a455c2950acd131615184c489130a6424448a788ca01da073c4d901cd068601881a0812b13e404a47bb868a3cd23dbc28d1c691e2e01b8e3c80a7014c3c54117806e045a3dac457073e11ea2b3c45f0acd1ece22f82cf0e56159a39dc45b0522106423c8e551e31173e14c84610dfe1fb406685cf0b051c7616180dc8e371eec1c34661858e1a8c71081fc8c833acc31fc6c31ccd18f604b847e8c4311bc22d84788b27164c3568ebe80eb029c03a461b88ca121a2c3cea501ad13a61ca8449090d138e239809901ad136e163869e898b17ec34544a98b223afa244c461019d0f862cd86230d350e6606787070fee19f218ac5751d4109962cb84b2843f188c274421d858e3afc34f858d09d107f616380dc832b087c132821c82ab11a41b38e8082a7026404d897881cf055479540b382aa0822025c30306c900fe26380311d9e1c6c764402184f609fc22785d50d021a7a00cce690cf90046003803f0042006427c80110b023d2200cc04b003202cc5f585bf099204f4294866709b502ce00c85bf099204f413a844b0e3a0624019832b02a602cc0ca85290cce1a3407341958b7e13240ca41538992062419585bf02a606562538ecb0af5054e264818902220cac2df85290bf6039e765857c804300642df84c9027a13dc5df852917d6192c38e80330165004600c85bf099204f422882750896008429b84f519d63d540088beb0cc6199c346857707260d5c737401189ea14dc2df84c904ea09fc077871d031200cc00881110af23d342f982088043006402584c9032a04f43d98c39189e1c740c4832b180600840888c111e5607741a28c4d17ba172431e8bf08033039c09e8019032a30e402580b909c6300a00cc4fb0f32069c00c804f02a604d2073c5811ead012e2df84c9027a012c27d85290952012c0738b9f009e3a447ab40e7827a012c27d845101ce0f6409a81a70731039e09e8093099216fc02584fb0a5209ec13f8f4b0475012e0ca8bad01ce2e7c31080e7173e2e8c0ca8bad0b7e132409e827b04fe113c18a8beb177e100c1208bb509e208541f0804b114e3b8c351404b827a16fc2648bbf176a06540108035174e012c2628b1d1e2e3b9a073cba3027a039c0fe8beb062b00cc38e41fd832a16fc264813d018e113c0628bbf062a2ed45d084f10b0e08442448ba703fa012c018800901560f6c1ff84f90a52131631c86630e762eca244c211027a13245df8bb509e20c545d08bad018e00d4244809117663b9c0ee84c50b92179c3e58619048e186c09783dd1751161e22780c51ce202b402883fe81cf065409e844b089e039c1958beb09120f4a254c667176d122609e84510cc61ed46758390865700dc38e40e7832a3cda059c13d04ea09fc5f58209031203fa025c195175a04f4193832b0f6e2ea201fc007032a04f406380c50952012c07b84d50e3a06240198f2b0012008408881dd007e02cc7968baf175a2e745d984b906861f54320876d0f9e02dc2c38b9f0b923cf45da40b38166039c05d8bce81cf050c05d8bc6816730cc0a18bf2807f001c02584d5027a062408881dd09523cac0ca871d006e00cc00480b3007e12243308bd917aa2f145eb8be117be18fc25c80e70b923d62330c0b9016a2f32244cbad173a02dc5cf404b827a11445e8804b091102ce063844f018a) (ReplayFast.packedGroup 6 0x7847ac86f103ca19e2378c2bb1fc21a7a0f2c2b503ca2c943788a608e5b0aec79d80ad16322e2414f872c83c3095c49889d313860784158829f164519fe0e08e671d4e165c06f82bb053a3cec34f8ec705be02b458c860d0cfe1cb61718bd31a4231a4776813f021e347233fc93113a640a44f9429d9cfa123c10c81c11cce3a9c2cb859b01be0aec34f860d0cfe0a7439e872d0e6619d473b901318211cce399850d0fba2acc5c580890132104c15a8e388fbb177c32187df0fda391a3a4c2b509c51cce55882b51f751cb640b881b133e26a420989751cd919fe10c81c11cce037c73e87491fee0a7c2478b8881a3297c5588fbd123224545cb8161056a30dc25986730aa2118439987310e5a1b5c3f9867f03c603440358b7d06161f725c4cb89128a40944d54ff78382399c75385970b36037c10c8e7d05761a7c3a4848f1eb22e247f0ce771c9630425c4cb89056a19e65088ab30cf22ac25c4cfbb171240e27ddcb89172d3d6640b881b128a4094736ce6d13551d26247873d9262270c4f982b513fa40dc49842199cce2abc0e08ea701be269c15a89fb05761a7c30685811f762c847ac81cb04321d143a487430dfe1ce47ec8a5d053a1cf47fb4fbb9cce2abc06f89a7056a123c73e8b870132138c7dd8fe0a05f031481780dc9fb305840cd46f181f205840e586f09cef112c73b80109cdb11ac75a868c9647072c73687430e79079659181e51fb140e65c59037811240d620980991c733eac2714b8988c2138437e87070e221fdc2718e47171107960b082910562072c33984610aa206a439686fd0fd619fc0f28e3892eb177c72643f592ea26a41fa89aa87bf177c1ef473d8dfa1cf4148808909c207ac22a90338bae1a32818c7110e8606a406a8193042d3bb6005800d02de3bb27decaf101f2297a0f0c9cd03c226e258ccfbd1631405e15990169c9f1324727502f84620a0a7a0cb491e822d327accaaf1eb227ea2ffc2510bfd40ae1168254846308c481545f78ae217dc345502d84de1a32815c07d0ba2076a814c1cb1a370acc68d50279c663b52812c9310cf226a2811c2a50f0540860a08ca483c327ec4fe89ff0bbe15440f0501f853e1e0a80ec28705a1406e146867ca0330dcc5ac50178e1a1d1c7364f3582c20a3c3664e6d83963cd233fc2930cfd07866e38e6d1b9505e639786cd03c205e27e2cbf316fe29842a98b9497e73f142a78bf29f8b3f1452e4315854a0c5280acbdd09c13c7e77a8f1f0329404e72582a5123540461528282a01f092c11c4fd59faa38e2806c2c1200a165c351500b8ac215c45d95007858e031472590070d1d3f865c98b8701123f827fdc6251ff5402631386a2a00f15847c54e43818a05525fdc41317f51bc604482911c86079c21c86f09c870a440448e4309c140162598bb30b361a8a801c1d704710ede1db85d49ff309fc7754ff785223fe45ca4b239fee2c8a800c31b06c53f9e71c858301023f9a0f4c1cb03d13ffe1498ba29ffb14cc270478388d61e0a7fdc4231e213fe60448e389fef3f5c5924ff5813202fa7f9c21f1fe311b47f84e778a8639da7f8c56f0bee1a22770c2c11dc13fbe236856b00ed3fb62fc86889fd71a9c2544fe98d4a3ce2608c46b05f1159e70f8c110acd1bc63a086f09d43150c2a98ea115bd3f9e2eb8f9c9fcb0b0431386b10d3d3f8e7d487009fc3104c05f4fd994be3f5e7ec8fd69cdb13447364fdf811207aa7eec4cf022917ae2f68eea833f177c2868dcb0bd6370a0cec19f04ce06727edc4cb07a93f6638387f71c8d3f5e23084e09fab07942c14fd38b723afa5d3c2b3174d38fe37f80cc806f00dc71f4e438e021d040f34d1b813a11cc10d8d1b01ad07a61658e4303d117ae265860a87bf11841ef45e58bfa12ca245c5eb091617927e8c28902f102ce059820c9f9f082401982069f9b0a8c3038fcb88d61a421c5c469071611341eb4fc98e0e1e527e3cbc5045a07f27e2c55516f53f0e1b3859f07293f0626784cb04153efe18d879e9f7b026c04b899e895b12b425386369f773a6c3864e6b860639aa3f2c4d10af11d2e3a587e49f7305ac3674fb78daa16aa7dac36b1d01136610284d902252efe2cc8bbe9f670eb4210846906060f3a04fc0a3013e007a78ac2a30bf63c527d8c2c70d463ebe0fe83fd072d0bf630882fc9f5b0a241684ba182322e827d5c70d1f533a6c05f4757872a0e5c1b5875689b3081426c82089f4f0afc11c4fa580a202ba5d4c1d117513e8e0ba86cc82fb30440be4fa189aa393a7cfc5431cad126e092812309353e762118e2e8477189c11d4f9b9c66160a7ccc37303413e5e28585b09f2b141c1cb4f9385761ad46274f918e061cc40bd4f8f812602fa7b4c4f51ed13e3623985869f03165c7c04f8b89b63afc27e82f89f13024c38e4f878d563b027c2c6a10d3e165c5d94f838a1a35fa7c0c59b0be53dfe15086050ae21a2a7bec4fb0a513dee14c8e389ef30c741cb4f778766187c2f78bf69eeb15745f784b29ee701645e241ab8b3e06aa7b8cebf178a1954361432d865a32627b7c1d1046d3b9e14c8ee687330a6423083988b6f16dc1cb4f5785423d5a7b6c70b01ad3dae76c85291ed313dc351439186360e4278bcf1719013d8626484cb179d3d6608d8b209eaf042c26582069c7b160471e426587c209943504f538e86)))) (q (q (ReplayFast.packedGroup 6 0x1ef43e785e30926155c1b98db6806312d431c8dcb1b4e3534018848b0da21f5201fc6510cb2133c26484cd052606846d38dc71a9a153c2a8803e8343189c14986510cb2133c26484cd0a42369c6e38d4d0a9e06843b38ecd077e27946c143bf87b214146798dad034e0efc6e449e5827e323233bc28d18650a4e5f9851f0a3a27941498b308797195c5d242938cae1334149864b0cb2133c32884c90a3e14740cf83cb1b7e369c146820b01022e2c33b8ef50e563dea33bc677161618ac5b046778c4e104458542938cae133428e851f05262b5c328865917490a4e328864b0cb2147c28e84c913ca067c1e58bf31662372c6e386770526189c585429385560a4c7fe4bf38ca2195c32c84cd174b3f646df4b8b867a36da1e5c521099a147428f86590c96195c5b78a0300b6321c20b8411172a0f2c5c749e5899a132428e851f0cb2192c32b865113ca2e947dd81bd17162dbc52581b51536036c14a811d16b92e2e5f98fbb01c6105c208862517152fce02d8c86974b3fb45f984cd0992147428f86590c96195c32881bd1f762e9480180e31f89400e1ea80811fe636fc8018da7203e0e1419e9018a03f116423d87a520271bfc7bd500388de105c3128b609fe7113422483ce9fc3105c6fd4fbd9916352c09f8d8097e7194432c84c91b8e194432b8bf30c96147c2668fe10aa206f430d8ff3148a10347de8a429fef11a41e74ff3882e10447de8a5497e73f8428e851f1fda038c2a8854f17e606f420b8a4097e706f45f94fed899219643288dc69fc3196432b86511b7d3f6664683451b4d279632886570c96196428f851d099213342908fe113ca2e962348ba493cb038c7f689e51fb227ea7f6cfed0a9e371a7f6c9e31fb227b27f0c64b09921944290851f0cb2195c0718fe08797118c1e54fe19f7627a44ff8fd9882e36fa4dfc553137d3ef623483ca9f770a7c3454f97883211f27c8c097056605fa717c463083e38ba7bac2a102062f3a1a9c05b06a52ed6150827d17693c1e7948f070aed3cfe7bd8f3f01ad3d662708f3f09c53d263f08ee29b8b0a342a88dc51f593c662d68eed8daa1ea2768c6a5033e136c2af8ff29d870b3c1d587608d7b1af480f4ea1858a1a7273bc6b9033d39b62af8ec29ca315bc30186909c731aac2474df788de102c23c4d7f8db20b526a4c2471e910596161816483a70a2c0e945f7854a17da1dbc2911e3107660ec83b68b331664728401988b20062462c40d118914ce14585329927324c19f8caa9a7f0a5406741d3852a074a513c8ab144d14ce29980ce9a3b1f1c3bc4c89855e138a63bc04f1b6931c61578ed098db014419247098e1211ea634c145027e362a61bc4b302d23dd2608c44d08920f4a5f6c2a30d212f7e14587ef85a21fbc3ad4bd386da0e4a5e6cd03026e0afc05180dc979311f45ddcead05a91366217836283a70a6451f408d801a074c04684d89753016c06049a983aa26a25cbc3471ba924c60628ba88f6715b47e647398516033a35ac41916b519fe26584cf040d114615185f30d2107fe0e181fe87cb0ad40bf43c181de03c40ae42018622003c25941ff8d4e1ad4356859108ea116c2e181b9037e0f044988591072a0db41b58451089211341cb8bc91ef2108418f835502de141c2c88f230d4e1ad435680e5178a07f433f8f31050a0804047808d03fe007c3ba87b2840316441f283d70d2a175c304820109661dd439c43c18b223c8c0dc81bf1262116c6838397063e3de41ca8449089a0f041b5836d02de141c2288bc9058e2f140fe8f3106ca1dd418485e5050a2e5c1e9808d003e1ece4158835106220a415687b2972f175c1798739905620fc39c8830971322ac49e42038632080a382c1f90e092c8e1458f0093e7182410349a98bea3baa1e0c78b04070f4410183ce87770f041dd499f85422f324bacb3d115628f2498c6611a0d246612c820a922b2c145d38b46912b1bfc455481b9bd237e419d8ca2902f2eec00347dd84de083234ac2c10c5e400a33fcf5d0d2a0fcc33f47098e12035a0bfc47102fe035a3bac7750fba05040a28c768fbb31b40a18d3a8eeb35246bf813f19111cf639e87750282051463d477598e2050c69f473d9aca32ac09f8d908e730ab41fa473784fa09cc106473385560782396c4591dc51c1618c81fb07a91bc622c8457167d19fe3518bdb17bd19e63888eb88bcb392c5f682828b0f38cc16a456788e211ea221c11b1af50fd61468df684c30ad413043e588663de41ca83970c6e11341aa85f507ad0eae3b1847c862f1064323429d88de0f92136c40d08322d1200dc0130035095e15a9030843317b42f241e5873a3e5a0f0c8ab0e563eb20e7c46b1d3e1a243478eb504de166c350419f88d63fb208fc06b0aa63e44455411d80d6154c2b340d18382034457781bd1442037c4b38e6714e20ad44e68891112a3a9c2cd85970b020aec34f8295023a2afc08d8fd90e6e1cbc3f6876915e60a7c75086cb1c3e11b40358ade823b0aec34f860d1d4e1604108848f1cfa2b9c2398af102c20a5415a89cd0132104c27185870e1e1c34382844307560ea439c8e9b0f2209b40e78fd901820fb43ba811d023e016c18b40d1837a19fc0e08e671d4e165c2cd80df053a086415d869f0c1a095c0f0872d0c5a19e4142829f07ea0794068819f156519e615d869f0c1a) (q (ReplayFast.packedGroup 6 0x404e2388356a01b0c6c77f500b9fc63dea802c09d0c220acc7184fab9eca035a736c2ad03c105b60b68e6c9e1b0ab47868a7c9f0b103423c4f8180921a7a1dac3b50142100a7a4c6310c5a00ba786c0e11642037c580845b05163c347a480ce9e1b06c47868a2e9e93037c5ee8b009e8b1d6c16a4f33881a1882786c06b1f862c4a6f2c59f1f5e1f121dec28d1bc90e162368e51018a00fc1d78367072a3bfc1c28ddf077a1a421c2c367072a3bfc6ef838488030c6c2004ef38a863f32774c6ff0fda3f9a76fc08120253b461e98f45079d3b361d68f049d6b0a1c2308ffc9cb33eac06b4e418dfe1fb47bd8e410cf5386635482a30d19385e233869f00921a82708c5df1e91137e2cd8597005d06361a084de830b06140c682829c1f20dc42980f9111937f6346844b0d3e392c10f402980520d040208f329be31e2c1c5404989fa1a3c29b80489bbf14dc27f802e8d3b1e0c73b826f1d3a1a742c6855a9b770a345de4d938fd633fa6b3cce30b8d33fe7b38ce38a86229a670c36b0b2e0e52657cf5d0c6d0bd617a8ed084030bd4100499f85ea267a61bc2f5186d114617a84508bcb0bd42f241cf85ea073a10cc2f504312efe17a900a813f0bd404f4bb385ea40123dcc2f520191e8617a8bbe8ee70bd47c0475785ea1d5a2c5c2f50b15099617a82648ecf0bd47c2421d85ea0872365c2f5176515a617a8568843f0bd410f455d85ea15722f9c2f51e19156e17a8ef28a2b0bd42ad44b385ea17ca1ecc2f519c50f2e17a8ee8847f0bd475a40e785ea1dca024c2f50d9500be17a84b2803f0bd400f4027838606e40df85a11bfa009c70885bf1c1e00bc8288d670f16377c6578ce1067e050c6c98dbb0a0e0c040738df11c32385c31d83ca805f32bc7078dfd19fe33841a68f090dbe1b7411f8e591d9a1ee43d080491bbe37c43c585071ace364c2738514804f37f40e181bf19fe0f64657802f1ace009c670837900be1d9a70dc6250d3500be3c58ddf19c20d040178edf1e111d9e0bb871701f90f660e181b9037e0f6470785c31c350f666fe90511ace1e2c6ef8caf067e050c1ec8d930ece141c76680491be141460a28cae975b0a345d68ee2a09f11841fa504d8fea1b5c1db4ef79dee413450e854f144541362aa855115c13bde5728a250aa62bda26fc4df1dbe3bda03dc04100f53cd679a875aa09703844c84ddd875a107c1e74cdf84fa09cc10240318a5e13dc018852a82f703e40bd464f801a193a669ccdf1bba335c1b98cd29bbb0de41bd8dd499bf37ec66f83751bb9412636c8e26a08f1d645de504585821a8281cc2b72071410e1218e88a08310643f1503f8102033281ec6ab1d4d40ee2eb8648a073090c75d4d999e2e04fc0a28d98a06f32a409f8d8e8f7b0ccc3de5031977611e23f1c7e3076d40a61578faca04b1af40724edb9db6325a709c2a31c25047614a811ca03f11b42bc5019851a2e8a801c45b0516044a329cebf0ca62f127f6c33b1921195e332865709b53f6616480e49f77103404c817e9e5707fc6274895912a1e92767c6a71e553a3e1638ec69cab39541db4e7f856a3d6270ec089017d15b6152856d0d1537b635580d09b9732e43244d49851a300a5d2c29b0c022e9268ec29b1749323e151820884770744160823a9867072c3088d1a97e737641bd8cda974b0744121820897170a3477a49e984a2040e081820a8fc7395423e47d5858235223e8c09308fd1f2623386a9090d1f1e23384868f7f0eac3fa470988e20acc384414f851a053c23e432d868e0cb23dec34d191d1b9e3738f7a8f773474455479b88c209dc7b3477b8e161dc614d81d10486173a3b6c0811ef51dae14c87218dfe1fb479284888ddb0dd41b983988dcf1f1c7b342f78bae020461742f585ea0bdc1c946d1864e132427b80230a4d145625d8514897f0a5c2a884590cf900be25f802e8cb31964499850b12691b1e3df83d08cb3143c28889ac8c971a3c23380e48bc718a41ff45c785321b1c7b34557837e1e2a289c6670a5113962d48b588797139425c851280930124747402f805e0f2a25ac5e709271f2c3e687b10dd6001403643d980521f221e5c37b1d9d0efe02f872086af0e7c2a78018865711a43e883d685270b943cd4257855e0a1c0e582cb04ae1d620a7cead1de9044e15784711d6103ee15184671c3902e604b8fab1d7100fe1b38e7e806700cc01f8df3066a380a01fc339069637b2019ccb119520cc465040238046196432886571b7e0c9c64683391b5a151c01f40238cb2194464686570ca219646df803f0066196432880231b5a0d5c2a340238ca2196405c80231b0502e60a88058804700cc32c86510fc6008c3bd85c680471bb46798db70046334203dc027029d008e0118f0900be04f409f8d4d0f160cac0b88dc706f201b2019c6510cb2195c6df8c8d006600fe05c8d248067194432c8da70cae36fc3258dcb191a1eec3b886e70ece3b34014803f006203ec1af852505ea014402c8d830082017409f80bb1a9a3434077803300f6044c00f81810d9d068601983d481f7151c6d681a102a203ea0d0c05901f7171c6c1403f8cb219441e5403197e600fc29084c90a3e1944018819f13d100c63288659099e3534328864b0cb2133c266803f006203ec07c803f099a132425a86590c96194431c8dcb1b4e371c3ea876b0eda) (ReplayFast.packedGroup 6 0x2eca191c2a5200d0c361608766843b1ab410e40c982aa351406480c70646007c1868eca908f0a7c15d884488030eb42108400908b1aac7c0903c904b1a943c1482185761ac4763481d8d52385a38bceed0f6900b601687171d91201626380288fbb117c29945138956129428947d1855e3b7a321c5811a9d18f6226838f07fd18ae0788d831b9233cc69281971002025c433462184b21dd21dcc3b908a5182e28590128acf0a8c12a42f784de03cc07782f7031d08de418883d0ff620e411b883485ef1a5c16381b103760b6c16082f6879b020437f838b8516117c06642f7895e12ac25280f1072a0d9c2bb86a50d5214a41c588691062233444f88c911820bdc468438b8956129429480f101de096416a87750eb21fec41788390e2218f217bc39f023614346c54237873e400a113c0a9123506b60d6888083ef1bfc3d28f3283eb41fc3ad41ad8152224444d81ad177607dc22d828b03ea089c06741f583ee07d4113c6fd0e22089c799888c844f417c1d684230c5620143e8840283eb07dc145822703ea3d9a113c7f71e66223482f909283eb116c799888d1fce417c234880503ea41c20fbc87d05560a2c7cd8ef50b8e175c3ad87610a861bfc3b18e29010207dc444846907160c0c7748885111a102431041f785163bd43ad87ed0f762e8c42281bf112d07d61bc8566835b02a4448889b08b60a2c44c81f5035a21f40fb82ab1c4e0314299875b0ec21fb43b18df71202106423e8f2502aa419a0d6c227113202a444881f705160b2420c825b17ea41b444682a70c4206b44324227913202a444881f7057e03c407a8237014e10644468bbb0c4107de0548891113622640fa882108b60a2c20c8f0083eb116c145872d0fea1fdc3b186d91bee3bd4446887d17ea3b8c40240a98fba107c3ee80a903ea07dc11380f101ea0bdc1e6826f0c6a08e21e6c0ef079a211c3dd90911146420445743cd85160aac77a89051f35089e82d909483ef416c3ee84a5001e00742588ffd03ea02a442941f5a0b602a43ee80f501de423c0fa8207040a118c1e681f71cf63d920fbc643095e129443081e111fa121c06d86b30af107d63ee905b211e0a8443082750fba190c0f0815511f902a682d87dd094a003c00e84b11ffa03843ee81f50c1a12ac2528017003a0eb48458403012602a412282270a5207dc15782ad103a190a0fbc245051603c407980ef059e1d6c3ae86ff1d3607dc0408f2f1ef602f45f1883e83ef091414580f101e603bc71785d703ee3e6c7ae8bd1107d07d682d87dd094a003c00e84b11ffa1f743058825055a0abc15481f50d3e1acc84b906d103b2074400909103621ff2412c28b059e3e6c404c75b0bae1bfc83b460b83ea1f74252800f003a12c482d86430c163ff2321c2af055620945fa88b48c170a2c167875b0dfe0eb420180930c16091405388251f5610d432180cd0cab175c83a460b875a100c00b801d01c202a20fac1f50caa3d6a0fac7dd0516003c00e90990c16020404881f50c6a41b445a8809104a025c7138fab0eb610d471f460b924a12942588e2f0bae182c0fb8017003a18d483688b50152389c3cf875d0da6191418d841b11d142663ee84a5001e00742588ffd051603d40778635212e41b440482cf1f361d6c2eb86ff0edb1db4106509783ea07dc71750958fba423e252800f003a12c47fec60b012238ba321c28b059e3e6c3ae8925107e1b4c321850d1242420484782a11ec9242e3578ec690a70a8417b47dd9216416c07088530d663aac429828b01ea03bc7fe909510020ab47cd87dd059d425614580f501de0abc5de8f9b0fbb1d6c2eb86ff1ef602043ee8c4e90a7214c7fec4610516424c3fb867b10420abc6018ffd1119424e14586d90e0e2ef47bd80891009214e5ee8f7b0102214c2eb85870b05214e32d8853055e20743fe90918b0e1da2429c46105160b3c3ad87ed10a6300c40e8dc50ff9196e07a80ef1e39193632d864d04153d9625784a501e603bc0c781bf0aed3b7e7b28ba69217242c1458c0301c22092482c5d70eb63b7c10542f781ea03bc10382f70409214e42987691209423e43081e111f934fe3ac875b03521bfc0b98d3ea11b18d4201508b88c6107c844c6b3090d421e1648d5ea10b189476650838b863232840c6b30c3541fe37f83b6a01f03c407a82c1201d41f62388eb89f373e6c167507b88261844322506d818a41b2839d07310ca2fd422d8df720f521963d287af0dfe1b6416782ad076e21925fac2bf01e203d40538bf4a0f740544464809855e0aac4045079883e3d6a771c4710832116423c49019202223448584590bbe3b8a83bcf7b20eb02047175073850e0a244225071876e2222837c3031fe73fcc75e4cb98c8a32e416a506d858e392a835c3f70865404e1678cb90c8d215e42587fd10c2215c42e884f051a404a410c8210bbe2012833d067111141a62158486a0cb4194430885d0a9e213a833c5df11f1419683289210aa623f2832c5550aa223ca7d3c0f1002e007407a80ab1f4e02ba67fc7ed19fd418e15582ad10cd41863608486a0bf03c407a82bf014e18ac120505d84961494338505b8d5e4166231842d090d415e2fc8f9ca0ab0a447fe47ad8eb210d43d646238c6a1f122a0c6230c3a156c73b44498ab21a8413782790d1e11242a050538c621a6a828c0510f0d))) (q (q (ReplayFast.packedGroup 6 0x160c4148081105a175c32d401d85d2007207ac2d100f61b8439283a30fde116c0ef8d3e803b00741b380f50d2e0e5207ac0f5003a11b403b86851c96031435480e481eb00740d680f5046e06c40dd883110560ab472b8543107e171c4184237803a1294257822b0af2395a07ac01d045612bc25281bd05c20b6c079c579089601da00ec2e9003902a64828dc4803b00740d6822b01de03cc11b80f501520a2c36181ab20da071c153889705ee216c1289063041602043f74237803a06b411581b1037620ac41e8831106a20fc15681138a9e171a079c01d035a08ac07981bb074903ce00e81ad01e603d405481ab10b503d641888d5036621d2079c01d035a08ac23a845b0d8608dc42b81ab112e03cc45188f3118223f41558dc481e7115c07a828b100203cc1cf811303c21ff2079c1e110b9007635481ab045606b4079885b038e1a9407281fd20da0a8c341801d0782095426180f520e621e4736885e898741b415188c120e623e200ec22b095612940ad8527003a0e5c3498fa708423b3200ec00f003a024409787c107a90bde07880ef0cbe3cf207ac8cd1096047443440f381ea03cc07782a5031d03d625784a501e603d42bb857b037a0bdc0dd9011018a1aa411b43a5906202a411b4227919a23241cf88c0835b04f411583a505d206b40d581c683eb41c447741ad874a08ac17b82e903ea06b4072906d0316395a0fac22b074a0bdc17481f50986229c0c58e4a83eb04f407880ef17d6144c5e841ad827a12ac25280f101e612c407a80ef01ca031406e90110d8641b44cf8285035a13c4289866904a61cf403a85bf05aa1d6c3f681f51222089c5d188ee8b7f231446444f1827a12ac25280f101de1dd429586650ca23b347d344c3827a12ac25280f101de130c3ba905b0a51130e09e84af094a03c407980f501de144c5e890110aee063c150905b04b50f766c189e51a990e9611583a501de0f74255813d094a03c45e6852920b606f426d80e487bb12ac09e84a501de03c45e680230a510e9609e822b095e12ac25280f101de2f34294852b0c720c9c1d286750b7e2ec4236862b07ba350c6a680230cc619ac6bb8d750d1a20bc2e484f105be130c0e38d51199233bc0c8809500be3d1c6aa43dd8c560e94255822b027a129407780f1179a14a425785bf176211b470986750c7214ac09f8d830046198c3358da31b4220bc2e484c31b0a403404a8e0f07ba361a315c3a5095608ac09e84a501de03c45e68529095e16fc5d8846d1c2614ac63a8c8d004619ac65f882f1cde403404a8e0f07ba32822dfc3a5094a08ac09e84ab01de03c45e6819f0a510e96252822b027a03bc0788bcd095e15e41d2906501b601dc04a8786874b03c40778d9d1ae204fc65d422b84560e9431581bf037216fc3bb884317ea21ba41bc0f1186d08ae1d2862b01e203bc2df8bcd00ee16e41154777874a18ac0e181b9094a03c400780ef0b7e2f345d985b9072e30147548c65106e04fc41787771b05200615682af10012356425806b118121d6434884b11aa23040b082970aaa3bec3bc43a58b7608ac2e081c5037e01dc1d286bf0152212c46a87bb1181216e25784ab094a12c4464885b11de39b443a43a5874a24060e280e4874b18ac0e281c301e203bc1d285bb0b861dd43568fc704b10e9631585bf038606e425280f1001e03bc5e685b9072e3c8c6028ea918ca40dc41b882f0eee3ef46d3890106820e92632c0f101de33bc6a18bd9032e21ba41bc0ef01e22f342dc8c050b7e06fc0dc9037106e2ecc5f18842906f04fc1a58d9d074a3612417c0f101de36546b4813f196118ae31584a90c56070c0e28831037220ac15681bf105216ec79188351fd620fc2aa87fb88ba0ef2315c1c3037220ac0df8829038a20c431585bb0456170403b8e6d106918ae0e181c5106206e441582ad037e20a47d687590e2216441cb87fb189e3c0c160882f174e20dc76283fd04b218aa61bcd9d1b1e332c0bb8379109d301607880ef1b3e35cc09f8cbc97eb03c40778bd917c604fc6ce817719952f8e62d817719752f6601d8cc906f235c22dfc0f101de17042df8bcd9b323c5c6a181431ad906ae07880f3058a06aa3f0c2e905c630143f04bb381e203bc78b8c8118ca16e40cb8cbc924b1c446c9490588b22f62480c0f101de420c3ba444b8896392a474c5911e451f8616c82df1c951d961508f5c8df308b474c44a38eba101c7d442ff85fe0c3c25145e3875a108c19085e28d73118c83042339a06141434d422f846608bc14143a586e63e642d283a48cdf1804337451988d617e435c8e770aca1564346866d04e21464775802e807f0ebc01f45df88b2177c3f087648a5b132c2648688815f118c296852908564222006c00d001202ba0abc4f5099e055c37c48d1852e22d62c3867c8f5b0abc7d687ad1b8907de0fb83b6915f027c38e489f85163aba44dc2c50d3d1a7618383648a831a942a0869c91330a2c3ac875b0e221bfc23f80b7019907a614381e890cb41b4432433f818a38ea196c33f0659225e313900e9123118c83444498d4e11222d9c5b31c9d2236235905691130adc821488188c6377211dc247047521f62368e50851f1abc73e4179851e05e224dc2991fcd03a6074849a83d30aac0f4486785223f52432c0c51f1521862808bcc90a7162c61b47678582) (ReplayFast.packedGroup 6 0x16b4168437f8a26117c17582ef0da20c9438b82a50e4a1e241bf806b01c21ffa392c28b0db21c1c4558ef51091144e17582ef0a251c5e0c680e10ffe1b865ee88aa8da3038441346cb8a9e19aa2f9c5f30d961f2436845ad8eb6150c2d646dd84f609d419246d188c60e44475839d072223ac2d082eb05da13e4493850b083637e46f4812f1ba91b2e2f987c911fd1ade16283248be70e442f984610d2f1a5c15786b70a9e0a3433982f105de1b2c75b4697855e371435b854f0d2d1b2e1fa87590eb6175c39186ff08e6033483a88ec8d6f0abc1de469790e206c4428466b85d60bbc1ce879a8be70bac177880f10260e7428943918cd617cc1c880e108561f244139091095e1ffc409854f0b8e0ab40d888028d071e4c3b0466b81c20e4440f86b3112109de146845d04ed198e2c38e468cb70bac176831b06da1e7c6e7830903bd097e12f82fc84ef153c13b8ba2895f0c0c25785d71fe518ae258878f07cd17ce07183910b9303844064391872216fe21587c88aeb15d472b45ad8e9a0df22c5c8ab10a9150617882ef088a1c4c06b43919122150435b86af11ae249c28c8391121914662398c8908261c343c884de87230eb423185410d6e235c215828b177a1d6c37f8519086a0334040839107a514665de87590e220abc7d58eb90126423445b4391875a0abc21a9055113a3c141c886090a3115a61578f9b101236ea2a0c67305e20bbc3598461053215042b485798e46411a2b4c2af085611cc14c8f9b059e171c2eb875b0a861bfc5f48f7b010238bc483854f11d9150623086af0d6e19cc46985410abb0bc4177847308261c543c784de8a831adc46383ad08c610ac069831b0a823c143cf836b0d2618d41a38d6b060e39c4785455b8c4a3c122a6c515119d150635b88c707230e443498f048a330dac1a345158a9e3d9a289c54f0f3513e6357848689e31844159809d1f19137e17882ed01320f9a263c4f9072d130e20c8bc88983109c83044bb83a2323a259c4e11ea638c2258c2ef05e21c5200cc299003112be2348c2f01021f5a255c55f005d1296233869088a311ac1d243b985760a7c23683b888972dbc5b389e716610f66643813f1a8d0f26357869a801f003c28c43c1801e15021dcc00f10890e9600788468747003c45740c9801e03221c2c00f07090dde0078dde86e7003c26f4347801e3d22024c00f00910c96007881c85eb003c17a4315801e214a186c00f08a1073e00781ce8433003c10c42f9801e2efa04fc00f013d0bde007876685e7003c3dc42e1801e1e8216fc00f0ee50b6e007875684cb003c2c5423f801e099211bc00f06190876007821c8457003c3654227801e0be210fc00f0ad107fe007821e83eb003c2ae41df801e17ca0d6c00f0ab506ae0078514834b003c259418d801e0f62094c00f05e503f6007823e81cf003c073402f801e00ba00fc00f003d00b625d802c81eb18945e240f383fe12a2078c5c31fa503be63980ef1b2e04fc65940ef828a050463f40a99d7238ac713404188c2405201ec2870fa1007613d86a0802f01ac60f88aa801f12bc252822b035a007407981c1037606cc007801703be15ea00bc0f101de036c07e803d11e62304427886f05120ab416887590e6a01046ce80171ae101060b0854d0b4a066c020817718ea00a46a840419992316c4028cd4807b036c0778bd9106e005c1bc837319a9005e6828cbb19ca379c023818c801f069407981bb038200740d6822b095e129400780ef002e15ec188889100822f6441b80a920ca382c65d8ce5044e0ddc07a8d05007a3c241de86dd05560ab409440f592420e7c48d40a98082003c25280170622007411580f3037612bc2bd846b0d1e1a24137827507860f24350838f06c6056c03dccd11b6e0de46e34041801e129400b8311003a224411580f3037606cc0e088f31182213c43782ad05120b44054875b11fa1bfc76081f4802f395c11580f306ce06940dd81c1003a12bc25280f101de15e400b8d8f19b630c401d8cfb195201ec02081ab00be1b741c680731d7a22ec80188de802f3bfc00e84ab002e1f6c07a8325176e055207ac0f303761294257822b0af2150c1b3836f034a06cc0e0801d0956005c436884d11760e540b082ad05120b4476085810eb21d6c44287350e5e3bfc0cd8fd1064a03d45cd8154834b007411584af0956129400b84b1064e0694100846900ee3bfc192815504f630c45db869f069a1b4462241a581e606ec00e81ad045612bc25281a501b6077e80f8e6e834b12bc25280ef0af603f40d28de719ea354466a84c102ee0de4016c05f00590696077834118ea316c5f18375109d03f666d803b19f63764705805f098e05dc5f9802c81e700740d6822b0956129400780f301fa0c4429588330257325c76d8e07068e32a207ec1ad003a08ac41e80f303be20d40788327046e20e41cf8d8f19b633ec654807b008e017c09586df0dba06941c680fd00e616b42388716846f007444841df906a03bc01d839d073e20cc448883881e706b4115801d09561294077836701e600ec63a81df064e0d342958d6c83bf3af441941ab88da0d9c1dc861a81e706b40d5882b003a08ac25784a503be08dc41f8eb710620b6416f81bd01e508de0d5822b003a08da0efc83d0eb6077c41f8237862a1f840e341df8fda1bfc3b48f7b10ce)) (q (ReplayFast.packedGroup 6 0x5544788e6d0716216404084a30bae1a04303818f112603dc0f444a388d60dfc3488c110a8610840f288e083af0dfc2ae891d03ae180c0eb837306fe15742f8891c83af16041bf855d123a0ddc35588cb0516200c251879506e60ecc2ea81d7115a1a1c77a479586fe128c1bb855d123a1aac4658803100e0a2c1bf8ed51f961d6c2a185710ade1cbc42c88f100d6387a368c3b317ed1a1e3af86d506fe157448e83770d4e244c3528917100611ac3488543075a0dfc3e085aa89470dfc2ae891d06ee1aac4658275054a21642518819055e07843ca44a386fe157448e82a311260ddc34386ab11960eb40fe8093014e22b476882ab203a0224251437786fe200c34f827b04de1a6c2ae891d05d60bb41d6846b0d1a1a3c22986030be20ddc3688f42803b1a8400e826f044e114c404c5390d1d20161528631068e06942b8810b179d162642c81e111e111262c4844890070dfc31a88ad0aba247422888cb055611ac1d68631100601243498275054a14f442c80fd068e0784344856f11e1200e1bf8635115a157448e845111960aac23583ad0c62032447881e110b20a9440080fd068e15c4348480186d61584712466b86160dcc791455d86fe1574465866b11e23f0c43b82ad08c21a0e7cf83bc8cd719ac1bf868310ee2fc43dd88588d0719ac1bf855d119611841568683122e3be440189128d070dfc2ae88cb055a2004481837f0cd60b1c33a855d0c721e7c30688cb05320bc417681fd0826024c34182ce90030dfc33582c70cea157431c879f08c220143ffc5911f5d19ae1bf855d1196118433a8819055e19ac2398903019223c43dd8805037e2162335c46105de0bc433987230eb20dfc2ae8dbb11951576230867306fe0bc4177855d122e208448180df103211cc38a870b06fe208448186b11cfa1ffa2aec37f0ce6118433589030aba202a335c37f1012175c4068f7b01023e4c48980c9100223c433588e108420c6c608839290030dfc0648f93100223c2406c37f0532118438387f71f2619f4489854f019223c2404cc2d1011202e06f881890130dfc06488f1115606f442c48078f8a21da402c37f1226232c48e88038a9e0ef2400c54f12251ffe5d388ac8ffb39f445645578aae1dd22fcc46b0bf23c5476840498d2601223f7c419124d1f9e20689088817243420589268fc3154446847d7881a20523e8c82110451f0628588e108423c123dcc1df01b9196e74084210cb51e860aa888a8f3f1a7c35185910d851e560aa88f08f27243441088d684ef0e7c13b478fa04e1de23bbc2f105de11c46ae474f88fa1d3c3d3477389b60fdc1fe8df28e2f3e4c49146d18786374a32ac2f105de11e42f987a304c61c8a315c2eb05e20bbc60b8d5c8be70bc41778eaf04d235722e4cd7f0f2915ae06f882689bf0dfc40c839f1f26207a1c8c11b03290dfe1bf80e30b9217cc1bf80e3118e11cc1c888bd0822026426f87950e26138c13482b50ad621ac23088d70c171aa473345f3883e038c1bf85f301c60dfc3e488d70192230c28980e306fe182c06488c28c17038c1bf8391117a0e742f9d08b119d16b61b4802e8b2b3dec23087e68ad70bc4176862a879b3da429343838d523b021bfc3cd07220dfc1c180e1101e0abc28c828b059e23743ad83bb0f9223aa1ddc7ed0dfe3dec32a858287070f341bf8391083e237428c85ac86ff03841bf856b07060d9c2428481080e16543c7841f1ace0eea1c1c0e10ad612142038383079a207c285841f102a0a2c733878f2026183430880b110150dfe2b58485080e0e0c1e6837f10260a2c73384db095221c430688f5055a182a2b5c38306fe15ac30d85f28ad70e0c1bf856b0be70384409456b8706038427486a9103e209c8488d670ffe06c43c744f58b021aa4306869a87070dfc27a856b11ea0e0c274456b89ea17cc2b587770d2f0324483456b8be60d9c23280d30d66186c3c4907907771dcc625856b04ea0eec34445f388360f3227ac0d309ea17cc34b83cd0c72032436887c90ee513d61c183cd0c7216842858485080e1a5c06984f5083e1dcc38b8ec1111e02243c944f585d60bb41698df51ba613d43b747939cf604bc1e28d188707101c1bf841f07051a5e23086970f130abc6b343cd86fe0e4482d88e711f6038441180c912121b4438b43838e2e23b21bfc37f0f120a2c1c186a91246038440f82af18063e6c4838bbd0bae1d6c1e68e2e8707118c1c184868f130e0c274c6b30b2213a23c0c45f20a91b46208841b12110e0e3c086d10a2e121420f840701c20e0c3c4478f855a0abc401478990aa1c5c3ff438388be0bac177806b11561c0c3a983830a86073a3c1c60d01611b4620f842d090a1e0474a84070f061c5c3688781090a12a424287811d2a0e4440182ad0fba171c1bc828b06de0bac41188031fae0ab473685c71f3636dc6ec88070ffe150c2eb8bb506320f1478e478390e639b40df88548f030dfc203841f120e1dde0708717103d1a0e34183ea8ee7243438b88268ecf135c344437f87220dfc3b38407085a107c17582ed0e2e2374484839d0a160d446bf87808ecf0dfc069836f0be51d5e20f87c884ef0bac17782768e4b223c78a89088e2f11cc26f8ea319111aee35d878286ff0dfc1c8839d0b5b0384407437f8516117c17582ef0a260dfc13782a9058e209c23386a90d1e) (ReplayFast.packedGroup 6 0xbd4222838d08de231a05bc19f02d6000413980b71ff6029c20a8445847e233c5c588b0882b09cc7fd80a708460eb40cf816b0002031411f81550ab60e3446186cb11790e3601e8b8b04ee229205bc19f02d6000411f803d0b3e0bd423780b7118d0bd60cf816b053219cc01e845b05e20bbc6ae8723080e10343f58005120e2e8c476419f84e6031417582ed0d4a067c1e0846b1fd20bd475f8e8f064614dc2bd84d31ba60e3c22981fd06a30ec47d2416b800209cc11f88d71c4e22dc3138bc5047e235c145859f1daa21ea0b2c6fd0f461fac2448f2508f50016000823f007a001423788c71f8602de75b8872800b0a64339803d08b60bc4177872302ca1fac04085830cfa175c2a18d9a80031d6c37f803d082a38a404087610ec61d7c3a8863904e6116c17582ed1e66138400080050c4a0eb4211888d02d62f1444e8f770c020dcc38f855b0bfe23fc4758841073e105c2878350800b2434235872480031d6c37f803d08b613843b087631e66105439c87ed0c7209cc24c84970002124424684950b06179c77c8005120e09dc3b48492800b124431c8497007a1d843b18f33091a1d6c37f845b09c21fb42c185e70f96186430b838d05de0bc43ac86730e4602dc00280030c4a108c0398d0108ee33e220ac7610ec61d6c3f686ff04e608fc01e8f33118e3fec74783ad084617e435688d70a9a126c23488c288170b0431a879e84e708fc1394409807a0bac176850b07421d3c1a843e785d60bb418d8373060e374a11fc23f016e00f406f87d708321f4211fc03d08b60bc41778451047e19cc6ae846f016e037c40a8f93103e032440984df0a250a7e0aa88fe847f15ac05bc03d08b611c414f80b70eee11e433982690f461e940bf87110dfe024c11f88d70132138475c890d113a22dc10fc635207102de14f803d016e19cc10f87ef053e243401e84711ff61e4c049816b08fe1c443d180c90f6a23fa10fc40d007902de14f803d08e2116c17882ef088a1c6438987f5043e02dc2eb858307ce0f6c5d3840b116e189c2fe85ed05e50f9e17782f1007a116c23884450db231c414f82ef05e200f422d84710e321fd410f80b70bae160c48683ad09621e9420388d70f26249c20a88eb1cd623fc3da8716843f00f4238845b09621e9417782f1088a1c1c14f808102ca38a479984190f26249a05bc03d08b611c417782f1088a1c4c14f80b705160a4414c88d7113a347475c88b6816f101c1ea82ef05e200f422d84710e321fd414f80b70a863d9c10f88ff06061c7c47583ad0812243210fc2ef05e200f422d84710e321fd42a18f6709621e9422287070db20a7c45587b510c6248c10f8f93116e389c46b40b7807a116c23882ef05e211143838407182212c43d287190fea0a7c74580b71ece23fc45587b5074b218c0df8922816f00f422d847105de0bc42228707019e12c43d2847b06f20e9446180b70566229468e83b7111502de01e845b08e20bbc17884450e0e033405b8540874b0bbc178803d08b611c42bc429f81a611ac1d2827386fe039211fc0d306fe3f620f4ce9d047d075e2c588ec82d73b14491400f801e15942ac86290c3e00ba0b2c2f105de165201ec37f0aba24740b289170d7a232c352846b1e2a224c0eb890302d6206401e87fc82d70dfc2ae891d02ca245c35e88cb104a0a9442c82f51fd223c439988ac82cb05941bf855d123a11ac2eb816b119617241bf81e91032157448e846b02ca175c0b588cb03ae240c20981fd01260b1c14582f105da0fac1f3860d0c7610d434f8bc50d4e16043e2891310ee3b54156875f20aa1b544498ef30b5507a61bf81d71206157448e846b02ca175c0b58519119505ae14f86ab0d1905961bf855d123a11ac22888cb02ca09cc48981e91126128c1bf855d123a0a8c15782ad0556206443b88ad12621f1438e816b03a208b47e7809e89470dfc2ae891d08d60594139891303d2224c22888cb0516075c48184a3115a146420982cf10321d7474d86d30c9207f42868093107602fc12280810975128e1bf81d71206389c3ae86d320f509e61458ede84e71a9c8168c4e83d30dfc2ae891d08a2232c14581d7120607a42cf88771daa1d74369837f08264054324845f0a1623c43ed88e083d30dfc2ae891d08a2232c14581d7120607a4601881883d30dfc2ae891d08a2059413c81e905821a8c306846b04e6128c478856f0a070c2c5f344a386fe075c48182f105da117c0fe8413012613847e483ea84f30dfc2ae891d08a2232c0eb890304f222b430882ab0396346c40c80c5007e1e044784279858218bc351427386fe232c0ee855d123a07a4160823705ee0bcc13985610abe09e442c88f110320dde22f806b055e14ca139c69104e62fba13cc37f0aba2474342853b205d07a61bf81dd0c72075c48182ed115a18440e58d1b10322f1431b850304aa36aa0b2c37f0aba247422888cb0c06181c44985f106e6075c48181e910ee1f14716860d0d02166417b88ad0556072c68d881902ca3f0c2c441e986fe157448e84511196181c44986030be20dcc14581d712063b543ac875d0e861b4c0f486a30c1a104c32241e986fe075c48182c70582206480288ac83af0dfc2ae891d10060ddc35286a70d56245c48988cb0516075c74c86a31dc221dc137827904f622b476a875b0ebe1bfc36a846b1d02))))) (q (q (q (ReplayFast.packedGroup 6 0x123c119440580aa141c7708501181e10122efc63511110f2e2358e808143037405087b906da0f2a2e2c31b0b89175618d83631ac63da478d45c988421652032c16700c917161cb879d080b1a4c202459986361e1a2cac39707261a4c7a1458b8076321409f8d7a87b30f646be45899b8632340a18d828a573d9c4d74505893a34f2099c4cf0a5501562238d030266141402a445988b2115c552457983963f7a1a1c34f068632422b9c59b20a515ae75f84db0c5a0dca2b2c3970f0e33842cd82df061a1b44222455d82160dca2acc1431ab1125e30484968a9b0eb41ff80511e21089e40482268a831a94747435d86120d72290c31b1f7e2f4c0ef451d854a11ac77085970b36146e07e86911aa6111228cc2a508d60eb431686310d2611144008518880711ac1d6840307fe3b4419086030be203f41b988008a3303f434843ef871e0fba289cbc50b76136a26fc0811f1e07f225dcf89017d07c613e81f08963074412044a38ae6158c017449b9de20cb47f68dcc879702940ef83cb00c9126628d851f005d125e1858ff6892b05a40c742178236085a249c3b715d5124607e8c10891b14e41ca447783fe3a82222c5710ac200ba21ac5d705be31243224359855a0d62218c03f0cd510560c0818705051026328852106e62f1218fc54f0aa22932074c31f003d000600080e887cf000436243e180023d8a1e6c0010f610eae00086c8874b0abc1568952871b106c2858646870b10c427c437f85820df63598c4e86b713241e64359855629e218acbf11f86293217aca590f762dda178ce531f2d0bbe181843318210bb65ed8cae85d70edc574419f8d5a067a14fc72902950a760e885ce84ef40e463b888884e71da47198fac84d30a941924263a02e3ae211fc435087a181c7e683d50a86083a0f4c6a50bee07a20ccc2a30a861a040cc423d8eb62e2a0fac25b0479075e1568eb0833f3c0c2c8861d07c207d418a851d0b890116022806f0dfe1fb403cc001053211847bd80cf174601e40158e648333083407b8fd082d722543da40b78a1a16aa01ec42d0d710016146877e80071d0c39a82ab02360662000c003007a106400280010006101c13982c7018a0eb405b863102d6249c2358e8106d60db407e83470f720c3c1e7416b816e000413980c5000a055447d823f11a600f413b87ff123d02de0028003080e09cc1638001018a08fc1bf879f178a11ac31e8e80800b000401e87e70007000411f803d0006234c00282eb12110016000823f0006234c01e8005123e05ac47d839f08fa1ebc05b86d91c4e22ca0b5ce4304e50016000823f0006234c1458273018a00f422d8feb1e5a249c45982ab059e14cc0aa875b0ec223ec3f687631e4a11f2001c273058e000411f803d06fe000c3cf860d02d6235c0028f2b0bbe220a002c03d000a11bc11f816b118e000c000827306fe0bb4361877303f905ae01e800508de0dfc0018001047e09cc163879f0c1a116c0b58e11033e223c7958907081209dc46e87db11d9067e01e845b06fe000c000823f04e60b1c3cf860d02d6384431a819f08fa1ebc36c8e2705ea21fc13b8f2b1161067e1bf8003000208fc13982c70f3e1ffc01e819f073605ac13b837f0006000411f8273058e1e7c31686c311c60f9c75f419f86fe000c000823f04e60b1c3cf8635007a116c306816b1c220a2c06282f50f420aac79589e7202616a406488f482d70a2c01e800508de0dfc0018001047e09cc163879f018a243431a88b71dea1d6c3b086ff0ec611f414f803d073e22ac1d24005800608fc01e845b05e20bbc6ae867304d2098c75788d68007000c139803d1fd605ac0cf88f5000a11bc34b419f84e63fac0b5803d000600142378907051602dc458819f1dea238c3b0839b075505ae001803d053a05ac0eb88ed05d711bc00241d780060a74204803d06ce00142378ebd11b905ae14e803d08b60bac177836f073e11f43d286ff0e9a0df42a1800302d600f422d846b0d220a940eb846f0ca90a76001803d053a0d641cf904086b300f422d80b705ea0d561559054853b102413980c5007a0a741cf87a1054609cc0cf838511b50bd613980c502aa229214ec03d0986000e139823f007a000c23782f4800709cc11f803d08b60bc41778d5d071a000c7f588ce800700f422d82f105de357413184790f4a1bfc06787a30f1a08fc1768409117a000c3158c4106aa309a001c23f081222f41758003091a0bb414e8c1b180e0d6c60e8bab183218ec2868b9d184a1a4c610429d847e102445e85a100020bac14e8c0b025e30ac61a85a70c7630ec3498c3e853b08fc01e82eb05e20bb41aa8359181a18ec14e8c1507e6231a1c6c16b047e0bac1768c3d18a2308c60986a706aa233c20488bc82d700f422d816b0caa09cc7f5803d08b60bc40b584790f461e3411f82ed119e180c2f8840906e622f45e2819f0c1a0a74463416b84e608fc01e846f02d60bd64638feb119e102445e819f84e60314235865a82d700f4237845b033e05ac45486030be2181c11b82f7111e1a042cc9055055a21ca0cfc28b0bae09cc77a875d0da619143068bc50b36165c07e416b816e09cc062803d02d63fac0aa904111620e7c452416b8c0e21fa05bc07504e50016145803d08b617ca000c2731df2067c0b5800104e608fc01e80b7178a194c3128627000a) (q (ReplayFast.packedGroup 6 0x2562039c0731a0d0fde15682af12ad0d76031816e80e70754002839f073609f423a80730d8601d40ef8b0b047a2dba0efc56b09b60b1c18d839303fa0db41fb81df06ba148c2ea407388ae00141cf839b04fa122c54b82ad1cda41545238ad70cc233841d68fcd0c0e01cc2cd8bf70889122e18d8457000a0e7c13e80750b32311c248848b0c5641541528af500921592248c2ab1e19122e20c831b188e0a2c0fe80930b3633841c982cf0eba3a6c05f80810842124211ec76b047911ee22b828d11322ef222cc4191d5d10d622d889e88171dac3ad427d800a09f421a847b08b225fc59583a116763b1459584170de211d47c8840b15f511ee002843508b22cac1d081d516751166002843504fa0e6c59a839b073e2cc43dd81bf146510d623a80e5086a10a42db8e8e886b0c6c13e86f108ea10d459f8b3d08320eb4200842101260ffc306840b15f63e444bf8e4d201607542eb80810d860f54183856a886b11d4072827d000a10d4221c42106360e4c1b68c471f7e077c2dc835c886b0e7c18d84750d862d445a786ed0f761dac20c8a3b0f4a3b8c1d68421130a0ffc6f08ebf0d320c24050440381123cfa178cee305321c843d2427d84fa341a14ec17f0126171213ecfeb000a0b1c13e84db053a2cec1cd8b31063603742b5859907260fdc296836d06ba1ee214ec48f1d7e136c163854107420e7c59e8b2b083203742cb859907ee36fc2b3886484fb0a7459d839b04fa2cc214ec3a1073e2cac13ec4210b6d089e2a7901a8343091c150829c820b3ab475b40f58c6a1472002c0051a0d01ce3498f7f068d00e6270895e800b01cc01c800500ea075408280f503420aac53b87bb141106860d08a0d04e62a820d0c7bb0226284a07ac105051a0754163845900ea02840d080f5044e0aac53b8a7d17461fd410986d709c229a2113c1a108b2089c82a821314d9089e82a8113042629ca0d0c28d03420aac53b8a7f14fa0bc45d141a1851a194c55a814f15450416163845900ea2a04552828b055607843299055142e2ae453a80f504260282002c10500ea01cc01c845b0516075411381a11d1e03d42c0800504fa1d843b1847d080e105c2db8a470f762d6213ec61f171628ba002c2ad1d6e371400287610ec611f420384170b6e29020d0c2ad0ca63b543ad87ed034218ac5c0422785160ab432982271d1e0b3c3ad87610dfe1d8c23e8407082e16dc5ae88ab1495089e5c28e6d14cd07561638226834312fc5d185fc829f153c4f341058072116c03982ad00ea0b1c3be80a104fa0a3432981051d8a189407a85810b2e166c1d684230426086478281a1029e3adc0028bbb0ebe11f436a84170b5e06ec28489e304a61dd20a7d05515ae2b0420b814e820b07f416384750f3e0fdc08286c30ad63afc3148581082e07545b6800516b509f616380a104fa189407a83ad0846084c78282ad0516415456d84171d850fbe1068543173d09f60fe82c708ea1e7c1fb81050d8615ac3148417083207545b8421388463ddc789830f06e5068618c81a080e700e43788073150a2a3c16387bb141602841098a8b044f16447d78ea484270a642a7851506ae1fd421e86d70ec61e6c270847d1f2e0bec53584071e262a32039c075044e00e4378877d1d8a03d42c0821300e615f41d684230ab609f41f787bb14750fbe30b854f1fc228ca13ecb51023a28fa039c0f500ea1df416380d300e60282109c625167e2bec14c867305620eb4211855b04262caa039c59b0b2e16043128ec50c720eb421182190ab601cc339827d16022cc414c82b10427105c23e8e0119ee36243d7819304261d5213ec27d0a9e11ec23e843d082e14543cd87f505f61b5c78984e1158901ce59a841719ee36246ff8cd70fc6017c023848b00e61bcc3e9427d8a9e3c62113c039018a11d416381fd0f3e0fec1fb81050d8618a420b841916662cf45a98b4f0b32153c7838e0a83ab0c3c6b141058952164429086608073041403a8541007207542618a7f142a1ccc55141d580ea031423583cb064614645e2863d07de101c2b2847d0fc618ec53441058072150406281fd075a0f2c1b681df08d60ab422d828b20aa041432980811daa1d843b1847d080e105c1e883d30612181c56c4105855a2f7a01cc54100722a145468f970f4a1bfc08288ab141504162a08a8d2082196c53540399fd615041138039020a2cf48208ac6820b115c059847d08322d3c08e8a3c81671e9437f88ab09c2286201cc2271fd6150406281fd012602cc23e87a700723a6c3698b3d086a02fc04083ad08d63f347da83d709a615ea059c407082e106459985b71d8100e611385410f461e943d387430dfe3a6c3698975083207f40498075144e02fc04084350562029416382a31fd603140e380b3039209f40ea821b0d9e18342f28bc5020a0dcc1878038844f0b1c2a080c503fa01d45e3865b04aa06ec113847d0f4a1bfc1db8abb0886271a113c2a5080e100c23583cb0c621464113465b858e02840478655858e028408480750a8206ec12c8ce11d22082c402868109b5194e20c8ec28c7741243d7462b83c2298a302c2a30c0a1a2a314c4db03fa0fdc701400f8846003c73b461f85123b5230cc28d0f1d185e14b877e8b6f0c6c2ca4521863614842db835c8bfb130c52845f99f8214a2107c20f07ad17ce14c83568bdb) (ReplayFast.packedGroup 6 0x69431981311d11196e16082450bda276231dc39f0a2a0a642a787f506ae1b5c3b1843d1ef63e5c23e879b01022d1420382fb1e1d18b61608f2a8c532aa428a8aac833f06c4002819f0c52115c237840d08f21e943f686ff033e037c3168fe91cfa1ab41cd462d833e103422b846f08f21e943f687a701be1b4c37f81bf073618ec3168ace8cab354c179463b88ae11bc2068e5508f118b631685d70c0617c4322860d05e518b6152846b0d2218ae2b8856105f2354c17b439b88ae13841cd462988ae037c56485f30e0e1fdc2ff8fe91cfa2d1c35686179ffe2d0a2ffc26d0fc60e7c0df8b42833f115c0cf81bd007311bc20684790f4e3a6c3d286ff00721164290808914d50a762708968833f17fc0cf847113023e4c7f289a1053a268a0cfc45708f21ed430b81bd033e2d0a30bc26d1f26347a2ffc4570f4a1bfc0de85f28bfb138457645f389c22b222f6c7a70da61ea436a850d1c9238f418b45e388f21ebc36c8ed4847f11f4203823e8bab115c2e4c46f081a40c22e2ca13044e285a2bcce27145515ae0b081988acf283c3dd8aac8acb389c53c455b850e03e47e8826b03cd148e217905c8a4310347fa416588ae148404b8eb90e121c441cf8165171d148658f85f3163514765c787bb14ad139628a89a48917175c83d42f585ea2e4222cc2b51f75112e3ac8fac888f1bc47c88afa85cb0a2c22d8471055e0b94757442989c22b1a201c45b1f2110061db8abc87ff13844b143e589c22b8a1e7c9630e76266a1e5c55316a1040e2698e60800b040c6f2800487372b3428a8ad086bb0aac299426785120784133807285e3178c10c42e7928e15544d742bd857a3b92081c1031a0d0b96145844b17790a761cf8f9684c313844558a24843f26bc0b5894a82cb0a6422b8164842b025c1598402842710643dd817d128e0e7c3df851482fb3f5c14c87bb0832115c2388ee31f220d5c3d28a230ee228ba092c7bb05320d5c5314103836a0012050c11b1b020b946ce4073915601ac0be406f88d60f2c7da835c801f138450e400588b6028400280df001e254423884291542208455184191f2211e453b87a51c721fb455284bf037a2832007c45b000a037c050806f001e11444ce400f80de028400280df1042266c0078fd712c61084092400f8142001406f88211336106421489991316003c2858f970f4a1e9c3f68e9b0da63a1425f8963128201cc05f80c10c92020402d85d7125e0934081407381be20844cd82bb0126087c4b986470c1a085434f8f27088e0b9c6bd406f800a208400280a10852084c15a847100de1064039845108022e1404980d70e161fb425f81bd14a1049618d83ad00f30ffc3168c470b320dcc1838609079d01be00280a10852084c2388f9107ca01bc00280a100f2114458b4079800a028403c80930c6a38e409240799cba123c58a406f88e211e43d283e504c201c403787ed097e1bfc050829d05e2228403c42f18fda3a1425f86ff0126028400286352072221c03c429d897e028447b8078842711c44108b81083211e47c883e50f4a2c4c04987ed1c7218d45c190391d0a2b82092cb1720721cec572412389c229b2050c213073e0284002812308522adc06f895710420bc455a4123800a20842148213073e0e6c0508457000a037c0918b9916de26bc20c82b5053a3e442478b288247037c1cf839b091611644d6898f0ed61bdc3a287df075a10842008f050126183431a8977032a02fc06086450c8e0494091811b010e17746ac448b856a1394238848a89cb0e7c1cd82f116d9122e200876b01263db223dcab90ef2285222cc41913590ff61db8a7282ff115c1fe80d30a2a05fa214c1c500090ff67c88a808427001410982e31b6d0fee2808c0e84fb1f8c4b6423d8a9e154c4a5421385d200120efc8ab128d05fe4ab8f9114f90286228800480e7105c35a400f93320e844c54005800a11d40ea80e4800b341c039827d001e001403a817f00ea116c23a8fb119c207f42cd809303be08f482a80a10742105c5c18b1315c22e2c7bb875d201600bc74d8081018217fc02d89ee81430b1c5ae8ad316b2371410980a1148108f623a81df03fa0b1c062828b047a1b0c3cf84190c1a0fec1fe906b20261dcc3c38f070666139470a41df86361e7421486c303bd101620285ec84f30acc13c444b88b62262007c36f001d110e14885788863031421841f1854207c2214c4290ab508063528dfc80e701cc23a854101c901ce23a80e51fd60014007807304fa08f410080a90832110c4cc847108b60a2c22c44438742262c22d8b22840301cc06283cb06da11ac7da83ad04fa003c03a817f058e19843dc859b01fa110c22d905515c20a8c047804907ae2fdc1878200888711ac0628fb5000a19842cd80fd07960db416387b9075a09f4007807502fe0e8422d905517be2b4c0408fcd07ae1954187857a847b2d6c1d08b8082ff0ab41558a7680e701cc68340a9855a0abc4a8407388860c6c2e481de801f001413e80730916003c762839f07360fdc4c780a916de115c7fd809308f605fa054c4711d0602a4585400f891601cc002827d0896003c1cd8075037e08f473687bb153508f61cd8a4b047a28a2225c48b00e6115c002839f073609f423a8a97055a112a254c3790fb9112e2a0844b06f214ca245c07308524212222c2ad055e))) (q (q (ReplayFast.packedGroup 6 0x347c554812505160ab4167905503fa1d7457480931d363f3430380bf010206ec0c1818912622462080c2a502010416155825f1de904060e88c430cd500e614582cf0ca61d6c37f84928033000422b8005037e00642e48038809f0e7c261403982e2115c5c780b303620e7c1458aad03fa0ab404990550ca60b445ef8aed17221d643af87610102021c3a187290ec611f430080bb041e27a43be8b1f13f200e408d81471b1a07340804019800206fc22b828d003211bc206835708f21e8c3d287af0e221fb436c8c890e5a2e2c2eb804f02d604141098bf1041e29f2109c1b112ad05ae1508b8b051a0d5c16484750d86399c75b895714fa1a2c0e88698809f115c237840d08f21e943d786d90f461c4464486ff051a0d5c14e8bf11d6e0ff200cc005000206fc0d8816b0032013c10986290fee1b642b28601041d084e0d8816b08ae3adc3ad87610dfe1fb43b1872d044e175c107876b1c521df458d847d017606ec4fa811b18f1013e0028001037e0b5422b875b0ec21fb43b182271a3e1dac23e4019837e06c40b582a108ea0e9400c82c103a2084c11d87d5048e189c0278c390d4636d41b985ef1c11084e0e882a105921b0c11b810b1d0e1a643ad416b82d61d6c75b8629209a29ba107c0c50eca091c3458bf883bf0a8449841d38f5e1b643d286ff0516138477a8ac2833f0ab480e417d8592341a082c10508f105ae22b86ff0fda0bac11385fc824b0b944d040b385ca2692000c001000a02cc092817d033e115c237840d08f21e9437f88ab02d60a8c22b846f081a11e43d38e9b0f4a1d3437f87a30f1a2094303846b1d823f344ba86a70a8628ec1cf81d3144e026c5fd861101020fa422083a7041d074e76086a714763f3430382a3058e0744498853b0af6135410382450bda26d20b5c45708de103423c87a50dfe22ac23781d301e605aa0cfc2c708ae28dc455806b0e061bfc3a987a51e56085a0bfc6a71d8105f60928d0682d728fc1ab8a3a824b037c059800102d63e1c7c9857d08ae103423784790f4a1bfc09286b1036a05f40ef823d073e382a0bece7d02fd049622b840d08de11e43d1878d024a02640cf845708b2103423784790f4a1fb437f847b02fa0982092c21f04260492130c8ab142d05ae05980011f0e00147c980191fca05ac4d28213134505ae28e847102d6296c0be8a58840322ac4a1419f8f8a167c1cb860d06260fb2059c00108ae00140cf80df0166080422b85f3146e1c0c37f806b0ea61e947f5821796860e7c3da85530701067e23a819f01c9080622b8201016711bc20680b308f1080651b87bb168d067e000845108ae00147c9819f081a11bc23c87a50fda1bfc13084e11dee3d9a0cfc45108ae139428e84710f6a1e9437f87ed0a2a09820b2c68b0d2d00e615882168003067c00081bd0542115c0028d07058e059401c820104fa11bc20684790f4a1e9c3f68e9b04da026c0fe801b001a06c40dd877d05f602fc040839b175e13140c08cde898b0b1c0628bdb0bca01441b98396887b35ec0a18db087370b1c06281ed0736136c0118bcc873719a4333873c84030a8435285fb098a17dc2b0820085f7278428a89dc84db2c0428a8b048073059468382c70542115c002847504da06c40dd877d04b210f423784790f461e9c17d87431d361b4c04d85210d8600e44e089df056241ec1cd80be807306ec05f80810b1e00e43ba458f83123f32290c2c7018a0a8426d8ebf095a2f5427e802f05da172c0c08bf8887b2d0c5a289d9073e17b47cb439b85fa02042eb858e85f72c04581868513a109f65a1863b168d05960798d0680733da42fc401982ca26844d2839f0a9e145400c87f5087a1b5c3b1879b1ef63e5c23e82fb0102268c2038f0e8003067c002827d0362115c290846f081a11e43d286ff0fda00041cd80390adb1a9481140398002115c237840d08f21e9437f8039058e0edc5668acf073e17b40dd89c68003115c237840d08f21e9437f85ff0f4e1b4c01c8ef9076e000456786a7091615b22ffc3b71575000622b846f081a11e43d386d31d361e943f686ff0f461d0c1db8abb159e29ac568809b17f641ec3088f67091217640608025010617740ca85490001148622b8ac915fa17cc2ff86fd0e0e1c443fb907d13020b1c0f48ef90c2e2d1a13ec1b1033e115c002862b081a11bc23c87a71d361e9437f8f9304fa1aac06f80ad0a420a741cf865b013634c232dc4e112b909f6002862b1f2605fc06f8457081a11bc23c87a50fda1bfc14e839f0a2a09f20bfc457081a11bc23c87a50fda11640bf400180d20002290c40d08b23e44290808914d118ae2288f9302ca037c272c9a112ca4134272416588e205920cfc475033e074431581af067e0392315c1bd033e0014315865a8c5b24c434581670c591a161cf85ec8cd7074416082450cd518b60e886070d0e0832315c62d0c0e18ac7e6462d8c5a115c206846f08f21e943f682a108ea1a14498868b02ce08160e88687040a08347b885f50c120dca34cc7ed0dfe3b9a342c4570d0a1454545845913091a5e150893102ce0b040e880c518861a1c10685f50c12267c115858d17891a1e04786868d170a84498816702121a1e04f81fc8d0b2a3c22c89888cb7074415082c10c5a2d0c1cf863b168e3a0c1368b4508fa341c0628c430cb617b44ec866b92f2) (ReplayFast.packedGroup 6 0xa2c77a875b104a3f343038ec10dfe2ddc3538e290ca62dd404083a116aa33840fe80a10af62ec426a830704160d843c28fa4814306240dd8918809b341c012c0191f0e00e200cc0a108b60134012800f000200643d187af0e221b6405c8105035a389c59f41ad813600643d786d90f4a1fb437f87a30e8618e401c81dd00022e2c45f84891ef63d9c2c18087097a3be459d826d0aa215140d881bb150a275c1098390820b0004007804d014203ce22d80190f5e1b6416a8afa817310340d6820f042e11fc5c589728143116c02680250072003c000800516f22c3c59b828d035e0aac5d68ef5058e171c2eb875b0dfe033404080a1080e105c1ea8c1116aa0c1c67080dd07260e540ff8fa503b20dca050cb0f051a3bd43b0876308fa3be45ba87e1063e0e8418a81bb16aa1df454e89eb085e046c1cd8d7c809b009401c800f0002001415d824f0d62037c0de80ad038a07040da8f3b009a083c692404d8afa2de458789eb16ea2a7418f80a0804b00e40078001000a074c07981b70136116c00c87af0db21e9c3698e9b0f4a1fb43d1878d0e86103423780bf0182009405c907b020a184459f88bf07da0c5c0ca8f670bb2177402640b981722cf20dbc001001e116c0e98005007203cc2378afb036e2c52079c47516f22c3c5bb8b3705322e2c0d782ab0eba0b1c2e386530da603cc3cf8b750c1a16a418b41d381be116c0028001001e074c00c87a70da63a6c3d287ed0dfe1e8c3c68743081a11bc10781d71f2220444ce899b05323dec33d8f670c22021c2ec85dd032a0fb418b80c1009b13cc026833b028601746ac86df0a8a0f820ebc45b12e611640da8a7683a72c3c5bb84191f22087a01cc00f0002001401c80df03ae103423781f703a5075e587845b15ba0d5459b41d3957a2b1c05cc2ab086900e601c800f000a000423a902503a611bc20683cf03ae022405c873b1629075e2018abc83a7265456e8b7708e21cea01cc45b0072003c00081d700321e943d786ff0db2037c21481d3171610020ebc0050002003c01c8b79161e2b741db86ff0eb62e2c0eb420f813602644b941ad888e25fa01cc00f0002001422d8039081a00643d286ff07fe3e44200403996f22c3c4ca803915b906962eb86030be219141708c4882470b043518ba1048104062f8860305ed003e0008005001e048c1078215081a3ccc3d786d905aa1e9437f845b035a0694151893103a2040451a8295019a02047e686070a76397c2bd4101834a06b459d8fe9167a1e9c3698e9b03a20a8c06282c10d1604044eb850d0c92175c26f820c835b1a9c2248ebf09b61634317822b035a181210ac1a5054624c40af81d1166e0b543ad86ff0e5e3f343038ec11c5202040cc820d0d1629320d2c2a312621aac81e824309b614fc319822b034a181426a8bf8841f003c0918001000a11447f4845b041e11bc00c87a50dfe08ec214420f88b62cdc56e8b7720aa0edc0448419055a1c0454e8e9b0975048e0078475024608167c380e482470004002845b024606bc00c87a30f4a1c4437f84e1040906be59b82e51329048e22d800f0002001435581af00321e9437f83ff08b2399c09141af932a11c410a8adc801f116c0028001001e06bc00c87af0db2089c11f8261041e1e943f6825f177609b659d84bf1469098611f80f3044d097e0e8868b05421a6211fc45b000a000400781af00321e9437f84e10f5e1b6416a8ac6847706dc1f24227801e341a10bc99d19122cfa102cac719120ffa0d7c45b08ea2cdc1728995035e2b740798b75018a2cdc5bc87e1149a1a2c3b28167054208120dbc419206106be59b82e5132a2de423a90551fae0ab45bb8a9d0b2618fa007c0df08b600140008217001e0744121829b00321e9400085cf133a11640da8aa4801f116c0028001042e00643d287ed0dfe0ffc22c8123036e089c2708ae5097e06bc007422788b61384570421788b62de410b821f81be265210bc471042a2b7414d824303a2173c3d28ee308f22ddc20386b10c4e19ba10ac73b1fca2dda109c6130c2a12d20c2cfcd0c0e14ec10381851cf1083e16a8b3e84030ba469241e9a06619220ebc0df166d05f674d8e1c82d738dc1eb414f9cce2a3a092ce930faa0fec11d40b381123f8a027c09b013225ba01cc471042900662378f84800300e400c800108ae0014145804f0d4a0f047338e7d016611bc79987a50f5e1bfc36c88ab1dea28bc504839f03ad02ce1ac905503c23b0450f404f800200e400c800503d202cc7f586e114b2013c52b40b385ca08044d189430dfe106473687a508fa254c1cf8c4d024900e6059801900020a2c1648457000a11d401c846f081a3ccc3d287af0dfe1fb436c88ab09c23bd40be82c71df2053c0b5863f145e0d5c518414f88ae178a01cc28b0592115c23a80391df214740a785670c7e083c3ad8ef50af21eec58f420f8dfe1fb4455822714b5053e1568e6d029e296a059c0190002001405981e997763cca0b5c4570b8a3cac50340b3859211d414582f50166159c73381b90d8502ce1568e6d059e194c2058a5a80730b9405987bb1285006600080050032175401c414783620fda01cc2c908ea00e40f482c701c900e60d88457028e0e7c01c84c3155500e61cf8457055a00e41458bdf03ae0b44040875b0ec21d343b1823e828f0b240d881bf054a)) (q (ReplayFast.packedGroup 6 0x9643be846b0c0e3f340598189014202043ba89db13da00e416a415f81ea008404782a50c59048e0dd802081eb00840de80e4811f00840de808e8013002404840bd957e1e04588408f804206c407a808f017a2a2459c8aff08be2d2c56580890522072c15880cd0dfa1c043a1874108d60bf42218b410bae0eb407281fd01263b442038004817b023c05e812300420a944128a71157e11ac12a80e50efa0b1c01081bb15e22bbc4e680b302363e0a05ec0f5004206fc0478a7b1abe057c12a846b14f603741438ed50eba3a6c3ac80c500420b1c0fe877d0646024c05e83ad08a614645e2863d080e387205ec093001a15fc0448021017a2f2c6738d090376064c05981a91a16050c0bc415f8f02265a047c08f024706fc01040dd81ba2a7a07ac56d0041023e741808e81bb1e04538408f82462d2c5448acb16720b0407a898300ea03745a0809308be023a07acacb1696008415a8089206a03d45a0412382462df45788ab1055a1e02091c123004203d4145802102be2bbc5388ed50eba1b4c0bd850d037627320afc28b02be117c54f8b73132e3b54160841301ba1d74049817c82bf415415482ad12aa2a9c06e841301260012080c1010b2e166c34982408247008407a82af01a60a2c60181e70f022dca05cc15f0245008601081c501ca3fac0104073811202fc05c8004804301cc0108b490d563b0403980211bda2d220bcc9cd0396274a0aac24303a219fc2948f7d09ee2222076c2951ce901ce01080ed00e6037c51c407381da037c0c28fc30042055459c8179043e08fc3e2807317aa12b41364073836601ca0aac0ed01be05520bcc6751cc6399a0aac021159603b4062819913b603e40e3811f05862ce423582eb02aa05e20ccc1b3030902e605c86f4830b0084544818505ca03b20c2c021023a2ce20b5c2e901a1040e394814c81db08146f680e481970264047c413000901be1558289019500860378185149e3f0c0378103030a293c0768021011d03b60378103030a293c076802114a9040e0378185149e28440818a2105463f34303887d05261952081c2ad08da40743ac8711020605cc4a2410389c6032452a406f9fb201bc0d280c5030a07f40498fc305162c4415581eb05960a8c3ac875b0eba1d0c3978e9b08d63f347608607104a2df40818b73075a114c29c857b1e52134c203816a82070aac17e826b033102963038fb2811f11b4047406f80de11b40d28fd90042023e163817880df3f6416381a514f60314145818516222a7c0b081eb0c3e0a8c3ac875b0eba1d0c3978e9b03fa3f34760882516fa06645b980a50c0e3f3423582a300de3ed436785e50af6023c081419997f60bf404081c903310bae03a871d06ce0e540518eff0f563ee47378305074506967ec8185034a0b962368172834b0a2c1728a9f00ea2dcc0628fe903fa2df4049841305aa1d6c3ae846b0e5e3a6c3698e1d017e069456f808117da0a8c0e88f5d1d82057c0cc42e59fd22df476a875b0eba01d43978e9b16e6104c0fe80931c3a02fc56f808103a23f342b58ec083d72b7c58880cb811240740e580cb0eb5079e4b38c0315cd05e6062836701ba114c1a8879c82e710c473740cb8e7e1bfc06680cb03ce07ac21c817702e605e2010c46d06ce3c8c67083890e360dcc1a383b30042114a024c87d08da3c8c670859b00920dcc07e8ff9007d0af61498688853b1d9c5f3416d858a1a947f8829d057a0b840b6802e857b1a9474e429d894e167423b42938abe15bc115427d8d1a1a3c2688236830b0614370845f0d4a3f647f4854109b628b452a860d0556026c259829284771d6421f8678830b061411d8b21055609f211dc6e1210e251422f836f0516297c0c28a2d1c4e1d6c37f80cd01020aac82a8a211f9a150c303875f0daa1d643a181e5148a0a8c11d8ce114aa15ec17e84d51e6d08ee670831b1f6216642cd823b061a1324269836085273b045104185a10e0b241b786e1128a117c0628a5f0582037403a809314aa104c0028a21054607447ae8ec1030a09147988bc50f8a0a4a13ec1e114b905a60b48e3484db15ec7e64261858240220bdc2c108d605ec351859b0b2e090212fc2c11d123aec1fd86a284830a94235851a82030b0415286a305f211ac3488f4d020108fe51c88ab023a154c3818a890daa3acc2cf8c4716960794597423b8b2e0b7c1b983470da1059e0b386ce820b143408240ed81da2512113c20b0d023a4210fc06b147103b613c8a2c81673da4059852881d703ac07681a882f70a9430682f91a8101ce45587030e620a542a986e113b600440bd80731596057c15182bc842f085c3708a88842f04747368b48842b0a8c1924213853239020fbc22b0161075e15681cb1e6a187a0e9c22b0d4506de0e8820c835f117c39c41ad8d1a1a3c268857b0a6e1232082c5ab06f23922079c4251ac502ce152857109961a42026cdd71bf20d1465240398e560e2a012c625079100667908390801f0264002c0b309c1000601c8019054620940078005004a006433a803903ba000402640b9886e1b6a026c09b081a11bc79987a30f4e1ebc3a1878d1d361b4c36c8e27167a184483d8bfb07da0c5c1f481950182021c0218143096e0cec1d4805d0bd21f3c371400f800a0094007800101e50016026802500720064151800f000200145878b370556) (ReplayFast.packedGroup 6 0x45a38b4d08c60e145a980cd08be2cfc0ad82b51f862a3a0add035168d03360008b4d08c60e145a9841308e6026472c825d1fc6033209bc001169a224400086b3169903d60d881bb026e1cf44f040eb899207ba045c0e113110216056811b1a42025c04d898080e30e743bf406188c20a343398c710a66413c2e387590eb6176c2f085450a9e1cd407586ff1ef6021404581e30352018403686e907ce058c1e680710b0a03d20abc15b0a5d01367da82f0801b00340ab818b009a0d046ed418b869a2e5a0c2c50b1da505ee5a88a3f0aa62cfa0bcc2c10f3d05ce2a8854f1469048e48a8988809301240918f22824f0abc093416f8552313a0b5c09b0009057e75f82610d8505764ab895b2032254204fc4691cae1c6c2b181ff1e46166c1b9809f04fe17aa080c2a508d6040413e4155853605520abc40703cd0456234811482a304f42ab401d803a1a6a09dc5431add04c62aa83ca824f0ab44ad412384ea00fc1b9830b0ade036a08bc06b19b5045606383b10ddd02765a3809d1609044671187c4821f38ac814410d8786036a07fc3351bdd03e60ec802e81470b8c10040018146071405181bd014600041dc80768147028c68340bd817a114a07ac1270339037623486ff0fda3dec2c18f670102175c2a18389017b113405e40d98c220e443a5864681af041c4f940bd88d20bbc1eb40b3848e189c12f40a38072000203ec6330c5e06ac00d400b82d6002a01bc14319d1002e0058543006d002e72b800a806f00dc03e81bb13b6002c008836707260e5427f809f9cae00fc25140918606024475e40378042027c579800b006e11840d88a71055a1a0a01bc021013e2bcc01b8aef21222882022c2af1d6e1d643ad871101b2011406b40a1855e09ca04fc00b0072008401b8041172a0a1c00589ab055e0b343af86d500fa06ec4ff8367004211a43ed8e5716d6150c28780110b56190c229407d806e01f4005409186d2036c3f2906e80fb008403bc46900c701dc029ce6f1dde3c8a01cc46902e500a60628028806f0394062800b005311a401f8f230b6a140c132401b81b63a2c18585ac801b079c0c9400b8042057c005801b001a07040dd81b301663f140148151030a00847e280370d2a102479c4037991636cc0c286570a4a36e41a580f48053057c005800d038200840dd80b30366006c0fe80c500521df4098813b014e136c3618ce1054e08bc0b780630726014c10c8522805300847e2813d02ba045c6458dc1199e36cc6c08da509720dd4014400d82be037c00d815f001607f41638021007206c4050807d1ed2303c04f80a3001a1a5401b84cf06e500de16383dd0d86194416e823904e2063a006c02102be002c03e80a303fa00e404f81b1058e3da460780a1003603e426d86c30cca024401b8fdd02ae358c00640918042136c36186391f7a162c1ec8f41021a0f6c1da8a7b01fe037405e8091006a046c7a58d791a76016c20e87971f310436006857f01ff29ec06e80bd02363d2c05d8d0881f3057c00d81fd058e03141188693082a0f72051cebf178a1944361409f858e03140c5818309920a0c2bb82310a6e2f1203ec02102be002c01c81b10142006c0fe807d0146027c09d87991789027e0af81fd0016006c01c80210362028403e82c7018a1dd434a84150462059c179810d013d01f60d881fd058e0314010877d0eea105403e823103b6089426d84a10d8604543388423001900e60af800b003607f4010857d1f8a071c01c80f901fe3ef44ff89b913b642444fd4039834e3dca00dc15f001607f4010801b037a06ec7b8825b04a63ce405380a30cbe19a43338167013e00e43d587870f3a3b4201cc30906c9006e01c815f001607f406f810f0366056c0108f711f8a0b1c062811109b61b0c33481790496338400d8ecd0b2a18f41fc845308aa068c0bd812314f641520d1ca45042e2d5a00dc2a70cd2197c006801b0afe05bc141807d0fd2076c82885d307a504460108f71058e0314118822d0d2640ac747801b1d3e0692087c15f001607f416380c500423dc40e381a304a60a9c76b403982be002c0fe82c7018a0084059857d0316060c0de82830446094a005c15f01e2090428981b9038607140df81fd047e01640108039040a08c402c82c7018a00843ba8111021e127c00581a582de0a9c1414039834a3be401c42418b6a170475f423f82be07f428981c3038a08b4129420593fe26e42aa89ec82d707140b5415f81ca0ba40af41eb9a96322c0a28dc082bf03940e280d08143057c05041e783ce0d0c02641e7867a0d241a58c9483af056c12d41a59b82322c0a18d808333329440d83371931064e6498ca282bf27fc4f6854f13f503e67e28c8b1b66333c6e080f91b02045c0a18da506ea27b207cc77501f227fc4dc89ed032627ea07cca3916722b2c4ed80f902bd064e22e87e0830b1b0c6e3417d80a202aa0bdcca71c0a0d3c6fd4039937200e44f6417995e6288456f8a710c322b2a0afc15f007500e64ff85550071057e63983791986331c0a18c5282472ce45a4839d165d03d65b58a4515aa2c2454a8b2f0ce6075a059c1bb038615f2050c9ff13b627b44e182ad0ff5023e6a68dc3028a323201cc9ff13b627344e189fd055a1eda010c0210aea00840d880f501be023c76086a50042023c3d980f5058e048c010808f02be)))) (q (q (q (ReplayFast.packedGroup 6 0xde47ba89330cb20d4a00bc20505560fdc4bb828f135a3f5c01a842b131e005c4cc87bb128e06cc09686590a5e12146224017840a121400b82a905560fdc34f86a112ee18bc31982e10036182418585430656020437340179ace0812002c9af08c2005c00280350826118c1ed801f12ee02b414282ab175a402c69585330b8e175c04083790a8630447458998803f26bc00f8f45135e11843f68213027614aa00fc1d1051626643dd89470542007c3ad8147059d007e37f87ed0b9e0e2c2c1870517c1005e00280350826118c31c82c908561f244d78461095e26643dd894705aa1d6c37f87ed04261dac1c5852b0b06113c1d78daf0102150c2eb8f75003e2ed412c83070582267c18e879c800b3f5c4d786a90826012430581cf1332255c2a1845f002e00144a3818d050909161458c028477008411f41df8d161cdc0ef41ed88ce38620cfc0e1033e01440f681b1009907b611d8021212202ba0cfc0df03c600840578461033e08bc15883bd0a9e00e404e419f815e067c0f6823b034311841568eb71b8a1d6c0d0804c83db01fc06f81e3055a3ad20cfc0af011607b403f8e470fee1b640cf823a83db07b4156823a83db074415f80af018a16840f6823b05323b54139875b0b9e0a8402641ed815e0a6423081d10322091412181e31daa0fd43ad81c703da175c37f82a10ed908ee06f81e2832700840d34135812e0b5411d8256824b14346e582d4823f06d40e082d905d20b8c0de8253038a002c0108115024a03dc3c5811f026e036c7d086a0824b04541298021049615440c9829103d63ef427d8135024a0552148c021052216cc7534291811e064a144c7c31ecd08f611e89410aa22672143c2e713310a1604c809b12ed08960f387bb034501ae22f87bb00d608041ae8224850708e41188b8b03cd06a60d381a3171606a213fc205042e034c13c81da84fb11cc02242758a0a3d52138c5291db23de20d5c2a11ec100d60d5803501c225a2136c3bb0eb500d6138826d006909c61368acd051609c46018ae884e341e40d5426d81c606aa000c00117f9002e000800a80430004010421f8002087a135c0011631034600080d084cb00047e24261800229ea12ec0011cb5094e0008a108497000455942418002243a11fc001172908e60008b7e846b00045be423180022c42117c001161108960008b24844700045af421980022dca10bc001170d0846000898c840b00044d3420180022d320f3c0011671078e0008b2e83b700045a441d980022b7a0d5c00115dd06a60008a2c834f000453041a58002293a0d1c001147106760008a5c832700044e1418b800226e20bdc00113b5058e00089fe82b700044f6414f800227ea09bc001153d04560008aae820f000454440f580022dea069c001164103360008b92815f00045b540ab80022d9a04ec00116ad022e0008b6880ff000456a405180022a52026c001148900d60008acd15de0a2c6018bbd15d21d6c1dd86a915ed007e21583d4802700045a68013003e107c5a3401f80022d34045800100a200d458282b307b6027400f8b5108e6004c5a686b309c61c343c8804d062616441694051806a2c14159801f16a22cfc271870b0dfe22ac0df8a3e806b000400f8b5106fe2d3200fc001002611cc04c8b4d090a007c3868791009a3a6c38586ff0b42034c1ed8407015e2cd401a83e9086e13842168ad116a6142c028823700fe2ea44f0407f8c120744122810701ae082c142903e80a3004c20380af166a02b40608335065e34bc6968d2709ee1dba01ac001002600d45a6404d8002101c5a683ed006b18342168b530c2202c4582401f8e92053a009c001169a022c069804d0002004c5a6801f006a193c23180af00a236d4055807f022a1b1a028c001015e2cd45a88b4d08c613e45a9850b003e00d40288d451dfe1e7459f8f07073a37ec6fc817b037614ba01ac0af006a01345a88b351a562f5c1ce8b3f06ce00fc1ca8c6b06820dcc1858d28809b00042748b4c806b00040098b47169a038404c8988803f02bc59a840708222d1c009c0c900022d3483c801308c602bc59a8b3f003e13045a9841b0b82334a00fc001167e2d3483c801311020eb423180af166a2d441ce801f1e0e14146148c0909d62f0a00fc001169a22042318cd3102e106c0268b52802700045a68463015e2cd4009841b09f22d4a009c0cd006a02bc59a80c9167e0c64188849d099a004c00f801501ea28fc0358cd718ae0d3466e401f80022d3400f90788027004c1b682fe803f007c2a686931ad503360008b4d1c5e135c066808915a2048e2fa837305b503360008b4d015e41e46878cc101922cd459f839d06f22d4468a8c670b7a0d3468940af80022d3405780c7884a16dc83c40af80022d342158001169a022c0008b4d08c60e145a980cd010202bc0008b4708262d3423180d3160a048c278870d074e1b4c24583d2815f00045a680cd01122b440408b4708c60e145a98413013204dc5a882c1018e348c12289e10a1a34cc7b480af060e3f6a063c001169a03340448ad1010e02045a38463070a2d4c20980d3018d04a681d83d2818f0b041088463070a0c9c0ad8307018e0d8c7b480af027a09146d48c870dca3b746be84ef046a36f2063c2c100a202ac063807f08a60f4c1c786a30c660dac094415b87a20d7c1d8817c819b) (ReplayFast.packedGroup 6 0x1c07a800501aa121424180b50e161d245a1859506362cc402d86af169e14bc0ac40d58532117c15a90791686138c23980991cfe1c2c79f80350fda1dac04082a10cf636dc69885d704f901ee0df81bd0362008c070802d000e0ad407a845f20aa00d4145800505a21d643ad87110dfe1d241c5808100ca005c5c7406585420fd41de85d707dd005e71786090245001e4ab8a8b156e0abc14582cb18061d6c1dd8aa8800b00b401180e1037e06c40de8189000e03d4002895715160abc145845f20aa0b2c01a8c030eb62aa42318fcd075a107c1098ab6800b00b40df800701ea061c0c4802301c206ec0d881bd00f60fdc002845f20aa0362002c023037a06c40dd81bf01c200b40c48187000e01ec00b8483090a0fdc03289af1d6e1d6c1dd89a1000a1abc4d6406585aa1d64388874905aa1d6c37f80f508be41541c580350102042406a904f0bae03d422f821307aa30441d8879d0632019407440d5971e03542ca40178c960fdc7ad829101d6005c4d740eb81d60a2c6019079171d03ae2169079085614bc74387590e221d240958b6080f703dc07089dd130a0ad403d864b002603ac216907908562d3c5a18b3109c6016c28881030e1d03ae07a80eb0e161d2483c8b4281d7118c05a407b81ea117c0708985090a120c03d870b0dfe02d4270801301b33f3401a40b58fda1bfc22f867309123d9c1b883bb04262d0c1d384730e2901ee3a48b430b2a0c8418d8319166204cc0064007830203dc016802301c206ec0d881bd00f612142418007016a03ac4bf89d70f92004c3578b3d0a1a036438587270e9203fc59b85b7165503667eb8ac708c20eec1098b37089e026420980d90eca2bea075c0eb125e04a43e4899c82530ab414582d10eb63ad423083bb0426258c4ca844f0d5e1d944cd8973041e143420980d881d70ab414582d10eb61d7c39487590e221d243e486af01ee03ac5bb8b790cc611841098add075e15746a740eb877627c407f859506362d7205aca8512a20a2c16a8c030eb62a741dd87c91549001e011807b0906121407b802d01c206fc0dd81b1016a001c35486af01d6161c0ae40eb85160abc08982d1138a2ae43ad875f0eba143460186ff0e521b4c556838b029a0eb404080bb0251001e01181bd037601ec24281810312001a05ac02300f6120c2428181031200b407081bf037606f405a80078f92004c2a7800701d636e464580bb0dcd042e6e08db106f2333205ac7c90d5e042c156811301ee0b543ac871109c602d44fc87810b2a273c06ac31b075a080a05ac2ad05aa1d6438884e30ebe1ca408980ff028214340a4814d0ebe1b543ad86ff0eb21c4415687dd071604140cb80b501a905065c885b716e102ce2c0816903a6096405982710a5d042e156811301ee24dc4d882d50a1a1e043ee875b0ebe25b437f87290daa042c1c580ff0292053408289930176065c1388cfc827f1d643ad87110fda406449b84e320f227e207fc05b0a1e053203dc02320b201ec7ad802280f7008c0168291090203840c381bd0312192c0c081bf037606c40b8842b20f201ec12d81fb03f209641eb844f0ec903e669b8cb7016a346203dc52f01f204ac03d89e281f304ac07c807b165503e612b850d1b8503ae35782b08167168c05985a71b8102ce2d285a2806f00dc6318cf1027e33b201bc03718be050462e4037828a00da04fc033066632aa038d045046500fe01d8c69204231e2019c19900620d241988c9c80630d341a580fe805b008c232836f037e06ec0d881bd02e23bfc7918e7b114e1c6c28384ff012a06242b183730fb600fc04f80c917a231b40fa825917822ee45ff802d17c9008e01181bd00720392011c1bd001606c40dd81bf01ca3d440108ce1058e07f401880231d7e136c2cd8033021601c428f81ab01d63cc40f88294806708dc019802e80e306f47a8800b0542137434e8183085e10841764033854218742e585d104b21054103402380421b0c0598601085e008c26c869d20020c747d281ff01f1008e01189a9093100c60de800b036206ec0df80e503fa0b1c6708167004208ac330858110c2166c01886c302f61a4c4d4829f005e042c038803304ea06ac33381f1187100ce019800d03320c3c3dc8c6c80e30e7416640338d86101c33480710eea053a018c4db0a8e00c40e78033063241ac1e2864c816702cc361417b8faa1b0a038c39d05a6016c0bd807102c50b4e6428ca307c632a214fc15b026e03d4118828300b6143c08d829f0ebd0b3611d81db092212a42e341998332206c1a783391bd508ae0cf80aa83eb0b0411584b103e906de15081b6858710f464242b184b21d9412d41d38582074a153c26f19d5073e0e7849b065a1ef214acf571e9d0a462158318851f083c04b899485130abc49442858aee182426983d484fb08340e88e7304b202b48288f9c80e30a34038425d873a153c144425791ca26445b88b6304fa2a620e7c49b039e0d041948c9c839f325419a8dd0828f0f547348e8d06c904ee1528561092903d607a801f01c62cea00fc0f502760a2c20f801f16e904ee07a813b08c60384243899904ba09b46dd413b96ea0a2c00fc01f1806266200fc0e101e9005e20384610cea0a2c10280170b8e4154299904f059e00d42eb875b0ebe1bfc3a8842d08563dec4c780811ace150c4cc828706f6)) (q (ReplayFast.packedGroup 6 0x112c0b0801f0e6a3a5c0cd40b3805e357a04fc0210066027a017c021005d010606f8204806701040ed8249019a00840194041804208ec0208205055e02cc11680b5048e3ad401a40b5859205e2059c041040a08ec010828d0592300c10b848f1ff61b0a020c1fd04760084164822d0452136c0bd80410069027e01981db047e18e43618d5f040a3f5c01a848f02be136c10b860d082639342eb81fd0126402c04081df041606747d087bb1cae007a019c033005f037c10281b5022a090c0e8829b047e173c3858749042e177c31a8ee1075a101428089a90b2e00ba019c0351fae08fa018c199006600c404f8c9a811f0a3c1078b0e810b021404789bf13e1023e2a8854f136d021607a89bb0aaa280a038c16303161eec0ad4065800a071a02bc4ed0c1d005e2318e80800f008406f81d5000a01d400b864104c20044003823a805f035c017402d8ade12aa00bc01103aa076a008c02d01be004400281a3002e041c01085a10ed21fcc39880ed00ee079a016c01108c200b41568005004216841de803980720992016c011002e0014848825280471184016854f004500b6230828d1169005e00880df002d008e80a81d8802f00842d0863f1f8606c4132801703ce087c1cc40178b420994230901b0fee1b6414186e1035100460108005034e037c10086e1007208e2003c0c904ca171a002c071002e06f403280130532001c016802301c206fc0dd8005130e25fc496850d0a9e2e8c12e86e70fe625f404086d50856051c2d58307016500160388017037a01940098007000a00b401181bf037606c400889d700ae1214215808480af275c59e850d011e2cf47eb8ac7150a0ad44eb80570a860a9c05a8f6b060e132c0d58881010240d459b40b593ae40041b18b370a0e104c39e408f93ae2cf429781391655015e67086e71ece02043f580bb050a1cd42978056802301c400b81bd00ca004c0038005005a008c0df81bb0362153c0088a8d13821434047825d0dce1214541808119c202ea008c017037a019400980070a9e008c0388299000a00b40df81bb03620ad4231808f090a2e8c37387eb0fe6020404487110e6a1b5427180b50022338405d852f00ae3c1c14283ad1591015e00881eb01de0964158830100ae088405c40bb828e0c1c138857706c6141c07740b399c215dc05940b593be27640f2859506362752047c4630026121c215808513be27540c2825c810b14bc0478bcd04b20c040584071a0b6008a032c0231ac2008c00b8007000a00b407081bf037606c40de80651382275c496845f0d5241e476089d91cfe271a032c06500e22a14546845f0d5241e47608a87019629aa038c0710d52063483c823304b20214581407180ca0a94233838304b602d42c086a90d361a340388c6f0ee902d628682b502760a9412d80bb016a150c252810b0c0603f466284c681772b1c04486a9206a41e459b40b5816a04043548233157641e404240b588be13847db870280cb01943ab898080cb0f6c4a686a9031a08cc4b782590109005e0038005005a008c07081bb036206f4145801708ce0a9405a806501760b2c601875d0da6035435d899b0a1a104c35481e881ab02d414582cb0eba1b4c3af86d50eb61bfc60182a508be0e2c0d790550102035435d896b0a1a104c08284f50c8d035607d80d51d8102ee05a8245125e117c82a83831255019603280bb0eae27aa05dc0b508be41541c18757139501ee30390750715019603280bb0eae01ea05dc757132902d6154826880f7117c1d2905507062592032c2a505162ef43ad86ff00ca0e2c040807b055e117c82a84670d761f2420384850d1a3b042eb812515d501ee09d9079083e38bc05a80fc80cb0a943ab84670d762ddc35487c90d1a101c2eb8124802f0a2c0038005005a008c07081b1002e118416a90150eb61bfc3f68f7b0a2a0204054806512c60eec6018adc802f00b40d881bb037e008c0708005000e01ec1458017133a300c5bc9079083e0eb406c8595080a2e1418d852f01d62d7200bc02d037a06c40dd81bf00460384002800700f60a2c09382cb0eba1b4c3ad86ff08be0e2c82a8081017625b400b89a501d2416c4d840e98a1a104c09286470bae18440db897a817701ec093828b18060b2c3ad86ff035e0e2c3af86d501d2121435780bb0b0203dc287850d028103de2d583790b5d02ee67080811f2a0e5c07b83d90eea162c05d809506ea320a07bc25b04b206dc30481d281d3416407481050b0201c4822825907b903a683c8b9080f70a2c074807b13e2117c82a8ce1139e0b44150893713e203a43ac875b0e221bfc644838b13f204fc040841f050a165471782a7031e3a445da83210c1217d4140899e80f7118480a8113139201ec33b40e9855a0a2206cc4270d5e3b1c70d86250ae60a9c0f78ecd1eaa13443364007800e0a9401681bf01ea008c07081b1037a03644c28a8b0d5203a2075c41b0e7903a615a845f08ce1a343039079006a3d645a140d9805a06fc07a845f000a001c01180e1037606c40de83f720aa00d476083f708be415401a80fb05160b443ad86ff0716020406ac22704b2181c0db40b586421652003c02d037e03d4002802301c206c40de8007130a26bc1fb828b08ba3ad401a82cb0eb61bfc1c5807b81020192003c1bd00f6004c0dd81bf13ba06c401180e1005a) (ReplayFast.packedGroup 6 0xd8c018800e80730d840e7800e80470fb421d83ea801f008c0208039165a03240118041001e2cd459587bb000a28ca01cc0230082078c01c82c1009a003c59a837d166214543dd87eb146601e438881b112fa1d2454140398082008c0f1803920b6020201cc0390082008c3088413008601144be4043804601040078b3508c2026c8058083010e013414c88b908e62e9c385870d0dfe3a6c3a387911156033c06083ed146601a402181b107562a0c36f839100b901360208023009a2caa028c07d01610136011804103c6003c59a8cff0e1639ec2188041004625f43a48fc31505003e011804100922cac22f81e30d523b04562804d080e107c596816b001e00e44be8ecf00f1013601180410f92078a022c023008203840f1404181c60714010822b015e084402080390566011438584e30446032404e87bb0115011601080af00061fb43b4808a808300840578461045608440da8051056a010424782231eb2138c3bd807e808308ac1088021015e06d402882b50d6202047eb807f0536090c0e885cf0e16138c11186351dc2097c4d480d706e5008e026828b004601143548041033e017c4c58c0320f22d5202fc049008901361458023008a1aa4020819f000a1b8449f82af05a21d6c37f838b01123b0450d40458082067c02f8067008a40643fb86d91d6e36ec4a7404580ce11840268041033e017c0118a91015223644c58eb71b8a01143ad847307762d52033c04100be2a6c0268b5d023a0014525404d8082067c011828b009a0ab4168875b19fe264c3ac87110192138c5b2404d8082067c02f8023129e1e2454d404180d6020401180410d5201d483c80e105160b2c3ac8711009a2d84271898e809b008c3548ec10a2e3fbc767803900ce01bc0364041800a391402f8075013e010454b8a470c3203d4026898f180603245b040418046017c35980e120f2010449f894f0c32359c4c5404180be008c6a48a93148639b4020409f80462dbc35980e120f2264c6018b6480eb0ab402f8023055e03844a7406ba0b6008a033c0230d7e145c070893f02fe41e450d8c331485017e035806700be01d40508e6700461aa47e18b5c80eb008c0358eab1f8603d2035c05f06ee019a02fc06700463aac162806b131e017c4c986a908ce085434f89610c1a1b844c5816d01021f242038cb900de175c15e803880bf017c01140678046182c03381b11495019e0118eab00ce06c45234067809a06c40118067127d01ae38e859f1c421f12026c0e100470084057828d009a084404f806b1e5a01ac2478021015e0b2400186c30192188c02881a100450136035807500d608ac0dc8051055a0084057828d059e1d6c75a85c700fe150c0b280ab009a186404e406b804202bc16480390556389c2e3875b0a863f6411580a301560274035808a8157036c06e830b0439028e0ea822a813f300c111408b800a0132040c08b1666001452480810dc22d6a045c0e301150206045808101c62cca040c08b209603241458c0316c501e60cf8b3080db286c0f08ad280cf0abc14682d101421d6c3f690191ece338c520405f9e8a1fb480c8cff131501066b38b54807300e457c805f12e20104586828d045e019c2b48b0680cf00e457c805f12e201046a48b0c80bf03841174041845e1f2401c8af9045e0a2c07089711806107c583403981c608ba019c0210496047c00281c3020e094c8488002805f1afc3e3402b843e079a00fc2250401000e017802b003e000a017c02b00060774068401f8112007c06981cb0d621aac06683df047d00ae0ed823b003e034c1558eb5000700d4001802f053608ec00f80d30056093c06f820505660a6401c870b09c6208410b402f803e034c04b8040805701040158217019a0aec019802f0c1a0ba434f4033853208ea017c3ad005e101c20d80ab063601e2017c23b08c2007c06982b305360084726900b0bae020401786ff0fda122433e8543006600e402f820d000a37c4132405f8a86007c06982b3047619cc0e48bb50d9a05d40ce4039847611843f6867d0dfe122400f80d3056619cc2e781c90d9a05d4002819c806708ec23087ed0cfa1bfc244801f01a60acc14d8673049a06ec2e7819d03923e8a017c29b003e034c37b87450fbe030410d81950c8e07240a18209049a053a015c01f07b6037c00cc0ad0145000e11d8021003e034c0ed82ab051a006401782170136000c06686c30c223bd42098dbf08c2413c2998f1f0eba404c80584330bba00ac2738e9b19e60c9c06080470ab1000e010823b03b60a340178217003e034c15586391806081400185c7037600e2017c00701c9006600c82171abe001c1024019806a008411d81db003e034c04d83db0556006431c827908261b0c12c85c7209e081480585430bae03147b884db01023dd427e863704ca0ebc23480bc803300d406682510007053c00f80d3013608ec0ed846107b60aac1208b8b0b8e413c299827f0eb21d6c25e87430dfe3dec04380830032184c30a85e70f961f341e686eb0a961524036819d00be06c40018114803300d411d828d003e034c1558241032a006410d8121022a07240e6833f0bce06743e5806707cd007e005801f0166081200fc02f03b608ec062809f019a00cc08a812d033a1eec7e1801e8067189c01982bf1d12046401781db055a08ec002819d0f76))) (q (q (ReplayFast.packedGroup 6 0x6a004c08d0052001400181b9129a070c49680010d66028c448898700fe0104035800901820dfc02740098d661bdc37d86ff0e522e240a5897f023601444b74003801200740468029000a000c0168013130a24f43dd897f015602340148005127a1eec4bf87690fe61b542a88057002100b60018009011a0014016805d05aa1d6c3f68f671296099c4ce402d800200240574003848a002401480050002004c0018a3b0f7603d47e187bb01ea00e45454003801200a40098005000600b403a8f670fd61c443a48a0b0f762a12016c0090052004c0028001005a282c01cc9250e9100b6000801d0052012c00480130aa21da43f986d50021000e004809908e600742098fc30005006e02080c0800706cc0148013000a00042be80751ece1fac3f887110da63ae400189d70a1a0442001cf670fea1b5c3f986d50c721eec0018a27013e10ac2c08d350df236e2004c039013211cc004801d011a00a400087c90d52119c209863907b63b04215805901621834317863300e6006c0228034803700b400d405984aa0162022c057082618e4306808700e6381c02d8ac6807300a4004808d00021aa400e8ec112be261400287c9085600e43808b89009225fa01cc4131d361b4c70e80710f06013a004c01d000a0a2c601841307b6023400082d50eba3a6c01c86a91d8224e404480091c3900e6033801d05160b543ad86ff11561d7474d8c0308260f6c05380bf0013030c04986390052000435480a90f9210ac05980090d52119c3e480451b6e0f1477e81d7007102ce354846700de02043e48045078a0f1c1378de306b61a22054c0290002343468b81d7085603e40378d10814f0234044804912c5019e3038066813b229c04e8f22803b0074051d05b00010076014808d003a261c00080a708ce00144a486e1133602cc0d984451f5a1d7474d86a90f923b0405480a3080e25ac2af8e1d03ee054a059c001011a00a44c3800512921b844cd8065126a0b543ad872f0e7e02cc4b5808919c6156a059c00105461ada053c08d003a26b4002894913621da43fb86d90052023416a8986803b007400080a7015f001402940ab800a00042158090814f00140148245147a007400987bb1679007612280a70052001451e800108ce1aa400e87c9015210ac59e805b022d028e00087f9021a028a054c56f053900ce019901914cd029e0148005169e298c0878c888147186c000409f936a28ec05b8a3c8017002c532408d81c2000203bca5104e62e1203ac029000a004c0b98a3b0aa204c407a406980d23c8a011c023196501c602b807f0c8d0066041801880b302b469240558d5211940588293053a08da029c46500a6229a01cc7ab0071012e28480570856012a023ccd718aa01d466c40438a6a011c2768197057100ce145802501ea06947558a0d055a0b3c021875a804b0a2c01980250eb5010e02180e11281010e02181a4804b069401289410087300c52683bb083e1f24529403398e200944a0402b94ce04745c2402981c60002011cca506f23162010c08300d6170c655401f8aa6000a00cc06b0c8d004674b85aa80170ddc4d7400380b60062000c00b000a070c000802100ed000600581c3000600440e081b3004200141328033003e068c0c980010b8d007e010801f00261b8411c401f80220a5c230867d0fe61cc470f802b0002371200cc0570b61002e04f8005001607140dc80190052008c07881fd0a26010c02a80590042096400f405580860164010822d003f01c400f82d50eb61dac16140438042004c1258e6d034d00a6014800a804706e40e2823503ce0a2c09b8ed50eb21d0c3c6815b037204dc07881fd0a26024c3068059072208c4053822d043205442098023062600e200cc09f1202002e005811f0085002e0c8806505c6064404680650006004400c800b000a000c008819100ca023400c80a900aa028a054c021019201c2051c19100ca0ba42c4400b875a00140058065011a008416b852f08420aec7b584cf092e132403882651f79023600580650536000c008800502aa090c15b808d014602a40558f6f02fa00e2055c00b00ca001414d8243014605542838038815301940058155007200341f985071111028e0e8878b1aae356a04fc007014602a404f80030022006613580188153027c00180110016028c5d2862704ed028e04f80438086000a04fc1c51df2039204ec5b51ddd022e02d80571bf100760738005147a1aa404587c9046e0072045c6dd0d52039c233869b11361a7c546826f023a34e459e83670b9a0dca00ec6dd0d52039c233860d01162d141f88631068e14f400e408b960611cc1318ec1159d021e2968530801f143c00740838836003a040c341001d01fe207800e80fb0cd400740798662003a03ac34f001d01be1a6800e80db0d24007406b8a22003a02bc50b001d011e023805680d30b7c033c1ed004100960708010802f1f2420382d50eba1b4c00b842b001d005e354850b071a0056324860d0bae1a7c1378d38801300540044007800e242c13d8025084e189431e8016800f001c41080e480bf2d3c02f8b99051a2e2c601875b171a0eec001405f80be0e0c001405f969e00d402f8e67026a2ad202fc6a90005017611e8286801b00341b2800e80b70e74007404d8fb2131c29340459802121a021c01101c9010602d800e8063) (ReplayFast.packedGroup 5 0x10c6c840118062141c006878b008e362401d8cf7032e05dc4d9400b8036000400381b9038600140058487098217042dd85c3001a00c43c5850701de007462380830095003e62b83bf18f5002e2318000800f006c000802b000e03cc006800b009a132c440400b8002001c00d800d005619744404007805a001401281b30f1600cc01a800b0052004403a808505aa003c020875f0e52052c003859f1dc2046429786208023006c01281b3000a00cc01a857d001600440078041195a329c6598079012a327a008c01b000a00cc01a857d0022002a012c005006600d42be801b0056002c01480650b2a04f418d80250023001c008801c804b00cc01a831b0632006c005800500ea001c097801d0106015c045802519ba05dc6b2404b9c1a37ec0378cac806b0004002846506ce02741c340118106015c6dc81571c19002e02582d50eb61bfc005803501120e2c008400b80360004002808d0096013c06483ad08c603d402882d504da002a028cfcd0c0e07ca027c08d0036000400282d50eb61bfc02780f5077601ec005404b80960042027c0a50121012e01480051476006c00087bb0f92004a01cc039191a36dc03e806f1b5a3d7c6e14039991a369c0408db6805b031c000401d803a000401686a90052001451e801300062d143dd80c9167900b60148003168a00ae83c8000803b000c000801d03861acc015401d803a00b401c8003005200140008b8d14c6017c55a8b270c3e123c3ad86a90fda2e643bc805301e900e60468935038626b2016c1b903662802015d07913ed00762d0808d000a000400e802b12920a2c5de875b0fda107c06487c9005900ae00e8039212228140d98ab9000a03240154039803a00ce3ab8000803b00cc2d08003011a001400089f71346296458e81b3012e2aac3d6813517222bac354801d007100ce001808d000a00cc4d18a59008a023400189a3055e001452c800100aa07845bb40338096000424786a9011a11142d080050002014c019404b800a06cc4de808d126a000424786a901422812022c0a1172100e6000800508ce0a8c0d6403385160b443ad87ed005a078403b80f4805b00cc531401d80021194002806900c5006e20f80008023032407a40098d660142001c003000200f4004828b180600040028029011a000c0e1800911d20f6c359837f06fa02b412c82a91a4a026c04781e11275002600180010d660024001801d002205bc27140118006000421580110826002404c81c300520014385870d0dfe3a6c00d89b5115623a44eb401d9eb60002008c0a30006002404c800108c606e40e1802913be2a343a486b30e1a121c4488e9b080e)) (q (ReplayFast.packedGroup 4 0x2ac370800e801b002c0468003000e004416a875f0daa004c002801f001e0034000400f801e2de2009c0110016028c002808d0006001c00080490026005c0418014802f268c1bb8b76802b1aa402b82d50eba1b4c00a8646802716fc0004011801600140468003000e268415781e101ea01240058003000e02344d08005055e078407a80011ace2e3a007c0f501422652002c00b000a001c001808d12860abc145802900022ef43ad800f038623a401e8a4d08be415450f817f14b61dac1bf86b304b236da007c0050016001c001808d12860abc0008a57001e287c0338a5b0226359c526400f800a002c0038003011a250c157806114b60014001800700160004051801714b1002e0018007005200040518b4500162d0c0e186b313b22244020803900d632dc12c85b92089002e00080070052000c0058b370b420036002804900a5002e00380290006001451b800b0f76004a005c003000a001c0148a370002182c08e8a86800f000400d8007005e00d400d8001000e002c44885c32001002e0158007038606e4000801b0b8600c42838005001a1e2c2dd86c10016150c0078041006e00fc39e802100da31f40118cb5032e2a8a007c007038606e4000801b0b8600c428385bb0d821684002801d0106009c008802500de003c630402599fa) (ReplayFast.packedGroup 2 0x8d0006001c014800b051600340dc83a5001e0b2c3ae86d30386000400281e10d66224431c803904b2002405889eb0c1a0062007c001001a00f4005808d000e000c00681b9074a00140f088e916ed0036002800b000e000c04680a30022004c006804513450036009800b000a02340018007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27484 : (runProg 6 (evenMask 217) (s27484,get4 s27484 0) p27484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h80 h88 h103 h104 h106 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27484 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4198,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1351,Z5412,Z1351,Z1351⟩,⟨(R Z2237 u111 111),(R Z6514 u28 28),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u106 Z2988 106),(R Z7801 u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨(R u93 Z1496 93),Z5530,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2474 80),(R (R Z6817 u64 64) u68 68),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3195⟩,⟨⟨Z908,Z4674,Z908,Z908⟩,⟨(R Z1736 u42 42),Z5659,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2614 113),(R Z7156 u71 71),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3454⟩,⟨⟨(R u88 Z1122 88),Z5262,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1948,Z5811,Z1948,Z1948⟩,⟨Z2787,(R Z7583 u28 28),Z2787,Z2787⟩,Z3660⟩⟩,⟨⟨⟨Z35,Z4242,Z35,Z35⟩,⟨Z1388,Z5438,Z1388,Z1388⟩,⟨(R u106 Z2270 106),Z6587,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3029,Z7846,Z3029,Z3029⟩⟩,⟨⟨Z551,Z4477,Z551,Z551⟩,⟨(R u93 Z1531 93),Z5555,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z944,Z4714,Z944,Z944⟩,⟨(R u103 Z1808 103),Z5698,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2669,(R Z7321 u28 28),Z2669,Z2669⟩,Z3501⟩,⟨⟨(R u88 Z1175 88),Z5299,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2047,(R Z5974 u68 68),Z2047,Z2047⟩,⟨Z2840,(R Z7631 u64 64),Z2840,Z2840⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4307,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,Z5464,Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z6651 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3066⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4518,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5594,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2529 49),(R Z6910 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3307⟩,⟨⟨Z993,Z5213,Z993,Z993⟩,⟨Z1831,Z5738,Z1831,Z1831⟩,⟨(R Z2731 u125 125),Z7496,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3566⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5329,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u106 Z2174 106),(R (R Z6126 u28 28) u71 71),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u88 Z2881 88),(R Z7718 u28 28),(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4362,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1470 29),Z5501,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6741 u68 68) u71 71),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3092⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4571,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u88 Z1647 88),Z5621,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2576 49),(R Z7018 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3353⟩,⟨⟨(R u29 Z1044 29),Z5237,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5775,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2769,(R Z7544 u104 104),Z2769,Z2769⟩,Z3618⟩,⟨⟨Z1316,Z5371,Z1316,Z1316⟩,⟨Z2199,Z6286,Z2199,Z2199⟩,⟨Z2964,(R Z7753 u64 64),Z2964,Z2964⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4206,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1356,Z5419,Z1356,Z1356⟩,⟨Z2247,(R Z6538 u104 104),Z2247,Z2247⟩,⟨(R u106 Z2992 106),(R Z7810 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4434,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1502 29),Z5537,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),(R (R Z6833 u28 28) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3205 u125 125)⟩,⟨⟨Z926,Z4683,Z926,Z926⟩,⟨(R u106 Z1753 106),Z5667,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2628,(R Z7216 u28 28),Z2628,Z2628⟩,Z3460⟩,⟨⟨(R u88 Z1134 88),Z5266,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5854,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z2815 127),(R Z7605 u104 104),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4254,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,Z5444,Z1394,Z1394⟩,⟨Z2276,(R Z6602 u104 104),Z2276,Z2276⟩,Z3033⟩,⟨⟨(R Z559 u76 76),Z4491,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1553,Z5573,Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z957,Z5194,Z957,Z957⟩,⟨Z1819,Z5703,Z1819,Z1819⟩,⟨Z2676,Z7355,Z2676,Z2676⟩,Z3512⟩,⟨⟨Z1187,Z5304,Z1187,Z1187⟩,⟨(R u45 Z2095 45),(R Z5994 u68 68),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2852,(R Z7698 u28 28),Z2852,Z2852⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4323,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1446,Z5470,Z1446,Z1446⟩,⟨(R u109 Z2315 109),Z6682,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4534,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z5602,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3319⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z5219,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1835,Z5743,Z1835,Z1835⟩,⟨Z2742,(R Z7516 u28 28),Z2742,Z2742⟩,Z3577⟩,⟨⟨Z1254,Z5343,Z1254,Z1254⟩,⟨(R u106 Z2179 106),(R Z6190 u28 28),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2895 49),(R (R Z7729 u28 28) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u14 Z256 14),Z4378,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1476 29),Z5509,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6768 u28 28) u68 68),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3097⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4582,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5639,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2586 49),(R Z7082 u71 71),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3372⟩,⟨⟨(R u93 Z1077 93),Z5243,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z5780,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,(R Z7551 u64 64),Z2773,Z2773⟩,Z3633⟩,⟨⟨(R Z1329 u28 28),Z5380,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨(R Z2971 u42 42),(R Z7769 u104 104),(R Z2971 u42 42),(R Z2971 u42 42)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4217,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R u12 Z2251 12),Z6554,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3009,Z7823,Z3009,Z3009⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4450,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5542,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2497 49),(R (R Z6840 u68 68) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3209 u125 125)⟩,⟨⟨Z931,Z4694,Z931,Z931⟩,⟨Z1761,Z5675,Z1761,Z1761⟩,⟨Z2648,(R (R Z7271 u64 64) u104 104),Z2648,Z2648⟩,Z3465⟩,⟨⟨Z1148,Z5274,Z1148,Z1148⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5860,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7612,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4270,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1402,Z5452,Z1402,Z1402⟩,⟨Z2285,(R (R Z6626 u64 64) u104 104),Z2285,Z2285⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z563 u76 76),Z4499,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1564 29),Z5578,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R (R Z6868 u64 64) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z971,Z5203,Z971,Z971⟩,⟨Z1823,Z5713,Z1823,Z1823⟩,⟨Z2680,(R (R Z7376 u64 64) u104 104),Z2680,Z2680⟩,Z3531⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5310,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6010 u68 68),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7706 u28 28) u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4335,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1454,Z5478,Z1454,Z1454⟩,⟨(R u109 Z2326 109),(R Z6707 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3083⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4542,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5606,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R Z6991 u28 28) u64 64) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3326⟩,⟨⟨(R u88 Z1022 88),Z5226,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1839,Z5748,Z1839,Z1839⟩,⟨Z2749,(R Z7530 u64 64),Z2749,Z2749⟩,Z3593⟩,⟨⟨(R u93 Z1281 93),Z5352,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2184 106),Z6214,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2934 113),Z7735,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3848⟩⟩,⟨⟨⟨Z317,Z4387,Z317,Z317⟩,⟨(R u93 Z1485 93),Z5516,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R Z6799 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3102⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4603,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5644,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7101 u71 71),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3385⟩,⟨⟨Z1095,Z5248,Z1095,Z1095⟩,⟨Z1934,Z5786,Z1934,Z1934⟩,⟨Z2778,(R Z7560 u64 64),Z2778,Z2778⟩,Z3641⟩,⟨⟨Z1341,Z5388,Z1341,Z1341⟩,⟨Z2218,(R Z6406 u28 28),Z2218,Z2218⟩,⟨(R u106 Z2978 106),Z7778,(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4235,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1382 u28 28),Z5432,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u12 Z2261 12),(R Z6571 u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3021 u63 63),Z7828,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u12 Z519 12),Z4458,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5548,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2504 49),(R (R Z6848 u68 68) u104 104),(R u49 Z2504 49),(R u49 Z2504 49)⟩,(R u127 Z3255 127)⟩,⟨⟨Z936,Z4700,Z936,Z936⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨Z2659,(R Z7282 u64 64),Z2659,Z2659⟩,Z3493⟩,⟨⟨(R Z1169 u24 24),Z5281,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u111 111),Z5869,(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R u103 (R Z2029 u71 71) 103) u111 111)⟩,⟨(R u103 Z2829 103),(R Z7622 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4294,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1408,Z5459,Z1408,Z1408⟩,⟨(R u45 Z2300 45),Z6638,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3052⟩,⟨⟨(R u12 Z574 12),Z4513,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1581 93),Z5584,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R Z6876 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3301⟩,⟨⟨Z986,Z5209,Z986,Z986⟩,⟨Z1827,Z5720,Z1827,Z1827⟩,⟨(R u113 Z2713 113),Z7390,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3540⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5322,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u106 Z2164 106),(R (R Z6058 u28 28) u70 70),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u88 Z2873 88),(R Z7713 u28 28),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3799⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4351,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1464 u76 76),Z5496,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2332 45),(R (R Z6725 u68 68) u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3087⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4553,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5614,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2557 113),(R (R Z7010 u70 70) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3339⟩,⟨⟨Z1030,Z5232,Z1030,Z1030⟩,⟨Z1852,Z5757,Z1852,Z1852⟩,⟨Z2762,(R Z7540 u104 104),Z2762,Z2762⟩,Z3614⟩,⟨⟨(R u93 Z1299 93),Z5367,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2188 106),Z6270,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2947,(R (R Z7747 u64 64) u104 104),Z2947,Z2947⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4410,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z5526,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6810 u68 68) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨Z894,Z4610,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7150 u71 71) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3434⟩,⟨⟨(R Z1117 u24 24),Z5255,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1940,Z5805,Z1940,Z1940⟩,⟨Z2782,(R Z7578 u28 28),Z2782,Z2782⟩,Z3649⟩,⟨⟨Z1347,Z5406,Z1347,Z1347⟩,⟨Z2230,Z6434,Z2230,Z2230⟩,⟨(R u106 Z2984 106),(R Z7797 u104 104),(R u106 Z2984 106),(R u106 Z2984 106)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4199,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1353,Z5413,Z1353,Z1353⟩,⟨(R Z2238 u111 111),(R Z6518 u28 28),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u106 Z2989 106),(R (R Z7802 u64 64) u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4427,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5532,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u80 Z2477 80),(R (R Z6829 u28 28) u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3197⟩,⟨⟨Z920,Z4675,Z920,Z920⟩,⟨(R u106 Z1749 106),Z5660,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2615 113),(R Z7165 u71 71),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3455⟩,⟨⟨(R u88 Z1125 88),Z5263,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1949,Z5812,Z1949,Z1949⟩,⟨Z2791,(R (R Z7587 u28 28) u64 64),Z2791,Z2791⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4243,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1389,Z5439,Z1389,Z1389⟩,⟨(R u106 Z2271 106),Z6591,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3030 127),(R Z7848 u64 64),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z555,Z4478,Z555,Z555⟩,⟨(R u93 Z1533 93),Z5556,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R (R Z6856 u68 68) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z953,Z4715,Z953,Z953⟩,⟨(R u103 Z1809 103),Z5699,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2670,(R Z7346 u28 28),Z2670,Z2670⟩,Z3505⟩,⟨⟨(R u88 Z1178 88),Z5300,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5978 u68 68),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2841,(R Z7632 u64 64),Z2841,Z2841⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4314,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1440,Z5467,Z1440,Z1440⟩,⟨(R u45 Z2307 45),Z6654,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4519,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1593 93),Z5596,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R Z6946 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3316⟩,⟨⟨Z999,Z5216,Z999,Z999⟩,⟨Z1832,Z5739,Z1832,Z1832⟩,⟨Z2734,(R Z7500 u64 64),Z2734,Z2734⟩,Z3572⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5335,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u106 Z2176 106),(R Z6150 u71 71),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u88 Z2884 88),(R (R Z7722 u28 28) u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4363,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1472 29),Z5503,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6742 u68 68) u71 71),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3093⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4575,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5622,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2577 49),(R Z7029 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3355⟩,⟨⟨Z1065,Z5238,Z1065,Z1065⟩,⟨(R (R Z1869 u68 68) u104 104),Z5776,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2770,(R (R Z7545 u64 64) u104 104),Z2770,Z2770⟩,Z3619⟩,⟨⟨Z1317,Z5373,Z1317,Z1317⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,⟨(R Z2967 u42 42),(R Z7758 u64 64),(R Z2967 u42 42),(R Z2967 u42 42)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4207,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨Z2248,Z6543,Z2248,Z2248⟩,⟨Z2994,(R (R Z7811 u64 64) u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u14 Z476 14),Z4435,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5538,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2492 49),(R (R Z6834 u28 28) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3206 u125 125)⟩,⟨⟨Z927,Z4686,Z927,Z927⟩,⟨(R u106 Z1755 106),Z5668,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2645,(R Z7242 u28 28),Z2645,Z2645⟩,Z3462⟩,⟨⟨(R u88 Z1136 88),Z5268,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1975 u70 70),Z5855,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u103 Z2816 103),(R Z7606 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4258,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1395,Z5448,Z1395,Z1395⟩,⟨(R u106 Z2279 106),(R Z6603 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3035⟩,⟨⟨(R Z560 u76 76),Z4492,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1554 29),Z5574,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R Z6863 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z959,Z5195,Z959,Z959⟩,⟨Z1820,Z5708,Z1820,Z1820⟩,⟨Z2677,(R Z7370 u104 104),Z2677,Z2677⟩,Z3517⟩,⟨⟨(R Z1200 u71 71),Z5305,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u45 Z2096 45),(R Z5995 u68 68),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7702 u28 28),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4326,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1448,Z5471,Z1448,Z1448⟩,⟨(R u109 Z2317 109),(R Z6686 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3080⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4535,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5603,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2550 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3320⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5220,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1836,Z5744,Z1836,Z1836⟩,⟨Z2743,(R Z7517 u28 28),Z2743,Z2743⟩,Z3579⟩,⟨⟨(R u29 Z1255 29),Z5346,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2180 106),(R Z6191 u28 28),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2921 113),(R (R Z7731 u28 28) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4379,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1477 29),Z5510,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6772 u68 68),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3098⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4583,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5640,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7087 u71 71) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3375⟩,⟨⟨(R u93 Z1082 93),Z5244,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5781,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2774,Z7552,Z2774,Z2774⟩,Z3635⟩,⟨⟨(R Z1330 u28 28),Z5384,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2213,Z6382,Z2213,Z2213⟩,⟨(R Z2972 u42 42),(R Z7770 u104 104),(R Z2972 u42 42),(R Z2972 u42 42)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4219,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1375,Z5427,Z1375,Z1375⟩,⟨(R u12 Z2252 12),Z6559,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3015,Z7825,Z3015,Z3015⟩⟩,⟨⟨Z512,Z4451,Z512,Z512⟩,⟨(R u29 Z1507 29),Z5545,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2499 49),(R Z6841 u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u127 Z3242 127)⟩,⟨⟨Z932,Z4695,Z932,Z932⟩,⟨Z1765,Z5676,Z1765,Z1765⟩,⟨Z2649,Z7272,Z2649,Z2649⟩,Z3467⟩,⟨⟨Z1160,Z5275,Z1160,Z1160⟩,⟨(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),Z5863,(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111)⟩,⟨(R u127 Z2822 127),Z7614,(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4274,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1403,Z5454,Z1403,Z1403⟩,⟨(R Z2293 u76 76),Z6630,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u127 Z3043 127)⟩,⟨⟨Z564,Z4503,Z564,Z564⟩,⟨(R u29 Z1565 29),Z5579,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z6869 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z983,Z5204,Z983,Z983⟩,⟨Z1824,Z5714,Z1824,Z1824⟩,⟨Z2681,Z7377,Z2681,Z2681⟩,Z3533⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5313,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u109 Z2121 109),(R Z6018 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R (R Z7707 u28 28) u104 104),Z2867,Z2867⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4346,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1460 u76 76),Z5479,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6717 u68 68) u70 70),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3084⟩,⟨⟨Z724,Z4543,Z724,Z724⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5608,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6994 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3333⟩,⟨⟨Z1024,Z5229,Z1024,Z1024⟩,⟨Z1844,Z5750,Z1844,Z1844⟩,⟨Z2750,(R Z7531 u104 104),Z2750,Z2750⟩,Z3595⟩,⟨⟨(R u93 Z1286 93),Z5358,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2185 106),(R Z6250 u28 28),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2939 113),(R Z7740 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4399,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1486 93),Z5517,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R Z6801 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4606,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5645,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R (R (R Z7127 u28 28) u64 64) u71 71),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3390⟩,⟨⟨Z1101,Z5249,Z1101,Z1101⟩,⟨Z1936,Z5802,Z1936,Z1936⟩,⟨Z2779,(R Z7563 u64 64),Z2779,Z2779⟩,Z3642⟩,⟨⟨Z1344,Z5403,Z1344,Z1344⟩,⟨Z2223,Z6422,Z2223,Z2223⟩,⟨Z2979,(R Z7781 u64 64),Z2979,Z2979⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1383 u28 28),Z5433,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2262 12),Z6575,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3023,(R Z7829 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u12 Z522 12),Z4462,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),Z5549,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6849 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z941,Z4702,Z941,Z941⟩,⟨(R u103 Z1796 103),Z5694,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2662,Z7285,Z2662,Z2662⟩,Z3495⟩,⟨⟨(R Z1170 u24 24),Z5282,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2041,(R Z5951 u64 64),Z2041,Z2041⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7625,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩,Z3735⟩⟩,⟨⟨⟨Z88,Z4295,Z88,Z88⟩,⟨Z1409,Z5460,Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z6639,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3054⟩,⟨⟨(R u12 Z580 12),Z4514,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5587,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2526 49),(R (R Z6877 u64 64) u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3302⟩,⟨⟨Z988,Z5210,Z988,Z988⟩,⟨Z1828,Z5721,Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R Z7490 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3555⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5323,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u106 Z2165 106),(R Z6062 u70 70),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u88 Z2875 88),(R Z7714 u28 28),(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z3800⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4352,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1465 u76 76),Z5497,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3088⟩,⟨⟨(R u80 Z756 80),Z4555,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u88 Z1641 88),Z5615,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2558 113),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3341⟩,⟨⟨(R u88 Z1033 88),Z5233,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1858,Z5758,Z1858,Z1858⟩,⟨Z2763,(R Z7541 u104 104),Z2763,Z2763⟩,Z3615⟩,⟨⟨Z1304,Z5368,Z1304,Z1304⟩,⟨Z2189,Z6274,Z2189,Z2189⟩,⟨Z2953,Z7748,Z2953,Z2953⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4415,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),Z5527,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6811 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨Z897,Z4611,Z897,Z897⟩,⟨Z1712,Z5654,Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3436⟩,⟨⟨(R Z1118 u24 24),Z5256,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,Z5807,Z1943,Z1943⟩,⟨Z2783,(R (R Z7580 u28 28) u104 104),Z2783,Z2783⟩,Z3651⟩,⟨⟨Z1348,Z5408,Z1348,Z1348⟩,⟨Z2231,(R Z6446 u64 64),Z2231,Z2231⟩,⟨Z2985,(R Z7798 u104 104),Z2985,Z2985⟩,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4202,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1354,Z5415,Z1354,Z1354⟩,⟨(R Z2241 u111 111),(R (R Z6530 u28 28) u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2990,(R Z7803 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z465 14),Z4430,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1500,Z5533,Z1500,Z1500⟩,⟨(R u80 Z2480 80),(R (R (R Z6831 u28 28) u68 68) u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3199⟩,⟨⟨Z923,Z4678,Z923,Z923⟩,⟨Z1751,Z5661,Z1751,Z1751⟩,⟨(R u113 Z2616 113),(R (R Z7166 u64 64) u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3456⟩,⟨⟨Z1128,Z5264,Z1128,Z1128⟩,⟨(R Z1971 u104 104),Z5814,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2794,(R Z7596 u64 64),Z2794,Z2794⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4246,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1391,Z5441,Z1391,Z1391⟩,⟨Z2273,Z6595,Z2273,Z2273⟩,(R u127 Z3031 127)⟩,⟨⟨Z556,Z4479,Z556,Z556⟩,⟨(R u93 Z1535 93),Z5557,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R (R Z6857 u68 68) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z954,Z4722,Z954,Z954⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,⟨Z2674,(R (R Z7352 u28 28) u64 64),Z2674,Z2674⟩,Z3506⟩,⟨⟨(R u88 Z1179 88),Z5301,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5986 u28 28) u68 68),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2843,(R Z7692 u28 28),Z2843,Z2843⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4318,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1441,Z5468,Z1441,Z1441⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6670 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4530,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5598,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2531 49),(R (R Z6951 u70 70) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3317⟩,⟨⟨Z1005,Z5217,Z1005,Z1005⟩,⟨Z1833,Z5740,Z1833,Z1833⟩,⟨Z2736,(R (R Z7514 u28 28) u104 104),Z2736,Z2736⟩,Z3574⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5338,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u106 Z2177 106),Z6170,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2887 u104 104),(R Z7725 u28 28),(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4370,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1473 29),Z5504,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3095⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4577,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u88 Z1650 88),Z5623,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2578 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3357⟩,⟨⟨(R u93 Z1070 93),Z5241,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5777,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2771,Z7546,Z2771,Z2771⟩,Z3620⟩,⟨⟨Z1327,Z5378,Z1327,Z1327⟩,⟨Z2210,(R Z6358 u28 28),Z2210,Z2210⟩,⟨(R Z2969 u42 42),Z7761,(R Z2969 u42 42),(R Z2969 u42 42)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨(R u12 Z2249 12),Z6547,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2999,Z7818,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z495 106),Z4446,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1504 29),Z5539,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),(R (R (R Z6838 u28 28) u64 64) u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3207 u125 125)⟩,⟨⟨Z928,Z4687,Z928,Z928⟩,⟨(R u106 Z1756 106),Z5670,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2646,(R (R Z7247 u28 28) u64 64),Z2646,Z2646⟩,Z3463⟩,⟨⟨Z1139,Z5272,Z1139,Z1139⟩,⟨(R (R Z1976 u70 70) u104 104),Z5857,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u127 Z2818 127),(R Z7609 u104 104),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4262,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1396,Z5449,Z1396,Z1396⟩,⟨(R u106 Z2280 106),(R Z6606 u104 104),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z561 u76 76),Z4495,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1555 29),Z5575,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R Z6864 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z960,Z5197,Z960,Z960⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨Z2678,(R Z7371 u104 104),Z2678,Z2678⟩,Z3527⟩,⟨⟨(R u88 Z1228 88),Z5307,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6002 u68 68),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7704 u28 28) u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4330,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1450,Z5475,Z1450,Z1450⟩,⟨(R u109 Z2322 109),Z6690,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3081⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4538,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5604,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6986 u28 28) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3321⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5224,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1837,Z5745,Z1837,Z1837⟩,⟨Z2747,(R (R Z7521 u28 28) u64 64),Z2747,Z2747⟩,Z3589⟩,⟨⟨(R u29 Z1267 29),Z5347,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2182 106),Z6206,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2927 113),(R Z7733 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3845⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4382,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5512,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2363 109),(R (R Z6795 u28 28) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3099⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4599,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5641,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7089 u71 71),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3380⟩,⟨⟨(R u93 Z1083 93),Z5245,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5783,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2775,(R Z7556 u64 64),Z2775,Z2775⟩,Z3637⟩,⟨⟨Z1335,Z5385,Z1335,Z1335⟩,⟨Z2214,Z6386,Z2214,Z2214⟩,⟨(R u106 Z2975 106),(R (R Z7775 u64 64) u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1380,Z5428,Z1380,Z1380⟩,⟨Z2259,Z6563,Z2259,Z2259⟩,⟨Z3019,(R Z7826 u64 64),Z3019,Z3019⟩⟩,⟨⟨(R u12 Z513 12),Z4452,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5546,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2500 49),(R Z6842 u68 68),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R u127 Z3244 127)⟩,⟨⟨Z933,Z4698,Z933,Z933⟩,⟨(R Z1787 u39 39),Z5677,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2651,Z7273,Z2651,Z2651⟩,Z3489⟩,⟨⟨Z1165,Z5279,Z1165,Z1165⟩,⟨(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),Z5864,(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111)⟩,⟨(R u103 Z2823 103),(R Z7617 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4278,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1406,Z5455,Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6631,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u12 Z567 12),Z4506,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1567 29),Z5581,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R Z6870 u68 68),Z2522,Z2522⟩,(R u127 Z3299 127)⟩,⟨⟨Z984,Z5205,Z984,Z984⟩,⟨Z1825,Z5715,Z1825,Z1825⟩,⟨(R u49 Z2682 49),Z7378,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3536⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5316,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u109 Z2122 109),(R Z6022 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2870 88),(R (R Z7708 u28 28) u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4347,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1462 u76 76),Z5494,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2329,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2329,Z2329⟩,Z3085⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4546,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5612,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3335⟩,⟨⟨(R u88 Z1026 88),Z5230,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1846,Z5755,Z1846,Z1846⟩,⟨Z2754,(R Z7538 u64 64),Z2754,Z2754⟩,Z3596⟩,⟨⟨(R u93 Z1287 93),Z5363,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2186 106),Z6254,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2942 u125 125),(R Z7741 u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩,Z3850⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4402,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1487 93),Z5519,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R Z6805 u64 64) u68 68),Z2435,Z2435⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4607,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5647,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7136 u64 64) u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3432⟩,⟨⟨Z1105,Z5253,Z1105,Z1105⟩,⟨Z1937,Z5803,Z1937,Z1937⟩,⟨Z2780,(R Z7565 u64 64),Z2780,Z2780⟩,Z3644⟩,⟨⟨Z1345,Z5404,Z1345,Z1345⟩,⟨Z2224,Z6426,Z2224,Z2224⟩,⟨(R u106 Z2982 106),(R Z7786 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4238,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1384 u28 28),Z5434,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2263 u42 42),Z6579,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3026 127),Z7835,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z531,Z4463,Z531,Z531⟩,⟨(R u93 Z1528 93),Z5553,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6850 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z942,Z4703,Z942,Z942⟩,⟨(R u103 Z1797 103),Z5695,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2665,(R Z7309 u28 28),Z2665,Z2665⟩,Z3498⟩,⟨⟨(R Z1171 u24 24),Z5283,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2042,(R Z5962 u68 68),Z2042,Z2042⟩,⟨(R u127 Z2831 127),(R Z7626 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4298,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1410,Z5461,Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z6643,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3055⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4515,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1590 93),Z5589,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R (R Z6880 u64 64) u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3303⟩,⟨⟨Z989,Z5211,Z989,Z989⟩,⟨Z1829,Z5722,Z1829,Z1829⟩,⟨(R u113 Z2719 113),(R Z7493 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3563⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5324,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u106 Z2170 106),(R (R Z6070 u70 70) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2877,(R Z7716 u28 28),Z2877,Z2877⟩,Z3813⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4354,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1468 29),Z5499,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R (R Z6734 u68 68) u71 71),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3089⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z4567,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R u88 Z1643 88),Z5619,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2574,(R Z7016 u70 70),Z2574,Z2574⟩,Z3351⟩,⟨⟨(R Z1039 u68 68),Z5235,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1865 u104 104),Z5759,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2764,(R Z7542 u104 104),Z2764,Z2764⟩,Z3616⟩,⟨⟨Z1307,Z5369,Z1307,Z1307⟩,⟨Z2197,Z6278,Z2197,Z2197⟩,⟨Z2957,Z7749,Z2957,Z2957⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),Z5528,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6812 u68 68),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨Z906,Z4614,Z906,Z906⟩,⟨(R Z1734 u42 42),Z5657,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2612 113),(R Z7152 u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3451⟩,⟨⟨(R Z1119 u24 24),Z5258,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1945,Z5808,Z1945,Z1945⟩,⟨Z2784,(R Z7581 u28 28),Z2784,Z2784⟩,Z3654⟩,⟨⟨Z1349,Z5409,Z1349,Z1349⟩,⟨Z2235,(R Z6506 u28 28),Z2235,Z2235⟩,⟨(R u106 Z2986 106),(R Z7799 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4203,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1355,Z5418,Z1355,Z1355⟩,⟨Z2242,Z6535,Z2242,Z2242⟩,⟨(R u106 Z2991 106),(R (R Z7807 u64 64) u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4433,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1501 29),Z5536,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2482 u104 104) u111 111),(R (R Z6832 u28 28) u68 68),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3200⟩,⟨⟨Z924,Z4679,Z924,Z924⟩,⟨(R u106 Z1752 106),Z5666,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2617 113),(R Z7207 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3458⟩,⟨⟨(R u88 Z1132 88),Z5265,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5853,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2810 u39 39),(R Z7604 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4247,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1392,Z5443,Z1392,Z1392⟩,⟨Z2274,(R Z6599 u64 64),Z2274,Z2274⟩,(R u127 Z3032 127)⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨(R Z1552 u78 78),Z5572,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),(R (R Z6858 u68 68) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z955,Z4723,Z955,Z955⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨Z2675,(R Z7354 u104 104),Z2675,Z2675⟩,Z3509⟩,⟨⟨(R u88 Z1181 88),Z5303,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2083,(R Z5990 u68 68),Z2083,Z2083⟩,⟨Z2846,(R (R Z7696 u28 28) u64 64),Z2846,Z2846⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4322,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1443,Z5469,Z1443,Z1443⟩,⟨(R u109 Z2314 109),Z6674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4531,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5599,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2532 49),(R Z6953 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3318⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z5218,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨Z2737,(R Z7515 u28 28),Z2737,Z2737⟩,Z3575⟩,⟨⟨(R u88 Z1249 88),Z5341,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u106 Z2178 106),Z6182,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2893,(R (R Z7726 u28 28) u64 64),Z2893,Z2893⟩,Z3829⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4374,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1474 29),Z5506,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R Z6757 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3096⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4579,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1651 80),Z5638,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2579 49),(R (R Z7042 u28 28) u71 71),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3359⟩,⟨⟨(R u93 Z1076 93),Z5242,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5779,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z7548,Z2772,Z2772⟩,Z3632⟩,⟨⟨(R Z1328 u28 28),Z5379,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2211,(R Z6370 u104 104),Z2211,Z2211⟩,⟨(R Z2970 u42 42),(R Z7762 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4215,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1359,Z5425,Z1359,Z1359⟩,⟨Z2250,Z6550,Z2250,Z2250⟩,⟨Z3003,Z7819,Z3003,Z3003⟩⟩,⟨⟨(R u106 Z505 106),Z4447,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1505 29),Z5540,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R Z6839 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3208 u125 125)⟩,⟨⟨Z930,Z4693,Z930,Z930⟩,⟨(R u106 Z1758 106),Z5674,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2647,(R Z7265 u104 104),Z2647,Z2647⟩,Z3464⟩,⟨⟨(R Z1146 u70 70),Z5273,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u103 Z2015 103),Z5858,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2819 103),(R (R Z7611 u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4266,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1400,Z5450,Z1400,Z1400⟩,⟨(R u106 Z2282 106),(R Z6610 u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u127 Z3038 127)⟩,⟨⟨(R Z562 u76 76),Z4498,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1556 29),Z5577,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R Z6865 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z962,Z5199,Z962,Z962⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨Z2679,(R Z7375 u104 104),Z2679,Z2679⟩,Z3528⟩,⟨⟨(R u88 Z1229 88),Z5308,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6006 u68 68),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7705 u28 28) u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4334,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1452,Z5476,Z1452,Z1452⟩,⟨(R u109 Z2324 109),Z6694,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3082⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4539,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5605,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z6987 u28 28) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3325⟩,⟨⟨(R u88 Z1020 88),Z5225,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1838,Z5747,Z1838,Z1838⟩,⟨Z2748,(R Z7523 u104 104),Z2748,Z2748⟩,Z3591⟩,⟨⟨Z1278,Z5350,Z1278,Z1278⟩,⟨(R u106 Z2183 106),Z6210,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2928 113),Z7734,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3847⟩⟩,⟨⟨⟨Z314,Z4386,Z314,Z314⟩,⟨(R u93 Z1484 93),Z5515,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R (R Z6798 u68 68) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3101⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4602,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5643,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7094 u64 64) u71 71),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3382⟩,⟨⟨Z1091,Z5247,Z1091,Z1091⟩,⟨Z1924,Z5784,Z1924,Z1924⟩,⟨Z2777,Z7559,Z2777,Z2777⟩,Z3639⟩,⟨⟨Z1336,Z5386,Z1336,Z1336⟩,⟨Z2217,(R Z6398 u64 64),Z2217,Z2217⟩,⟨Z2976,Z7776,Z2976,Z2976⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4234,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1381 u28 28),Z5429,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u12 Z2260 12),(R Z6567 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3020 u63 63),Z7827,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R u12 Z518 12),Z4454,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1509 29),Z5547,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2502 49),(R (R Z6847 u64 64) u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R u127 Z3246 127)⟩,⟨⟨Z934,Z4699,Z934,Z934⟩,⟨(R Z1788 u39 39),Z5678,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2652,(R Z7277 u64 64),Z2652,Z2652⟩,Z3491⟩,⟨⟨Z1167,Z5280,Z1167,Z1167⟩,⟨(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),Z5866,(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7618,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4290,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1407,Z5458,Z1407,Z1407⟩,⟨(R u45 Z2298 45),Z6634,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3049⟩,⟨⟨(R u12 Z569 12),Z4507,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1580 93),Z5582,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z6873 u64 64) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3300 127)⟩,⟨⟨Z985,Z5206,Z985,Z985⟩,⟨Z1826,Z5719,Z1826,Z1826⟩,⟨(R u113 Z2708 113),(R Z7387 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3538⟩,⟨⟨(R u88 Z1236 88),Z5318,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2128 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,(R (R (R Z7711 u28 28) u64 64) u104 104),Z2871,Z2871⟩,Z3794⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4350,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1463 u76 76),Z5495,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2331 45),(R (R Z6724 u68 68) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3086⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4547,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u88 Z1637 88),Z5613,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2556 113),(R (R Z7009 u70 70) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3337⟩,⟨⟨(R u88 Z1028 88),Z5231,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1847,Z5756,Z1847,Z1847⟩,⟨Z2759,(R Z7539 u104 104),Z2759,Z2759⟩,Z3613⟩,⟨⟨(R u93 Z1293 93),Z5364,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2187 106),Z6266,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2946,(R Z7742 u104 104),Z2946,Z2946⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z4403,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1489 93),Z5523,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2440,(R (R Z6807 u28 28) u68 68),Z2440,Z2440⟩,Z3175⟩,⟨⟨Z883,Z4609,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5648,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7145 u71 71) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3433⟩,⟨⟨Z1114,Z5254,Z1114,Z1114⟩,⟨Z1939,Z5804,Z1939,Z1939⟩,⟨Z2781,(R Z7566 u64 64),Z2781,Z2781⟩,Z3645⟩,⟨⟨Z1346,Z5405,Z1346,Z1346⟩,⟨Z2225,Z6430,Z2225,Z2225⟩,⟨Z2983,Z7789,Z2983,Z2983⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4239,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1385 u28 28),Z5437,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2269 106),Z6582,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3028,Z7844,Z3028,Z3028⟩⟩,⟨⟨Z550,Z4470,Z550,Z550⟩,⟨(R u93 Z1530 93),Z5554,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R Z6851 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z943,Z4711,Z943,Z943⟩,⟨(R u103 Z1798 103),Z5696,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2668,(R Z7312 u104 104),Z2668,Z2668⟩,Z3500⟩,⟨⟨(R Z1173 u24 24),Z5298,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2044,(R Z5966 u68 68),Z2044,Z2044⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7629 u64 64),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4306,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨(R u45 Z2304 45),Z6647,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3060⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4517,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1591 93),Z5593,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R (R Z6883 u64 64) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3304⟩,⟨⟨Z992,Z5212,Z992,Z992⟩,⟨Z1830,Z5723,Z1830,Z1830⟩,⟨(R u113 Z2720 113),Z7494,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3564⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5325,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u106 Z2171 106),(R Z6082 u70 70),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u88 Z2879 88),(R (R Z7717 u28 28) u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4358,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1469 29),Z5500,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6735 u68 68) u71 71),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3091⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4570,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5620,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2575,(R Z7017 u70 70),Z2575,Z2575⟩,Z3352⟩,⟨⟨Z1042,Z5236,Z1042,Z1042⟩,⟨(R (R Z1866 u68 68) u104 104),Z5774,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2768,(R Z7543 u104 104),Z2768,Z2768⟩,Z3617⟩,⟨⟨Z1315,Z5370,Z1315,Z1315⟩,⟨Z2198,Z6282,Z2198,Z2198⟩,⟨Z2959,Z7750,Z2959,Z2959⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4423,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1494 93),Z5529,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6813 u68 68),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3183⟩,⟨⟨Z907,Z4615,Z907,Z907⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R Z7154 u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3452⟩,⟨⟨(R Z1121 u24 24),Z5259,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1946,Z5809,Z1946,Z1946⟩,⟨Z2786,(R Z7582 u28 28),Z2786,Z2786⟩,Z3656⟩,⟨⟨Z1350,Z5410,Z1350,Z1350⟩,⟨(R Z2236 u111 111),(R Z6510 u28 28),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2987,(R Z7800 u104 104),Z2987,Z2987⟩,Z4195⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27484 ok27484)
