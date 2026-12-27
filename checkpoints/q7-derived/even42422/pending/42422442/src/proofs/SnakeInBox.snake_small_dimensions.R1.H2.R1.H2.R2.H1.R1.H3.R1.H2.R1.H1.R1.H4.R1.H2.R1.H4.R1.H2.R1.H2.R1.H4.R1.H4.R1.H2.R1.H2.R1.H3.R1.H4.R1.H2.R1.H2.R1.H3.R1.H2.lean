import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s34353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 9076861010750892507148) (lf 57349)) (node (lf 10920940896786177097736) (lf 783709902878392344) (lf 8707908152260916215888) (lf 10920940896786177097736)) (node (lf 62127843434569) (lf 864786790799114286) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 882790749048438804) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 4899151881) (lf 12080144436) (lf 8560172037099036901396) (lf 4899151881)) (node (lf 93091568025198314593337380) (lf 123155906297886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 9371954894725486215220) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880243) (lf 1130537658029604902) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 1135014320024813612) (lf 7231952429390097743908) (lf 117110136283283)) (node (lf 4094074925) (lf 16912449614) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1080976068271784012) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 1130537661385048152) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1302683) (lf 131954482479182) (lf 9002893914660080746552) (lf 1302683)) (node (lf 1035945575395639430) (lf 9372080983420424912926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 1130531058946473992) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 7305739390291907379208) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3244399) (lf 9076536752677232869390) (lf 1204363)) (node (lf 95119232770189) (lf 864774696573861912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8855355985369596788782) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 828747553654112278) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11610988683) (lf 14228676692) (lf 7231862349700968775702) (lf 11610988683)) (node (lf 7986421783) (lf 98967723868206) (lf 7986421783) (lf 7986421783)) (node (lf 48934106603545) (lf 8855355995265201438784) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980549845) (lf 891820483057057819) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080563219) (lf 1135014320561684532) (lf 8560181053094384680996) (lf 2080563219)) (node (lf 1040447) (lf 139654889193596) (lf 1040447) (lf 1040447)) (node (lf 17114603743) (lf 1144030862041055310) (lf 17114603743) (lf 17114603743)) (node (lf 8389533793) (lf 1130538762775740532) (lf 8389533793) (lf 8389533793))) (node (node (lf 1843393) (lf 1144031966183538774) (lf 9003074058645175894072) (lf 1843393)) (node (lf 57729259970569) (lf 7527136367765052981292) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 747682759690207244) (lf 7986864231) (lf 7986864231)) (node (lf 3391803) (lf 7969885227341442498568) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3211649) (lf 8781623034677966864398) (lf 10000343173)) (node (lf 96218744414351) (lf 7896125281440327368728) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 9371909855430677545006) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 1130538756467507222) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480967) (lf 17046683715) (lf 7305793441184017317910) (lf 10671480967)) (node (lf 35737953542169) (lf 117659824472116) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272277) (lf 9298167925027583557696) (lf 15101272277) (lf 15101272277)) (node (lf 16577781975) (lf 1130538759554515012) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301641) (lf 1144021520621748288) (lf 9003074047650059616292) (lf 31337759301641)) (node (lf 581699) (lf 9297969747952281223198) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 9298167937122211463254) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3449251) (lf 7674512142180183867400) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 98966247473176) (lf 8707836088069808390212) (lf 1026915284114751620)) (node (lf 100344237589254090412032012) (lf 7822338316140471222316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 1130534357749841932) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 9076770936559321677832) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 954870333587488792) (lf 7305649324896429572116) (lf 2617368583)) (node (lf 7583834157) (lf 9298122867041077215256) (lf 7583834157) (lf 7583834157)) (node (lf 9002984002601856041108) (lf 1135006070465953844) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 925777) (lf 828753601303609382) (lf 925777) (lf 925777))) (node (node (lf 114358739894408) (lf 878297596391964716) (lf 8560226081394077073430) (lf 114358739894408)) (node (lf 2056381) (lf 14227767368) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 139646433083464) (lf 2056415) (lf 2056415)) (node (lf 135256306548920) (lf 1130522267685158992) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14563877015) (lf 138546787188803) (lf 7969930279830390702118) (lf 14563877015)) (node (lf 1026937276964839618) (lf 8855355976573503766558) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892515) (lf 1130485978969063432) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 7305649318299359805448) (lf 3277077) (lf 3277077))) (node (node (lf 466983) (lf 8264852997332330070040) (lf 8707836089169320017990) (lf 466983)) (node (lf 8707854109071898083468) (lf 9371909854331165917228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 936833944174329870) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424599) (lf 8560027917512914272268) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3309923) (lf 6124994650483552600078) (lf 155655)) (node (lf 7181017131) (lf 7895990173451506008088) (lf 8781713142954398154832) (lf 7181017131)) (node (lf 62128917192781) (lf 8265006131814288850990) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 1130517865612050452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83572078723204) (lf 13087801408) (lf 8560181044298291658772) (lf 83572078723204)) (node (lf 134702591025317) (lf 95669054717996) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 918839882200711232) (lf 135804116164807) (lf 135804116164807)) (node (lf 64329148440629) (lf 1130511270958104632) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 954846693886673028) (lf 918841538044854318) (lf 8560118002699601379364) (lf 954846693886673028)) (node (lf 12953559213) (lf 131955623329876) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 8855392030659290234956) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1130533264412213352) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551816850382935736334) (lf 963886874261880899) (lf 8560181064089500958776) (lf 10551816850382935736334)) (node (lf 40136939708425) (lf 7822203208151649861676) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1130534357481406472) (lf 16443613413) (lf 16443613413)) (node (lf 3309873) (lf 8707691939896383438856) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3195253) (lf 8560117990604973473806) (lf 1597587)) (node (lf 1062952877763674276) (lf 8855301930079440338968) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 963865983540903982) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 891797948437413910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758734477) (lf 15033172003) (lf 8560027923010472411158) (lf 13758734477)) (node (lf 11437512784544570687526) (lf 11677581358) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 53332287332425) (lf 963875879145553984) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443416757) (lf 936856485035114564) (lf 16443416757) (lf 16443416757))) (node (node (lf 118207768879239) (lf 918841539252813888) (lf 9076689887159191650340) (lf 118207768879239)) (node (lf 12953575599) (lf 8855211861385427648542) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 1135030259721961550) (lf 17114587295) (lf 17114587295)) (node (lf 1729450434148171840) (lf 6124958618387998687240) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 1351843) (lf 1135030264486920288) (lf 8560181070686570725444) (lf 1351843)) (node (lf 57730333745161) (lf 8265006130714777223212) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 882790748511567884) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 9002902895471056437256) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 10201096216) (lf 6789077440436839301140) (lf 11074117765)) (node (lf 1071961176664260774) (lf 963853888912998424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 864790089333997620) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211049) (lf 882795697320525860) (lf 7584211049) (lf 7584211049))) (node (node (lf 96217938911367) (lf 810737553727979550) (lf 8707745990788493377558) (lf 96217938911367)) (node (lf 12416622745) (lf 139650057355316) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 9372081002112122585152) (lf 761939) (lf 761939)) (node (lf 16577896681) (lf 1130522267014070342) (lf 16577896681) (lf 16577896681))) (node (node (lf 48929945329673) (lf 5235081251) (lf 7969822193439333613606) (lf 48929945329673)) (node (lf 1630403) (lf 7896071241543333707806) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 9372081014206750490710) (lf 827427) (lf 827427)) (node (lf 3211529) (lf 6051207670890045292552) (lf 3211529) (lf 3211529))) (node (node (lf 385063) (lf 10201186328) (lf 8781695121958818873412) (lf 385063)) (node (lf 112713566560397) (lf 9371864818334892130348) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033582820) (lf 698140415144149006) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359055) (lf 9076842994153359736840) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 1080971123154092056) (lf 9002749779680795328532) (lf 9597689991)) (node (lf 434227) (lf 9298239960631389061144) (lf 434227) (lf 434227)) (node (lf 48934106587207) (lf 8265060178308352278580) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057856721) (lf 1130512369261789222) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 107213927022636) (lf 8781695096670051434518) (lf 12013707411)) (node (lf 2056383) (lf 17046683720) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1144030862041055304) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 1130533262801600592) (lf 1024123) (lf 1024123))) (node (node (lf 10268876937) (lf 112163272900684) (lf 8707836071577133973542) (lf 10268876937)) (node (lf 8412670172895966150788) (lf 1080950779504345118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 1130494775062216712) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 8707601867903835865096) (lf 3424537) (lf 3424537))) (node (node (lf 7046897703) (lf 6420241640352802766872) (lf 8707908146763358076998) (lf 7046897703)) (node (lf 61028331806735) (lf 9372026947921477763116) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623227781164) (lf 1062934733740933134) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3277145) (lf 8707691942095406694412) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 6789140487533087719438) (lf 1138821)) (node (lf 15772016811) (lf 9371729699350954491928) (lf 9076843038133824847960) (lf 15772016811)) (node (lf 12396716473473078771788) (lf 918829986596061230) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9298240007368015970476) (lf 1062934734143586324) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476770955) (lf 13691543628) (lf 8560226080294565445652) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 112161729380396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 1008911876090298432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101522781667380) (lf 1130517868027969592) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 954862087250813060) (lf 954870335063883822) (lf 7305793448880598712356) (lf 954862087250813060)) (node (lf 16980091053) (lf 131955757547606) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 9371909871923351961676) (lf 6510338079) (lf 6510338079)) (node (lf 1148555359906676926) (lf 1130537662458789992) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 86441664369572064459407374) (lf 1135023667417153620) (lf 7969930289725995352120) (lf 86441664369572064459407374)) (node (lf 57730333745223) (lf 9297942734051098345516) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 1130538755527983112) (lf 16443547813) (lf 16443547813)) (node (lf 3506485) (lf 7674728314962298044424) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3309943) (lf 8560172033800502018062) (lf 1409359877)) (node (lf 1062952877763625100) (lf 83568118792216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 1144009971320078382) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 1130522263792844822) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 43432789794827) (lf 16107462768) (lf 7674593214670058078230) (lf 43432789794827)) (node (lf 1515577) (lf 131953073193006) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 7896161332227578953792) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023543) (lf 1044942876092203076) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664914) (lf 963877535526600768) (lf 9002947946860493013028) (lf 963857191877664914)) (node (lf 17114325167) (lf 783713201413275678) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800657) (lf 1144052852273938510) (lf 53332555800657) (lf 53332555800657)) (node (lf 3219847) (lf 7969633025762309292040) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 1135039060579942512) (lf 9076689904751377694788) (lf 1351717)) (node (lf 13758980235) (lf 918828887084433452) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 936833944040112140) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 8707800026287440527368) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 864780748853870616) (lf 7969669061156398088212) (lf 13221798021)) (node (lf 385069) (lf 1143997876692172824) (lf 385069) (lf 385069)) (node (lf 119311307415701) (lf 7896071253637961613364) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584194665) (lf 1044925283906158628) (lf 7584194665) (lf 7584194665))) (node (node (lf 14026924173) (lf 107212987547678) (lf 7674737329858134196246) (lf 14026924173)) (node (lf 516123) (lf 116561118134336) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 1080976068271767624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577798329) (lf 1130533262130511942) (lf 16577798329) (lf 16577798329))) (node (node (lf 10330573028832560988180) (lf 116553870278691) (lf 7674728331454972461094) (lf 10330573028832560988180)) (node (lf 46734412161093) (lf 918821190503039006) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 9372081028500401651824) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 7305586267904576503816) (lf 3195149) (lf 3195149))) (node (node (lf 126455515504802) (lf 131951596797976) (lf 9076861041537218084932) (lf 126455515504802)) (node (lf 130306960629957) (lf 1144008871808450604) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 738668412469018638) (lf 15906726059) (lf 15906726059)) (node (lf 3211601) (lf 6051171644292049518604) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 7231952420594004721684) (lf 10134610055)) (node (lf 1482805) (lf 95668115193886) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1080962874132250676) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990160) (lf 1130522264866586662) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7748434236364146507923) (lf 94568939372588) (lf 7231871364596804927524) (lf 7748434236364146507923)) (node (lf 1400987) (lf 123158993305676) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1144031961552699464) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 1130537660848177232) (lf 2056435) (lf 2056435))) (node (node (lf 119307280490633) (lf 1008918479804039244) (lf 8707908129171172032550) (lf 119307280490633)) (node (lf 98530627489893313900199942) (lf 8855392005370522796062) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 1130511267736879112) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 7305658325498614562824) (lf 3440927) (lf 3440927))) (node (node (lf 860197) (lf 7527046284777389129752) (lf 8781713137456840015942) (lf 860197)) (node (lf 100948774286038799349235726) (lf 7527082325669036064814) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 1130538755930636302) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473755) (lf 7969885229540465754124) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 7969732108252646506510) (lf 1138823)) (node (lf 24741897609229) (lf 8264952076524132401176) (lf 9076861061328427384936) (lf 24741897609229)) (node (lf 15101206733) (lf 1080959575597318190) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574799) (lf 1130538756333289492) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1206988890263601156) (lf 639043) (lf 8781695095570539806740) (lf 1206988890263601156)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 918839882334961728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662549) (lf 1062950677531951160) (lf 16443662549) (lf 16443662549))) (node (node (lf 47830433718291) (lf 864790095440904244) (lf 8707745998485074772004) (lf 47830433718291)) (node (lf 4362592287) (lf 138553498501216) (lf 4362592287) (lf 4362592287)) (node (lf 8523604047) (lf 9372026965513663807564) (lf 8523604047) (lf 8523604047)) (node (lf 8523849793) (lf 1130534364192292972) (lf 8523849793) (lf 8523849793))) (node (node (lf 1581215) (lf 1080981571400237142) (lf 9002947957855609290808) (lf 1581215)) (node (lf 57729796874309) (lf 8855247897879028072492) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1130484879725854732) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 8781532959386884407304) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 7969930266636251168782) (lf 4630618117)) (node (lf 3154436111) (lf 1134990677303164952) (lf 3154436111) (lf 3154436111)) (node (lf 48933972254741) (lf 9298113871936450363438) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696983726) (lf 1071941933532561430) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961593105863866925062) (lf 16912449603) (lf 7305739397988488773654) (lf 9961593105863866925062)) (node (lf 532537) (lf 12080185396) (lf 532537) (lf 532537)) (node (lf 14564384981) (lf 8855401031261475225664) (lf 14564384981) (lf 14564384981)) (node (lf 17114783987) (lf 1071964473856475204) (lf 17114783987) (lf 17114783987))) (node (node (lf 1253401) (lf 1080971125838446656) (lf 8781623046772594769956) (lf 1253401)) (node (lf 12953575609) (lf 9297942726354516951070) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 8855446078252865290324) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 6051198663690790535176) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 1144052856904466556) (lf 8781587035567761784900) (lf 99517413499013)) (node (lf 44535388872717) (lf 1008900880974020652) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 1130531059214909452) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 8560262102494514708488) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 107212584845336) (lf 9002686729286012026900) (lf 1543577607)) (node (lf 925743) (lf 9298113859841822457880) (lf 925743) (lf 925743)) (node (lf 134704470204565) (lf 918833285130944564) (lf 134704470204565) (lf 134704470204565)) (node (lf 925805) (lf 1071946881670430756) (lf 925805) (lf 925805))) (node (node (lf 1155209) (lf 1134993975838007326) (lf 8781541974282720559126) (lf 1155209)) (node (lf 1564861) (lf 138551351017536) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 117653516173384) (lf 2056413) (lf 2056413)) (node (lf 16443449529) (lf 1130537660177088582) (lf 16443449529) (lf 16443449529))) (node (node (lf 84122774184073) (lf 117653516124227) (lf 7674737338654227218470) (lf 84122774184073)) (node (lf 97926681115941660810297348) (lf 1080950779504295966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1130481580922486792) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 8707538817509052563464) (lf 3244303) (lf 3244303))) (node (node (lf 319525) (lf 6420178589958019465240) (lf 8781587036667273412678) (lf 319525)) (node (lf 8117504253868195217548) (lf 9371900847131911159852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478797) (lf 882790748645785614) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424597) (lf 6125057699778824273932) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 11677319203) (lf 8781478922788425629716) (lf 13355901063)) (node (lf 64325255864341) (lf 112160789856286) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511405016791359471638) (lf 9371900851529957670964) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913395) (lf 1130533259983028262) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 8560036937906308562980) (lf 46732801155093)) (node (lf 1548349) (lf 14227767374) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1135039055815114824) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 1130531064315183192) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14564139161) (lf 1144026463994478659) (lf 7674728341350577111096) (lf 14564139161)) (node (lf 126458200121538) (lf 9371909846634584522782) (lf 126458200121538) (lf 126458200121538)) (node (lf 7315693637) (lf 1130517864806744072) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 8707610875103090622472) (lf 3227941) (lf 3227941))) (node (node (lf 466953) (lf 8855211858086892765208) (lf 8707836094666878156880) (lf 466953)) (node (lf 44535523156041) (lf 8264952088618760306734) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 747682760227078164) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408225) (lf 8560226075896518934540) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 5534689832924518449166) (lf 155653)) (node (lf 1400875) (lf 7527055291976643887128) (lf 8781695128555888640080) (lf 1400875)) (node (lf 62128917192783) (lf 864786791201767470) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 891797948303196180) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9740205143286557491204) (lf 13087703092) (lf 9076680871163843870740) (lf 9740205143286557491204)) (node (lf 93091568025198314593337364) (lf 131951999451166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 9298239976024551850036) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 1107976778201088038) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136316053) (lf 1144008874291871788) (lf 7305739405685070168100) (lf 117110136316053)) (node (lf 8389107765) (lf 17046683726) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 1135019264605536332) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 1108004265991782488) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 138551552344142) (lf 9076680890955053170744) (lf 1269907)) (node (lf 44535120453701) (lf 7084333445201925619756) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 1062934733338279944) (lf 16443580645) (lf 16443580645)) (node (lf 3178801) (lf 7674674271766769500168) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3285391) (lf 7674593210272011567118) (lf 1335435)) (node (lf 130303739125901) (lf 7822284261949826400280) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 9298077843139431333934) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 1130504671606538262) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758472331) (lf 14362632278) (lf 7305649325995941199894) (lf 13758472331)) (node (lf 7986372647) (lf 105564793733166) (lf 7986372647) (lf 7986372647)) (node (lf 53332287348809) (lf 9298077853035035983936) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 891820488761327684) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838725143) (lf 1144021519816441908) (lf 8707755005684329529380) (lf 5838725143)) (node (lf 4228243487) (lf 6420241643651337650206) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 1080981565829988430) (lf 15101321375) (lf 15101321375)) (node (lf 8389533761) (lf 7969624018563054534664) (lf 8389533761) (lf 8389533761))) (node (node (lf 123158188507288) (lf 1080987066810892384) (lf 9076861034940148318264) (lf 123158188507288)) (node (lf 57730333810761) (lf 864785691690139692) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 1130494775330652172) (lf 7449927751) (lf 7449927751)) (node (lf 3440955) (lf 8560181037701221892104) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 131954482479139) (lf 9076861011850404134926) (lf 11074084997)) (node (lf 105015105872015) (lf 8855355973274968883224) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 9298239972726016966702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211053) (lf 747687708499165220) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745222791) (lf 17047249022) (lf 7674728322658879438870) (lf 11745222791)) (node (lf 3825639449) (lf 123157382692916) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 9371954901322555981888) (lf 14564368537) (lf 14564368537)) (node (lf 140204310421719) (lf 936857584546742342) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48929945346057) (lf 112155286896675) (lf 9076861023945032040484) (lf 48929945346057)) (node (lf 614467) (lf 7527136360068471586846) (lf 614467) (lf 614467)) (node (lf 843877) (lf 9371954913417183887446) (lf 843877) (lf 843877)) (node (lf 3482023) (lf 7969660047360073564168) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682161262724) (lf 105563317338136) (lf 8781623064364780814404) (lf 1026919682161262724)) (node (lf 100344827939109294114947084) (lf 7896125292435443646508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 1098963530625744908) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457353) (lf 8707908112678497615880) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764852231) (lf 963853888912908312) (lf 7674584206371291693076) (lf 4764852231)) (node (lf 925761) (lf 9371909843336049639448) (lf 925761) (lf 925761)) (node (lf 9003002017000365523092) (lf 1144013269854912564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 882796796832153638) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 810742501865848876) (lf 8707800033984021921814) (lf 1204243)) (node (lf 1564851) (lf 15033172040) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 963886874261880904) (lf 1826971) (lf 1826971)) (node (lf 1108019664322756792) (lf 1044949473161969744) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 101715094462601) (lf 138551552344136) (lf 8560226090190170095654) (lf 101715094462601)) (node (lf 954875284410613892) (lf 9298077834343338311710) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990891) (lf 738675560167014408) (lf 1990891) (lf 1990891)) (node (lf 3162391) (lf 7674584199774221926408) (lf 3162391) (lf 3162391))) (node (node (lf 319497) (lf 8855148807692109463576) (lf 8781623065464292442182) (lf 319497)) (node (lf 44535523139655) (lf 8855446056262632734764) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630630956) (lf 1130517865209397262) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473751) (lf 7231952416195958210572) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286727) (lf 3342691) (lf 7305586271203111387150) (lf 286727)) (node (lf 11745468587) (lf 8264925054926368129048) (lf 9076861048134287851600) (lf 11745468587)) (node (lf 62128917192777) (lf 8855301942174068244526) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 1130522263658627092) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1006739467) (lf 1335368) (lf 8781541973183208931348) (lf 1006739467)) (node (lf 134702591025301) (lf 98967589650476) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 105558351347776) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329300533) (lf 891813891691561016) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 954862087250813074) (lf 95668451000366) (lf 8707691955289546227748) (lf 954862087250813074)) (node (lf 16980123837) (lf 138552693194836) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 9298113888429124780108) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 1071984265065775208) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960965571011592206) (lf 963886881576763476) (lf 8707755016679445807160) (lf 10551960965571011592206)) (node (lf 48933703852103) (lf 7895990184446622285868) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 1098963530357309448) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 8781478916191355863048) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7305793436785970806798) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 9298023787849274884120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 1008901980485697582) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735727) (lf 1130512368188047382) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552835717) (lf 15033720928) (lf 9076536757075279380502) (lf 112711552835717)) (node (lf 11437512784544570687510) (lf 116559910174766) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 53332287332377) (lf 1080969471202017344) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664461493) (lf 1130517868833275972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532423) (lf 107215269249088) (lf 7969930278730879074340) (lf 118208171532423)) (node (lf 12953575583) (lf 9297933719155262193694) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1144037459110920270) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 6789041405042750504968) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 1144037461594194016) (lf 8707755023276515573828) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 8855301941074556616748) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1130511268005314572) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 9076689871766028861448) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 7231799298206673846292) (lf 13221601413)) (node (lf 1071952929991475342) (lf 1008889885857792024) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319301) (lf 7527136372163099492404) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211025) (lf 891802896575283236) (lf 7584211025) (lf 7584211025))) (node (node (lf 783713206178758790) (lf 878300893987373086) (lf 8781532967083465801750) (lf 783713206178758790)) (node (lf 12953526425) (lf 12885491776) (lf 12953526425) (lf 12953526425)) (node (lf 778323) (lf 112155421147208) (lf 778323) (lf 778323)) (node (lf 16577896665) (lf 1044943975603830854) (lf 16577896665) (lf 16577896665))) (node (node (lf 48932092846101) (lf 10939383880) (lf 8560118003799113007142) (lf 48932092846101)) (node (lf 1663171) (lf 8855301933377975222302) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 9298240000213807661152) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 6124994647185017716744) (lf 3227913) (lf 3227913))) (node (node (lf 319495) (lf 116558433779736) (lf 9003056050843736145988) (lf 319495)) (node (lf 130305886871693) (lf 963864884029276204) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 1130485979371716622) (lf 7449976939) (lf 7449976939)) (node (lf 3408207) (lf 8781713103371979554824) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 1134990677303123992) (lf 6789149498030877360148) (lf 10134560903)) (node (lf 12148170899) (lf 9372026936926361485336) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 8855355988668131672116) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919587536) (lf 936839992360697894) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161191059) (lf 918828887084204067) (lf 9076843001849941131286) (lf 14161191059)) (node (lf 1466539) (lf 13690847308) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1008923970718318664) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 1071971070926241872) (lf 1040507) (lf 1040507))) (node (node (lf 12416393365) (lf 954875276826345539) (lf 8781623047872106397734) (lf 12416393365)) (node (lf 1630279) (lf 1134993975838097438) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 828747552714588168) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 9002749773083725561864) (lf 3490073) (lf 3490073))) (node (node (lf 7046750217) (lf 6641602569237720039448) (lf 8781695123058330501190) (lf 7046750217)) (node (lf 43435743043599) (lf 9372080991117006307372) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091627) (lf 1130533258372415502) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359067) (lf 9002839847275296391180) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 7231862345302922264590) (lf 1204357)) (node (lf 8633859947400709554314) (lf 7084360455804573614104) (lf 8781713147352444665944) (lf 8633859947400709554314)) (node (lf 12396716473473078771784) (lf 95662746697774) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298226494919463764140) (lf 1130533258775068692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 13690830915) (lf 8560262109091584475156) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 11543363628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 1080969471201968192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724904574675183108148) (lf 972878684984377400) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 1080959579020197934) (lf 7674728330355460833316) (lf 1237015)) (node (lf 1135012671898681516) (lf 138552827412566) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054863) (lf 8855446073854818779212) (lf 6376054863) (lf 6376054863)) (node (lf 9408965512754617893054) (lf 1108013062084804712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546511) (lf 1144030866671910996) (lf 8560226100085774745656) (lf 10671546511)) (node (lf 48933166964745) (lf 7084360466799689891884) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 698136016963354636) (lf 15369543845) (lf 15369543845)) (node (lf 3522869) (lf 7969876220142187741192) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 7674737325460087685134) (lf 2483101701)) (node (lf 1433647) (lf 954846689523990552) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 7896161322331974303790) (lf 48933972369429) (lf 48933972369429)) (node (lf 1080995317913796782) (lf 1044920335768289302) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43433863667727) (lf 16107044931) (lf 7969741119849947774998) (lf 43433863667727)) (node (lf 4362543157) (lf 138550143057966) (lf 4362543157) (lf 4362543157)) (node (lf 12691792317210438467608) (lf 8855392024062220468288) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800679) (lf 1130531062973005892) (lf 8523800679) (lf 8523800679))) (node (node (lf 963853893275631750) (lf 1008911880586788928) (lf 9076734923155465437220) (lf 963853893275631750)) (node (lf 17114325151) (lf 7527055295275178770462) (lf 17114325151) (lf 17114325151)) (node (lf 6510288977) (lf 8855401042256591503444) (lf 6510288977) (lf 6510288977)) (node (lf 3227907) (lf 8559928836122088685576) (lf 3227907) (lf 3227907))) (node (node (lf 3557138469) (lf 1144046257687216240) (lf 7969930296323065118788) (lf 3557138469)) (node (lf 1053954476615417994) (lf 94563235069996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577847527) (lf 1130517865075179532) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 8781587002582412951560) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7231862348606289805445) (lf 878307490654584856) (lf 8559964871516177481748) (lf 7231862348606289805445)) (node (lf 4362461229) (lf 7896161310237346398232) (lf 4362461229) (lf 4362461229)) (node (lf 134704738771093) (lf 8265006135112823734324) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695761) (lf 1130531060825522212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171593) (lf 963877533244899358) (lf 7969885235038023893014) (lf 1171593)) (node (lf 1007679) (lf 117660629778496) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 1135019264605519944) (lf 1827037) (lf 1827037)) (node (lf 16577667257) (lf 1071965573368102982) (lf 16577667257) (lf 16577667257))) (node (node (lf 10330573028832560988168) (lf 116553870278723) (lf 7969876236634862157862) (lf 10330573028832560988168)) (node (lf 97926681115943860034904130) (lf 86866653675550) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 698134917183275016) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 7674521149379438624776) (lf 3244301) (lf 3244301))) (node (node (lf 1035923583015338118) (lf 138548666662936) (lf 7969930297422576746566) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 8265096202707324796972) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 747682759824424974) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 5534689831825006821388) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 7305739396888977145876) (lf 11208351879)) (node (lf 64324987412517) (lf 98966650126366) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151174) (lf 1144013269854961716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124957392) (lf 1044926383417786406) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1220629) (lf 107213927071788) (lf 7305658340891777351716) (lf 1220629)) (node (lf 2056363) (lf 131955086458956) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 1080987063388209224) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 1107999867945271376) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007061) (lf 1080976068271767619) (lf 9003074048749571244070) (lf 119309428007061)) (node (lf 98531217785703672605851654) (lf 8265105202209998159902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 891797947497889800) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 7674593206973476683784) (lf 3473695) (lf 3473695))) (node (node (lf 3825508361) (lf 7822194189957278826520) (lf 9003074066341757288518) (lf 3825508361)) (node (lf 100949364644900102929465358) (lf 810743595673223214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 698140415546802196) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539291) (lf 8560181039900245147660) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 8560027918612425900046) (lf 1204359)) (node (lf 3020201997) (lf 8855247886883911794712) (lf 9076870070726705397868) (lf 3020201997)) (node (lf 16174948557) (lf 1135002771931070510) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574767) (lf 738675561106538518) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1207006482449645572) (lf 1597518) (lf 9076861015148939018260) (lf 1207006482449645572)) (node (lf 4228325399) (lf 131952938975276) (lf 4228325399) (lf 4228325399)) (node (lf 1777753) (lf 7822338327135587500096) (lf 1777753) (lf 1777753)) (node (lf 16443662517) (lf 1071957876786708536) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080579607) (lf 1008905283517022260) (lf 9002893903664964468772) (lf 2080579607)) (node (lf 8523358271) (lf 139653010145376) (lf 8523358271) (lf 8523358271)) (node (lf 6375989279) (lf 9372081008709192351820) (lf 6375989279) (lf 6375989279)) (node (lf 8523751521) (lf 1099008061853302892) (lf 8523751521) (lf 8523751521))) (node (node (lf 1843359) (lf 1135024762163740739) (lf 8707836081472738623544) (lf 1843359)) (node (lf 44535120437257) (lf 9297969755648862617644) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 698140415009931276) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 9002893888271801679880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 8560226076996030562318) (lf 4630683653)) (node (lf 7449468967) (lf 1143997876692123672) (lf 7449468967) (lf 7449468967)) (node (lf 64327403610133) (lf 9371900848231422787630) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 1130534358420930582) (lf 1974385) (lf 1974385))) (node (node (lf 9961593105864873598982) (lf 16913031292) (lf 7674674279463350894614) (lf 9961593105864873598982)) (node (lf 4362543129) (lf 112162266251316) (lf 4362543129) (lf 4362543129)) (node (lf 15101272279) (lf 9298122889031309770816) (lf 15101272279) (lf 15101272279)) (node (lf 16577880279) (lf 1130534361507938372) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 1135012670153392192) (lf 9002983975657512042532) (lf 13745439023113)) (node (lf 12953559225) (lf 9371729702649489375262) (lf 12953559225) (lf 12953559225)) (node (lf 15101305049) (lf 9298167936022699835476) (lf 15101305049) (lf 15101305049)) (node (lf 3318163) (lf 6789068426640514777096) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 86871619387416) (lf 9002947964452679057476) (lf 125906229502117)) (node (lf 59928820162573) (lf 1080958476085690412) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 1062934733606715404) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 8707836055084459556872) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 83568118751256) (lf 6125057704176870785044) (lf 2617319431)) (node (lf 7583834159) (lf 9371900836136794882072) (lf 7583834159) (lf 7583834159)) (node (lf 9003002018649834406084) (lf 98961281581108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194641) (lf 1130534359360454692) (lf 7584194641) (lf 7584194641))) (node (node (lf 14026907785) (lf 1135014319085289502) (lf 9002902903167637831702) (lf 14026907785)) (node (lf 1548467) (lf 139650862661696) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 123151745400904) (lf 1810587) (lf 1810587)) (node (lf 15638143161) (lf 1107994370387132486) (lf 15638143161) (lf 15638143161))) (node (node (lf 101715094462613) (lf 117660831105096) (lf 7969885243834116915238) (lf 101715094462613)) (node (lf 97926681115943859833552900) (lf 918821190637289502) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 698139315229851656) (lf 1925351) (lf 1925351)) (node (lf 3293455) (lf 6125057697579801018376) (lf 3293455) (lf 3293455))) (node (node (lf 3825524773) (lf 6641539518842936737816) (lf 9002947965552190685254) (lf 3825524773)) (node (lf 8707800064226900869260) (lf 8265105209906579554348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 1130511268139532302) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490133) (lf 6789140486433576091660) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 7305793440084505690132) (lf 13356032135)) (node (lf 33538661720085) (lf 10603839518) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215052822) (lf 9298122882434240004148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 1071947981182058534) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801122309) (lf 1080958479508570156) (lf 8707610890496253411364) (lf 46732801122309)) (node (lf 4362575925) (lf 14362001486) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 1144046255204073544) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703836) (lf 1062968269717995608) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119309428007049) (lf 1144026468625399884) (lf 7969876246530466807864) (lf 119309428007049)) (node (lf 117661100425350) (lf 9298167906335885885470) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315693605) (lf 972862740790706184) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 8781397851398063046664) (lf 3309861) (lf 3309861))) (node (node (lf 860217) (lf 9297933715856727310360) (lf 8781623070961850581072) (lf 860217)) (node (lf 53331750412365) (lf 8855247898978539700270) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 1130494775867523092) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440993) (lf 8707800028486463782924) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 6051198666989325418510) (lf 286725)) (node (lf 3154485291) (lf 783709903281045528) (lf 9003056057440805912656) (lf 3154485291)) (node (lf 53331750395977) (lf 7822284274044454305838) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 1130512368053829652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268778631) (lf 12886237248) (lf 7674737328758622568468) (lf 10268778631)) (node (lf 101716973740197) (lf 138549069316126) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 9372026952319524274228) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 1130538757541249062) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 810743601377476654) (lf 7674674287159932289060) (lf 117110136283269)) (node (lf 8389107757) (lf 117661971955796) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 1144026463994495052) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 1130538760896692312) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 139651063988302) (lf 7674737348549831868472) (lf 1269899)) (node (lf 48933166964805) (lf 7527055302971760164908) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 1130533257969762312) (lf 15638241477) (lf 15638241477)) (node (lf 3211569) (lf 7969822176946659196936) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3309935) (lf 7969741115451901263886) (lf 1597579)) (node (lf 130303739076749) (lf 7896071238244798824472) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 9371864819434403758126) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 882790749182656534) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988677) (lf 14362001475) (lf 7674584207470803320854) (lf 11610988677)) (node (lf 7986274327) (lf 11677532206) (lf 7986274327) (lf 7986274327)) (node (lf 53332287348761) (lf 9371864829330008408128) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547861) (lf 891820486613844036) (lf 16443547861) (lf 16443547861))) (node (node (lf 84023517438318590189256710) (lf 107215269199936) (lf 8781541981979301953572) (lf 84023517438318590189256710)) (node (lf 8523341871) (lf 7084324430306089467934) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1135024762163740750) (lf 17114587351) (lf 17114587351)) (node (lf 8389402689) (lf 8559919828922833928200) (lf 8389402689) (lf 8389402689))) (node (node (lf 303139) (lf 1080987068958376032) (lf 7674737355146901635140) (lf 303139)) (node (lf 48933703852041) (lf 7822284272944942678060) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 828747552983023628) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 8707754990291166740488) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 10200834072) (lf 6051207677487115059220) (lf 13221568645)) (node (lf 131403384938639) (lf 9298077831044803428376) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974708232082422267924) (lf 9372026949020989390894) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211049) (lf 1130494776941264932) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745353871) (lf 774708756708950046) (lf 7969876227838769135638) (lf 11745353871)) (node (lf 4362543129) (lf 131953475846196) (lf 4362543129) (lf 4362543129)) (node (lf 15101272217) (lf 9298239982621621616704) (lf 15101272217) (lf 15101272217)) (node (lf 140204310323415) (lf 1130517868967493702) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48932092846103) (lf 112155286896707) (lf 7231952430489609371686) (lf 48932092846103)) (node (lf 680003) (lf 864777995108745246) (lf 680003) (lf 680003)) (node (lf 876645) (lf 9298239994716249522262) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 8559955857719852957704) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 10201137176) (lf 9002983993249698086980) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 8265060173910305767468) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 1130537656284774412) (lf 16175145191) (lf 16175145191)) (node (lf 3391821) (lf 8781695088973470040072) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764917767) (lf 963877532842246168) (lf 7969732111551181389844) (lf 4764917767)) (node (lf 1369155863667130412) (lf 8855446045267516456984) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 9003002018649834291348) (lf 918833285265195060) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107217) (lf 1130511269750145062) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 8560262110191096102934) (lf 1543675923)) (node (lf 1564843) (lf 16107044936) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1080980466318344264) (lf 1728715) (lf 1728715)) (node (lf 135255501242552) (lf 1130531063778312272) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 119307280507017) (lf 139646433034307) (lf 8781587019075087368230) (lf 119307280507017)) (node (lf 1026932878448541828) (lf 9371864810638310735902) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 1130493675550572552) (lf 1925315) (lf 1925315)) (node (lf 3277079) (lf 7969732104954111623176) (lf 3277079) (lf 3277079))) (node (node (lf 860199) (lf 9297870665461944008728) (lf 9002983994349209714758) (lf 860199)) (node (lf 61028331806791) (lf 9298167914032467279916) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016382146554406048989228) (lf 1044920335231418382) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539287) (lf 7674674273965792755724) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 8781325797102559870990) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 8855220865286147522584) (lf 8707908156658962727000) (lf 15772000427)) (node (lf 12396644407632502292552) (lf 9298023799943902789678) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9298240007368016167084) (lf 1044920335634071572) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033271307) (lf 589891) (lf 9002902902068126203924) (lf 5033271307)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 954868679756546112) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 1130512370469748792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230218758660702340) (lf 107214061289518) (lf 9002839860469435924516) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 139652204838996) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 9371900864724097204300) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443678910) (lf 1130534363923857512) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551960982613777399830) (lf 1008922877850550356) (lf 8781541992974418231352) (lf 10551960982613777399830)) (node (lf 57729796874311) (lf 8264925065921484406828) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1130537656016338952) (lf 15906676901) (lf 15906676901)) (node (lf 3391797) (lf 9002839845076273135624) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3309941) (lf 7674728318260832927758) (lf 1089541)) (node (lf 1062952877763674252) (lf 9371810764144247308312) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 1080959575597367342) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 936833944711200790) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828891447050372) (lf 15033172035) (lf 6789149499130388987926) (lf 918828891447050372)) (node (lf 11437512781245633052694) (lf 117659421818926) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 48933972287513) (lf 1135012667535769664) (lf 48933972287513) (lf 48933972287513)) (node (lf 139104664330421) (lf 972885282054144068) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 711652314142883974) (lf 954870336271843392) (lf 8560226089090658467876) (lf 711652314142883974)) (node (lf 17114341567) (lf 6641611579735509680158) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018385) (lf 1135039055815114830) (lf 53332690018385) (lf 53332690018385)) (node (lf 3187075) (lf 7231763262812585050120) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 1144037463741677664) (lf 8781541999571487998020) (lf 1400995)) (node (lf 5302231115) (lf 9298023798844391161900) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 891797947766325260) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 7969930263337716285448) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 810731499300347928) (lf 7305586274501646270484) (lf 11074183301)) (node (lf 1071961176664260750) (lf 1080947480969461784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112149942421) (lf 864790089736650804) (lf 117112149942421) (lf 117112149942421)) (node (lf 925807) (lf 1130512369127571492) (lf 925807) (lf 925807))) (node (node (lf 9597722761) (lf 878307491057238046) (lf 9002893895968383074326) (lf 9597722761)) (node (lf 105565532881048) (lf 112163071557696) (lf 105565532881048) (lf 105565532881048)) (node (lf 680011) (lf 954875276826345544) (lf 680011) (lf 680011)) (node (lf 16577896633) (lf 1130531063107223622) (lf 16577896633) (lf 16577896633))) (node (node (lf 48932092846089) (lf 5235081283) (lf 8707691956389057855526) (lf 48932092846089)) (node (lf 1728707) (lf 9298023791147809767454) (lf 1728707) (lf 1728707)) (node (lf 843811) (lf 9372026976508780085344) (lf 843811) (lf 843811)) (node (lf 3326217) (lf 6789077433839769534472) (lf 3326217) (lf 3326217))) (node (node (lf 127005338427527) (lf 117657945423896) (lf 9076843027138708570180) (lf 127005338427527)) (node (lf 130306155323589) (lf 1080958476085739564) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 738668406630473742) (lf 16040960235) (lf 16040960235)) (node (lf 3457359) (lf 9003074032256896827400) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 1135014318682636312) (lf 7231871355800711905300) (lf 11208302727)) (node (lf 16308936883) (lf 9372080980121890029592) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 9371864822732938641460) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124990184) (lf 1130517866820010022) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013723795) (lf 918828892922937388) (lf 9076861016248450646038) (lf 12013723795)) (node (lf 1466523) (lf 116561923440716) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1080981565829988424) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 1130534362313244752) (lf 2072827) (lf 2072827))) (node (node (lf 14563877013) (lf 963882476215304259) (lf 9002983976757023670310) (lf 14563877013)) (node (lf 47834058006599) (lf 1144001175227056158) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 1130504670667014152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 6789149491433807593480) (lf 3359007) (lf 3359007))) (node (node (lf 466981) (lf 7084324427007554584600) (lf 9003056051943247773766) (lf 466981)) (node (lf 61028197523471) (lf 7084360467899201519662) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873101) (lf 1071941932995690510) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391835) (lf 7969876222341210996748) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 7305649321597894688782) (lf 1335429)) (node (lf 1417261) (lf 810731501045317656) (lf 9076861052532334362712) (lf 1417261)) (node (lf 12396716473473078755400) (lf 954858784151896110) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007367613317292) (lf 1071941933398343700) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7453250302387237781643) (lf 13691805772) (lf 8781623037976501747732) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 116559775957036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 1135012667535720512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101521842143284) (lf 1044936279022436408) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 17044108140563) (lf 1135014320159031342) (lf 7969876235535350530084) (lf 17044108140563)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 9298167931624653324364) (lf 8523604055) (lf 8523604055)) (node (lf 8523849841) (lf 1130538761970434152) (lf 8523849841) (lf 8523849841))) (node (node (lf 8191210140077751713934) (lf 1008923977362178134) (lf 8707800052675719594040) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 7822230229749414133804) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1130481581190922252) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359031) (lf 8560172030501967134728) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7969885230639977381902) (lf 4630585349)) (node (lf 3154468903) (lf 963853888912949272) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158293) (lf 8265096203806836424750) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144046262788374702) (lf 1130531059885998102) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9961448981879698046982) (lf 16107724912) (lf 8781397859094644441110) (lf 9961448981879698046982)) (node (lf 466997) (lf 139649654702126) (lf 466997) (lf 466997)) (node (lf 12691792317210304249880) (lf 9298113881832055013440) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523800663) (lf 1062957274601717828) (lf 8523800663) (lf 8523800663))) (node (node (lf 963857191877664902) (lf 1008913531800387648) (lf 8560262117887677497380) (lf 963857191877664902)) (node (lf 1581121) (lf 783713201815928862) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 9298122900026426048596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260675) (lf 8781289765007005958152) (lf 3260675) (lf 3260675))) (node (node (lf 3557072901) (lf 1144046259834699888) (lf 8560226106682844512324) (lf 3557072901)) (node (lf 1679437) (lf 954857684640268332) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 972862741059141644) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 9002947931467330224136) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 83567715835928) (lf 8707538824106122330132) (lf 1105927)) (node (lf 7583686701) (lf 8265096191712208519192) (lf 7583686701) (lf 7583686701)) (node (lf 134705007206597) (lf 8855301945472603127860) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584194665) (lf 1062939682415673380) (lf 7584194665) (lf 7584194665))) (node (node (lf 14026924169) (lf 1008913529518686238) (lf 8560181045397803286550) (lf 14026924169)) (node (lf 417819) (lf 123158187999296) (lf 417819) (lf 417819)) (node (lf 1810643) (lf 1144026463994478664) (lf 1810643) (lf 1810643)) (node (lf 16443580633) (lf 1130534361642156102) (lf 16443580633) (lf 16443580633))) (node (node (lf 10330573028832560971784) (lf 116561319460936) (lf 8560172046994641551398) (lf 10330573028832560971784)) (node (lf 97926090784102505085681668) (lf 954849988058873886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 1130480481410842632) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 7969669054559328321544) (lf 3162383) (lf 3162383))) (node (node (lf 126455045701766) (lf 139648178307096) (lf 8560226107782356140102) (lf 126455045701766)) (node (lf 130305886822541) (lf 8855392013067104190508) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 1130494775464869902) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342673) (lf 6789068428839538032652) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 7674674278363839266836) (lf 13355835527)) (node (lf 31339638464533) (lf 105563719991326) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 8855392017465150701620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132506990739664) (lf 1130531060959739942) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 29138736029715) (lf 954870334929666092) (lf 7674593222366639472676) (lf 29138736029715)) (node (lf 2056347) (lf 138552156323916) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 1135030259721961544) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1130538760359821392) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 1080976073842098252) (lf 9076861025044543668262) (lf 12416393353)) (node (lf 98531217821732469624815622) (lf 8855401012569777553438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1130512367248523272) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 7969741112153366380552) (lf 3490079) (lf 3490079))) (node (node (lf 7046897701) (lf 7895981166252251250712) (lf 9076861042636729712710) (lf 7046897701)) (node (lf 100949364644899552838074382) (lf 7822230230848925761582) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307900154029) (lf 738675560972320788) (lf 130307900154029) (lf 130307900154029)) (node (lf 3318163) (lf 8707754992490189996044) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 8781388847497343172622) (lf 1335431)) (node (lf 7315234853) (lf 9371756720948718764056) (lf 9076897092324469669996) (lf 7315234853)) (node (lf 16175079633) (lf 1144009971320029230) (lf 16175079633) (lf 16175079633)) (node (lf 62129856700463) (lf 747682760361295894) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797121270128132100) (lf 14228414548) (lf 6125057705276382412822) (lf 9887797121270128132100)) (node (lf 3825524759) (lf 138550008840236) (lf 3825524759) (lf 3825524759)) (node (lf 53332287348821) (lf 7896125303430559924288) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 1130534360702631992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836387863) (lf 1080962877555081268) (lf 7674737337554715590692) (lf 47830836387863)) (node (lf 516143) (lf 138554572243056) (lf 516143) (lf 516143)) (node (lf 8523603999) (lf 963886874261880910) (lf 8523603999) (lf 8523603999)) (node (lf 8523751489) (lf 1099009161364930670) (lf 8523751489) (lf 8523751489))) (node (node (lf 1581209) (lf 1135024766928781398) (lf 8781623057767711047736) (lf 1581209)) (node (lf 57730333745221) (lf 9371756731943835041836) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 738675560435449868) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 9076680864566774104072) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 8781587005880947834894) (lf 4630814725)) (node (lf 7449468943) (lf 918817892102406168) (lf 7449468943) (lf 7449468943)) (node (lf 64327135043605) (lf 8855401021365870575662) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 1098963531296833558) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480971) (lf 17046683683) (lf 7969822184643240591382) (lf 10671480971)) (node (lf 466969) (lf 12080234548) (lf 466969) (lf 466969)) (node (lf 123709622509721) (lf 9371909865326282195008) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 1130537660042870852) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759301653) (lf 1135014321366990912) (lf 9076770951952484466724) (lf 31337759301653)) (node (lf 106115624304824) (lf 7084360459103108497438) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305041) (lf 9298239993616737894484) (lf 15101305041) (lf 15101305041)) (node (lf 3326211) (lf 7231790284410349322248) (lf 3326211) (lf 3326211))) (node (node (lf 810742502000967812) (lf 94568200896536) (lf 9076734940747651481668) (lf 810742502000967812)) (node (lf 59928551661581) (lf 1135001672419442732) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 1130533258238197772) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 8781623031379431981064) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 954846689523687448) (lf 6789140490831622602772) (lf 4764803079)) (node (lf 532525) (lf 8265105198911463276568) (lf 532525) (lf 532525)) (node (lf 8117540287063797563540) (lf 963869282075738164) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 925801) (lf 1107975678689460260) (lf 925801) (lf 925801))) (node (node (lf 1712269) (lf 1144021518340046878) (lf 9076689879462610255894) (lf 1712269)) (node (lf 1548459) (lf 13690830920) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 131948912164936) (lf 1827027) (lf 1827027)) (node (lf 135256306680024) (lf 1130538759688732742) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10268893321) (lf 131948912115779) (lf 8560181054193896308774) (lf 10268893321)) (node (lf 125908377247941) (lf 7896125284738862252062) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1130484879457419272) (lf 1990887) (lf 1990887)) (node (lf 3326223) (lf 6789140484234552836104) (lf 3326223) (lf 3326223))) (node (node (lf 2617548809) (lf 7084261376612771282968) (lf 9076734941847163109446) (lf 2617548809)) (node (lf 8707854109071898132620) (lf 8855401020266358947884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 891797947900542990) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359063) (lf 7305649320498383061004) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7305658333200028598407) (lf 11677491246) (lf 7674728321559367811092) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 116558836432926) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 8855446060660679245876) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 1130534359494672422) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840614172431630340) (lf 1080971124496269356) (lf 9002758795676143108132) (lf 83418980840614172431630340)) (node (lf 4362575917) (lf 15033172046) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 1144052852273938504) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703804) (lf 1130533263338471512) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7969822186296669536392) (lf 116561319460942) (lf 8560172056890246201400) (lf 7969822186296669536392)) (node (lf 126457193447558) (lf 9298239963929923944478) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852564549) (lf 1130522262853320712) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 9002758780282980319240) (lf 3326245) (lf 3326245))) (node (node (lf 860169) (lf 6641611576436974796824) (lf 9002983999846767853648) (lf 860169)) (node (lf 62127843434573) (lf 9297969756748374245422) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 828743699054944276) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473761) (lf 8560262104693537964044) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 6051207674188580175886) (lf 90119)) (node (lf 3020251147) (lf 7822203197156533583896) (lf 9076843033735778336848) (lf 3020251147)) (node (lf 62127843418185) (lf 7896071250339426730030) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 936833944576983060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268778629) (lf 12885450816) (lf 7969885233938512265236) (lf 10268778629)) (node (lf 101716973625493) (lf 139648580960286) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 9372080995515052818484) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 882806692436803640) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 810731505810817156) (lf 864786796906020910) (lf 7969822192339821985828) (lf 810731505810817156)) (node (lf 12953559221) (lf 123159530176596) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 7896161338824648720460) (lf 16980353229) (lf 16980353229)) (node (lf 8523800687) (lf 1062977065811017832) (lf 8523800687) (lf 8523800687))) (node (node (lf 1302559) (lf 963886874261880867) (lf 7969885253729721565240) (lf 1302559)) (node (lf 57729259987013) (lf 783720898397323308) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1071941932593037320) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 8560117987306438590472) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3482023) (lf 8560036925811680657422) (lf 1335443)) (node (lf 846771849111306380) (lf 8265006119719660945432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 954858784151945262) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735783) (lf 1130511268676403222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758472325) (lf 14362894422) (lf 7969732112650693017622) (lf 13758472325)) (node (lf 11437260579666500304918) (lf 112161863598126) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 48934106505241) (lf 954868679756595264) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443547829) (lf 1130512371275055172) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879251) (lf 918839888039215168) (lf 9002902910864219226148) (lf 118207768879251)) (node (lf 8523341855) (lf 7895981169550786134046) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 1144031961552699470) (lf 14967038111) (lf 14967038111)) (node (lf 7584096321) (lf 6051171642093026263048) (lf 7584096321) (lf 7584096321))) (node (node (lf 319523) (lf 1135030262339436640) (lf 7969885260326791331908) (lf 319523)) (node (lf 57729796874249) (lf 7896071249239915102252) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 1130504670935449612) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 8781541966586139164680) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 10939990040) (lf 6124994653782087483412) (lf 10000375941)) (node (lf 855780147877691534) (lf 9371864807339775852568) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400518164) (lf 9372080992216517935150) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 828752501791981604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96217938911371) (lf 878296495940796446) (lf 8560172038198548529174) (lf 96217938911371)) (node (lf 12953526453) (lf 138550545711156) (lf 12953526453) (lf 12953526453)) (node (lf 1008925627905638552) (lf 9372026958916594040896) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1144050111280365782) (lf 972886381565771846) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 31337759285257) (lf 112163272884296) (lf 7674674288259443916838) (lf 31337759285257)) (node (lf 1614019) (lf 7822284265248361283614) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 9372026971011221946454) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 8781316786604770230280) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 112160387203096) (lf 8707908145663846449220) (lf 1368103)) (node (lf 130305886871749) (lf 8855355984270085161004) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 1130538755796418572) (lf 16175145189) (lf 16175145189)) (node (lf 3457357) (lf 9003056017858387312648) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 1008913529116033048) (lf 8560027921910960783380) (lf 4765048839)) (node (lf 1466419) (lf 9298167903037351002136) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 7822338320538517733428) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 891803996086911014) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 94568939323436) (lf 8781623039076013375510) (lf 10134659219)) (node (lf 1564827) (lf 16912449608) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1135023662652096584) (lf 2056403) (lf 2056403)) (node (lf 134155989614776) (lf 1062963871671484496) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 119309428007063) (lf 139651063988296) (lf 8560262118987189125158) (lf 119309428007063)) (node (lf 1026937276495052932) (lf 963857187447881758) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 747682759421771784) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 8560027915313891016712) (lf 3375385) (lf 3375385))) (node (node (lf 3825524745) (lf 9371657641756916432920) (lf 9076770970644182138950) (lf 3825524745)) (node (lf 44535523106831) (lf 9298239971626505338924) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623630434348) (lf 1130531059349127182) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3211609) (lf 7969822179145682452492) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 6125057700878335901710) (lf 1106053)) (node (lf 11745452171) (lf 9297942723055982067736) (lf 8781695132953935151192) (lf 11745452171)) (node (lf 12396716465226540220488) (lf 9371810776238875213870) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8855504637150434525356) (lf 1130531059751780372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9597722763) (lf 1597512) (lf 7969930269934786052116) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 11543314476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 963875879145504832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781798484) (lf 936849887965347896) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 954862087049461892) (lf 954858784151855150) (lf 9076626836764408348708) (lf 954862087049461892)) (node (lf 16980091061) (lf 123159664394326) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 8855401037858544992332) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443547838) (lf 1099005862830047336) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551960982613777399822) (lf 1080980471888609364) (lf 9002902921859335503928) (lf 10551960982613777399822)) (node (lf 44535120453641) (lf 8855220876281263800364) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1107970729612066824) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 7305793433487435923464) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3252619) (lf 7969876223440722624526) (lf 872488965)) (node (lf 8707709974640019669132) (lf 918817891968155672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8929188018558074372242) (lf 1135002771931119662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203773452463) (lf 1130517865746268182) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 15033983072) (lf 7231871356900223533078) (lf 1171471)) (node (lf 11437512784544570589206) (lf 123156980039726) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 53332287234073) (lf 1144019866924728384) (lf 53332287234073) (lf 53332287234073)) (node (lf 9298262528114529304756) (lf 1130522266879852612) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7895918115861830975622) (lf 963875879145439267) (lf 8781587017975575740452) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 7084333437505344225310) (lf 12819226783) (lf 12819226783)) (node (lf 6510338129) (lf 1144046255204073550) (lf 6510338129) (lf 6510338129)) (node (lf 3195139) (lf 7305550239107557474312) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 1135039058432458864) (lf 9002902928456405270596) (lf 1466531)) (node (lf 15772262603) (lf 9371810775139363586092) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 1130512367516958732) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 8560226073697495678984) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 810737553325326360) (lf 7674521155976508391444) (lf 13221666949)) (node (lf 1071961176664227982) (lf 1134990677303214104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771141) (lf 7822284277342989189172) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211025) (lf 972867689868099620) (lf 7584211025) (lf 7584211025))) (node (node (lf 1171597) (lf 918821190502998046) (lf 9076680872263355498518) (lf 1171597)) (node (lf 516147) (lf 12885540928) (lf 516147) (lf 516147)) (node (lf 679963) (lf 963882476215304264) (lf 679963) (lf 679963)) (node (lf 16577798361) (lf 1062958374113345606) (lf 16577798361) (lf 16577798361))) (node (node (lf 10330428896601853558792) (lf 13086867528) (lf 7305793449980110340134) (lf 10330428896601853558792)) (node (lf 1613893) (lf 9371810767442782191646) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 9372081019704308629600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 7231799291609604079624) (lf 3178765) (lf 3178765))) (node (node (lf 95668720124038) (lf 123155503644696) (lf 8781713136357328388164) (lf 95668720124038)) (node (lf 114912724033677) (lf 1135001672419491884) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 738675560569667598) (lf 15906726091) (lf 15906726091)) (node (lf 3178833) (lf 9076861008551869251592) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 1144021517937393688) (lf 7674593213570546450452) (lf 13355786375)) (node (lf 1089970077883973778) (lf 94568603549726) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 65426915254295) (lf 1008905279020580916) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587536) (lf 972868789379727398) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161207443) (lf 918841537910636588) (lf 6789149506826970382372) (lf 14161207443)) (node (lf 2056371) (lf 117661435084876) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1135024762163740744) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 1098992668690514000) (lf 2089211) (lf 2089211))) (node (node (lf 101715094446217) (lf 963882483530252364) (lf 9076770953051996094502) (lf 101715094446217)) (node (lf 98531217821735768226848834) (lf 8265096195010743402526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 882790748243132424) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 7231871349203642138632) (lf 3408159) (lf 3408159))) (node (node (lf 303113) (lf 774702703623634968) (lf 9076843028238220197958) (lf 303113)) (node (lf 100949364644900102929465414) (lf 810743595270570030) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 1130534357884059662) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440987) (lf 8560172032700990390284) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 7674584203072756809742) (lf 1597573)) (node (lf 3020251173) (lf 7896017195049270280216) (lf 8781713156148537688168) (lf 3020251173)) (node (lf 132506252353741) (lf 963865983540854830) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 1130534358286712852) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1335374) (lf 9076770943156391444500) (lf 1155085)) (node (lf 9002857884217955877012) (lf 117659287601196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 1144019866924679232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549875) (lf 1130531062167699512) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910035) (lf 1144021519413788718) (lf 8560172045895129923620) (lf 1677910035)) (node (lf 532543) (lf 131956428636256) (lf 532543) (lf 532543)) (node (lf 6376054815) (lf 9298239989218691383372) (lf 6376054815) (lf 6376054815)) (node (lf 8523849825) (lf 1071986464089030764) (lf 8523849825) (lf 8523849825))) (node (node (lf 1302681) (lf 1080981565829988419) (lf 8781587028970692018232) (lf 1302681)) (node (lf 48933703852101) (lf 7896017206044386557996) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 698139315498287116) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 8707745983091911983112) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 8560181040999756775438) (lf 1409392645)) (node (lf 3154468879) (lf 1080947480969412632) (lf 3154468879) (lf 3154468879)) (node (lf 64327403610181) (lf 8855392014166615818286) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788341934) (lf 1062934734277804054) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9961593097067773902854) (lf 16912769148) (lf 7231952421693516349462) (lf 9961593097067773902854)) (node (lf 3825639449) (lf 105565196386356) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509781) (lf 9371900858127027437632) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386390102) (lf 1130533261996294212) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 963857191810515078) (lf 1080969474624847936) (lf 8707836070477622345764) (lf 963857191810515078)) (node (lf 532537) (lf 8855220868584682405918) (lf 532537) (lf 532537)) (node (lf 15101321433) (lf 9371909876321398472788) (lf 15101321433) (lf 15101321433)) (node (lf 3285391) (lf 5534689829625983565832) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414894044026257412) (lf 1144052854756982908) (lf 8707800059272789360708) (lf 88255274414894044026257412)) (node (lf 59928820162629) (lf 963864884029227052) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 1044920335097200652) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 9076734907762302648328) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 83567716098072) (lf 8781325800401094754324) (lf 1006706695)) (node (lf 532527) (lf 8855392002071987912728) (lf 532527) (lf 532527)) (node (lf 121510330671253) (lf 9298023803242437673012) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584194641) (lf 1130533259848810532) (lf 7584194641) (lf 7584194641))) (node (node (lf 1712271) (lf 1080971123556745246) (lf 8707754997987748134934) (lf 1712271)) (node (lf 94905178124558540946620442) (lf 131954281152576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 116553870327880) (lf 1810635) (lf 1810635)) (node (lf 16443580601) (lf 1098987171132375110) (lf 16443580601) (lf 16443580601))) (node (node (lf 10268893333) (lf 117653516124195) (lf 8707745999584586399782) (lf 10268893333)) (node (lf 97926681079912863791333380) (lf 963857187447832606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 698136016694919176) (lf 1876163) (lf 1876163)) (node (lf 3211535) (lf 8559964864919107715080) (lf 3211535) (lf 3211535))) (node (node (lf 1035923583015338118) (lf 6346391613663047041048) (lf 8707800060372300988486) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 9298113870836938735660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 828747553117241358) (lf 1941613) (lf 1941613)) (node (lf 3391829) (lf 6051207673089068548108) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 7969822183543728963604) (lf 11208417415)) (node (lf 64325255864357) (lf 10603790366) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 9298113875234985246772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 1062940781927301158) (lf 1990771) (lf 1990771))) (node (node (lf 29138736029701) (lf 963877534184423468) (lf 7969741127546529169444) (lf 29138736029701)) (node (lf 9224227824150015983770) (lf 139651667968076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1144037459110920264) (lf 6241820749) (lf 6241820749)) (node (lf 8389566573) (lf 1044953871208480856) (lf 8389566573) (lf 8389566573))) (node (node (lf 14563877001) (lf 1135019269370642508) (lf 7305793459875714990136) (lf 14563877001)) (node (lf 98531217821735768159698950) (lf 9298122870339612098590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 936833943771676680) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 8560036922513145774088) (lf 3522847) (lf 3522847))) (node (node (lf 7046733833) (lf 8264916047727113371672) (lf 8560262142076933308496) (lf 7046733833)) (node (lf 1712209) (lf 7896017207143898185774) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 1130493676355878932) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375457) (lf 7969930265536739541004) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 9002749776382260445198) (lf 1597575)) (node (lf 7315234829) (lf 864774696171208728) (lf 7315234829) (lf 7315234829)) (node (lf 131956429430988) (lf 7822338317239982850094) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438094895) (lf 1130494776001740822) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1207006484530044932) (lf 14227767363) (lf 6789140491931134230550) (lf 1207006484530044932)) (node (lf 7986421799) (lf 139649520484396) (lf 7986421799) (lf 7986421799)) (node (lf 48934106603593) (lf 8265060184905422045248) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549861) (lf 1107986673805738040) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 1135006073083625524) (lf 7969885242734605287460) (lf 5838675991)) (node (lf 516127) (lf 139654083887216) (lf 516127) (lf 516127)) (node (lf 15101321431) (lf 1080980466318344270) (lf 15101321431) (lf 15101321431)) (node (lf 8523620417) (lf 1130537662861443182) (lf 8523620417) (lf 8523620417))) (node (node (lf 1843353) (lf 1144031961552699459) (lf 9002983986652628320312) (lf 1843353)) (node (lf 48933166948361) (lf 864785691287486508) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 1130493675819008012) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 7674737322161552801800) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 8560262105793049591822) (lf 9463472261)) (node (lf 91277957943849737030778894) (lf 7822338305145354944536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632900) (lf 9298122879135705120814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211053) (lf 1107970730551590934) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745222795) (lf 17046986878) (lf 8707691947592964833302) (lf 11745222795)) (node (lf 4362543157) (lf 116560312827956) (lf 4362543157) (lf 4362543157)) (node (lf 14564384921) (lf 8855446067257749012544) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 1107993270875504708) (lf 17114783959) (lf 17114783959))) (node (node (lf 48929945346069) (lf 1144019869408149568) (lf 9076843009546522525732) (lf 48929945346069)) (node (lf 565315) (lf 8264952079822667284510) (lf 565315) (lf 565315)) (node (lf 15101272273) (lf 9372026969911710318676) (lf 15101272273) (lf 15101272273)) (node (lf 3350935) (lf 7305577260705321746440) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049378) (lf 95667712540696) (lf 8560262135479863541828) (lf 1026919682631049378)) (node (lf 100344827939109294114947140) (lf 918828887218683948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 1071941932861472780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293511) (lf 9002983960264349253640) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543626759) (lf 954846689523949592) (lf 7231862348601457147924) (lf 1543626759)) (node (lf 925741) (lf 8855401009271242670104) (lf 925741) (lf 925741)) (node (lf 9003002018649834406036) (lf 1080962874132201524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584161873) (lf 1130538757407031332) (lf 7584161873) (lf 7584161873))) (node (node (lf 1712265) (lf 783720904101576748) (lf 7969930271034297679894) (lf 1712265)) (node (lf 1548443) (lf 639048) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 138546787237960) (lf 1827019) (lf 1827019)) (node (lf 135256306679992) (lf 972891879123910736) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12416393367) (lf 131954482479176) (lf 9002902911963730853926) (lf 12416393367)) (node (lf 117111747289221) (lf 8265060166213724373022) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 698140414741495816) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 7231862342004387381256) (lf 3195157) (lf 3195157))) (node (node (lf 7046750245) (lf 7895918115857467949080) (lf 8560262136579375169606) (lf 7046750245)) (node (lf 8707854107422429315212) (lf 9298122878036193493036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1130512367651176462) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408215) (lf 7969732107153134878732) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 12080930868) (lf 7969876226739257507860) (lf 1122313)) (node (lf 93089501971846011145191444) (lf 117658348077086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415315) (lf 9298167918430513791028) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 1098969578946330662) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190675) (lf 1135001675037114412) (lf 9076545771971115532324) (lf 99516071190675)) (node (lf 8389140541) (lf 16107044942) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 954875276826361932) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054572732) (lf 1130534362850115672) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 253979) (lf 123158389325902) (lf 8707746009480191049784) (lf 253979)) (node (lf 1035945575395639430) (lf 9372026940224896368670) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1044920334828765192) (lf 6778560549) (lf 6778560549)) (node (lf 3506473) (lf 7231952413996934955016) (lf 3506473) (lf 3506473))) (node (node (lf 7046897673) (lf 7084333434206809341976) (lf 9076770976141740277840) (lf 7046897673)) (node (lf 53331750412361) (lf 9371756733043346669614) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 828747553519894548) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490145) (lf 8707836057283482812428) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p34353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c3f340b1a23a42947b1901702f244ac2368139016205ac83140b18062039405880828fcf44143f387e980da4d223f3d1051ec6208c8828f630fd2015400f8077214a44748958f63029a1f9a3f4d1050fd201dc411c1e721e91fa688290a50d9e1fa23b1c5810b9a198c307472f8b460fb41b940b18e8e20d43b1874d0f4e1f043a488370e5e0d041ba812506e21534058800c8fcf4c943f391310d921fa615091328fcf11b41a0931309621f9c3f48837104620a43de83750a86152c15a8692a64b16142c19113264a44c2232d12d250611923d6c159011111969938f63225a44749a686db0da21b5c8959133226211948528163261a43d403393090f7220dc3d68089005a011495d911288cb0a9498690f488c3118426a8464a69b44149a5d30d2693078487a53478612089a9a2c04101114b8e2d48067034e0d04045823925c61cf439787a7106e1f043ab8375024602d29a1c34706cd4d061b9933f81724cf63ac87baa677154c319533989ca137c247533785ba091a1e9c34707a54cd62438130a667172c2f253318abe158401543d380960f541b243c987a60f24277532f891213ba996c63126571ae42b6532980ba4c22993d12d261a4c8a992c14300b24c92403c837100e153a3d9c035086e4aec347873b8e761eca992c03525764b169628082a647078c87a531388624c4a990c5cd0c1d4c7e11d8620a63b0cfc01a8358a637173431953198cc616ac31953178cc649c295cc34725714c563318632a62710dc21d91132572418a988c21105ed4b1696287aca61f00d495d530d8b624a42985c3470b0a0d9a023c157008e4aba984c3410b4e11ac1ba53078b0a03841a3804b06cd4c16007801f0b1e113c1b35303801e006c0b6930188a2042297fd24f0f714bde3df92f70b854bf626f83d6a5f716cc36392f98ac618e297bc7f510254aee19f857d086e0d6224bc3492575125624a84dd092d4bd603d926aa5e7109424952f18cf6163c2b652ef88720d62976c58f089e4af231bc3470c6d4bae0a1846d14694ba62d3847106e94b9e0b292e580d602221bfc5b900de0dfa971c05f01160032970c70f0c711d664178758a5bf004c007812ca5bb003c097437986920de23b2c8230ec90a6603a837c852b0a6416d8294826b120c1bc4131826a006c09852db835201240de461581ce041a308c6150aa6184296cc5930389113622684eea5af039c09752d581ce04320ebc5bb03ad4b4e194925e8f3320cc3cc52d1884e1a0a967c80f259b20dc41452cb8b520dce1a083729057208c41552c9809e0422963c1ab0b6e15b20e9c5b700da074a962c8370e911e1e4178786a5874adc3e752c1874e0e346ba52bf8416091a3ecc8330fb14af61a392bb808a0d9a33fc56d0de219fc27752b9809e0d9a3bdc1a50ef606da1abc33f06ad0dbe1a0836ea56f20d43db52b589b613b41ec467d8de219f2959c33f0aea0e641ab52b18c66082c17b467d8cfa13ba356c6ad0dfd4abe07381088e2314a41998710a55b05fc18f811b03194aae0bf83230166063a380c6ef065a148438785b30616140438085cd02214aa629092a4a54f1bb428286a10e054a96377832d0e214a8e23b8d4d8e821dc2661cd4d198632fc38a8cc09a9b4a8c6a687191a954a8e38e87231a9d4a865328a670e46289a94fc5070e01044637686ff0e0219ec2c4856c8217042c0098110a53b06a402185910512070a94dc04f06c51cc600687310e5d4a662e983b2870301e41c047698dde1ae438784dd0d051236419876887030d2424685b907014a5e1988712a52b16141b052938b0e1722948c1ab03a94a061a49280a51f12fc372445588961154277528d8a060f72945c3490b5e0dfa944c021025d1cde39b87e909611c4e377871286f70d241bd482d868e06a4028802a890b109427740098416089a000c009000212123afc8370ebd207e41a881e8e771cec41652879bde37b427752858b2601441b247938fea1eca242c0fd0f2612c21bdc48506f54a0e2d7927aa50312141bf4a33887228ca3bec0e905ed1cfe39f877c812b061404a527f90461fa293ec34906f549ee1a4837ca4f316f4124526b869249aa930c32906791db6930876ca4ef0fc493ac7430ee549ce3778710a4e31734318526f8e422d32936c6ef03ae16dc2dd8712a4d716f41be52698b760752933c1ab03ad4996076812ca4c7039c0965261907a1fda92fc20b04994976281845ca4b729ac3908a6ca4b30d241c05257869216f41c05255835616f40eb52538f5e1d4e41787528f9320f43e4476190461d8240cc82f1031491627f83d88f2749143af47458e8a1e4a928c6ed0e01493e41b87ac8fc3206441787ae8fbb1fdc3e6c83d0fb91d0e3a187cc8e831d043f0477b8f661fd43bd524d8a0e0f7a925c3092471492625892478f5a491641b87e68e1b1bbc38652438f5a20dc40752418416092291fc55d0ac618c291ec5510aa618c291dc1ad035e0bda91cc20b0459201618b88048f1b20e43c6523786960d342775235884611da919c285245d48c61a485b500f20df2917c20b061a0bda916c0f302a1201613482aa8c6f163c1b346358c6a156c31b472d8e5a20142a74781904e1e02915c0e7005548a6212845ea44f20f43b65225907e1dd64008774907720f441d5223861a08a2910c3af07ad487e2ea82f109dd) (ReplayFast.packedGroup 6 0x4e2e2948194a71314842a05387a2060e2c8835383a14e0e2c851538181624e0c03793809c9b392c72684eea70b42a41c690a2a70702c493e938182ee209a9bfc06307ce3f64878936b011602dc9bec7570eb2493c3dd937b86ae150c1b953798cc617229bbd0f303c2440a9bac6d508c54dce80a8383202549b6936801300d60574099537187ce20f29b7d01b03ca403a41ec83d220502ee031935d0f761d6411c80baa6db44840f290f2a6d73f641dc90f0a6d344041dc8fdaa5534aa4890839922214d9e1d18397222d4d961da840ea6c716741b953618b6a49629afd109071a440a9aad01b071a4052978d01b0732404a977c59d0cbe0dcc9618412a5d340641d1901aa03b40743318661146d49b6035926ca5670ee495952b98dce19ec372501da03a3f72954c38d0706445a936c15d0111487e2c58364a03b08ac891821f13dd20f60fd9120907307ec89a48378b5649c241ac3e707ca4072413c827223e0e3489a483383f6078487c482f8b6e499a3b0c761223e0e0c88a4761872e0e2c888400d8ec20032413c3a30716448222bd23708ad202e03b9354901301a493d47b3873e1eca402c1ab24d92006379921e83ab0d1c0ea47ff8c864ae23fac34725e11fce1a092e88d5b1bb435647018e024aa20c4c17f0311063e0bf818e836f06940db4353867e0d4a1aac33f06a90d6e19f835a8fe30acc402419182fe06420c6c17f0319062e0bf818a86eb0d041ba47098dd61c221b8c34106e10dde1a083768f530e74977479d8f521e723bbc7a90eed1f6e40087fe8f4f20043ed476b90021daa39ec7a70e791d763d3875c8e9b1e9c3a647398fea1ce23dfc7f50f7d1d6e3fa875a8f8f209c3e347c3904e1f0a3c7c8330f1d1e8e41c87a28e6b20e439a47c590721f123d2c83d0f491e5641e87948fa720bc3e94751906e1d42395c8350e55153e405854e8fdf20242a744d18fe613423f6c7ef09a11fae3f884d08f4b1fac26847a38fda134216bc7a505ad1e863d182d68e6b1e8416b400d8e6a0032399c73300191cae395800c8e731ce4006473d8e7a00329aec5a900ce0f9c1b9535b8b6a0de2397c0630e5d0dfe1a4837ea6530e4c994429986920a6296cc1a925b1074e0d581d2a5a31bc496852cb80ce4b2a94cc34b25314a7e376929ea557146c955529b868e4a6a1bdc07906f54a561a39294a50301e494053598b624a4a078c18301e11a0e3788682842706b4109470b8dde1c2a387c6ef0e1d07460d581d087670d2c1d941c5835207120e1c1a9038506fe0d481be838306a40e041cf8356073a1b1c34706c50da61a383688bab1bcc2ea46ff8dda1bfa37ec6ed0df91bee37686fa84df06bc137442f869a10ba0dec1a9037906560c081948e071bb43814365868e0d921b0c34706c14d5e03b9268a50b01dc98647118dde1c4288ec07b24a9405e1a39284879f018c033900e83ab0f3c1b240b1816244740ea8063202d4d560d58131018a073a7b1c425091d02c67b180b0a6a718ec31853358eaa1eaa80bd335202d4d462a28620846302f4015422b84560b741185247a576491c25a534f8c7a170a7b1c5bd1ec64d2e037927aa5df00ec977513380de44c62da927aa25f1734305512ba5fe0dca1e9c58b07a5444e0228088a20b01b493450f58082285a852c3b107b920c6036817083ab0754058d0f503ca02c235bc04525cd0756058911d0b3a3d8c036926922664294895839108d64c243df87f5102620c47b1806d24d244cc0d580b103aa16dc89786450e0e170c2a386b6a14b3d8c882806d223a02c40bd90a5070e02240229112a14b441488e8f6300da49a489981ab016216741a0934b214a4ba43df87f5102607542db9131225d4d2e7b1817b00da06ac058859d0682073c0ea85b7225e4d2c23383750f7e1fd440991318db244c42b9934d8c8a170a9a5c2330262061c06290170e5e0fb43dd875901754d262929296a68b011450bc06d0111285650b836d1429441605881fb22094cd60698f62a65f1d2404147b78f6e20d43a3813b01054c9e0d585bb03a14c963db88350e8e020a934c1ab24d104d62dc81348faf20e43eb52ef867e15d4977512d868244b222bc67d09de03bc217444d88ae11321acc33f06b1075e03b81ab03ad3d8e7b181fd016144b62368374a0c7173c277437d80f6495a058d063225a02c42d7834903c60df47b1532382de4d12245c48b265d418e89680b10b5e0d2483190f4a5d7140c22f437d80de0df2831c07b06f920a602087e982d20222058d12d25d602c47b1806b00da429487a87e9105244123f4d2eb01621fa47b14367a6761722058d2eb001e007c88e80b1225a0e4c1c4912b22261b6c36786d50b0a1e7c1b39105226644c48318295098612e40a3827903ce285c87a847100ee429240bc837102d4bae88e80b1225a4bac36d912b07260e147b19113008a4c4e0ba8088a5d744149a5912ca5c715f421e86928eab20d43aa4821905e208295cc21f0af20ef499947e782ce4cd20b8c17126891e7e2c2879e8327064c097479f88a24ae2232c83d0f3e0b5a058d12d08ca02c403d807921ea4294414806f00f63d8c87a81e7220902c6232912d0fce02c4035806d214a43d4414c6d1054a44ca411c0e5006e4b8a058d12d08ca3d8c9918f630fce447402a807700e64294058882322561b4424a92ea9047)) (q (ReplayFast.packedGroup 6 0x10f405c933506a91dae1618c5a8a63440409e905e8a5b14c429691050dae11843b59065227a44ec238843d19c51dae236813f19c610dc834452d904e417409f9106881b017c8888fdd20c22524045910f0dae02e48938757087a15f4927835a86e3428c8508fd707ce018c04583b926fa02e208ac0b700da495c092808d24da02c408a805f011200b4022803f00820dc41f38a31081a14b4882876b0efe3f8488b913f07721fcc33092c3081d1dfe2ce865f06e64adc40686d90b8615cc2ba911a8ed714c43b59135027e419a3b5c59d0cbe0dcc3dc87bb249e1f4c209857502320d642558fde8a63417c09f91148a5b44247ed8531220110360fd813d20cd0dc602f912122223f74830833f02320ee404580e50f561ebc3aa872b0ea621544ab809d023a094405a4201820203c208cc0392565045603692570112011401f852c816f49b450a80b7200e403c08a86d1054a408208ad00f03c2404205dc6cf203102de50a85c1024a0234936807f016210341a083e700c602ec84e80d91fb2022c3ea82010efe1dac5188115016e1d5c3ac87bb06e60dc42a6846d02321cc401b8154822b022c03183e70682045408e895706e21ee43dd87310eb21f4c01c80b921e209649b28dd08fab3f64045806301620f9c1a08a31028a04f487b90ab20b502ee058808d24da049420683e70faa02ec091811b146943fe2be83588fab4d743dd875900c60f9c11c80b9011603647eb440d811a02c49368125142a4e3c851840d224a44a406c911f203a05143ea9102a1fb045405a440d942a4e3c879823924da428c02f80b1024a44a406c911f1fba022c88780b90eaa1f3c299840ca1571e7c878936b007219849bf840f022a04743e889570e61373608f811b16ad28569b78125011a49b4058939101b228541f3936c942b254402f936d107228546e690f91fb21674045865f06e61eec3ac87d3016e02e4207811d04a20ed49b583bb19da2edc02290fb0bf60d926e6c11b0175285651a847108da373450a90f69b9b28d409180ba942b1b4c87f4949a20604f4830484d8eae02e2413c13d028a4192092c827024a0234058884d0db6209c058808d024a49b4803884d271e4dcc3cf900525da407c80a9011052a04f413c8a14909b4d546e692f0904f209c036930d104e01b492b808d0162444c9544827824a209c36d80b1011a04949c8882724da0364855912907060d0402f894921de43c47ec92ed0b0a1e7c04590fd257a416c14a843101ca00dc09e827901fa21340064949816204949c8882724da03648559129225607844a4512b81620f9c1a0879f034e017c11c81e11fb6417404580e5006e0a6e14d80b8a2531b6c9bb475d8eba02e2887c3b50772374488850aba13a078436d909e9ba30114419c58506c9209e9c8812524da02c49c2805f1ba242ac419935f01b2209c9b6808b047207941f380b90eb21eec1bb84710da644fa855c59f0b5244826e8d0f3071a43e2413cfe1071a3f72092c08d0162049441392e920324e3c1c59014824b4d140924827816249b46e89391104e4e0c02f80d9271a022c36887d507160f9c87b913d0b5208e423890a981724cf41bb47d58da243cc15291288ebb10443ae87d49ba302c40469387024a37360228cdb80de022266cc4712279333e853846b2155254684e81e5215125360918c169293440c1c19100811b03640464943824630a241ec4dd0a8120e6419910903ca43ba046c17701191d9621e8ccc8e67150c1ab429b8eb21cca046c08d24da02c4092829b1fa2404c803901907724dc480a846d199e05a48028439107a338a259c0390b3a4acc97f8374853702c4046812524da0a6c9c781691072017c259911f222a3f7c832834107ce00e404583b901ca25243988733033a1f443a98765191512ce02f80b1096644447ee9061067e00e404583b901ca10e41aa87ab0e56250c4a8883d8a06117427283d89073428c1f39397033e336a3b2c40f04c2027214dc0b1011a0494936829b0a5a1d9488f83e710711d96259883c8a6300e4959859d225514b67eb90a9214642842ce83e700c600e489592b289670f9c2368cd8886711b4237912886ff1f4c3d7429ba4da01bc1bf925702ea0a6c219913f054a43e2219c433221e0a94877443383d20a8487f429ba152427c0f4909c824b1d84037928b26ce44541cc9134811b05dc936894d200e3f449c080b12032023480d938f202a11b40ba901119b220d42d5939303c2403a046d0071b9a374409c9371202a0d04032846d0b3a255c1ba87b90f7a1d9493f84b30a5a14c40b48175200a40440728037024a1cc414d84b1011a063c219877709a14dc6803806f06fe495c81082a5201d25360bb9371270249b40588169129a0f9c66c9395033e336c9cb846d08e2419489e88230b5a4e4c87b53978a66429a4a6d3710b0a4e3c022836502d205d41da938124da02c48518fdd2206418402f808b01ca00dc4a691250b564e4c14e90f2a72701b4948494d929a2524398819d0fa2322c131840ea6e305dc0ba9391270249b40589371107305d466c883d272611b441c9106a72b3f5c2368fde907b05d441e5393a15207ec84f512587d20f9c892445988b218da9c8c06f24f94e3e037928aa70302149c0538d9fba0e2c7ef5381a7024c340bb9381251602c40ba9387a70e4ddc1c581e121ed) (ReplayFast.packedGroup 6 0xf0a9cbc6a30dfd4e562fd85ef0ad94dc6188937081430294050538d88d60fba050c0a100554e1e26f83dca70b082c065538387b24e062c59342a6ff0c449bec5010dfd4dee1d683bea6ef040c22f53738f321dc29b8c50126b94dbe2c78364a6db16dc0e8536b80e609329b4c51b016606429b3c2270b1a070a9b2c42509210fce1d683f2a6bf01cc015521b8aaa486a9aec5ff24a14d5630080a904594d1693a83f2a67f16e41bc533d85d608a299ac42508b54c961728228a5ff178458e52f1823e0db423d52efa47a4ba62d585c8a5af010c04452498b2206fa915c45f08b64876027921ea437158c3055219809a06f290ac587037d482e0ac92d6a3eb052c21c803b24920d628e8c58722eb010c0e0514380e248aa894c3330a521c3a87fc5210e1d400603a91309f9f199c2e44531887a43fa02bc057200214c4417c073105d12062c9848080af015c298d1750a62078c7e740578a623f3c02b9129243207bc8a151a3809a48528a1d359228543b603b9290a13701342c8828d0385410e3ef8472a03f012c1b1501d8b2601441b440578c76410c80091292432199c905805726191d7e0b5810a80af40748d1928521da486c2988fcf00ae003c03d91f5071e0f9c0f79143203e161c90a81c30106426c13882890e921d2c072921d0ebe1f4c07e840f086210f41da836923a14b0e073828702191206028934288fb120423e84eea5670ed480b41d58b26075292bc53f098d494e2c281d488b3013c22c41d58096075290dc5311f9e00b401980312286426c90ac587227f0a1c0e1513d80f24a0a896c3af0ba944ae2d785c8a24b01d49415001a00244a490c800f0a623f3c0f1930d22e940062988fcf2002449489591430b0e070c0e085311f9e417c0f191750b620742895c53103de3f3a80fc5311f9e161c0e1912b21da4a1480f512b8a623f3c0a0813b23460a1c84d51298a6207f47e7512583fa4862371c02f0dc5443e2d1805d005e0f9499283728dc7015c37150018a623f3c80081ef228540062988fcf203a468c800901f83c645d280ec53103f23f3a800d21b2002037490550018a623f3c0fe92190b0e4c3494281c300aa01ec03990ed050e47d4821909b071e00c409d86e3a64a1cba298c0d9203e1b8c88791a302f614c4022808900da45d40f286db243114c6800901d21da474419f80390772034c821808b00be4494037806d23ea45d41c183e70a61449680e90ed20021b8c88791a302f64c8c044909b008603948a181a504361cac3a7809ca03b1b8c9738043203a450a889c46706ed443e88781e122e9443e85081fb2431440e3ec87eca1e316440e150ab82ee0222810c4d309251dae2a8927a8dc71b8c3b590212431417e1869238a043079497a91748ed733643714127824e03c2371c0d920be1dac8a1804320021b8c0e1830d21551b8e90a91f5204248641c8859d0ed6450c02185930b22474490e86e300724aec3d592b70ba2428c87650aba0be48e48109219213a07948ba509d80da073a810d05f23ea1dac8a18043242a161c0e1830d214245d42d4806720420e141c591d12416405c06a80db0836106482190012472172411c808b0b56486c1f680b918561d6425187bb06ed4086810909d203d428e0358163011142763b591430086161c0e1905f23ea06a406c909ca14301b4986509d87ce018c1869001045a022c175820d12ae486c2d585c90c763f5c8e88347268615b4834c6a925a1417e8fa876b2286010c90a80d301be0364821920b2002018c1c583e720be4864830c5870381417e2ce865f06e63f5c3dd91d10fa64d9480b502181a6410a3b5c76b203a43b27edc0d907b91dae06c876a8fd30f9c977476b81be1dac0d89215200208ac10d87e9213604fc7ed817503da468a3f4d20b204201bc02287e8a043044c90a91f5092a11b41c58bb69fb7482c7ed89ee8ed7474401e857f242a034c06f80d92086482c800839704360ee4045876aa03f037c905501d83e2076490c928522e94056236838b06e9404e2c981c2a00f0b9411650058b2607023dec5d108da1cde39b87bc9fc3010c0de4fdb87460e2c90c91f519b301bc94143e18f2e0aaa1edc3db09ae0f82118c0e704624b5a417c245105d333e667846d19b11746032912c84471a5c2b64091844617440484fd780720ee450a4fd18f461fe250ac40f0fa21f3c92792b726f5255e031872f047a4cfa4a4c80f0b85215697b83728427156c30540918122084a219c4332145209e92185c28fab1aa422d437f86fe04623bfc579011600e410f876b813a494c1ab4531847201840458039077202e43ab87550ea21f3c04e825f081d14b60c384b38a56068a206c5010df50dc62b8865325ed04962b886530b85045627e845c817710c408540b789fe0f5a046c0b124da023409280b700da495c08a9007202a0194044802d008a00fc02090131fa240141dc8371203602ec29686d5203e44142be843d20420d6c97f87f2817728d4238846d017640821b8c065096611c49349020822b02dc0369257024a023493680b1022a16c40449267005a011401f804104660dc420683e7224a418480e8949027e1b6c88f440d816249b409280b700da495c0468115011200b4022803f0b62499c1198371008228c4206852d0daa1b6c02f823301620a54298876b1fb64da482e910d0116))) (q (q (ReplayFast.packedGroup 6 0x23c436a8d971b52136c2748db508ba10e45e04dc39b2e36a426d84e90cce4a0c6d686d51b6a117432c8385087233925cacd971b3a36a416f84db05da13a46e1829708c62e5240dc81b100207f46db85ab03c64a446d04e7f830a0604065824503c6368240dc801118a206c73f92a703fa37949f1824527eb078c73952a783fa3b7c75880511e2f07bc7284edf87121dfa73fd13103fa3b2a5f3cbe71d860e947634be7871e0e4c76f48eb876a4a5416f84e305ce199c36b86c9254e0cf4387865917ce2eac38c8be89037206c03f93dd043e231416f82f1045a13b40c184db09d20614416804d0b0e0f7c0fc88eb279a118c0f18e631bf239fc1de843d178123ae0f18e609037206c400477f877a1dfa40dc5ab2521205617684e924d24ff2400c8c5002a005c16f82f1045a13b427182e709b60bb427488011e2e09249fa81ef03fa07e447588151cb23c2c40d8e9a91d70bb42748d9d1b6e369440dc5870b6249a49ff481589b613b446284e309d2200417882e71e2e09249fa81ef03fa07e49fc83df0c8609340168015002e0b7c116821f102a206c47583bd224a3a8a475c21f1521206e75883bd178e035c3374815902a3ac42bc87ff077a0e243c9c81b0f260d5a40ac5a30682087c2e585b127f6391c74385870af21ffc1de856d102a23ac33b872ca7f716c417684e9250a49a49fd858727ff15b49fed3cd0d054fee271836b09d212647248e1b1cba0ef42388bc2a7f3005400b82ed09d2014472893fb1c8d4fd617882e71e2e092426d84e309da13a440088c5002a005c17693f527f20d3c9f781f103da35fc6b593fb8b621614934856d0dae1a0a9fcd3f51aa6087c16f82f1045a13b426d83df1ade4fde1de8a90a7eb0bc41738f1727e7034c1264b95887a09f45ca53efa7de01440228d62a7df35bc0218e48a7bf060c0c08139027604b470d4f179e2e4f7c9f793f09beb013c6fa53f19ac64f740fe92670b6239429f7d3df1e2e4f740f781f124ce16c46bf53eb81ae355a9efcf1727be36740f881d91b6e4fa46d053df89b613b4462804507be0b7c178822d1e2e4fac9e8804527de39241de8b8504764f7c72153ef808a07c40ec8a91077a3ac49f48e62a7d739640f881d927d54fb606592869e2f23140218f171b0e078c0fe93eb9cf63c2c9f4c5b124cd3c5e26d84ed030a060c41683df118a010c16f82f1045a3c5c6a981e31b42499c2d893e183fa36da78bc1850302087c78b83bd170a4f7c06593e4a7bf2e1427182e724ce16ec3898bc90c3e2efa78bcd6f03c6398c93385b111db07f475848c585be0bc411693d31189231e06b824c918b231416f82f1045a060c173818527c24f4447688c7049a09240d5802b068e4f7c1a38dbb1caa3ad41dc8ee701aa23860f78d82918f4f440c1818511c2231c78b823b1cee06ac015855f24cd231e47081850302032c0c1818527ca06ac0158347118d4f469f393d11b754f8646282df05e208b4276818305ce136c0c283df068e00ac0d5824927c64f9447093e727c236ea9f3c21b043e39529f2d3e5047a08e473d53e589da138c26d84e91ba608ec94353e3830a060406553e19b42364c6ce8239043a23829e9c183030a4f4a9ebcda103b207946ce90611b6d4f560ec80b0918b4f5416f82f1045a060c0c288c5043a087c6ce93d3838206a42ab802a918b0b7c178822d27a64f549eb84db09da0f7c46288ed27bf035c47848ed8306061447688ef005523c647883bb076e36a2478cdb1077a3aa2462c2f103060b9c0c28181048e2384463802b11e223149ef88ec918f060447988ef118e4f7e0598dd9077a364a9eed3dd03b207bc6b353dd9c86078c6b153dba7b607c40f28e42a7b739440ec8e72a7af0b7c178822d030a060c1a3802b0ab24f4c27684db06ca0f749eb85610ab207c40ec8fcf1ce54f5e0c28183105a390c06b818503060d1c015882d05ce4f0c6e7823911c14f5616f82f1045a4f4c0c181851cee4f5401581a927ad4f5616f82f1045a4f4c73b93d527af076472a53d58aae07029e9c4ed0306136c0c281ab00560d1c2ab83df27a636ec9ea81c11ca94f561a38eb50aae16dc10d88ef07723b9c9ea8fcf1e0d4f561a48ecf068e3ad41c388e8a7a7136c276834707be4f4c10e88ef27ae4f549ecc1f11b6d4f5626d84ed068e0f7c10e88ef27ae36a41db93d51b614f5e10e8347077a0eec75481f11d624f56333865911f94f4e2ab834727a6087c47783bd038239229e9c1c11b3923860c1818511c2237c01553d1843a36729e7c11d03151ab6282830f0d591cde235873726114f3614481bea79718a493d53c98bda17e42b653c78b16162422d53c58de6174c27753c3835a06ac12353c1868e0d2c1eb43c389e60f0a9dfc5f70bd615b29dec69d0d5615b29ddc50b0a1e32f23f1c7430fc54ee68da8faf07124752990c66526414ede1c1839b1f01173e2e783b28887108c2508442a76b0cc4127c6bf0a4a1c3a125c24f05ca092a9d9c6bf09254ec62fe83d6a75f18ac9d453ad8d621c3a9d5c52127530cc493953a78f2a1e2a9d2c50124a14e8e1859250a743135424941918a3a0c9c35a8190a73f01cc0e752638b1a070210bc21704fd489603b92628323048c384922503214e763518290a73716340df47978e6a1e5c153539985061e2c3c884650f4e133c22143c3875a) (ReplayFast.packedGroup 6 0x160417684e90b9a15b436b86d10d05495609d8e389d8f1a5c37f48eb84362ec240ad2830b3623aa029cec70b36014c6bf881505e20b9c93c824d03c649547394ec78b36014c7638ecaa54f07e474a4ec78b36014c6bf88151e1636dc7638eb10712255c06b8de49d8f060c0c28b83905a3c5a475d3f51afd014e40a808705e20b7c2c0866900a6089c47585c91b0e06140c1882d05e20b9c2d885af0b5a27c46b38249009a08ec5c186db25d12e0e6ad8d8f1ae635bc27184db09d235ec247845d087211ac61948eb9706035c40a88eb0b6216bc6f6c1e31713368473d8e6712ae374a5c1c18503060b7c1788053044e20b404386690b022e0c8958eac97070b7c1788053044e021c3348185030620b42c086db0b9216bc0fc8e8b07123a1a463c58105be136c2e4855b254d15ee01780351b51014e40a82f105ce231c02980870af62e249f481e303f24f7490a82c71cc1014e76393e3102a021c2bd8b890cd2060420c92830346014c6f68b8304be302a6f6c25d171e1c9c5c64053830606149f281ab26b237b4129825b11fa014c5dd4deda7ca06ac0c0940d04aa2e8c592861d016637b2a06c183030a24e4649805380563ab40b68052a80307bc0fc8e469d8f021c33485811d8e183a3bcc64d183115ee334858109b613a41e6921d06c218443bc857a9713205404385810cd22e243068ec78ab617225c4cd6f1b0e19a42c082f105ce136c2748ec7261a359c124823b28024f348d18d8b1ab6118c21e8b8904be30daa00c669261a359c11d92e99ad60b7c173833d0c9a0cdc6054ec785be136c6b181ed1ad61b5c37f4815810e173433292e928022052756cec707260e247564ec79d460e7c7635409806600bc6ce54018b0218342d582df09c60b9c26d86310dfe1b243874815810e4ba42cd88151afd4ef69de86fe902b17340f181ef03f239cc7288e95035616dc2c693d3102a005c2b652e98b364ba4a0094090b6e4fd2a05d2b708ce4aeaa04c1e3252239caa03c6652635500e2d58630a80316ac043866505be0bc4113858d0b914ba62cd80870cca0b7c17882270b1a4ba46bf45d18ba20e249748eca8ba34ba4758459b810e0bc40c182df030a166ca0185d1280220b411393fca80344c4a0283a1072a5002a02cd73070e35ba2e8d4030b3650146bb838d0ba235caa02c59b28060e9c1ca85d11d85500e0fe93ff0b360bc40c182e7030a20b40fe8d6f070e35cc93c824d03ca49546b3527985e20b9c0c28181019649e414c459b83fa166aa00d1311d454ff62c593fc8ba34004070459b8ba20bc427182e71af6500c6c394050692166c06b8d57049a49cc11e8c1d0e0e04d46c7459b8b36500c2e086728b37500c6c38649280235bc2e88d7b1aa6501c2cd8d76a80f035c6c382f105ce355c126823d18315016a018d872802354c6b989571aae035c6b98d871ade354c27684db1aee0f641dc83e51995255e04583ed12ad500e04385cd1aa650046b785d11af6166c6bb866509c60b9c0f28d670b6e49a438786308b3719742ba8119249e203c2e185970b3616746c78d7309064962a00c183030a50022e8c183030a17440fe8d6f280320b49ffc1f11ac518560278614a7fb0f3499052bb80ba0dd22e8c1fd0ba11ea60c1804d021117462ba8d53007207c40f28d631ace17443d492bb1ab6426c6c545d1a4d2363c2cd849b09c613a43d5924f256e203c2e186491b0e16dc8768d5f0926174492c8d72a7ef173496347b78f6e1fca9f7c1b9044d4fae0c1816d02114cc62c583cd06c94a9e6da860a91d723ac0434dc38cd217226dac6d50dfd2e5635086fe93e3060c0c2933091d719a4470c5810b911ece2be87b2918b1c1c66a48098492032a3bcc2df09b619a41e686d50dfe18422bdc6a108bd021e46282df05e208b427684db010e36ec2bd83df1d6a1de46c1804327a2202476788e11bd2035477383b907062ec2470c0df1d9e3b9c1c183e7176520268988087118a1de46c180431caa0bc417381d903e239dc78385b124ce2024126481b81be3b9a3bcc0870ef220060fe8f068ef3078c9868e768af7014402288e11ca9021e46282df05e208b4400881b0af61de426d804509da0f7c5ca821f27ee13a426d80450082117410f8ead01be23c45d88bc1095a021c4f847798af60b7c178822d118a200440d8b95043e36d43bc83bd27de35bc02788eb03e235fa475c3b509b613a494a88eb08bd1de640d8801118a0b7c178822d172a15ec6da91311ae635ec10f802d1b864fbc6b7804f1ab64a9c3bc875327d64fee045809c9b8713b426d834f070a0f7c5d84db59af6087c16f82f1045a13b427184db07ba35dc1dd85410a662f122bdc2df05e208b4462880110362e5410f802d09da136c6da8dc307ba35dc32d83bb01c24fec9f78d6f0af6013c6ad8bb120024a9c6b98779071a20646bf85e9252a113c37b8d8aa7f7087c1dd8bb120020e0c6b94dc390360b7c178822d118a20045ca821f09da136c6e1834f077a0f7c5484dc385be0bc411688c51002206c6da8b95043e00b49f78d6f009e356c95380d71aae022c6e153f983da07c46b586db1afd4a9e2bd821f036e07b40f8827d1ad635fc36b8d8a9b871de43a980989b6b2e5427684db008a0f7c06f8045043e23c45484b9589da136c6a98045008601041ef93d11b3a07c46db8b951b86)) (q (ReplayFast.packedGroup 6 0x103e0c18185068e011401543cf9cce0764726405b86aa016c6d081d91b39016e17382f1081e091c276859b05be0d54113805b00a6021c26d87490f520f643a583b911d6390c1e78dcf0b520f9c045823926811ea617382f1048e1d240c18185008a00ac473894b04360f9c6e74749830606141c1874b008a27c401585670e924c549f288df1216086c41a474b9c923764731821b07ce08e45c3474985be0bb41c6838b2702394477b844f08a2086c7878e0d052e09f4471459b881e166a3a3c21b1c91166e16f82f106aa089c04384ed09b60d1c1ec805b05ce091c2cd874727ca1d8c9ed435580b6014c04384ed05e2060c17384db030a06a4416804307b227c40158355081e091c2cd874727ca4c6c31d86630e9239cc6e98e63071a0f9c0318fd68e9308e40f28de48e8f242448683b907ce37622cdcda11b2615ee1f382391219103e069805286ab0d240298dad1d460ee406983491cce0bc417382471bba08e448441b18352010c015405b9cd6014c0c184db09d2061402d81e503b2078477180b11d1e06a4416804323464a740158ea91c0e3bbc231843d122208e404fc0d31bc1016e17882e701a6091a029c2f105ce06140c08053013e1d24029805b1aee2054761857b0b362e0c02e8183030a07bc0fc80b11d1e20b48d1928524d23aa47038e2d1de60e243db409f80a6016c6bb80870b3620545c1866303c607bc73593590161016e0d8857b00b6166c02988151706021c20783550e8e0ee46d6809f025d1d1e75183e507ce3ae46ec85cd0cc616ac319824503c6398a1aac05b036215ec2078053076a166c40a8b83010e13b4178818305be138c26d84e9030a20b4113876306aa0f940f78e58825f04bc6d6457b83060614a04882d0af5103e0d88815081e36b41c780530b362e0c3a385a31b7e39fc070474780ba0dcc0f181ef03f21f046d08d9d1b4a1d348d192850106365c09d8d9a881f06c402d83b50b36014c40a8b83010e0ee42078ea3071e1d2c3b181e303de07e473187471c911d2e2cd8053102a2e0c02d83b9081e19840d88ea3071e021c17882df044e337433181e303f2398c3a3ce8723464a143a3440f8362014c02d859b102a2e0c04382f103060b7c0c2882d044e06140c1882d09da138c26d84e906aa0ed43b182e709c649cc0c28183105a0e3c5d9821b1cb22c0c38393dd24d239720d8c05b076a166c02988151706021c178818305be138c17381850302354c6b983b91ade20b41138d630ec6086c6c383e501c249cc0658bd104921c1c9348d8e80b7021c2cd8053102a2e0c276818309b6061402d8d530362358c41683d91ade1ea43a54007870600e42078fd70fa2001c3a8809c8f5316ac33185cd035235cc31987a907ce355c1228d670cc225d493c87e783c235aa3d4c6630cc234023a5cd73070600e40c281811b0e193c1f285a312ae150c6ab87d10f9e032c927881f04664d441ab41b180b6354c40a8d730b36014c5c1808705e20b7c27184e90362086c11381ed27ba35ac0d585b1250a49a46af84991b1e11c447b927917960f946c347499012038202dc81509da060c27184db09d2061402d838f07363a8c416835583de393202dc053010e166c40a8b830306061402d8dad00ba078c0f78da11b3a20b49ac857b1b5218ec3318a15025f0f946df409f87ce39fc6c9405b83de016c01780530b3620545c184ed05e2060c16f84e309b613a40c2809f044e393402e93dd1c9606ac94292690f82386c24c8e5d0e9a11c404188f717864f7c0158df52569027e029859b102a2e0c04f81e3261a399a04fc05b005e04bc3dc8751013d04be029805b0b3620545c1808703f201740c28183105a00bc1aa812f261a1d2496583730e66398a3a4c4e305ce0f941f387490b9a16ac368870f0cc618c23a4c4ed05e2138c17384db09d206140c0824927d91d1e75c8e011c4a04ec887412fa34601740c28183105a1ed43a6808303c604bc94292690e8e38943f98ebe825f04e40c181811bf204ec0a48e1d1cde1f9c0978e8308ce169c95d474780ba1ed43a68083250a1d1c1f293590cc6495470a47478cc228521aac05d030a060c416802f1d0e078c73087470e921f4404183550f5e1d4c9fd8dd7105e3a6c2a1c64f07ca103a1aac139030a060c4168e8703020d5c1aa854308624aec3d484671bfe04bc09d8e208e8f493c3a8835727f6150c6eb8373105e0f9474d405b805e014c043859b102a2e0c2c084ed0306136c0c282150436016c3a487470e96493c95b87d303f2392c41683d90ec606140c1882d27a6013478e864f081e0f947458ea31c064f342988ed69e3b3ae470a8e9b0a624f3478e4e4b89da138c26d84e91c9a01749ee928524d2386c3f98e5c80b7014c2cd88151706392c02e805b00b2399c9428e289c97086c01780530b3620545c1808303c607e49f18e671c963a2c94291a31c5204ec70153e384be07e40f1821b00a6166c40a8b83010e060c0c293f1081e1f3c95b83730b2e168ca068347105a390c72c93e31c8d4fc60f1821b030606141f283e7281a20b47218e5927e209146e7540d80a613b426d940c9c2b396474d91a31c292e0e6db8d7f1dc63b2c5c1838f09da060c26d818503de3944416940d87b22b725c1c183030a0ee45c18eb0902b4bd440a53f58d2e1a0a9f1c1ab24f14ba609c81a2a4f3) (q (ReplayFast.packedGroup 6 0x1a40018071106921e61739272906b138c17882e7049213a40c086730da249cc24c87330fa220d45988c17129a1ad471f48358c3e095c64547d183c639ea0b5c7d100a6003c178875b05ce093433484db09d2060406f841b083a000c0d1817902d6487c22e81fd1bca3c2c7588e0d1dee08f421c839f182920563f3880987d20f9c76947e9980630bc38c8c308fcf13b427184db09d2378494383e51bb91f4627184db0f0e1d6c3dbc6db0ce51d6e17882e70cca198c02980550eb603843c2806d00de14ac12387a9079f0f3c73381e51d951ea66f281e51ba50f3e3d48ee307ce0f3a3d4c1e50f1239aa1e7c3cf15511e261c687e88f0f15043c2c0530302038404281a28eb7014c331806900e61d1c001474b83064c023a3c1e303fa39ca399cc1d04ae325a2a4c6d90dfd03f6029800f03c607bc0fe8e511ce636dc783900500e601ec4768de51dbe3b2a03ec00300a6003c27682f109c60b9c26d84e903de01f4830807300f603846e78e4d0cce3964126823d07da2e1a04dc1f91cc1000e07e80530006355c03980711ace07846b586d10135114e00e801f0b5649e20e6c5810b564de207ec0530006355c03987471acd026e6af8d67054a363a001c053000635cc03d8d670e8e014c0018d7300f601e417380af05e2091c6b38239039a069c6af8d530116015400782df0136160403e822701fa070a0e6c7e71acd03f613884db09d21b6c8d182891af6356c22f8d8b0876039409f8037121e003600680fc8137014c0018d7300f60bc400782df045a01f683093dc800701f4001823d1b0e08cc9b640038e9607346bd8d53013635bc01c80028137014c00782f105be4cc4116900527f2358a001cd53039a35ec04d82f1015e0b9c126874b00060dac229853f083d114e6b786650cce360c6bf94050efd000e6b780531aa60dac0e68d7b00fa01dc6af809b05e202bc173824d0e96015400183410116003c27684db076a106c1ef84530e664fec3a7872b0a9206941ab875b1ac51cce10a87a888a71eac3d7872b0ea6069404e8d63042a498a001c53f01160154007800301ca356c9f5930308a610c46b78d8b0afa1ccc3d58755024202d23add359280a35fa3a5c0af01c1026e05780e100a601f403b8d5f039a35ec1a08d530116015404d816d1ab6039401b88790e621d5c05c83ed26da361a04dc1cd1af614fc029807d00ee357c6a9808b00aa06040d18335013602e43ac87bb0e96361c2d18a05166a04741bb474b80a601546a9808b01721d6c3c4807d0b6e1d2c98d8d5305e20b7c1168d83043e2e1a04dc1cd1af614fc0c081a3066a014c03e80771abe0dac6a9808b07da361c2db87871ab61edc3a5809b0f091ede6a982f105be060498d822d1b06087c591811b13d11e1e29f800f27d64c0c22984311ade362c01c857d0e661ebc3a987870e964c6c6c1821f077a4fea3a5c63b0cca099410f8d828e6735bc1ac835b280a0ed46bf8667083d01f60e68d7b06d6354c04580af00a6015417882e70302359c123807d02c2038439983ed1b0e1d2c31a87b70261026e3a880370132026c10a821f04360ed46c18d630b1a4c823e0c7f70a691ede27182e7090e1c3a3a5c6670e8f07946bf4733847216a405c875902621eec88941cd815e0384029874b1ace01dc6af846d0936138c274836b0922354c17882df03020734119823d1b0e1ccc1168d83043e2c9c0598bca8e6716dca0341cd80a61d2c6b380771abe126c27184e906d6124405782f105ce1d1c12681cd08da354c17882df030208b46c1821f164e046c4fa819d174e098c5ee86671afe0e445db41cd85e202bc173824d00a601dc6a9800f039a1ccc3d4c21b24c6358a399d3fd1ade0e146af846d0936138c274836b09222eda0e6c2f1015e0b9c12686650b9a014c0e680771abe11b46a98055003a003c00f82df09b60854113858d03861ccc9de860a8e670ed41e68d6f00720e149fd874f0ea64adc3d7873306e91d1e02980771abe11b424d84e309d20dac24887471b0e0fb461447478936138c274836b00a601dc2488d5f08da30a46af846d0936138c274836b09221d1c60b474b893602bc029800f05e20b7c17384db09d2071c11c824727ba07940f08d7f1ad641842c391a3045a070c6ad82891b16117c21d80e10cd230dc13182c718091d1e24d836b1aa60bc416f84e309d20e441b68d7f0cce16ac31a931b045a360c10f8b8b0b371afc247440f8c92257a04fc3371249014e02d80df00a5016e02d809f06ff16dc948412f87ce253a04fc7b700a6016c0d58183030a04bc771809f069200ac02181f10161027e3db812f1dc63bac029805b0356103c7548db11d860e1c4ab809e825f014c02d82f105ce04bc02189f10f5104be029805b0f6e0dfc0d5840f05e20b7c113926b09da136c1ec812f177e166c1dc87c08b373ac40f88e48825f04bc2cd83b917620e0c1cc8eca8b373a8c1f28eb886ff08542cd837f0e95166e02193d286ff06ac207874706fe0e646db821b1ca10dfe0d5837f24d6166a1bfc40f0e8e0dfc3e0d3d91b390dfe10d83b91ca239641bf85428f6f014c02d82f105ce16c43d4d3f324cd1d2e6d88749843602c23a3c7471b51001e1dc80068b3713b427184db09d236b410d8e4c879f379411c8e7286ab173498c405b80b60d549ed84ed09c6136c2749283079d) (ReplayFast.packedGroup 6 0xc2f781f903c63a7c74184530b621cea25ec05b08de01f4001805300ee01e4038809b08a61f446f680810dc612f40f18e668dc7078c6e944bd80a601c4173807705e2091c1f693e5097917be27182e70bde16ac389846f0b0201f4029800f0386016c00185b101360a248d185ab0fa20bc417382490b5e136c27486db058e117c9c08ead0e0e1cca2f7c46f00fa014c00790610b02070c00f81a905da13a437182890bdd1cee17882e700e609340e846e38b0211bc03e8053001e070c00f805b000606a417882e705da13a404d807303a209342e6856d0d361a0a04dc1e3013517be341856d0bde238203ec04900f911be02d93dd0b621b8c6b1928500b607b46b58d5f09c60b9c26d84e90db61b442498d7b1b1e1c3c23788e10cd2198c6bb85411b0e14cc3838d428dc7016c9ee85b109c613a40f79401250a386c36d86d10926393c72e846f11c2393c27184db0cd202c42a083a50a6633aa1e7c2f105ce4c9c9b59268844b38846eb8e8b1d2636940a186e2839b1cec971407d8b1a08940e0405b80fa01ac02d407d8f0a0f3c3c18169008201f43c380df0e9605c4034806f039a03644008e8f1bae39847458e87070623aa3c3c169008201f4044806900de037c3d48e931d1e375c7308e8b071623aa1e7c7850b0201f41e7878701be05dc044806900da01bc0e680d910124af40bb82df05ce060419e84c1034520264008dff1d1e375c7308e8b1b4a3a1c1c188231c41200640081e11cd6398c1c18b888f0f01f43c387a989c613a406f80d900a601b403780850922200440487a903c23872404c1e11cdd20060f08e668f5305142368a35053a0e2c73547878f0638846ff8e93027e0bc427182e709d2398406c80d3048e014c6eb823900de02142488e8b08da28223c2c78500fa3a543c181e11ce51e1603e878303f60794730478380da016a03ec17500f906c64a18b3480fb0bc417384db09d201f402d800f00d201b4037806b048e38746e48e2903ca076411c8e331c36114c8d1929d1c7206c46f98e3d08c60fb4712857b887a309a03ec07d079f003c01f805280b7037c06c805a80fb01f406f808902260bc427182e709d201a4036806f048e4f6c22986d1093202340ec93e51cd6374c7338e83101209962388c2880fb037c17884e305ce163494e81c303820a1c112805300d201b4123807d03620f3c2e690170c0218d4132870e879f014c034806d0f5213b403782e705e2091c26d84e9030220249f28a05166a047490f93811852180422f84b70f524f941e784ed9cd6079477143cf901230b4615840b182509962d986328363136c27493810db6117a03ec225050e4a742c681a900fa014c037806d00d20b9c178824700a601543d481b10a560f3a0d8c2c70f0901f627684db07b213a4231805300de01b40348055003e085408984e305da114c36884990d0615ec31d807d0bde0cd40d0856d098e165c0d893e504ca1e0c95b82a51de63b6c80a8f028af7138c26d88c7058e1e1a0d8c4e909b611742718113092239bc7338e631bf211b421c813f14a503f620d85c8810f021c773857b03fa3c1c0d88eb501fa003c0438ee724a60bc416f822d03de418472a41b181fa015400781b1100201b403b8d831c6e07f40f781f91e0e395474c858711e2070a40dc0dd07bd200673b881b11d906c640d8d8307123b3c07e801f001e06c4400481b810e206a2bdc0df1b0510ee1c4837281fb021c77380dd00a5021e07e808701b236ea07ecd8301fa07bc72a41b1830606140d5807b005503f60438dbb036239dc07e80cd11d903f60438dbb030a01240c180fd035200ac1a48ecf036239dc17882e71bd2091c2bd40fd905a3b3c21d81b11cee03f46f488eb85e20b9c05783e70472091c609482d80de360c0d8880183c639da21dc0871b76012421d88011b060e9c1cd83a51e0e3ad477d879f260a161c16f82ed0db60a4c0e148018876021c6dd804900de3b3c1c683831e0e3ad483080a91ba110ee0438dbb009206a40c18185105a23ac01541b18306061421d88011b0601b40d8882d11d70d2475a83831d9d200621d8183030a0e3c1cd8ecf1d6a01ec416443b810e36ec02488eb00e601b403d80771bd2360c76783e71002161c0e189091c6e3b3c27184db09d2468c14486db1c223c6c22f8efb092211b421d8d1c921307e474c48f1806a468c1448e111e3604ec9628530900320046c148eb810e36ec02481a90306061401583491d9e03f40978de881fb021c0678dba810f025c0438de911d603f4476c1e31b0523ae73b807300a503f60438de9012e03f20d8c183030a06c2043c09711d6360c47683e71d9e01bc04348ed91da39dc05782f105ce091c11c8aa891db23ac6c1809700da021a475c0af07ee025c03f80e0897b057c502416b897a0de203ec07d02d60bc416f82e700a608b400780e100da01bc12384ed09b60f744758ee71b623784735821f04722e140ec88f1200a02c2475d3d711d637a473b8ecf04720f9c55448eb8776087c5d082571709239e28e818e80fb05ac17882df01fa08b403e40fd80d2021a03ec16b00a6000c00780fd00fa4f4483093e081fb000c029800f00fa4f9c83080fc80fb000c03e80fc906b01cc065475b8b86490c08c416b82d6035c3ad816b00a601a40018075106a1edc5f3483582d61d6c029807300ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7e3b7878d050538465c48d1517ca177c6a54b899c22176c5c44e119c222f8a74dc3111d8d3a6618882f69d2b089c2e68e938b1a182a5e2c3330dde060491d8bc524a139ee35f8e7a982f305c58c4e8f856e0aaa5e2c5f317893a2e2ff8e879c661bf26ffc2690501145628a8dfe9d070d442234e7f81f22c1a274c31109d12e562828b949cf712e49794e778bfa1bea735c5071cd539ce2eb93a29cdf0c2c37f4e6b8c06399e34f86fa8447141c94f86ff0be2180c1114e638b5e15b23d0c6a10df51e3e3c787a09cbb0c7c3ca9227054e06240e380af048d39662c68e4e9cab082c91c82291ca301244164e4f8086070a726c5870455392e35886e49c9307cc80d4e438b622852352c6a50dcd38fe0208106921b0c7c4864e3d8d7a172271cc051202538de091851705564dcc0c64e33845a08a434ac04921e11a461a6834708b5151e34a85470d21244631689109c5b16dc3184e29801e04226eed2af1bb93896149804d0521387628e83270319239e19388e6934b26b44d2861912fd386e26e81949c2b363437b8d849c2317846894b73823e046c5b94e0d835a06ac1244e07a6e60a9a6eec28f1bba0702701d23d038138062c6860c9bff1ad43844df98de64c426fac55b0c1937ce1bf8077048d37b6183926093e31bc44f8437f849a0dfc1234de9861e4e5a242c50309093796283929f0be22f126f0c771091a05426eec28f0b220a4a6cbc5170942365a16bc77505ad2ec6148858d1761053e3b8848d029d376641f87089baf01040844dd38a4e06526e7c50307ad3726196833c9b7f3db47ad81f51eed36ee313870c9b6f134c22e4db189ce136422e4dad88461e1628b8784902320644084bc58dda44a438885290b662f126d4d32506790a16376830d050a08a426d82890e0536961b4901d0096089a6bbc55f0aca18c20dcc30d037235da6d0c01700520422355c30d0d56181437e4d9d8bfe19b26cdc1f903fa078c8a5469b88561aec34d8bb29b2f108c3c24d93870e3e7a6c7cd6d03f636026c5c06b0259361e7938f2b03ea3cca6c1c6f71f1935fe03581329aef00fc11347678f2a1d9a5c1c331170518a62fd86289ad7128491a4d6782360aaa6b1c51d2559073e993911d039e01dc24a41d78a520ccc0eb45e9861e354a2f3c5ff0e6515162f485450bcd357e35481030529356e2d986c6970718bc3168b829aaf180411543d18e22188c1e84bc5a46e04420ebc1d7178a24e26a9c5fd253d350e10583310c56138c51a85bb2481325e1de91789863134c9c34c278de6083417b4c178e462c5a064c18304d648ba063c0c9018d2f9e33c81cc8fc31f842f248058b9a08a20ebc1d7100a01cc1674bcb8aa24cea5e2c82f100a01dc0ca4bc394ba048c4f040c7818e00aa5dfc0ff00552ece1368682839b07342984bb185220a4c02681c09347268c4d2856c971317745e24b8784da1a6c3b44b858d7e4d225c1c30d245e48ec136856c964f18ac3394a35849228541264a338092418250ac073252127c613682f693d3048c0c4422f845e0a5a142c30d050925360dd822a9297012c1b4494384160c340189233044d0a16114828505ed24e629483330e252446317856c921f0834896474b8eee1d2a486c1230a2e0632485c4e507ad24260818460845f0bac1174629861a06ec10582288c4b1894314856c91e30e0c7eb405b873e016a3a8c50b0ea1114e2cc8452902b0fdc40a43c387f60f0a476c517279d064e03881928e8f130c3a34733861e1cca475c39f261d14c601d853082b7056c91248c780d6482a416c587038504d61a481348fe701943f9482387da190c2d1823d0b961882404c0512009200618593a48fa3014496c47a989fe105c2a047878c561c423c2d2a303190036045803700191e0e28b811d03191d4624e92348e970eb427b84d08e8f134c26e873b8d524dda399c6a30df9023e124824d011e4d7a371c30d267a0a422f7c2e505b21746300822c8a9b1afc37044e98c124a7a271c3310c561c3225ec51b0e1e1c2c18a8617268a063a237c6bd26550f4619985290e221c3c313932a859f0ccc9c542af878e0f4427742ad855e0b3c156418b8a3649dc0c544538ae24d3a07ec5b101f910ee03580e702b204ca1e7c00f24f50bb619b893884cb0fb4761422587da1934616409b819e014a02dc149146501562ba83568063021c001c09b00061d1c02d807d00a601ec017c09b0006016c2c6807d00a6003c0e08215044a070c14482870e8e01cc03b805505e2138c17384e903fa3b2c7068db71c663794018813b05da00bc1e7824d1e161264789823d04c90bb60458ecb0b1a0b7c26d83ed07ce3c2c77185cd0cca1bfc30583b5079a02742e88751265d016e0fe8f168007026c02d80031afe01f49ff402f8b9a026c17684e90e8e16dc11290ed03fa07bc7658de51c6639441a0805d0b1a01f40298db7003e003c017808b258e070c0e0828705120854706868301ca4c9c11980b90eae1d643a887310f764fec2a6843b076a405c758422583fa4a9a04dc58108de06a403e8053003e114c2d6809b0b9a198c996409b88de01f402d80030bde026c0fc8e9a8137016c237807d000617bc029809b00f6114c11293590cd21b3c5f3422588de01f4029805b000617bc04d807300f6114c25e86cf03f208922f7c6d108a711bc03e805300b6) (ReplayFast.packedGroup 6 0x44ea5dad13b03b645b251bc6cf0d921b442c385c70b02161401989ef103628dc06f8da9177617845da8cd097131bdc7cd911b03e6460251bd3cf1b5228dc0d08b8909524ef251bd3cf08624d7c51b8cf3095a06745324a37895612a40ce8a36903727bc01985850b02171c2c386d10d921b3c8b993cf1b52206c8a08ce526be34e4257819d14ad206e6d4934910364f440d08e10a7a3206c6d493cf0e2e4f442f08cd11a32128c35f8d0e90374534281881b1b9d4f465dd8be909461afc5ee53bd99a217845dd4ced99f61afc676534f873e0e4c8bb81f32221491e37b8f6aa2e700cc2c285c70b0e1b4436486cf248e06748b981a11a71491e4f780330b0a171c2c386d10d921b3c0ce917319ca295c25782bd279945ce23080410112006c020936b020d453627284d708b545065ea85e11a1127be01985850b02171c2c386d10d921b3c4f74fcd82d21182779cc850d1a34fa689c51f26c92f4e27e883d08b527e68b9914093df2f4c6d489ef0342067406f80d91a2627e49b5914d1f9927e61618ef3148627e451b81b3080a02c28a6cc6b18be286c20284af23f13f367798c7c9a27466c8bf91951fd214cc1dc8d1297b72f6c7b48f8903b63de25edcbdb03e6079c87d4bdba21607748a64a6594ae29942548a3697a72ee44f7c9ef03f207bc88549ef9ed207b47c440338b0a16042c386d10d924ef47e689ef00663d645dcc0df176b03641ed49ef9f9a4ef42c285810b0e1b24367819d0bba4e2c9af8bd3177227bc25284ab176e4d3c5da4bd397a627dc25184a913ea4d3c4f94bd3895e12b42538bd3269e2f6a7e6c5810b8e161c3688fcd03421c846d48b888ef71dec1ad4fcda77a16142c085870da21b247e65173a342076c8b950bfa2fe076c8ab4fcd80663d6406f8661016207b48ca40338066446488591410e420e7c01a814d248d00ce0f981dd006645fc8d0914d073e1c849ab9247028642fa7accfcd1f2e3da47c48721007a076c7bc93571eb20514923838525ea3e92923c437248d4ef632c93bca79f4f3489d81f326e544ee37b913aa79b1bdc8cf516d8dee45b29dec5810b0e1b44367913703da466a9d2d13703e6466a714c01b1c5136a61848da8a71702a41155379860e0cf29bbd1c50dee47029b9cfbb0dee3efa99ac4fd26694dae18392e306794d7e20c935189fe4bf42a0534f8a064cd29a4c30b0df948a627e84b72451418e9e3860b0de6418a9a0c5fd0f414cf61858d52a6770cc4386532f836602c2996c5af06f144b62f8912c9dbf02cc9a2407380e64fa26c3cd871dbd1e2603187889db70c4476d49e9863e27a2995c2f10062175c16f822c811f3834047423180e208c2992c1f103b2458a78ecf1d0fed4c662528ce3895e12ac67150259f260e647dc4f1b9e36409411d9040a62b029c9a14d5f9abe33bc24e8ce69abf128c2548d3492b7049c4ad849d12a9262e1648d5e824f128c254898a81ff03fc0934b798a1e14442858b78a623163c1b4444f889e0a4a987c3190f054c1603c9258a60716f42b6494b996a127465d43d587aa252a2cac6a70b2908be11783628b2b06ec2ca5301a4ca49ae7c9926b1f7148969128fb903ca3dd297cc55124b14b8e17182d9052103ae0758108a5b307640f78f72a54706a495152c589ea2b9a100c42904014ad62148136a0d309b483452a7874246ca6c7cd8f03f207f474b5265a4ca46fc1c491dea54706b41145279a4ca3e4c935c3871f4149961ca83a1234d49562c68612a4a712041ed524380960f72216c4ab1999049e21681269ff7087410d8ffaa46b405c1b0929b0b1e0a52919c5830b0e0a42912c1e303fa459a905c4f509e232d28bacb0d095627528b5c4f309e22bb2117c051045d366e6cd916b03ca07ec7b6516b9b363ddc0f08f86a227444c7ba81d91ec9444e0f781e321ed09ae1b280150ad908061358200a21f16348ba412784d6049a87cd01721f1442627a84f315e943e622e828d08b543c627a84f11615325e64b9194a053243465d5015a3a647dc1ca8faca027162c1b0494b8b16252a808c2e305b20a5a5dfc041177e0222789cf071e250bf617e82ff153936fe3b6818c83ff40440ff901303be07dc6df41ffa02207fc0f48dbea0273d740f590eea023404480981db03e636fa809d14b03ba3e1a808d10921f2079c7b35005a00a40440ef81f71ee940467b281eb21ed401689a8fb903ba459a117c30d0096013c1174fd7a4b215742174f2b89ea13cc6514f1da44e4ab278dc23d047245aa78bc251174d3c4e5978f0f84a22c92785c31705513c1e12b825d16453c0e28584729bcb0ccc6f247a18a0a1e8277dc3230f051a060c0868103293bde404939b25b60f6a779c2c314c939ce26d8e7300613bbe1348ea898a706cc6294d67863e359a5e1c58d03891a0634082f696e72dcc5e14ee78e4624d2771c333049e04ca724c6511f61361e6c381ff1c913b7e808902903ee361a76dc6051daf1a7c37e4de583021bbc91d8de48d0303b4340826e9da709a471bc31f1c6d3b3e0bf8a809d97141422d4e5d82363972763c07724c91456190851497c706cc5f14ec3a4924e6c37e4ebf803604320a7c3210a3a046c0a7818c9d730c2c5ca4e9f81f23a7a75ac235054d19fe2dc867e9acf1dc43cc8d669d631dbc754c20506021cd26b3c269056e359a751c55d25f1)) (q (ReplayFast.packedGroup 6 0x3f7a3ffc58f24511eb616392608f27147419292ab0c3e1dd46ec477b8836180433846e38dde2e0a34ac30f0a024e5a2bfc32d0e1d15be08d92ad056e3782258c57f0ef51226144869485530c349178c270c6509de230842504e6116c269936484e701ac02087ac83e7050c23684b0829f0ef401c87930ffd03468c2838522f100ce154814f0b0a16042c386d10d921b3c0688273006607cc13b839f1eb207b49234277a79e4e949b9403384e603442c085870d9216b4367803327262ed489b81db22d100ce0a785850b02161c36885ad0066196488c9393217d00ce0a7865905520e142c085870da21b2401991f325ea27e2019c2a9070a03440a787230e2a1c8413982770b02161c21b803303da448a019c0330b0a171c36486cf271e1afc2448cc316f632da139c6c90da2161c2c08585029e03443678be3055231f41cf8273070a16b42b7934b231515be37b8cd9231d09ce6c18f5881a309cc13b82a9029e00cc2c285810b0e1b4436486cf1712097c12c8bad181a1b8c115820b1caa02a416c8ca3080e034406d865923290346414856f01a22ee697a8246971309cc13b814f006616042c386d10d92097c5d686e3056a315a414ca6522f20e7c7c1456f8ade20a48bd83891f0920a69a78a368adf461c8bb839f1f0106de01e81b6896b05a487a42778552053c01985850b02171c2c386d10d921b3c39987a11db639ac37d850104c612d45c98ba517522e842548351238a45ec13b9114896b2b4425a85df1896327c0d9840b083e02c225ac4b506a2312c64f81b3095244da25ad1c1223212a462942a980662b2c139c263029d06d667e873318c5053e01985c704e6053c15c8c92829f1b3c36486d10b0e171c2c280330b022ee40a781b504e612d49bb81f3052a0ae415484ad1b5107ce5c4911903e63e5a25ac2730da2161c36481b5052a12d42b78385073e10dc4148fa91ed6076c97a8f7c905320a4036806f22be076c893456f80661b3c2d686c90da2161c2e385810b0a2ee40a781b504e612d415c82bd14520d4465082950ade2eec35f8cbe97770de40b493cf23c115be0da86c90da2161c14a80330d9e171c2c085851772053c13982b9057a28a41c4816926e512d62c385c7006606d413982b9055332cc4c582bd145109ce13985c715c909ce36486d10b0a352c68a41b58b8e00cc0da8c55057209cc2e381b51a96317a139c5c7036a34ec62f41b58d9e1b2436885870b8e16042c280331772053c2b786b106062eec64982bf17c606d4672868d2302443421c871919f633b435f831704d20a0c3c587950fe20aa423681dd231e4e3c69c41b5857e2f8c18186b1086211840798273230244340da87250e320d6467687b124fe12d4134811f05064e9c3f842738dee09ca5acc11f0fe109ce15f86b122161c9438c827319e633b471b819b16b12eee36786c90da2161c2e385810b0a00cc5dc814f1776353c5ea8c6b1b9e0ad45f1910b072e0e7c0d991951f122eac708c0db0455373e36885870b02161436786c90b8e00cc5dc86f7029d31ae63582770dee44626d4c16914512f5615a914d17c62f548c08ca1073e140c6e78f8d01b60f7a6a7c6c90da2161415f8d15057e352e36786c90da216042c385c70b0a00cc5dc814f17c616b437b917f070a0e7c8c5934b1f1134ee2c286d10d9234568c086cf0d921b442c085870b8e16140198bb9029e2f8c1c2839f1a292eee36786c90da2161c2e385810b0a00cc5dc814f0b5a2eec69d8cb30d1a0ad46a54cbf998e1c5c9af8cbe9a972f8c1c2839f231e4d2c69c4d3b8d9e1b2436885c70b02161401985871772053c5dd82bf17c60e141cf8d150dee462c7c48719271e1afc7794d158d921b442d6918f26963e325ddcbbb19660afc63ed18118d71bdc8bf4be3a79a466a5ead1a1233e46041cb839f077a46647c680db1fd52eee34682b523012ee639987a11db639ac37d8501177232fc6508c551756324c6598351036612a488a4bb995ca0ae45ea8be317722eec2548c7497c74434880843716112f568bd910717c606cc5ea8351178d2f8e63a835118d52eee5f18c7c977306cc5f184a917a9053e01985850b02171c2c386d10d921b3c662814f177234545dd8d3d1316320c15f8cf91a7628dc7ae92f503b23db269dd34f073e4bd488081dd22892eee5dd8cf89a733dfc21b8f8c9a2b2ee436786c90da2171c2c08585006633140a78cf91f9a34f45ddc4a9033e352a5dcc6cf0d921b442e385810b0a00cc66285870b5a0ae48838bb903de3e125dcccc5029e466c8bd8cf91776021468b935f1a961c7c6a886bf1a8a49648c3836d1a59053e67c8a6901020b140a78f8522f6466c5dd8bb91a2d2eee1db83bd2322036c7f3414f895e129c2568d4b1a8a4cd469e40338b0a16042e385870da21b243678033029d2dee27e845a946f3dfc1c28f8090373dc41c28f6e829f4d246d4814f19f2097c5de414f9b524d2440d814f146e06749b5825f173627ec04082c31f0929960588fad03e6464251bc0df034236a49a48bb926d628dc205865923f128de5f28c7f1a2a06cc20380b0829f06749a481a10332274c04084af094e12b46a08d3b16f61afc2308d4f01e60af40a749ef9ebe0e147b0481ba6922c72019c5c70b0e1b4436486cf006627bc40d8431146e06840ce8bbb095a29925ddd3cd03da) (q (ReplayFast.packedGroup 6 0x5b4030866926b205dc0f18e7c82ef255c0f18dd4810b037c04286690b0e018417982e90dda1bbc0b693591b1235a4124823b183a306438a8c1a810b05840428d8482c3474407fc2f305c203fa042cd710af202146c68d710b0e1bcc37884d90dda139c0d481611b2216b4367856d08b635f470a8437132105866c68d710b0e018433c81611aba013441682710dde38540da816d0e0e36220b0cd8d0a6210f43d8882b1c2a1a3a042cd7100c2426c36a8d5d1afa1b5c3648d6d1b2211ac8fa406180c202140bb858702c2405c62986cf18fa1dac5dd816d176a120c6c48bd51b0a18fc36a8d8c97ab1bcc37686690c1518fe383863e890702140b090170ed605dc0308c5317762ed42c3816d0d9e31f437986ed07123aec38384831d7a31ac3058eb70c7f18fc5ea4c6b8c7619a45ea8eb6890702140b090170ed6018462986d909052f5637686ef0dee17146a84bbb97760e3c1c48eaa977735e41c18d70976b02140b090170ed6018462981770b0e1b6c36a81a90de21bcc2b682e105d21bb46e1833d090635b470a833712791dae0428161202e01840bb858718a61b3c63e86f30de21bb437781a91aea3a9c1cd8ec502da3b54383876b0b6215b436a8dc313723b6437b8ed08ed702140b0901700c235d40f18c6a89070e240fc8e8882db16ac7e7416182ee0214030876b0902314c36784e109ce2dec29f8161098e126436d816d008e2ed20b6c177010a01843b5848118a60b8436d86d505de0a4c7288bb482c305dc04280610ed6120462986cf0daa1b6c63e82e105de05840b682931ca2120c9ac8c6b03c60a946b04b7b89d613641ec807d07ad1dae3b58177009a161c0e080a9010a01845bd876b02ee468c5dac48326b231ac0f181e11ad92dee3b581772346426c5c1879f0b5a1b82241c4eb09b2120c40483d90cd20f7a3b5c177010a018426c84e70ba238e49ba8c528ba30b8426c82ef09ce1aa422f86db0525120e17982e10ba105de0bb808500c22dec6c08ecd071e0bd603d8ee482ef018404292c102ee0e541c38d3b1ae105de0308085258235d476283a100f63a9a07fc0db045902160bb806101be01ac036876b01fe2ed40428e691c563b3436782a51db902160bb808500c2037c3b58bb500d601b4034801f0de61bc40d482f50b0e15b42e284828ed7037c0bb806110122e0c80b82e905e601a4036824700d60b84377808526aa18d42418ec51bbe39a476a83e90ed5120e17482f3048e1bbc31a84830362387c7178dcb1c760f9c3b5c64f047230b20d8c2e905e6091c3778635036239b46ea8e7d07ce193c11e8c2c83631384377863505d206540d88de31bde193c11d83e5185906c6377863509c2139c11c867f1e1a3bb42d683e7093206c233fc23909c2139c1f68b35140a30b40f0811d0c9e3a446148ee50da21262241c38d177d05de021806102ee155c0e18089068e037c17082ef01fe2ed424186d51d9a0bd675983831dc905de021808905e613ac17082ef05ea1dac0bb867f1cc638e20bbc0430112018427582f305ea1dac0bb80fe8ed7036c06a809485eb010c17784e7035200ac17a80df0cff010c044806109b2139c07f8e390e76120207fc0ff0cfe3b241c18ee08cff0e5c1c28ec481ff3a9c755838b1d5d01866e78d83008601bc044834905e613ac0d4806101b6035404a802b092e03fc9c8449785e60b840de81c30b1a08b217ad2e702e203c2030c0611b9e360c6ec804300de022417a817717a90bd60308dcf1b063764021806f01120d2437984eb05ea0b8427084d905de139c0d485931c72125c2ec867f0206398c22f929d17760e8c3b54e63a5da120a6ecc04300de022469c81a91d66164c2ec8e7503c205d474b4dcf80c234e40fe8eb31b5334e40d485930bb233ca2f2c5cb0c7a17926c1c1a900c235c42c98d4f8bb235a469c81e51b0134ee6bc807b83aa2022030c3490de613ac17a84e109b206a403083a100f6176433f8d3b00f201bc6b08d69054a364269dc061074206a403d85d9073a0e6469d8d4b83ca35a269dc1a90692176417984eb05de139c02181c10ed64b9c0b880f10056028404a80d5177f0794736476b83ca39c2241c17102f60a4a03dc061073a0e843b5807900f601bc6b08d691afa0a942418d9081c70d2417984eb05c206a406d8089012a08b401580ff0379018669c8d151b0201bc3b58d391a2a3604037804301120d240d485d9038639d40068ee5072e05dc77c400d834e09c40448139067e0bcc27582ef09ce035406d8de71b720254030802b177e038c0788e0f001a4b9c21c8ef89a7306a42c38c929a2b4bd4679c1e31ce9120e37886ef0b72120a2ecc6f30de20d2498140058bb20014403444f890211442274ced809a4b0a672c3870a6132fe2ba83a12639075602882f305c2075264fc6f305e60ba437785b52002091c31c41d583aa4cc4116409f867a027a649c6f30de20d2473146c7877a0d5a241c4830d8d31f66c88edd07123b02635cd691cd20e247324c5398a635f476483891d5d314e6298d7107263a9a629c385073e35d25eacbd51d5e0e647704be38862131a5eac39d07463aaa5ddcef51cda0a7c7484bb5976a0e341cc8ea6976b3b141c38eaa971339b40338ec482b3056496a4b838de61bc40d483470b2615b25bdcecd1d660e246c049f98aea15cc75e4829843a) (ReplayFast.packedGroup 6 0x145bd80611995001e0038db8890700145bd83590cd6104e1f280610de61bc40d485870906161c1f286f30dda16c42e2860b08720bcc1748249082510e61db86411a01104e73c864f047630b21acc00516f6018437986f10dda1bbc0d48eab06b23acc2c384131d6e182c3318ebb07ca253c2b685ad08723b02209c3591d66001475586f30dde104c31d864128063aea209c0051d561a3c75d83e50d1e3aec2d1800508263aac5bd8061199613ac1dd88251b561efc1b9805d0c7d1a3e20985d706b23acc2c386f305e61bc417081a90b5615b400b81c1045a20bc73281e30c7f03346b844eb86b23acc2c38061035213ac2cb85ab0b623aec73285cb263d13ae37986f10907253c2b6441386b23acc2c380051d5601840d48ddb07ce120c20987ba89071bcc37892cb0e5e399475d894f258d104e1f386f30de21bb437787d31042104c4118ebb0b5615b41b7c9830e2e26121acc0051d5601842ce83591bb607cc3df881300c207ec0fe865f1d1235c494e89f90b850d661ac859d000a3aac03081fb03fa079432f8e891ae23994034929d24d227e476085c3101a4adc1b787f308ce11ac7138eaf02ca202a21cc70719c10d660028eab07ca0f9c75d8ddb105e0d4e0f28e6483e7018c1f3936283d31bc437686af0daa1b2436b82711dc23bd47488439000106d6002867482fb15d42be8f1082cf00e4363408581b236f202dc3b70772384c03e8d98800b001424d808500c21bc437680df02ce3acc6c0805d036a164484d8db11c1e1abc02d814908720a240be87371d2e3c540f393571ce906d604281671d66037c6c0800500c23c4421b88eb0f561ec495b927f265207cc78a8e3526ae33ca0b3c0df02ce07f46b84167810a001424d80df0de21bb46c781670b22426c0bbc2891b621aba0b3c085000a037c24d859d1b1e15d403086f109b2139c22d81670b1a01340fe8d8d1aba10dc0f2853112aa35a492793f7101e4d346c44167800a126c27384d908b6037c030816703fa36320b3c16702e707f46c241678dda10dc37b8ce68003052c23580010e6d05660a287bc800b037c00280851b1d02ee3a887dd0a69001600281590db202ec3698f208177056436c8005010a01840b38f151d8216744fc80df1b2219742e1880f249e339498e8e19086205cc67680851e2a167472080df1b223b0436c84d90dda1bbc273853f01763864231843d0276296c52c871714a902ee06f8d910db227e4030804d050e163402b86511d82170c407924f01764c720b3c6d302b300140428ef91e0a16740ac86cd1e023abc77c857500c2059c7058531249e203c3b541679df20184376804d0b1a3bf432886f719f1056677c81e91d5e018426c84e700864a7422d8f0102b2382c991828702de3afa0acc63b0aea0d62002c1b502ee18ec2d3808500c2136427381590db200147598ebd13f2170c33c880f101a4b3495b87f31c4e13ac6b892bb02ce10c4231868f009a163437b8eb682cf119c0b39256800b1b6431d85a7010a018424184eb02ce18fc2ba8005086233b44138d8d1056203495b8352905718ec03085c286a7169c1a94827886215d431d85a7087a170c40692b71aba0d4e95d846724ad001631f8575010a18ec241816709d61b642d3834100c213642738005009a118c1a98d8d1aba0d66413853086a74c745dd940b0f55001603085510b1a43b40028d8d03d63a02002c5750cf2170c407924f259a32fc1ac83530d1e00146c2463f810a18ec241816709d61b642d3806109b2139c7888d810afa19e431f87ab0f624adc41592bb08ce2ed45dd8463009a163478486f70d1d2eee20e84c6976b10c421e8ced1c1d18fe2be80610a624c74707843119d9120e358836b00c2138437686ef09ce12642418e3508e214fc6778cf10e2e33aa241c4e100c21ac4273836b0932169c2ba85c3101e203492792b70fe6120c29f817917c632fa241c0df1ac10a8697b87f282b305dc31d80851df206d40ac81e983fa35f20dac0851c9606d40428e971b1e07842418e74836b0a840bb863b0b4e021403085750c7e18ec2d3808500c207a42e1880d256e1fcc0da8d8e8c7f170c40692b71b1e1fcc2758e22836b13ac0da42a1810a3acc0fd8e88836b120c70f415980863abc2ba85a700c21364273929d08b63c042e1880f101a493c95b8ce50fe6382c718828702b105de0da808502ee3be478680851d660a8478486f30dde18fc7168e748c7f021432c80610dda078474b86d919f21bdc78842a180c21bcc376807d0b1a182c7008db9076a085401c82a106ae1ebc31f87531cea4fec4178de6854315f478886d91d2e0a8471a84eb1b1d18fe03087ab256e1fcc0f18e3509d636020bbc1b50b4e018437986ed0c7e3bfc75d8575176a3c6403e858d0c1637041da80390cba05da5dac5750b4e018432885c3101a4adc3f98e3b09d607f46c448559bd63adc031857510a918fe2d380610de61bbc31885b70c7e20340f28e650aea1dae32e85c28c7f018495b87f303ca39c470f84eb03fa35a2275c04325cd0136026913e8907010c03690aa836b018437787070c9a33ea0bbc82706ad021606b80dd0b0e05b417482f3049a01840428dc11b2a08f41f68c12810b161c0b682e905e60934042806109d60b8427084d909ce06d41169061001e4fa40bb92871d761dfc78c41b58b0e)))) (q (q (ReplayFast.packedGroup 6 0x19d468440839d0201bc26c84e702e237ec231876480ab079473e404981fa3602006c007001a35c41db86410c2e175c1fb8b7b05e60ba402a866f18424bd4124400d800e190430b85d707ee2dec030800d0cde0124320861705e60ba404180cd049a44741a940838bae0bcc170822d1b560eec10f8bc680930edc668400d800e19042eb8eb3076e185c00383f716f601843378cd0800f001404f80070bae0034024808301be3602041cd3902c235d2024c00d013e001c00280610de61bc426c86ed09ce06a40718ea71d9a0cfc2bc858701fe468c0248e0508c63b64298843d0f5604bc041856c825f165c2d585ad0b623b5476e8e690b9619e40d3872c81ff00140fc8e8c81c7003469c8d14801b003404f81fd01c6037c0b38d8881c7001406f8d7480931bc4376859121360122006c09f000e175c006812f008601bc06a80ff01c64be40e0412f813e00340fe80fd83ca4bd46b44055846608ec88e8d68801b001400380610ae23a9c0a78daf03fa036c6ba4007800a01840068ea71da2163407e8ecd025e35d402181c304e2015476a864903f63a3494e82871db2001c7024055825e35d4887821500fa36bc01c80fd1d9a0184332805b076a01543d7875327f6377c417817383ca39a2097c0fd03fa3b3207ec58d17aa19a403082f305d203f40b68e691daa092411d8778801b06a41a48d39025e3acc784858d0bb239d40f18d81008601bc00681c282cf4bd464f412fa5ea07940fe80df1ad1027e0028ec5013e4bd4736409f800a3b1469c81e51dc9012636c817680171bcc3769254800f15d429881cd249e152c4a4400580c200141ac8007013e3b942ce8575025e3bc40248ee90016059c6d992db02de0a1c7048ce5249e203c32a85c282cf00145bd8359000e027c772812f1de201240058ee90b3a01840b39219050e05be0fd8e9082cf15d40b3924f101e0ef477884d90dda139c7048463087a2f0468585dd0b850126030807d0b1a07f40fd81e51af23a447368043220a013424b8ef50c7e3822005c21506b20014003809f1dca15d40308ee902e63bb42e5863d001636cc1de87e102cd002e00380051dd2027c77281731dda18f42e58359025e3bc42ba859d068201840d480490cde07f40fd81e51af23a4473691051dea19e4229880f101a493c40392b70a62002c42183750fe61cbc70484671c5e378c0b7823082e7001c0028ee906b2027c77285750b3a01840fe81e50caa35e473691050b6e3bd487682a11c5d04be0fe81fb1af24a74748409f800e0d6400280610b0e027c84d8e0903d21b546d8409f800a001c0308b7b0b0e027c0928eed00fa36cc4ab8de31c86001c0028ef116f6161c04f81251dda0d6403082f305d213642738e6d049208ec0f08e9123463824231843d1829027e2c3800706b200141b580610de60bcc37882e909b2139c0d48ee9013e3bb42d185cb025e15b42d685b11dea39b45c481731b66092411d81e303c235e474880cd253a468c6f18ef11c12118c1f6857a82e7069c2bc834102ce1eac95b872d261219e477086d51de104be00380051dd2027c7768643002e418417982e1045a0ba409786711d220cf4176409f800e0014774858700c21bcc17986f105c20ba40d485ab0ada005c830822d025e027c748412f800e0d6400284d90dda139c8d184891c12118c778843d01071bdc4c8400786b200145bd80610de61bc40d480070106161c2d5856d002e418409282f305c208b409783b7128d04be097882f1cf2078c0668d84825f04bc6f541258de61bb4331860a81070d6409283b70772020c784807d1b71020e0038359024a0ee437986f10dda1bbc209808300fa16340f98d95258e1e241f3836e8107001c1ac81250772104c2ce83b702e618ec030808307ce21520b9c00516f6016c784841302f904960028b7b00c2049402d817309d63c220b9c00516f6049402d800700c20bcc17086ef02fa104c04b822d02e6010c7014173890605ca0bec6f305e60ba437786310c6a16dc1234125800e0d64030863b024a06d403e8db902fa104c6ca40838b3a01846f580830b6e07f46ac910521da37c46e583710fe5104e41781f303ca07f40668d6883e707946d1417d8aea167497b81f2824b001433a83590c76049401c800700c21634209817d1bce20bc73a417d86b200145bd806109b21bb437784e703c607846c08e97253a01340be8f1108c6383c1ab843d0f5e343468587d30e2e1052092c06307ce23c2041cde703ca3752003c359000a2dec03086f30dda06a4003868f0c76020c78c807d0b1a184c6e083b9024a3c34209c59d0aea1d6a092c6f1128e17149ca4083800e0d640308579076e104c6c4805d006a0d5c3da924f0e9a203c09281f903c6020c74e8e7d23464a1470b813b1c750496786859d0249104e1ac83b70bae1a3c003800516f619bc03082f305c2474466583e7082637ba347c007000a0d645bd806100b63c641db84eb8cb63342241c65319a1104e066822c800f00145bd835908260f9400380610872016c784864719b9016e37986ed1d25001e0028b7b06b2104c1f280610de61bc437681a90c76120c2c68613000e253c9ca400786b20f9403e800516f61bcc376858d0c260854003806109d60ee40fd81fd03ca369c6aa8da3009a4a7402185bb00b637140e18dc70c7f09c45f344eb87ca) (ReplayFast.packedGroup 6 0x3ee20f4c98f131a1c6c4c94125836205642b2855706920d1c1a68385024a049c08c845b0a0a182c0f98fa4824b155c1a481b1070a3ea40ac8565068e0d340f4811908b6134c28281250c163e9437b89b113521c6c4dc41e9836210dc0ac898f131a1c9c49681b1086e05640f44127824e265424f898c83e725bc4cc85db133907a64c684af033a21820f3c08b215106c61a385570abe3e4c1a48f8f072217247ca41778a4a04920acc3470692314c0bb80e303620e141c98d6f02b107567c781cd873a3e8a0dac349068e3ab46b941b182ee038c1a3834918a606c46b98158836305dc07183470692314c756815882ef0d1c1a48c5302ee05f40acc34b069a05620bec349068e05f47c98fa107063eb20bec349068e05f41c7839b234d05f61a4834723660e248e9417786920d1c7568d7a82e7236c955891482df13fc9e041598a7a14e427740e381c60d241a3815882c30e846c94159829e3e3c1c58f90829f0e5c1c28f9e81c70e7c071412f860e1eb2092c349069a166a08cc5030d21040e081896908122602081c3fb080625d207fc53b01fb1bbc290923681c70d241a383a507264692066c5210f51027e21e835a810b037c06c80838e923fda03ec5510ab6183a03dc4251b6e4d92030c1631afd017622e936f08bd015e204840319950136202840b07fe3402024c1ed2325002e9288501034500162808e6e80030014024805d0016013474880571dc200145c185971c7209c403084e109ce01ec7728d390b5a16c47628ef5091e2e240ac8737000238bc0a68e09087635e203dc05d001605bc026c057000a38e41448593009a1364273845f0901017603d800480af001471c82e105de113c00580051c720a2402b8ef101062e0c03e85bb1dea15cc33c86f3068e1bc42c992c71dda165c13880610c8a01742e14057810600145c1807d0de60d1c3788593258e38e4144859704e201440309331090210c402b8f191e3e15c437b86510b864b3c2a34057800a405c1da80512662020c5c1807d0b76165c404821500c2021402b86510ae2179440885c2810b0184002901701061bbc3228707083633ea041c005170601f42d8800b05e901f600580051012075403e86db1dc901f60058005101207545df405d901e4b34349804988621202005c005170638e4404805105e60b84177805d00fa1704041800b25da114480b829302f60224034806d00de4d540be86d30b7d002e002800b010601f42e080491c71002e041805d000a164c26c84e7253a002a041c481000901f602e807d000a2e0c71c880900a2405c2408083010a3b3474685ad0b623b7414f8e68810b0fdc17982e1010a040c139808900d201b49aa81b11c3e0784711408585c20bbc354829281070fdc0028481202e017403e8e390b26202402882f305c2138417484e7253a013497586b702f60224034806d26aa091c0ca817d0ba239d47668e351bce19fc786407d800a0d3c6ec405d800a017403e80831b5200145c18ecd0b62078c734408383fa01f6002805d0b2606a46a78d7480bb01f41fb86f3000a0d1c378859300ba4b1c5c185bb0b621bbc33981fd1e1a3c54327808280fb0fdc3798005068e1bc42c9805d258e2e0c2dd85b11b0236246c8865f07ca19cc377807c80bb01840028b83010a027c02e85ab19e5017602e80051706165c03081e31cfa0f941b987bb0fa64acc2a1409f85e60ba46b48d810b5609246c483e50476304a042c1fd1a95020e1f2807d8e0e34ba01ac035101101561f383e51bdd012635486e6806b02a480b400d809a4baa005c04d08bd001e1fb8674800b001497a800b000a34e40fe8cf2800b00140038ecd03fa002a003c00b000a3a9c01a800707ee2dec03081a90b0e00347688579076e0d5c3d7881900aa085403e80491da901f6320933280ab00147538007001a3b441db800b006a01842bc83570f56161c19f86f30de206a490a9061002e15b42d8812f1cd23b640f382891d19002e00383f716f6001403082f305c206a400585871a723a9c6ba91d1001a3b4411683b700923b5466580cd00b5012637986f10b56251c2b6400d800a34e47538587000e0fdc5bd80610de61bc437781a900fa04946d78ed50772251c2b685ad118a3b72005c005001a35d40028ecd02e6001403080071d4e3b340058ed1009236bc1fb8b7b00aa3b5433780cd0872016e1f48dde80ab00140038ecd00160fdc417867502f901262ba814f0efe05cc76a882f1bbd002e0028ea70aea001c1fb8b7b00c201f402d800b1b5e18ec10a8039077204643d7924f0ea6203c9fd8ddf02e620bc76a85990b8500360d4800d009201546c2858d0bb2352a02ac08300aa0214041809f00aa1bcc78c85b50aea001c3778119249e203c9a980610b86167c97a8e7880ab0d2437986f1035216342ec856d0b6a015204fc3490de61bc40d48eb71d7616342da856c810706a40418eb70b1a17641a9408380c2166400386470aea170c407924f023206a4042807d0b1a17640f94049801a0d2400383f716f6018437982f30de20ba40d48f091d6601f42c68db90bb215b41dc8e750b6a3c34124823b18210036030800d0092020c75980d31bce03643bf8db88107020c97a835281074bd400383b70ca6175c1a483f716f6018437986f109b2139c0d480550b6a15b42c881e51d02020c738845b086e)) (q (ReplayFast.packedGroup 6 0x7c0cc832d25221bbc00b80250ce619d4276862b0196012419d82f701220224070404983e201222b8c5650aae0d1c1a6845d24ba134c309870f0d9219d21b8c49112560dc446683330462093c49884eb124a0db42618333049e24c41a48029003e214c771811f21a113ae1b888cd04620ccc127852b032e131a1b8c23109d6061c495850d0922126c1b889310a97150c29a45478a56131a2a1c7f7244e2432298c4d31bd113ae27a84f3127a0dd449444e7892e4aaa1b8c4bf06e1138631584e324d2092a26cc50d0a222342258c0f90add125e3b685348923226c1ff888e89130c1c241c32d08a1113e227896907fe251a229c30708a30b1c19e444f880a0fec4a7443ba5560eb405983fb268910e62798894886f1aa42618908883f1ab40838462882b0c442ff86fc88270c449ae4375883607f628381fc86e7093c1998371869200a400f834d0a4a1afc096849886df4c3c08e8de086b717fc9d142a185420b8c19e4359865a093a1abc19d01110d4e350846285eb146c0bf84230e964c3a176c5071bd10a86351830f05250a7e1a583470c1202a49264277833a2492118c07b124907f61a58347276107ee03d895e83e722d438e88c2836f01ec44741698a024e220aec15d12ea178447e415d8bb61774477411983e207648b340e38a3e124206ac7171279034619492be80f7005c00f80e30112034406a8349068e067c0ce815d02d224d425184a9126201ec49640d1823203540688349070a0e5c0db83372309034606a80d1036f005c00f931301c5034619b8349068e03441c59176836b147c2a041b181a640e209bc92906a224b208cc0df01c50356071855f0aae0d2400f8017011203540e182c90232461c94881e122b5046607180df002e007c071808901aa155c0e1855f059204641c19191252207848b041198abe007c1a3917b252207848a940d58692035488f855f0692007c0ec929122b503562af855701aa04646e181368233038c1a3811881ab038c1a380d50233037c08c40d581aa155c0b68137803e157c1a48347026e0e0c3b081d903f504de2af801f01620764948916081ab038c09b867101b608ac2af8347036204dc0da801f01c6035420d81f303b206dc0fdd29122a507ce89c91371fbe406410f83ed11e506de0ec81ed036e08740eac21b1ffd06de2af801f01c60d241a388f311de0db41a888f711ea09dc94886d7229106d607183470cde46fc89a920d01b6106c10e822b1ffa0ef44774137868e06c4071855f0aae172408c8e11026d06c61c381f1222904de89a920d241e087432188fc823304648d9838723ed04661c68383237d038e1a480e30abe046400f9291026e0e240f1915a826f0d1c0f19152824f046c08f88d28233038c1cf8393068e0d24087801f03c64c348a7410fa4ca0e4c1d4839f2351038e09b86f5023218ec07185570052005c1a3817d024e3e4c0da86690cce1ccc7dd8fbd0386043c2bc85cb1eca3d0c10e85e3103a1cfc0db81ed04fa3e1436b8fbe824f04dc1a483470232038c2ab8017036219a4093873303861b5c4f781ed146d06c61a4834703aa05661c283911f29049e0ac813702fa049c08c80e30abe155c1a4801f002e0d1c1a686690e661bec0e184d313de123c3689291146e076c40d417d8d4207f209bc11901c605641a4817d03e626b40bb8995026e06c47d04137932a0d241a381370cce25fc1b681d4826f26541a48029003e0d1c38888d5026e048c7a883851e9d07ce0ac817d13520d1c08c80e303f607cc1c283911f2a19a43338f971f321bdc3838f9b0d923e720fdc15902fa26a408c80e3036a19a433393731f7a1b243838fc083e70d241a38f8f073a3e8c33486671f4a3e9c37b87071f521b247d5417d82fa07ec0f983490e2e046407182311f4206d43338fbd01ae26141f68f308463157c1a4801f068e12bc43782cb146e4a4440d82b50392248c097891683f707cc196817703f6128c257819d10c907ee08c80e3036a19a433393730d921c320f9c3490e2e1c944a081771262128c7d081e986da24aa0bec17d127a1c7c4dc81e909460a7a0f4c11901c6157c00f81b50cce095c948891501ae092a0bec11901c605f420d80e3023206d43348fbb068e3e4c4bb83bd01ba3c8a0bec55f0692007c1a384af10da0b2c9488a3710360ad40e48921025e2452071c0e302f900f601e84b0836b0d241a3926a83630db44bf4125824a1c6c38b89b0824b26d439089b8823304641a383490aae157c0f94119823206c40ac83470692314c2b2855f06960d341c281b5024a07ec3508507024e13bc29281e90c6212a44d28fa683f704941a48347023206c41c2839d1f461b240ac834d03f608c425484af054226644c78869092a055c92e42a18e361c844dc829f82ee2672118c5650abe155c1a48569069a268c4ca89a9091e1c5429289ac83f715942af85570ad2129c2518867134626a40ce8ee6824b08c40714119836205642b2855f0aae0d242b4812508ce07ec1c284a3024e268c08c81fd12e2182c4d485db1f4907ee1a48fa1024a07ec1b6829f023225f214fc17d0463056420f41fd868e0d3476541fb869204947d0836d02b225fc7df81b1087a3d0c2188349024a3e841b6817d02b207ec4c08721130507ee0148017021e37a4283841e824b0d1c1a4855f0aae04940f9d2790b92) (q (ReplayFast.packedGroup 6 0x5ee193878282e720e40f681f103b2452a0aec32d0e1904960bd8163092901260ae804912be0684457871b0b2d0126024815d034222bc0bb81730a0e04920b9c04902ba07f40b9807b0aca155c1a5834707ae18341858db482e707a40b941fd8092057406c834b068e0f642ba83da83d3068445783ff081626020aec049034222bc0128557003e005c99e809102ba01ec0ce867306ea1b6c0e08089010207a41ff889a83d307a4058416f8a1e0d320aec1a1115e0244024933d07bd01260d088af089e00942af85570092057433885c882bb068445780490aca155c309888f00f6126c21c80170616070436a8eb90db64dac19e832b09b206740fd40498aca155c024816f0c1d0126024802506920d1c8eb9209236e48041c3816f081d01260ae80250bae19ac0fe817300f6155c00f8017038202c4044817b009105762eb80250ce2175c0ae93490daa06da0fec8e9128e177c4af41e983da3e0a0b7c0250ce503fe179859e80b70e341d38f8e80ab016c02a8eed07da378a02dc02506923b5402d8ec481ab00941a488150fce099477540b7a5b202c2012c0ff016e009406a88af082e05bc27f85d7006203f40fe888911761c64461413783de07640f88f76804b009407fc0d50ba10096012892901fe24ac1fc892481ff035445780b7083a06dc1a483470976130409b402581aa22bc0db80ff054207a401284bb098215ec375871911b625dc4368991133a0bd44c1457b92f626844c9886f11ba26e44c286e905e909de0db853b019e09da150c0d5033622ba13bc01f00a648dc17082f30002089a012c0d5115e06dc29b853b016e007c00b80250dda4dc491b80ad00a507a606a819f115d03fe05b80d5115e148420e81b701fe0b9c018870f0bae1b3c33a417da1de078c7ae40d58af61c7c4448199016e03542bd850f0b3a07a421c8717012209dc1ba88db02fa08c678e853482fb08c4257817c84ef03542bd850f0b3a07a438f888908720c2c75c8da1046207ec16382a08463126c03d8955095621620fdc5350fee489c425823103f62282118d2ad119507ee07c856f10e907a62ce857b03f603541a48347033a1c7c1188277097e04de09b81e9234904de09b89248b3b0354227417d812205f41ef457b816e02444614491a32645e41c39184869b14344c241fb816e02440fd888905971c7c46141fb816e02442b2855f0c72124405b866527461414269830b2692199c2af85570692007c00b834d24c21ccc36682cb0db24a440e1848f03f5124605b809111761c5c46140d5816e106c05b81fd117602dc04881fd01aa067405b809103fa0f7c03d8491003e005c1ba8089010205cc33186d51f621bdc7da43df92c61c5c4b3437590da1c5c43740d581aa26e4392894081ab1c7c06a40b786ea16746bb81b7002e0d2c1a380250af6170c1ef80ad083202da2e1c5010b860b7c9284375836e35dc2ce85650aae18342ba817706ea148445745758aca155c2ba860e87bf1bbc290853b0aca155c306834b068e48dc1ef808702bb05744d889010bbe25da2e8c1a1115d170e28080fc8b3b35dc2b98d77036e15942af863304160cc42ce80cf048e148400f92690e1d167629086ef003e014c2ce459f800208a22cec53b246d166e287851111b91666185833c8b2f05dc4b3457b915e05dc6bb45758a0e18322b9c177115d02ee08f80ba89db051c828417789da0ccc127809109da0ccc29481770aca157c014801f0266065438880c50c6513b60bb84b3065a114c196809109da0cf41858571916a1c8445d44ed865a05dc014824f002e041c2b8857f09a613b442584d910ea229c44188a1094a12c2276c347069a13b422e4571802e155c0e1855f003e4a440148107068e1b4c36686d108c207ee00f80170112256c8024177812215c40bb81fa8ae306740bb8727046107a60f489308a8f0c7c20fc1231b590dd6377923705ce0b7c38786cb0dfd05de0cb817706ea100c205894e86eb02444af83ff130105de0bb88a70936130c1ba84d90a6a1fdc913890d083d07a60f48924883f024446b819d0e4e23321bac4f1114105ce1a4834702e64ee41c38373872a3e420b9c349068e46940b091d4812306dc048817306e6151a048c09102e605f439288ba82fb00a400b8347069a1414350841e82e705cc1ba84c302f90dd60bb895b02e60dd421c8349068e226c44788a71142225428683ff06da108c1d683510a6a3a947508fd082e705dc048857112b605ca2b8c4c300f61c944b1417382ee43c42b8899d130626444b1850b06da108c1ff85350fee489c3e684730d6244a427181728ae31c940484177897e05da275c36d07dd13862528497261d0246444809109d609dc2af801f065a037c447807b09da035c27092671b36199c367870c89db00a400b8347069a0b1c36c86d3020e15ca13bc4c300f609da275c4ed033a13aa2b4c61707dd13b6295888f00f60dcc26343718666093a048c371065a093c0ce80910a5613b416384c7002e155c0e1855f003e4a44044895b222513b61b8832d049e067404884910a56155c00f80171b920c2418381c5098e02244ad8a6481230dc40ce837109120dc4014832d1d7212442ab80170ad20d1c1a6810704de070c04884ed1b920c242b886d50d9e15ce23184d30afd15c61a3857108c113b61a386d70db61182048c0b10abe) (ReplayFast.packedGroup 6 0x4a8c00182f68c13182418892a289f3425c383909484d709ac27c89b68d2324ec49b8715127d19fe2e481728cf31ad471b466b835606b40d781a927ba0bdc0db8df68ccf0764835459b8d6a191227cc71d135d09ae38c8723136508d60cf826b046a183c4234235834208d444e8885116e13f426087190e4622fc4588521086310742a0426b833e211c0cf81a1033610c40138015020e2274260826b0b36228c253888a84d713f42b385610ab215ac28f84250a82117420c826a888713f426085408863211c11a80270ac2007443f888510e222dc18c84f90d1a110c38c88a3117e12ec35f812d0ccd08d611a84c5108e08d425d8431093606840cd860f0b3721fc45188850b3621c2307c0f910fd166e160836e8a1314242cd9085073641ea2cdc389071e41f2284cf3f1e7a0e0c7a04431846a130444e4235804e00540cf8107086219ac43f8235113910c6280860e846b211c0d08885058214042b08559002a007421880f90cf241dc2848541046a106406f86d706d2222c93d810f1e851426284851f0b3604744514679895a222a335c19b10e1183e350845f046a20f220bc5010f52105c2fe93868867333c219911e84f70ac4056830b0cfd08d628085670ab21bec9bf841d0832183a056c66910fe19e401380150cd2041c3358847015a221411a923b0dde1bb445f88b70e2e0684455423584d206ac00e802703520c541958329065a04b4438887b117e05fc08d8d630dd64124856909f0ede09ec11a8734815b211c33c8027002a19a4083866b035606b400e81af0d220bdc05688bf06660cc4096887110f6086608d81c9215902b618b82fb04d200540d480230dd61c7438c871f116222dc4558d5326e22e5428080ad10ee227437f80f90d0a37f482e8fd5050608643c746918dde1bb445f8719116d1a3e2928e7a8cff19fc15b82b310a119fe42782bb123119e615a8669057a213a335c669004e00740c0812d030219ac42788c9057a046c710466b835606a415a8e6103b2391a334c015004e06bc0d48291051e1aa40844667a4f61252329c521275d191e288851d0a3634aa322c2691d1d190635e86b906961e822eac2b31da5135e2f584d724e6134c26f925105ba175226bc2d905ca494426b85d487fb0ff41f941858c561c4a0abc157255d026e0c181850056026c9e1463f8c7e3d4c85d8147209d18fe31f8f41028241d231fc13d02763e0a31ec24d07ae091a312c1591f1d031e1268e0d018d185621b90171315184e37484f90f45182e108912c8bcb1af4317933a8bb3157c38745d18d621e122b9c6c50d860a82221c4430ae61e0a06ac20b048e48e406a822688b7117c30a845a8b871494385459f8dd60bd22cec5010a3e15043d086a1245205bc02793308b370c646f0818c8b2f1484280870f0abe49ca2bdcedf255515d608e8d968ae71f643b845718dfe134c26d870f24760f7a04ec21f013915b6404910f07b515961888e9b1db649442f982a08abf16cc92885cd0221155e03a927c89b317342da82a088df2e543d082db05b21da438686270695113e211850b08e910e628f8f62881f14446df8534802f005c8a1426b802e09aa111c0170445102e00b8910818f005c06343e9802e1b8a1e8c01707a1023e00b808e87bf005c23743d7802e4fda1bac01727290d3600b86248697005c9df4349802e4f22050c01701410d1e00b92c68597005c3804111802e0442150c0170ad900ae00b802a853f49ec2ad83b285274a0c007883284ef149435f870a84cb099482083e723c509961f283e9206907f6022836283f700040f881e51c8907ce0f881d91ce907a60008d65043a36120e1c00103d2070c72b41e9843a086c6de41c3843e367a0dbc1d903de35a20bbc177036e30f430c8c40836f187c30e8d4682ef349c614861b1a4505be21284b708b5049e17582dd051d040e95480b081fb09741318bc681ab005c2c693f680af004c96e404d809a015c6684091876a10141fd805719b9015602a80911fee0edc7f6409187760ef48d94055a3f23ffc1dc91c0804b0db4750401f818a0cbc92f4017802e22bc09380910596040a00bc127004a15942ab834b068e06dc29d853f0a6e03f400f92370dda005c02a80cf0ce209dc1ec861280ab009402a4017802e24ac0b78984803f06dc29f801f0136035444d416f8e32260a07ec02501f9049e012812702de06dc29d853701fb21e407e416f8ae6049e0f98103802e2222024c5210e15005e0d088af02ee01240d088af002e15c414f81270e36040c0cc859b12f6237475c819d09e6264c43784ab0461049e00b88b48207005c02481a1115e040c14f857080f70cb42cc40298652490200bc19d003e157c024830902de499c0d088af0122155c0148017033204b404481e9067a0b8c0fd81c30bce0dd41ef8d9b010201ec36a82931b4212e40938f4b03c23d320fdc049061207a419e82e5004a005c00f80890ef6157c0b79267034222bc11380dd089e02da0f4c88f002e155c16381c3004a012400f80890052066409681a1115e02442cd877b0872157c0b7926700f6126c36d86731b3a0fdc1ba81fb026e020425c81271e9105be02480250abe0ca41058a3480930684457804903d202440b7841b087206741fb884b111e12bc29a87f7244e0664956887483d306844578177034222bc45a871b1185)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac42b83f910b513de27b84ad094e262227bc85f093e218a268c379267e1a2a218c31b0a421b1427e8430863713dc268831b0d8a0ed4363c4fd0a82137435087a117a6487422f44f78ad2107445944d191821c6445c431b8336227c46084f70dd621cc28e831b09a2067c08d88488d8b12ec24d84c503361ade43986af914a1904424446f88de410a345c627009119fe435899b0c822362335c3612026163c37d4669a2061102320c517088e353498745698ad2184e0cd88728ae7224c2b4c71d0ad223020c7c0b3031d15a618c888d080e14841a083430ae6226408d851b031e0634059877310fa1d0c2b493a883e70cc40f9460992f21c744b945d98a0215022cbc46f0fbe11d20c7c3410686146c93b818e8ae7067c424456b914a227c28b817f068a0d0c25086130ad513460bf8345068613443bb818c8ad71f7c2234565868a0d042b0c12308ea1f943bb890c8abf1c744cb4447868a0d0408e8474888b111426484468233046435b455989761d9226cc20b1c6511be1a183450f4511462f8801c8817140436c86d30dfe0b6487f43df80ea4a2a1e8c06f26450f361e6901286eb1804925434d8bfe19c21a5c6d10e1d0d263a690a286770cec67b872119f90cee38d871519e90ce655c89c501f22b82001c0030ed90b2e001875a8543000c237427b80061762135c00309b108d600185728447000c2af41fb800615920f9c0030b2d07a60018640802f000c00b41c38006324a0d7c003044506b6001840a8357000c1e841a980060f7a0bac00306e90446001834c815b000c1a540a180060d2204dc003014100ae00187f4804f000c16540238006044200ec0030541005601580038006009c1358023002a06b400e81af04ba095c131891311f60cc404d86c68007009c01180ad000605d4069823503f505d601380ad000624dc011823502e9000e01186ed0ad6000c19c80d90d5e1b1413d40ad833a009c49b819f015a05d60ba825f11c905d60118027035606b40d483110c12089c3c180dd016d02b62b08559035606a40ba867e804f009c011868b038608d405681e904a2241c19d81a283d3008c345823504ba02b2013c0230d16067c01380ad8386239447c82570e3e237c2288902804f070c12e88848047008c0ce80230ad6036401181c3061202b401381f30ef1009e0e18015004e19a40838309254615ac36b86db07a60ce423081e90cd51de619c80028acf07840f68f5a83f7159c0fd456b835a06a49a381c284d70cd40fd823504d5159e00e80270ef2068a0fdc5670ac215642b581fb126626ac38e89a28047008c4424783926e24cc20489268eff147c25d87a88ef33b8c167476d8616088a3b5c6730b9a19d23b2c51f08611d86072805f0e550a6e02f808b05351d6e28286a10f4217dc2f586ff0dba0b6c2e292d105411a9601986a489f713ec1d684d08ea7160c2c086fa8e9b004c00781328e97010c50b400da53a00323a4c71f0e2e28aa39fce3907b511be32086a108dd1cee83b813b1f09113e24e844e809b0244026409f8076027a0acc39302b1053e1cf814e82c30e640b046c5861e1b121abc4fd06ad10e625b8438830b0cc40c2416f89fa05ba39bc5871c9d03fe17080fe8e5f17d4487472d80023912389c0011ac908be809822e8e03130c39d46e386222f122ecc52506160cb42ec92a48d170c4434546cb8152355a334c309033a0b1c33446c78dda3a62348c33105ed09ae13586908d8b06bc0d4939c8d5f06ac0d4817d82fa07640f78f6c8007000c0e1468b8bfe4a8a228c1ab035a11420fdc1fb127e1c6c49b46878cca092a11ac6950469114619884508a9f1a2c343854e85eb4e842a040238d8a22dc36388b10d5e211c2b0801d004e008c20e82f509fe066c4388719117e1484329812d0a8221ec08d84bb1146222c92c8897019602cc1b6900a85eb1074448819b0d9621c442386e9003a009c38c88bf025a14842a084d509fa227444b82f52766228a365c871108e1ba426084bb113a228c17a88968d8f1c8c45b46c5916e1c940cf88aa8d5f1c9445546938a224ab2307c5071ced1146315824886af147c25b8540867706ac0d6832f0d890866369912883f71c9c38f89b283d3211c307889c838706740f482c703860b6405641918c3e02cc0c841e983860ca4196832b062a21dc45f887f10e221ec134817f0dd63aa43b7819d1ac6211a0e1c33b04321bb43778235038623fc481871711f1070e10c81ab035207ec2eb81c301b206dc0f481e31c8907ee10c833b046a0d5c0f986d103f61bb437781a90d2626dc4d3891f0e361c1c0d98451135d1a4e10c833b046a0d5c0f986d103f61bbc45f85670ac215642b581a90e2e1c54383891b134606cc228ce570cc6396a1abc21905c20cf219dc21905c211420fdc1ab0352397c0ec8e8483e706ac0d481fb03e6394a10cc219002a00741ab42198d261b1c19d830704321abc4714219860e06ac0d6801d004e087c36580cf033206743578247109e2324482812d057a0862365c1ab035208740be81e11fb11b1e0d581ad035e06a49ee82f68d2700c4349923a8d8b031412346b7a1ee079489a4693802a00741ab830706761a4c357c33b035606a4357817d03c207e47ad46af836621da349c8e3035206ac0b981ad04a2097c482891d048e0924069866317b5000e0d681af0612) (ReplayFast.packedGroup 6 0x2ce2433cc1d0e2e306a432ca110e2e283a431ca3b0e2e28e2430ca07095228023bcc32906124b4c0688779247e48f46fc83468ef30ca4105837f25a6006c3bc485fa11e3eb409d90de90b71c6c4f14859845a1634113485799461c5c652485587520e747c8485383d2061400e4803895e103a3a2c4ab01f214d413f8745100512f61d680b3097916562ca87270e3e1c946a845958b2a1c5c38d8cc48b2b331c3908cc8845f08bc2ca42358a4a17cc30283e9046a4a5a428c4d51215213e106801c845f0d842c7822e90973eb40f1916090931094247807925e5211e53b8a7d06a229e2421c50d075a0fec1f8483989ea2b62347c4b9084a149435f868f0b87170c918848e905713c456841298926123c0949130904f120411548258bfe1e82411c045243d20864f184ab16e1203e106822c8d231bbc10586908ac74bd48b0415f82be1b92137c5510aaa154c13792b08abb157440792e08abb15742b192e0903b01fc0aa481b87d2023a40cc7251a2d205626a90209027181c2fa801c851f0a5c366828e85171b7414586e486e74ee40b083732349204625784ab19d1203e1378c26901b4bd48009240901713c42798d0c900f072415347f5969e1c5c5a647f38c562e123f7c9e70e2e27923f6c7eb16fe1c845c047eb8e2e1c6c5be47e7a4b61c5c38d8a68821b006c007810c8fc306a4313815c8fbb16ac12547d99a661c6c69b47d386222e5203bc077048d136618885ff09b2105226bc62b09ae4ebc26984e30d7a1ae43df80ad1ccd1f1e76d81a88f7f06a499d47bd9db607ec74d81ad0d7a4cea3dac71d14c51ec635c81ac8f5f03e40a847ad8c0a17cc00e478f8f1e1c9c38f8d468f1f32e438d8cbc87fb18741fe4779a47e09ba39cc5110ef11cc639887388f072c4438d8b148ef314345b347618e322f82060c0c10ec10a6e060829a8a9f03042a7473d81821cf2395c0c10e551ce606087ee8e63030439c462981821cc207fc7191881031e39187191a8d00a69698e43005102ae19781810c020c34105862920be27c407f80ab02220324063476d8c8232a23b2c7210e4a32e23adc71716291cbe38b872519791ade38d8d488d5f35243908d468d07046c20746698e361c5c6a246458ede1dc439a87991d69190628d861d01664aac93a83fc8c2b143c1fd8613875a182695580b30c3e4d12099cd67255903b605783fc80ef03b403b81328acb16cc98d8732868716e41a144f788560072237c31109d20d84809858f0df9116e37086e50ce21a5c223c5c501590d161ff8534868749641c08075059d0d0625f869b0e661a8c16480ad0d821b8219fc6ed1bd21ccc18786a309aa134c2fb85eb0ae206a417186830e16189c056431b89860b2421b898b0d52164c37081a90c2a188c397880885ab1e8425c82cb0bee17ac168c6c10d7600720dac07d2635063e20d8c30830b188c26b40c1836a22b40608185114a128c44641859132030429982d1110e1c7c39388c111661afc1278525030a44a418a887d031e21ca168c19d0182126c42484ab094a227c452842505a223041ac868f110e0b5439288b885ab14143508de908b50b4642480c10956227c38f87170d6d07a63138276818303040da88ad114a22640f488870e4a1c7c39388b9118222cc29293af0d7e093c43e912905b221cc6a9889307f618220f4c0c1114a07a41ac88c083d306d4456871711721c6c459933d11263ae48b5889f0dd6067442481e902fe13da0f4c899036a22b41fd850d067e0d141a187eb05a21f1c07c83bf1102175c39940c1836a22b4285856510e6065c0f440bd818202f400a42d1867e0d141a184f10cd107a6424811f0c26111c18d889f05a2221c0f4871f118107a616888870e4a22e44398727225207a445942d190e6190435788c10a520cac1a083450a1611d43f2879d1d7215fc45c86b10dd211bc16882d50c8a0aac44082b126f11abe75c87171171190627a86ae86370d041a2850b08ea1f943bb817f0c820634169831b09ea227c35bc8870d5f3ae445c4447888e184e0da88ac8abf01149c044478c26111c38f855e8c2723040da88ad09e2142c2238873067e0d141a091290d623c0c3ef87410fae1fec220853501f2220430988b9061e379444983fb1131184e0da88ad0e4a066444342ad83920ab2223c1b5068a0d0c0bf8517023a111c3f287410eee063416987ed09e222b2237c345068211ba304c323031d06d60d081b5110d165e20c85408ae704fc79e456b875e00722afc88709ef0664439431b868a0d042cb41b5833e21240cd855f09ee0c6c9c481b486370c6c27f889289ef0c6c20c841d09ee25ca2afc49b09761ada0dac8c10636224c0da87050ad613fc30986af0a3e12ec2a041b5863606d427e84ff128a12b44b541b58e0a15ac24d81b509361c142b5831b0ae61c643ad87650abe18223b2c5fd268239ac20b931526a11d6e4cd84a712c1158628b85608d8b353423a468b8ce219fe34b81108abf129c2af899e8c13257438e89648ae72514253896c8ad70c6c20c841d0c1115a6025863689ef0c6c2b988ce89a30de493e8551001e0d9218dc569063622ca218c36502dd0c6e18d852108621b1420e854109aa09dc35f86270926123c03c927a88630c6c218819b09a210740cf856b09ee254c4ac84a110ad15ae362831b02d20d0443991d30cfe)) (q (ReplayFast.packedGroup 6 0x10d431487a5075a2132381c70309b21d22381c7170ade274a215c42b27e91b0e44884988d3b12ac63c4613817e030c00a4325864a12ca11ac2350e3e1c9c5bf423596961c6c5a741bb8fea1c7c3928b80811f0cc429293a90e1e1b0c31786ed04160c4404787ad1d0d023e18883310416032411a84db00624cac2eb80a524461c0c04781bb0d3a06b211ac331041608d482f9223014a06ec40d432582a20c941ac86130f822186541871b150d1f06194845306b214443a28eb910c21c6c8ba87c1159121862888ac510f212c4584474596421c6c58e461382a20ca42298359064a13cc3098a85150e29cc18584d91d72143c9308a6f14fa0ac418081b304d21d142028a768c270544194845306b20c94288861316422b2475c91750f8312c4586461382a20ca4229832509e60c9c3e08eb90c262afc08d84ab081e0fec55e4613864e13cc08d861315c2123e288848e8f8313cc08d861315cd15be18592610652082c20a85ff0ade38ca142c0c9050a175c3028031128627c404d80c30c7915be2ff8284864b1c5c1ac84f3150e046c18f87c0846308e47bd415182a20d6419281510462280c61287170e36143c6118c211d7222b460f8bf109563ae460f819909622cca118c32502a221942b78861142231142048eb9187612ac279819904622cea430c71b156115be0a88865064a22b42b78a1117fe3ae461d84ab03322cec28884b08adf054443288ad1d720c940cc89bf10c2143c27988670a6a101459883390ade2fba433c7f7244e358c5384865864a21940a8886709e6307420284af04620664434486782a20c9443284f3033221a4193811b0c26219a118c51104610c9619288b502a1225e2ef92fe90e717846a848478806341240ccd190e42346a192c819064a05441ac8af6903320640a8832503320d64543481982a20d6419289d506460d6408d87c18c262ba221dc5110875123e25584b0885b12bc29a4325891e1c6c579848f02a21f044e3819914f23ae4216835b115a143c192880389622aea192c17f1782319c6b183250edd1f060a881990e2e123c5228b630f821c5c3f5cd0307fe334a3e0c50f1a064aac6699227095e1f02309c4051005123e38d81510fd63ae424788790a1e024429a87f7244e0664048850f1032293430989e29033358c54147eb891e054438d8717103206643f548198c2a34b2247c15110323ae4287819906b622b424786cd1392184c4dd46cd880a0fec518448f891e133e20283fb15bd123e247850f0a6a1fdc3fc92270fae225c1d6861f0af629bc539884714fa03e419284cf0881123e25784ab16aa185466b435b861610542ff85e706b60b94719435b882a1a5c1ad84d309aa3b6c2f3830b067a3a2c36686d9041a123c43985b50039206640c88b6917310141fd8cde916f1c5c542861516010ab615e82ac864b0c943758eee916b442475c916a916706645b2450d8a1a143c5b648b18bf62532451c8a3047a08ec81148af81ae3c6a456c30b0d461ccc2f38453058e0b8c5d8487386b6367426a84d310e6205244bc9c91ac629ea430c89710c122ae53584ab1a7d229e57f8ab10c3e2c7a452cb350c322cea451d165047240f240cc19902a110b6257842c8fc31c9c40c46cd86221b321a4c163069113ee37484fa87e70fec1f9477d8cb61df22cec55b0fc1166e190859a8afb165466144d98bce136204fc57d013d166e08f859a8a5f13042ce44e18a2e13820a8c8a502a20134451852f0a661c7c39288a707fe28f46828d0306e21a3c19f8b5b19fe12c463248a7945e335466983710d1e0cfc5a88ccd09623162452c151009a228c20283fb146214bc299871f0e4a338466f83710d1e0cfc5a98cd70962316a451c1511143227c64c83ff1911227e20283fb191522761fd84091955226e56b8403159d226644c8ca107f632aa44cc4030812326244bc4ab155505460a884b2903b03cc40e48958a1a14445a2481189e613c451f415182a220441b888938e3e22463928b20911312bc67e481182a20dc438f8ab502a21c7c1b88af702a20dc438f881104a62a7a408c7270e3e149c2868b028a4f13cc3e989d5163e10542f38685102214d43fc87d7161a2b2457480f91d0505460a885268e131c84650452786e2126656d871715b105465668aa306e213cc4e1852711220b545688acf15b612ac28683ad0dd60c9430f85350fee1fe43fd883b0f92123438483f307de1ac4057836b11122adc08580f9056e05440898dd30932125416c842109aa15246fe87a291230dc4447cad7111b1c6c56d488b8dd21a3415b826901f24e62444c5e7110f0944546488599421c6c652482d97d2176c5f548058c3632aa0dcc69b0d4e0072093c6750ce2171441688050c71010e0218041024e06e2341c4ab0d05220e99280b086d301141b445bf8d8216fa440c1d126da16c433643f38a1a0fca2d4c5a906ed2016106880490ff0c7c207487d8282437a43dc5811c99203e26992fc8c674c6c319445d808a010422e4633901e18ca43cc9d109562c22366c6bb0d990cee295833b19f21c5c67d48759a5a1c5c69746cd8d821b3443a48778e2e345a43ac7ad0df921ce89e848e90e3082c18493672495084e2a8821290df1df4900864924111df632186552405060e0c1877c90db19cc3b5863890d712ac2578ce90e2e339a434cb3b0e2e) (q (ReplayFast.packedGroup 6 0x189a204c4d7030a0cd425991290f8e0f0e5568253152d025e04b83fb080a11dc05d409781f602ec07984cd094a142c38f84f30a6a1fe43e28b03012e1ab43998b0d0bae0f0c9bd409781761c7c07d80f308421334204852716062b24160832f094a13cc28585350ff612343fc87d70f8a031404b8b0d084603e422083c386a22ba204bc4f30a0a1e843508b950bae17dc16e83c326f6093431e8097069e199421380e1103a118a293ca9f04a62ad2204c0fb017603cc266850b0811133638f8b14884302ec210840507f611de38f8ce0884303ec05d871f09e62c542708a8688131c9c38f852681e702ec39280fb1126206c89487870d622c4c0d580f3064b2a741298ab281e7171c252850b09e617ec00385350fee2acc3ca811f055902ee192815501f61d4405d80f30e3610242798adb22521ac45468ad30bbe142c2528535023e1fdc3fc87fb0f9a1f142468d6b08ee2b4426684210d5a141435083bf156e0d3c15b922d08c502ee3a8832502aa03ec07984090e360c442798adb15a62e54894850b094a2b4435880ba81e70c940798ad68ea30c94079853195ae1c8456c4325833205560aa80f30a561e3c0d184f301f61d44541840914fe142c2528eb90a6a29f43fb87fb0846047c3e6848d08ee0c943588a730a6215fa3a8c75101f62c442048eb90a2213cc4018ce30a691f6653980f914f91f069378b4a8f1f03cc3c747658eca32ea3c7c0fb02ba1d44541872115091d4625284f3023a024443f46af96ea1c845bb415d96221c84589415581f603cc0aa86af0f0605742048b1f08122a0c204811d02f61dc43a087511d722b5a3a8c4090ea22c22357c4a509561e3c75c87d882bb2184279811d10fd055607d815d02a919a658f87171639075e43a871b0e4234c20aec7ed023a1294279815d10d221d20aec71b0e4220fa0aac6690d5d03ce079815d01f644a40cc81d702261ac42798ad30a1612940aa87f70f9a11ec567836d1595075e89487110c4606a42e3878703ae0b3c06b86750b1a22844414575861237220aec0f30a56057424481a282bb03cc295815d0345133e53d8abd091e2be20aec0fb02ba129428584f30aea138c35887c1099e14d23e0c7f7244e1f343e092ad25e229da3e0c90d14f515d626784a50a1613cc29a87f7244e15d453884f3094a142c29a811f0fee1e54539873984d21f022bac50b25590576279873902ba138c40186b10aea1014216457598ba04cc5ab415d95f60fec2798afb0e7215d42578b57155a10ec30b815d0d6204cc62e44e787f6139a2bac739155a1fd429a44db8d6a15d21a9c205273103ce07d84db03324eec24c883b01e61ab425284f315b62b4435a811f1ad61d043fd815481e720ec07d84db033212649dd80f315b5055644f853481e7227c25284f30a6a1fec24687fd0f861fdc3e687c9156e0b0c5658acf06da02041d683ef07560554383834f06a203cc2398ad1084214141a9483b81f6136c0cc8ad28eeb12bc647455d8586417226dc4b301f62de426d855d1d7222b45438ac9091e2c322aeceb901f622b42ae84a50eea29f4539811f0b361d9e3b383248eeb04740bd87710f321d042cd8abf0ea31ad43a8455d94fe3ae46718eb9160a12c456044db81f6136c4338b1489b71c5c5bc87751625049e20a869709b2179c20984db09a60c442ff86ed069a19d46ad8e8b024e16ac17280130ab91dd625284f3107604bc3ba92270f2a05ec2cd8b40907f12942798b81112234c241dc4a509e620ec3bac7f7117214d228ac775107e145241dd227107605ec59c8b6b0c3e1452448c11d10d30fec43f4867950e1294279811d10fe0fec5814865966e0984591484d84b62a6a385c33300ee0b3a313c6970e16189c00e4845835617ec2e3867501ba22c240dc3350965201e56080f91609200e3fb92270d2629fa3fac7f7244e1fd23e0c31d0f8115c618686ef0d461ccc76d85f30ae11fd657d92ab14fd1f0615e88068c2b3ae463a450f87f62aa20a8c615195103ee07d8151276a143c3d7c71f15ed143e07d850f15991c263848ca28a1f1ebc07d850f14860d6438d8a468a1f06643d78151065203ec1ac850f16ca20642298eb918da123c68647af81f6271c0a880fb0f5e1fcc57b47af8332143e0a880fb025e1c5c57a8eb90a1e1eb653c812b95da12ac40140fb825603ec3d68151276a10241fd889d0e3e34ba3d6c15101f604ac1fd87f311421c7c58147a58f4a1c9c38d8a2c8f4b29ac38f8a288e070dc42be412b82a203ec09593b50e062c7c3938ada8e071c7c38d8ad681f7066407d4435886a2ebc3928bea886b1c7c38b8bac825703ec0a887f3025627540a880fb0256066438f89c282570cbc0628dd3022606643f9812b086a097456d44358fe613cc38f850f05022b3c16a8ad1095614d43fc87fb0f8a12341928ab70e66175c9bd835115950c9615b87ae85031c7c24c412b865e03146e9812b0fe60c941408a9e864b0cbc0628dd30256066438f8a8d0503082c1bf41218bbe331207dc0fb064a26ea07dc151276a0c944ea83250e36274438f832502a21c0c4e186cd02a213cc288871701f614d40908eb9139612a44e241218e2e274a07dc3270dd605fc11987f70ff2489c3c68e1d11ce017c09789bd13a621144e0830b1d720c0493089cb056206cc13481210502119413f820701f6) (ReplayFast.packedGroup 6 0x11160918e0713d10fa613481c9121a048c70343bd87b64a341ae856a844308841adc35b10aa07ca1adc39707460e947ca42859f5e40541c88f9e844340947d64217809e0d9210acfbb241a07ac8b4418780221b8a047c21709d2023a0b6c16d030e052c0a68f46830f42540a38fbc82db467483c81491f1503b607392c8811f03b40cc821701da023c2f381270ece2b52093c5e707d103b6047821706221bb428c80ed041637b4194828481db023c10b85e70889036e2d9801c811f036c0c38217033218b40478b1b0ade2bc458b8a8115fa191c6b18e730c321dcc3bc874301d9036e10b8187066a023c09c8eb902163b6c0cc844508420d6c093813116e611bc06d8e7f100e2fe459f8c6f0322320206dc5ff0c760c4410a86f520aa412c39485791082205c2f185450b960ef482b8fd31d1622040b6822101b604dc822460b801e041a222caf1162e2abc540864115f90a0e1418351095a1e443d38444830f2b54561808f0272085c18882c1030e17fc41286fd021639fc237860a830f085c0c38a810d021d9e3fa8b1a8d030c4437683330a5244a43e385f3041a1a04067822c8c172bc45838ae3095a0d4483f86d920e1061e0c38519a5d2023e10b84e9029e067456a8217011e136428c8af0811f085c274814f033a023a10bca99042e182c4568766830b141c2fe86fb0d2e354c16c8e6b030a06a46dd801c842f085c0ce8768842f2a64561860b0ed206643c6933d029e2c6c19086eb1d7239fc13482b71d9e2a0408d8e1d042e1dba3c6ceb902164cf40a7830b06b23b0c5b98131158639fc0d990448ed32a643b3c25d15a9166e2cd811f09421d9a10bc3010f1a085c39a470d8bd617dc05682d108551a2e5788afd07f22b8a31ec5070bfa106c735868b0df518be82e86d920c9182e58b825f1531166619485988993132423a42db9cd62e5426186a10f420b6c16c87690be206a400e870d0b561b72304c3311cd618240d782db0c5e06b4305801c8c5f1a5c3b446098ab618bc3df45199006023c0a78421155e2b8c58d8afd07f20eb43fd8afd0a321822136c2eb04da18f2401c25d15311fee0cb8a80811f2bc456a808f0feb1c7458b426b892a2054135925087fb02cc1fe408f95aa023c60b47bd8d7e09dc25f8128811f2b54047814e8c5b0cc43de84d327521c3c31687c68fc306b49d4408f832e2a0458b8b1b15fa190455783310fc2023c58785710f7a2b0c26993ad0ba91f8658b826115311f7609189ba8f0b293c53089e50322283a35ac5c702211aae31584e30d7a28d2275c513075a0fe427542bf8d6a27320a7c14f0342273a0a7c9cf029e0afc3c286ab13851e3e28a8a248d571aac38c878e8fb713f422f409b813608aa28ac51512191dde38c8a0e89f71ddc27d46aba6e2274a15fc9cf029e1aac15f89c28f5f1ebc1bc47ada0264a5433a42bf8f1e0afc38c89d2857f1e3c0cd85010ab20afc4dd46c789821b1a15fc69513820afc4e686950cf3270413486788f1f194c4ea4785937e095c4e146ab937e270c12989bc8acb243430d851487d31c4489481810d560fa42b2414f939e06840a7873793a2270c13089bc829f27440a789c683e746d48fb839f1f5d053e3c281f3029d1896980810f0c49053e3c7819b0a0207ec1888b950d2a494437f8589041636943d687db080e053c06980d9044e4a743a587370496088c2da86e5092212ec098865d066e481c8ea90e108e228920a7c14f09761b541b987af8b6a0df412580c324f9053e32687af0b6216ac2d7884b029e46e23d7c65d0c9a1ebc2da92028fb7287c38e8a3a8f5b14fc06f80d7138a1eb43d785b10fb91ebe980810f0cba05647d147ad8b6a1e6e97a824a8f1f096413189fe8dc7003c06541f38f0a0c4428086e303e626fc4e4864113751e164e781a10ea31d444e1872313a11d46515826314d11c262c382968c4f1afc02444db89b61c5438e8a2a89b728a438c8a68855b171c00e412b800e04ac15684cf959a1c9c5794409993a1c9c68743278fc21c22156c12b0122001c566872515ea135c2108aa702f7094c548412b8256024400380fb03323ae4577850b09121eb2095c19901f6001c57784a52212047c53c831f081e2bac1ff8adc81772aec07c8aec8123001c04880bb1a3204ac3938ca4825702ec003809101f6344440c88b31d72202c08f84a51a320c7c423840e8177024400380bb0e3e221205dc1990176024400380fb02561c6c75c8b611a120c9c26d412b8e36343a05dc00701221c6c43b40918122001c3d740918122001c0cc8acc8123001c05d809116862d94456871716c5024605d8091094a001c08e812b0d5a22b464d8423194a0c7c35a8784825702ec048800710ae04bc57b811d02f61c5c3b88c230f321ad415640bb800e29e407d8b79000e02ec5668eb9025502ee57b871715e9024607d8aef000f02ec00380f30e4e102419984cf0122149c2b8825d1535149e39384e18e4a2c72048c4a50a1644a435884f3158a047c3f8879b0fb6024429a44cf81f602ec00384778e4e2c42204c81b017503ce39380978e3e2c7a003c09701e602ec27980fb067e135c15084090a1612942108477225206ac35885c70bee133c0038534899f1fdc3ca84cf16b2094c55044cf96b22a2a23bc4f308ee0fec267447789c23c1a210c1850826105476d87c709a6)))) (q (q (ReplayFast.packedGroup 6 0x6740aa848302aa12242574155846a0cd425c83b502aa297c3208a48897313a40958a40892f049c0dd81d7092e06741da833502aa273224bc1bb033a125a257c7210d6d125e08081bb03ae125c241872104aa2f7a241c3071a8a1c5c2418d46892f0bb411b8a40885b2c4412a8a96846b10b45ae819d046910b617686ae83af075c0ce81ba868b17443a2433b81662bfa0ebc1bb068a04040eb835901f60cec07d933d085a21ac8ba88630e2e191a216d0f1085a218c24b8a510e2e293a24bc51125560ffc24b442da1e20c8c2168717097234842578ce889730c8c581863915d110b6191842c895f046c40e442d96022c2c31c8ae68677140c21282c70d5212e43ea86e310124daa0ebc10101f60d6427081d7095e10b4356833a885b1384176842d0e421c5c455442d91121c6c2bf41d78a2210b435681d72556489c19d87f707fe14d427a8744885b10b437a85d18e4219a2270c2ed0fcd10b628882ed03ae43c495592270fee14d420183ff19f10d160dd819d06890a8e151861f0c3a2dfa151c2a316d90d160dd8101024e0d1407d82ed06b2114c193842d150d12663388673086b1714050442d8e2e13821a2c0fb05da0d643f642a38c362da20ddc1010376095c5694235800e277a0ddc1bb046a040412b80fb097e06e41a08498837708d408081bb0a220a8c17686810e4a1c7c6a48d252556489c3fb83450ba20c6c5308cef07fe10b21a2cd25086a33bc6af83448d030bb41918cbb09ea1cbc65486810636289408d87750a9a103a340ccb105da32ec27a851119524aac91387f7191e0ffc25485348a9b0ffc647443589ea13c469a42a3846a04042f4854d0dc6094421a423f854608fa31cc3ff0c6713c4341454d8d3607a413b80a10c4600742e3841b0ce906ee11a8101024e17a40dd8b490e4a2dda0ddc5e90376093c1938f0f0e4a13861288b2a864f0b9416c935483731a6c35f81e904ee188c0dc801d0b8e1b72173c6390b5619d211ac101024e0b9c58884e101f608d42a68595064e09dc30b86330e4a10ec6964633887632aa2a6c4e101f60b24351854d012f025c56b4235859208d4319840889c30bb42708ad688131f043928b7c85cf1c9c173876516920bb43b6840885cf1c8439382e701f61a0439483270c8232b2394c0fb05921c6c39386a30a9a2b6a340c2c90f8208d4319c6a30a990b9e39087270c8a1bbc17686bf0a4a093c13b87c105b20b9c18a8729196a482c3408a2b059212fc37285ab04aa2eb405486328d031a0c2018cac8ba313d4589457f9a7a12ac53443eb87d6096c1298b2887d72d2c12a8b2482030404550418d893a0cfa080c18d033a04021f1c31f067f048c207418d8202049c19f84f50dd21c943908717165e302c607831b107e30146038123063e108c24e851102fe0634207876f0ee21e8c3a083e308e90cfe080833f0d5a30342e8831b0ed10cfe080812707d615fc19f8c0d063217443b48681107e30fc091840f185e0ffc60d483f859207a42a682771077188c0dc433f90760cfc551871f156920ee55187271561153625f854c8d0330e42548c1a8ba31a04606457f965e2ce438f8b3b067e1c9c59b43eb89e22aaa080c12702022cb44fe857f07d62ff427a871717fe0d645fb8bf3094a047418f840f07fe2fba1f5c3eb020215fc4fe8127165a3ae45fa933d17f61c6c5ff835917ee0b4c5f943eb8afe0cd408089fd024e05545f842d38846047425584f10a2205fc2018535081e1fdc3fc82d3244e1f343d183eb11d915fe08089fd17da1c9c38f872517f62ffc5fe8185025504060938825060e0b1c41d89d9020228344568a0f0e2e372450841018e421c6c5078a111bd23ae41ac84d3140e0404504857f08460c7c09185d09077209441d84890e2e2ad241dc2371565209609384b287c70f8c601477988361de240ec3ff081d06d654482611561049e0cc81b5024e2ada40dcac70e422b1240ccc850e2e320a40bc1731fc2366a3e3c71b1591178e5648717158d06d60cb81b486870d0c9b08938836b1f1c0938199138604ac0da88450bc51dd62528774836b06640da88170a6102f616782010179205e2fc812a901728ac3908a28900b32ac3908cac8f8f065c3e343eb87d6113a401c61f10091fee56783ff159519162ca85070c891fd624e84a319191f1e09381991386024417684988f4f187465747978dbe41849714791893a272a195c32b08a51e36252849d14b5049e0cb81270f1a04ac4e0478d8f1a049c3c88727030a2b123c8c78d024e1c9c39285f919051e36093871f15911de6054860124a61b2a340c7270d0119166f485948203191425284ab186503be100810101de4baa3b4c71f0e4a311a322ca07093a28222f1c0a9061a44a438885b30c65049e2f18645024e19140dac33f061e1a8c37e87111bca06d2322c6450a4d1d9e393872514d11cfe129884c8e53121425c884922624ce2322c1970e4a17e409589d28bf3106c0d585c70bf219d22f1c893032e0cd438f86450bc61e92322c30f1aa604ac32246e3861a180420d93550ef619d410685c50c711a063928c428c8f12a452c4645867e27522f1c2ed012108de6f48507025506260bf811b0c8a062411c82370f2d15e620d80a90c021cfc36543e184d20c7475483e08ad70c8c9b4454588363bda28cd39b242a19b2237c1eb201d) (ReplayFast.packedGroup 6 0x5e48d941cd854206d40e693410256270a150c1cd036a4d042858acd159613cc2518405032e14d42a18a74839b06d415084e9039a2ada150c7f5105605642858acd15a22b6c56584050a6a1fdc3e487cd09d62b3a136c4d9069906d60ac828082f703e4568415982f614b40bd826d036a135c0c282a102560c1c0ac850b137e272c2b889c9138e26ec24e82b304d244a438886b10c2e0f8c29a41b584da1c940bd81b487c71fdc3e4879507e608e478541b593a606d4542426d82f609b219fc1270c5509b64e18a75036b17e4095417b84da135c2108185054212bc1f1817b093a2a541298aaa82f705ec5498253155105ee18c833f07f605ec0da433fa2d60cfa1f1d16b0fea22841f144af84da108426b8633032e3c1a136c26d095e1c9428183f1059e0c6448687710e82144429592c51602048c264452b8a22142c48692270fee14d42958257185d14ae1ff861a8a23128c30d4503832e0b3c12b8b38895f09b431983f1059e2b3c25783ff180209445cf44af907211a6565850b0946152a1f8c41b0a061de2136d109095e0fc42e8833104d90fc625791090a16191418d84690e4a0c642b2890d0c721dcc251874319be334c60d8c61075a1754059846b07e111a60bf91090a16119c45083e3094614ac2888c9518020eb437480b32556048c3b7818b08d21e8a324ca9d03662b1a323ca8d03662ada322c4af2212174623385d10e4a0c646af86398aca0cfa2e8c4af11421742136c26d0423084435544af832e12bc319c19714e918ae59e8725168115ee53a84af8e4a2a120c6c4af0af6063450343e1856a0f82264c50b07fe0db4264840e8c4b429c0ec81ef216642747aa461d941e094c4fd461b977a094c60d45e78d7a36ea273c4f309cd1746795850b0b3b1fd42a5459598ae1c8462a458d88460eb428586eb0f461f2c3ef84eb88461274275836d0e0e3c0a2bfc287153d07363fd81cc851f05fc4df89c9051e26f22bdca0307f628122b8c6cd138d0c1e0dd812713b50a8e1518307166d159645c87ea869b0c442f385ff069a105476d86751d4638cc2e2884e8a07140c05486010af24a3427287008a8b200c3d3432186420c74607452b9916128c65445119912128c64e42e788361804173877a8a1f0ffc574450d832e2a1a222c31f088913ee28d857a89db4d0436344e188124a821adc49b06b512ce2bc85448053198c01444af9022053a0acc12b02b110ae35d842a88c715442ce446182022fe2223c139003d06ee13881ba82ab09c40aa409182720242003c3b5000d04ae09c812a87630c0c445434986223a2a13dcb9917362e5c38d827b17390cbe7fd80b0860f0a8c45241d583aa087c41441d583aa44da090c5e102410c0618081b3060d0c3e0f881ef1f5d0c362ee8d1a860f0ad46ff42cf883618ac27186b909310a3e19192ab04d23ac2143c1b3159109b631584c3275e137426987bf0b8e4f1c33642198c822e8a062c62b164e03142c087be841f0fac43241cd951a106c2a2932e836b143c55341ad83662a220cac73f036905ce0258c3082af20b45e440c9861e1a8c37f84d50dfa1b7c5d98446818b18ac33840958a22143200ac6ef0662032418680a9002a4cac3484015861a082c0548095095e08b442c80c50029041620f8a58817f298c38f8a24803f09c40dd801f025e12ca051c12b0e4e270a04ac20f017e0ec40518094818b030c13640bd921a2c4a030c06101b2366a055d2210c6101de18f863280c3366c0b980df0ad9007e13881bb00c204bc00f87870156136404881cc803f018413881bb003e09c40dd8061025e0cbc167857102561022030c0770d5a09c40dd834904e206ec0cc80c500ee1ab4354832f0a56102438185950256041405e8711170e06b4183835d0d5a16548948033017a14ac38186a926ae055c10c80ef08c201841439005021e12945db825d191d055e9ab80330d4a4b9c6cd407784e206ec19780c5033201dc07d828f0f0e04ac0e6830f0d461bfc39984d30bee06541368156851f0664062828e859f02443d2428f81f60cbc09584090f4a0c3c39982cf0e2244a45c381ad09c216343a692af051d01de13881bb00ee0bb41a4c1990f0e0a0203bc2ed03320314197852b0812191438182cf0e2244a45c381ad00664d5c06282cf065e37cc16e807704320d2498c922485030a0436141cd8e9228b43928a6c82b313cc4e3410fa6021894087815903990416281835f020a1d3470d846286870e3c8ef42978daa0a520e0c0df01b20d0c9c141578e9a055c0e082968687029c06f834289c30bac38540d581aa190c324920c81ab484c32a920e80ef1d346ee82eb00ed007e062832f0302082c186801f015227c406a44af84160c349f74343808a0f62183c079068508de27d856a837705540808127104a08dc18381bb115a12bc263c71713a912be233878514d906ee0dd87ef13ce22b442d43078912209211bc155104a049c11b812b083612bc2448467094a047c22982e3058e0c1c26386a926d638943cb92fb20c219ca263c1310a560af426390bc846f122411b8344897313b47aa44af860e114c1729354892f02cc52644098ece202a19ac9dd13c61c8c4f241d788121c9c3e041bb93aa15944e84155837606740aa81d703760cd424484838eb62c4a19ad33d046b04ac4e641558202049c0dd81d7092e)) (q (ReplayFast.packedGroup 6 0x3ce051802502aa0734080833f01e603ec2bc81d70e4a06420ebc68f14263134627807707fe31220e6c0a3004a05540e680fb06e2093c2bc83150d1e075c39282110c3a0a3c129848f18710a3e2478bd684231c94012815501f615e459582511671075e0eb821104a227fc2478c04842327b42478ba483af482c4ee8b2f169a2c945a3820509560ec20e6c02503772b4c3928b128323094c5cd40f398a21c9463d40a3804a028c21080c507862b4a062c1e9049e0b8c16c842b0e1a3b5c42940a3832e028c39280c504ee185c07983f1064903ce392857b15662c0421d8af4818b028c392802504ae30fa051c0a307e202f64438aa2814700940cb8ad304ee185c53a8acf159a013621d8aa2804b0134079802501460ca422981bb018a028c0cc819d009a009405e871b0a161e34095ca87161a12c44ea40c581e6028c1948453009a00940dd8025014606740268191017b3ae41a240a3809a028c393888c814701340128096809b01340798331017a1c840518453018a3ae456340c5814603cc1988453033a066402680250421028e05e8727009a03cc01280a3025602f4393804d01e6031455b412b817a1c9c02680f3004a04ac051c0a30812111c2ca412b817a1c9c0798025032e04ac30488991056142c2ce8a7482571c9c41587210a16119c0eb88051296100c29a87f7244e40a205ec0f3009a0cc401280bd08a62b12062c331086e262c5c387470b261f8205ec04d01e60cc40128ac500f62b5c6f482ed0d5a134c0958b090e1e274424e83170d62065c20f8a8281471824051404d81e6009402687270e4207341478199017a3ae4304916b025615c43c880c4817b06644e98b01150a04742528467017a0c7c3b8874109922b9a147c9c300f6182409541cd833a03cc0cb804d0e4e009403d889b14ea182456684f308d1013613880f3004a2bfc02689d1094a04ac304807b163a066427a8a83023a0c7c20783ff15c901360798025032e06745418aff0a1601ec56b860905420c64267804d0d6213cc1d6890d02464cec3b9840f0c2e1d0c9c641bb8f8e2b120dac10b13aa2c342bf80f90ab9064658f89d10b362c22093c8190e421c6c64340f38322049c07981cd037600940da8eb904232b144e08a73157e0b4c55e41b5832207340dd80251035064607981cd004a08440c881b51d7229c4555848f137d06d655887211565064610881cd032206d409584e9031a094453741b5831a26ea0c8c1cd042200940c88721036906460dd81908423066407941cd833a03ca0dac18d150906465588ac5031a2a0a079c19101e606d439389c3154604ac2748255151906d60798191004a06d44e88211025503ce147802501e60732136c72715622bfc541843b04d90a3e0c88025051e141416d87d30d421e845ca84c300fa0b6498d927309ba48aa150ca830baa2b12147c1cd032200940cb87270a162ac457f8b0915061274273826d899e08462748194839b2a8c0da8191004a2b3c0cb8a750c82095426784e9151906d60128ad6835b2b3c1fe92750ad50646012807a831b0ad40d6407b8a4e14c202cc30908364d5405486010bde08346188675067a0d2c1734025804a067400f8025033a016499e8199025601ec2b7842113aa26ec4df8191139101ee0128059267a04ac0cc819d00f606342cc82b113aa19e44dd40c58256142c0628534831b00940ce8059033201ec99e812b08ce27544dd89c1137e26f43ee86eb057e05fc1f0407ba67a04ac75c84d700f60ac40da831f031a06b412889ea80b300940ce8059039a15e410841cd80b200940ce81cd0836084609580c8839b01640e6812b0966056405882110e2e2c041ff8ae68423143c58141cd804a01640ce80c883932a1c38b8a8482f302840bc41b593ae09444ec41ad86460fa2062c7f7244e24344dd4059804a067406280590aea06642bc82b1025627044e489bf137609a405981c908890316196819d03320b3c062812b22120fdc4e289bb0fba128c43f4059804a06740d6853300b2106c13641ad88c6067423381d100b206642598131036a084408e81cd035a0b0c143d0ad03b2427a0e6ca8b04a204020d6c11d0c4a1b6c4a881ad039a09e63b887990e710846537825114e106d64e986e90369031610880c484db06740cc850b00b212cc05886490dd213d40da84a50a6a1fdc91381cd0d2629ca0e6c1ad1df606cc53741b593820a3c4dd41798ce219d431182ac82b315fc38b86488193131c4e94059825626f412889be804b06d402c86ad0bd245ac095846702b21c7c56689c315a20b24064923515960d44567933f004a16320acc1b500b21ab42f4916b025605642858b0d13aa2bdc24e8ae9080a14d43fb9227121a143202cc1cd0e3e06d40ac8059268204ac4ea81b500b207340ac84c305961ac438f8ac90baa143202cc1cd0e3e06d40ac80590f1a042c5648b0d13aa0b0407c812b0a0e13a42fe8a9f0df60a1c259862e80b305640da81cd0e3e142c5648b0d117a13c424e842302f20fdc20d853516062ba457b87f70ff21ff41d6835106da1f243e687c50fae1f0c1df83c107de210c2278473088210fc1d585770b9600dc2d0808b00b20394344873082f32b241368179160612cc2bf850f016105e65868423093a142c57b8ae909e210141a885350ff21f5c220843f04fa09e4058901d22f2) (q (ReplayFast.packedGroup 6 0x2a54549811d01924c3a030c3bf151a08840308a9509fa156454b811d261e10743b893890f322a7c1e1869505962a2c35887f080c304e403083bf151a0c6411085590a022a7417e86e90e322a7c3f981b915122a2c13482bb031101861df8a8d137a088454b8517023a108c250841d00c22a7c1e1869515160b0407c836e87871c6454e40618442194c066816915122a44549806115390f0654d82210a2e1c8c54e8695151604cc3588113032903266a680c8877f068411043b18aa237d21d5d0e1232604f4848437f8a7e0c3618684b9029a052c79b430d9e9a42f40a49048815749c4055415782ae0dfc2ef830c86ff21cc68c43759522177457a435b9536225c579435385da02cc183434d8b0a162c33a434b842623821a4c77d10de193c32f9216868b02a41ed848127150d06108871901e50cfe3918210867b15540bc433b8152180420d83da8007000c73f432580061a2a047c003011d053e001814e8647000c767432180061e2218ac0030eb90c1e00189e085f3000c4fb42f780062e32176c00314150b9e0018b1885b7000c5b742d7800630d216ac003161d0b4e0018d408593000c54042c380062d7a15fc003167d0ab60018a268543000c660428f80063242140c00318d109ee0018a1884eb000c63f427180062972136c003139d09ae0018a66846f000c5f2423580062ea2110c003153108460018ad4841b000c57141fb800622a20f9c00315e1075e0018ac2839f000c58341cd800610420e4c0031a5107060018afc837f000c55741bd800630aa0ddc003181106d60018b16835f000c52541ad800631ba0c8c00319e9061683e815fa1220e1c842415d84163a5491c4159a1a24cb4870415589fe165a0a9c581225d05465a68715169504ae65d8715197104a637886f3003904060808112824f14040fd4113866243fa080c7b1275503ee16c900681e7000c58d40c98a26108c24f836d08e903162fe860f101e15a461840bf84420d6c05f81f3073646fa05fc3a7254d02f614c879a81471c8c38c8b7e812f05fc18186e904d20b5c4f440958bba176c5d0407b900601ea048c0a906e901ee6058619180501de07c8b0c802b02a41058309045a17d41138859002a0cb40d4870f10e238e426984df001e0f6406b837e80c305fc11b404d84ea0232012c6bf251d007e13b862303d214942e384f70f79001e069808c8007025c048807b000e0094030804d01f6000c00f81270dea0c2c2748507067a0ca4080825104f5000e0038091009a03ec030809700f6009416381270dea1bb41858eb91cd6000c27485071ce63b0c36086ff0a921b5c06281cf0b6e16f41948199092a4b7c76382f70482025406f80d904f6028c041853300ee1c6c34e8a1c80ef208450d80770c29020e1328082814731cc38d8c70812b4d0c0878c5f0e36318a030c07b012e001c0518eb9009a024407d8095017e0c2c19e83290332141c37f827109d239ac0df929f0006032436a8061213a4e7c05e8d8681931b0437281cf0b5e444c99c81c0812b028c003830b0122013407d85070dfe1b6436b819900061b0413884e91cd606fc75c809700f603142db8095017e09c4085812b0e3613e458480f913a1031604b807b023202fe43c871b22e902f613881b50e362ac419d8a828147025c03d8344812f0244003819d01f6007c03d933d0bc60244003819d01f6106c00f84b30af24cf403d8159016214cc06482c304d206640e4811b0d260c7c3b8848d0f32054c0f182a6812301ec012878300f6001c012819d012e4cf404889cc812f0094241807b800e00941ac807b012e028c30484e9085a2ab2051c025000e0d640ae8097800e01ec1968359004a0b3c2298579155a094454b407b809a001c1ac8025046901360ce8007809a001c03d8727012d01ee03d80a3009a001c9da837104ee185c136404d800e223c05e80a300f6001c01293b502aa31546268371167a09dc30b93b50202013412a8c4b09d22e4a05ec0bd000e223a05ec0a300f60dc412782d9172a02f44e18a75091e2b4205ec0a3049e0b6435f807b04ee12fc05f80bd035e16ac0af40bd814601ec25f80bf02260dc49da8007112a133c05e8aa2817f093c171842b05b21afc13b826b102a1a7c37f40bd94ea06b456b40a3804a001c23b80c480f701ec003c0bd01e61364003871f0146097454f4007817a009405f80f30c7a001c5698341156d02fe05e802501e618f400380bd01e6136431e80c505aa2a3425f8271017e38e490a8fe1037a14640078acb2796043a05fcacd0c8e2b4456584a906a202fa003c0fb000d02fe88a9013203e075205ec0a3004a05540a8871f1592054438f802502aa02fc05e80fb0af2028c14082d50c1e49240944151954600940aa8ab7017a028c190802502aa02fc07d857905020b546a9860f05f21a1492481290dd609a441589c315a22a340bd82b709560d4a094c2cd036902f605180bd0e3e2ad412b80bd817e12fc012815501e602f420a85ff08263b6c34b84d509a60d24106801d05a21714094866c81e7028c14040bf804a055405f841b014612cc2bc84cd004a31445d38ca90366153405840bf804a028c26680a3004a32f46038c9d017e05445a440bf804a028c0488197017d028e0518025276a135c0dd40c5804a2b4a051c025014603cc0c280c50469001e51280071939) (ReplayFast.packedGroup 6 0x100a190c395004d09be137833f06e509be0ae83208453129c013415d89120052017c36d004d005631d832d0dde023c19c85e502ba4bd49489393142a006c00783510612082c00a925f10e203740178e55045238e402d402f805e09bc897415d8c760ce4047815d06a3097c064415d81a20054067815c867309640df432181e6023c38a82e682bb082c1948309249605741098a3486333e0485c813b20e5087e10f8fdd043a3fd210fc21b043e448a185c3ab276e3dfc1c791768407066c0c081b50f0e080a17dc0130036022217ac081004d080e0cc819b04050a16142802685a70d349a142b985563f8c1db8fe480b7016c013410f821e009a143c351004d09d623d84cb08f10626134831905820bec0c441eb889221420f0c42520c507460c286bf0b86124a0b9c361268605cc3d4418589aa20f20afc51f05e9040e1b090130825018637a8373033e0182062c0c502060ea41cf908082073d141ce8f3c818b424c7a183a120fd018637a83730d2a040c0d082cd083a14041f1819b02624dc403086710ce6116c28c85fd0bd617140a7802305b20b7451a8f13264e0af406241038dea0dcc20e80610f6e1bd41b9841d0a02018408186ff0daa19ca081c6f506e6107403086730dea0dcc34a830b05ba0b6420e83e3033604c49b880610b8a485436a860f029e28d40e882bd1e26031608d8286815b10ac0c2406180c2023a001c26d0006075a030c10300c21404062815f0df2088c2fb869707ae107c05680d30bfa067c0a785410a460f8c34a84ed26b60d84085816103c20ce440384a704ea0ae40f291de83c30fcc6e6832082c3015c972415f883e040c05680d300c205a428086ff0dba0b6416e85b3220a091c43640ad818a17f420f8103033e053c2fb80610a02150429183e30d2a1bd4276935b06c2042c142833902be1b742d980ad0262373433b9059209641443d98f3682bf1a5420f8103033e13b403083e326b60a1419c810b018a17dc9b8869707ae4e6c09b905b20ce07ac79c40c580c2107c33a40618cc6103403086d702061404364936d083e13b42a080c5252a20041f1935b0d2a4dc490a8523033e042c0a7813102be058440384a70866076415c41619e261424003811b03da41220afc69502160ce421b904903c2411a081c1030cc61b542064103883e0f8c9ad802709821084307840d2026131420f83e300b6066c0b084c509821084307840d2026107c34a93712736040c085814f07c6057c215842d100d057e169815f0da60fc40c2880703e211c48ea442b885642241c1908088570e3421542d385a610c2190d04f20a641341909002886f066c6e64431a1c2430c1c390d0885b047c169442b873241ea210c41f0d2e1a7c36c93710d2a1dac1a38816883f1074047420d881a023a030c69f0cfd009e20f8a7708422b9c106842b15d214840138acb085a2b949b88061275e094c552442d88422b9c10680271596098412d8a8f0c5a2a92215c42b159610b438e8ae4885b107c53b842115ce08349b8825d00c110ae0d0820c8843083421081a115951086210871915d110863918ae5041a194c12b8aa4883f066c1064415875a13ea209c69f08190d0e1b287ff06c500ae31b858f005611541d7836484eb0dac13a834308e243941c690de84eb0e4413a4411a6ce03ea207c7230369102615f8281035a12f423044058416035c06e868701f6091a0bccb8702f10dce04782e68407023c181417f863e05fc23282031cb904969a5812486df3dc42ab8f28868747fc908838d23cd0a16142836f06860dcc7d0415f82be1242201c64d21d10b4e1698399071a43021ffc72d03c61c4a1fec501011d00f621e827d043600f21fdc3fb086105ee0bd8ab687f705bc027922887e70fcc83d9089073a421a1f9c3f321260e1484043f387220e1c83f43f187e20fcc903838323990fce1c6838723790fc68ee91b1073247ba1f4c3e921a6461c0a08fa087d30fa485c81431f010fa60a2814d1ea10eae8bc918507123e0a0afc3ab02be41f409e90c282bf0e1c1cc815f027a43421a0c60308a10c0e1a082e685070c0c34680f905050f8e28f84bb0bb10f8638e8b8087871c5465243c1a1763e0c0a1919083bf077c799902703ba406a0efc3c11e52077c79343c183ee11ba1dfc3bf22ba077489043bf83ee07ac879437386de0e347dc436f850a0d0c1d1838b1f450d0e1d383a506850a16142901507520e4c8ea42379c7a012203dc23700f6331a15cd15b22de11c485942b585720ad450942fd9456284c3468a2284eb11ac23690ea82c3015c973405b84ea0dcc0b0805a85a7438486a8383218d0aae8bf919507723fa2154c47d1fad0a8608f811b16b90a3e0518b7c84eb0dcc13a839b07063e8a13acf95071e46a2133c13526b6012211bc07b0a8a303a0e4c379267e16d40244191958a03e45844181851e0ccc29486ef011e065c0c881810c7649cc89486b10b660bf40e4826b03321c0c15082d305760c5c08f836d094e144c23d87e50f3a1fc4155827504ce0aa4130823685fb1c8c0cc8210851f0664047863b0af906460cd808f03221c8c0cc828e8597404c4134221883a2eaa064c06114de066c1104061844201840cf89bc80c301841df8a8c80c3018454d80c90e3a2a7a064c06107822a5c9da819480c301841df8a8d044212ec2608a97151e))))) (q (q (q (ReplayFast.packedGroup 6 0x7c0ae81a9140a095c51041a9835e02cc0d48253144a0e2451141af9412281c0178392835327d41c489f282bb04ac0d089dd13ae094c4ec412b8a42053c20c84430342007c09884e90ef202a41a285f50c0e06a402490ff05b20b94113848103920d5402d80d3066a06bc0ae812a835f057424b8a0c82bb057412c8a0e82bb096439189fe812306ac4ea815d05f20b3c1768205060e007c138808f04d606bc1968453012209ea0d7c333055902460d7835301210cce12982ec859f053c167816c82bb27540a784e904d6057416c82e5065a0ab49aa840e82bb053c0bc81b509d20574270417986761b2c2f3841b02f238e20d5c9d50336053c0c0c333030206d40d585e708360cf21d2c71d14410e8e16c933687431c744ff436986d2053c27480610e6d0d3652f87b5144903ee07d9240857b046c53e42b58a7e0ad2056c4990d6a02b215ac2630741044615e82b4815b02b4339834d02210e861438f92873f0a0c10c9036873b40ec16b902c873748a495a87da87333e741108faa872f46f48ee82351f6d0e567d482211f690e4e21185608723329c1438c9884270204109438f8a3e12121c6c18501c50e2e00793428713146c1448423024600bc36289e8835b06b411e8239216906b6804823b201904ae5268a5f2722048c017900a818f031c095871d0359031e6a480c719790e1e7d783bb1e49036e37386e501b619ca1c2c0251f090cae184845305ca4d540d082c70aea0cac09780f3038206fc30f81f3059207040df832508290e0e8eb822d236d0dae1b5805a860b0c1406440db8cf6036a1bfc04506850dc61b8837f237608b48fe437f849e08848e24371a3ca46bc01291da80bb13f402e436784b608bc8dd4359865e0754127821e86230b9416c841085ff45740ec912085ef046444181e9004a45540ec9116804f0e7c01342db8742009a16bc39d004d0b2e200802685870e6c01342c18732009a15fc3a5004d0a2624f802685070e4c01342818722009a13bc38f004d096e1c68026849f0e2c01342358712009a117c387004d08b61c2802684430e0c01342198752009a107c3a7004d07a61d1802682c7058c0b04097844208d2048c31f012d0166048805882f705ec4e141d1a03e0b2a0e4c01f0391001e06f800682a7198c0a941bd8b0a4af20dcc695011d06b60638d4481ff03fc61f41958b0a085a0c4c01b0c1505d617d8e3e824b2c4400fc01f097614940e88359003e4ed41b8841d049e0b9406e82d9024a189c20c8bcb225e08b410783f70a4a1afc0ba825b15e612f4558417586b2007c9da8371083a093c17280dd05b204943138419179644bc116820f02ea08643918261179d05d600f841d15fd049600f824f05b2189c25d850102d249449be869f010210649904025872e009a00fd3b506e606540c4868f02da12fc0ba86bf03d215e400f8277049e009436e82d905ca049471985fb0cca369405f418983120dc40dc830702ea0afc160819502da0dc40ba82bf04d21a3c2bc82db05860a0c013418983720bfc0ba818908c20bb40de82c10a361a3c16b8269255a1a3474f418986e206540dc86e902ea149435f816d0af2053c0d68189050210240ddc3f9004d06263748188835b06240d641b986b208420cac2f706b206ea0bac52506b21a6c0ca8289062207a49d7868f037209dc12786db0c460b64172801d02ea0bdc0ddc1bb04a208d20bad35502ea08ba17bc25d04ae0bda188c19502d90c360c3802102110b461a883c08513093c16c82e304ee065434d86bf05121b7c0b681e910750a262d59233003a188c0b641958d7e12ec0ca828b0c4e16ac0dc93b506cd065625d852502aa1afc1ac84bb276a06e412782e305b20b941b886270d2a0b4436e86e50d4e0a2489792231e26065410c8ad685a316ac2e486a70e11096e10c872304c2096c5c842199546095410c8ba0841f0fac1078b2e85130a2436e85ab2525098e256802682db09bc0da412788060e5418640ad80b640043394081815a037c1888b9501010316309824a8103023c056853907fa0c4437f83fd011e02b41888419080e020406286ed24a2175c2f9819b033e00c40a7816d024e1a54085416d88ae0ecc00c9288824f100c1ca837e8103023c056853f06222e540628369011e02b4013841926e20ff4188819f01ae49440a785f30c0a049c34a82d102161b942d585b1046e098c0b6824b00f60cdc0408f3a818b0ff418886ff015a023c2038419033e053c1b4802726e21f4c34a81030dae1d7c13180c4880f023c29f80ac88070c3439d813f02863cea1a8c351029a21f20f6c85f03da04fc0a48f5286170c2c01342a3854604740bb40218042006c06543f3a13204fc90743f187fa0c4437f43698342023a0f6d08f209e050c7a040bf817e009a056c08f0d2a067c05681a1059902b604786950fa6067c08584e9029e0ff4188925107c64dfc76d812726e206841b480ad0b5e16c401383f11cb2001c13181ed0ccd0fc61318508815b06840568369a6220f541b48da503360044007938501c102b6056837d2722366a056c139021602b401343d7a1be193c87342638322098c0bd43b7880e009a056c0ad017606440bd8407066e12421d5cb4b023a32e21cac13d028a05047a1436d8776325a03bc07715910d467d681451ea50cfe000901709020f1424243398cba) (ReplayFast.packedGroup 6 0x954004863b0ea21c741f18a210f5e2894165802f0cba4752082c537001102ae004863b020a16ac0d080910e0a053c20c84ff015618c493885d307ba029c98587a109b5080e1ab8008820b041400481a104060242082c0090342041205ec5af017904160048105055a053c20c863b02aa4eac28f89d5265a198438e834d23b200bc510410580120ab408281a12756275432680090c76136c38e84bb098206e45128a2102f64cb4085802f2115080e30c83a4820b002431d814f055a080c20c80090b56053c27f84c1020a02ac31892712616174c92142b383420022156c1ab04a902ae00484ff0b5602aa12ac00913aa0684156814f0c761c7412a84db09d227b2156c00903420e82148c291055a3edc1608fc8855b0b6c1619206852347347ce820f2379066e0cd8008849b091c126923d068d000600082ef0db61b5414842aba18e473423891a8854f430c868822f21c10a5e84090c7027e46fa147d2b91ab5054629f80088147028c0a8417d82fa07e42b3427f84de19ca052cf6903c643ea021c043014a038213ec0d9077909ee1108f50802b187c00a8a7c84f3328c38e8d1a84eb0afc0128f5f03b23dba138c2bf049e00947c740bba5360d9405d844c81b71dac06d426f883a0022105c20b101a091a136c3372179081e06f810e83af075c103426989fe429212cc0df19b209641c18025049e46aa12cd1f9238208848f0423f8b56172497780330409089e113823f23d20884900423f858208bc8eb4227a38e46ac12d91b681ef08fc11380f7050246aa11fd1c1241a08bc8f0423ba2f246440138f82836706cc7d94235a42647c411691ce842f1bdc56c40b3995602cc5a542118c86172c11d85a50c41019e03385a8841308248d98f9105064692104c209004e08d48e942099f3e08b47d64207840e46da0d9c1b32371081e8eb82351f6108160248113179507ee97a8f7483e7196c0ebc1d7044209dc7cb41d7a3560b0c7d241cf82362d220e5c24f004a3e3c79e913d027e3d3a0e0c217089a154405d801924f506fe0648253156106de7a2825b1e7d06d687082c3218d06ce11a82c323b106660cc8fba8347434c86f82771ea9067636d8296833309dc8f040a381460f84147415182a22d3a0cbc23521a103d607a91db1f6a08d48dd418d85820b6c7da418ba4020b0c7e1418385820b6c7d841818302060c14083211f75060e7d2821923c106067e1920d050647a2091c123232905fe8f882831f9505e60b68fbb1f2e0b5c7e1416d82da470410c91c682db0b6c013920c82bb2bcc69685e1179904ce0998fa51f7608b47cb41338266470414191aa8267009c11a91e0825f0b0c15f91c082473e24161917e82430c4c0c140f7844e471a07ac0f5235e09dc7cd40f585860e52079c2ab06da0ae2068cf8b232e09dc8c640bb8aa60d741d9409585960edc64c408f86b603242ef837480b32b6404a8bab0bba048457940038272042c05d901303fa0d842a880d1000601643d6819080b30edc724805902760c8432891f923ae4a04871400381a20d842c781fd203e404c2c99295017604e4085808f00b203cc3d68191076e480409c80030a761bec058920504fa1bdc56340f39ffa48341dd91f681a30d842c781fd2026164c94a813900060bd40688fc31ece3f1c13e86f70a7a14fc37d8fb904c631da068c1390006107432e8190811f0e1c7e140598292009c10c82bf20fa4a548484029817e4b5c17b401583761052004c029059207040478015019200240b683031a86007c0df82d50166048c02c81f3075a00bc192818a80b30c9c0bc40298382023c00483030e2244a400f8181032e185c35882d504da144c08f802f045205740e081f3075a00bc19283ee802b0dcc00480150dea007c1814015802a0b2413781b50012084416a802900b2075c13482b31c6e094c35884e3037d016600a8009034609bc0da8029002a0b2416a81230a2e0c6c0e7890d0ee21d04211828908ea00bc0e040298dea00241814015840609440df4009802a06fc004812f03ad00260e08015037e080c164851b04d200540df820305920c7c1918329011e0b9c004830501921ba40fd816d033a09b415b811b02664ab40bf86b10ede1dc43c584e30e6a1e640798209040e0a9c35982b704d206cc18081cb04fe153c07b80f50e79005600a81d704d20024064831d011e0b9c374819906460b24754876f04b10056229819905920c8c00480c9040a0c7404782e7060a1ba419680f3033a09b46b1876f0ee61cd43c081c10166187c11f879280130024195816c80130674136819903ae00240df801501e60b240db82791ac5005600481bf03ae007c0cc82d5031a0b22004c00901e6350c00a81b48013080c164831f033a09b40db81d7056e09a4184851d1ac604cc3b987710e861e6415381c701a205b438380af00b210140e080cf03e6034c91c8009075a00a471c836b07e909ae8c99179045e461212cd2ab0381089e16b822d23d106de08d82c8835f068413641ab8e0a02420d4c1b707fd05763f1827482570244095836909b504ae0d081b4812327540d58091020b053c20c812b02261ac40a786530c12148427f801f2712110c24d815d0342041451289dd0a8e288a082c723020905764f18a5f0a8e295a082c9e5062e0414530412b8256053c27f84192712126c29084430342)) (q (ReplayFast.packedGroup 6 0x4d6c12382f10915007e898801582a200541378bcb022600cc103401585ce1bbc06e82d506c60044007929900a644c400a82c909dd005616a836300261554137842f002a11fc102401585aa07f494a83cd001619640c0400b81ba0b5413780970016405c115815101be0b2400a929506c20d8c3358551001e49ec0478180802b0b2406b82b70016005406e82d504de007c2c7844b06ca0044007929900a611549e2867d0dde0ba4179824d0c69007e137819f0156054416a800b202e025c00a80dd0176007c91e8322817708ac06481d504522c42005c151002a09bc005823f040d002e00a826f0016072431a400b84de00540cf82d5033644cc97a9001012e0acc06e83a3001648e4047823f02f1025e00a82d504de068498d92710662044c04b87630c224ff41fe822305ba054410390011771025e16a826f002a068498d9271066202040a9912f0b16025c059c151040d025e97a820a802b025c16a826f15e6054406f819f015602cc80b810f25ea00541318287237e07948a9401582a2067c05982d5202e039c04b80df021e0de493d80bb01ae4bd4125826f033630dc0e4801481770d6c0b7828d031102ce137819f0156035c0cd80df02a2039c04b82b305aa2bcc06e80bb021e4bd41bc824b0166057417a93dd010208ac15a81e1186d02ee137819f0156037c0a8809701760bd47b281f11f7102ee06b81a9049608cc13782d501ba0acc04b80e7056e037c05d819f0156066c114814302920a040f88f6082930d347d18f251e66018c2d183ed03cd050e0a682830292050c10c91892112056c86a41a984de0b5406e82b3012e039c0a882b701be035c05d81a903be08c410c82811f4e08f47974231869a08f41cf8f3283bf077c1188321207e08f490742319e6208f47de41dfa3c608f481a41a984de2ac2059c2570166077a05dd2f506f249ec1258019001e487c192822b02ba4f940d480ba82bb302c12e8b8e81cf054413782d50342156c2a880970566037407392f50b760adc06f82c90092043c0c0836106ca405c1848011001e08ac1d980530462031c0ae802f043e0322118c6ed08aa1bea073c0df04de025c118819f01560b540d0855b0aa20acc06e82b70336035c16488af04c608a418f810f0b724f9402480150712039c3d080c681cf0d6c97980e70516041a1c4c10f0022003c1d9927d084a06a4277401585aa09bc57980151a3d0c7e1b08365202e0044007822b0766014c18f83230352115218fcbdd04a3094c65c4231833e035c13780ab012e092c18f8c3d0b7e092c137809701560c7c61e82b3181616e41288263046230da18fc22904a3037c912423180920c7c0dfcc450e32310a04bc26f012e16bc2d685b102a2037c0cf80d7009202ac12581bf04960bd445382311e6906fe61680bd05ea3cc47de83ed1f4102f61318229186e0c2461e409784de037405e85c910f606fc159826f1816094404b4133981631146168b37187a167c61b4015802a34fa05ec0bd04de0b5406e81ab0b92161443d8583041a054406f808f02650e1e1c387230e3a34c21c3cad90e2a32ba1c2d1310ce507ce840820f1e7906ce0f981b30c86075a1b3c367070a0b0411091ec870b46bc12d91ca86e70dcc848438384b6431a1bfcf531e9e0b047ab418d9f8e06347cd4367a40a0d9c8ed422fa3ba481c11791bc86eb4564117915086e74214117907c8327053c0c981ec868708a4132834286d70dac10184d086d74a541b081fd06c615441e78284868708a401791d284eb09d41a14271855a0f6426f82ce84130824138820906d63e4c1108fa086d7082413b82c3234d0da68b38cd922b509d61b481e904e90da61b4824f004a46a21b4c369236909e61b5827886db0c04181436b8e460f0a1b4c22d23a909d61a1828105ae4692052c0a503de07647bc40b7816e09d488941e1860207821aac30106a90d6e212811486af0c0410183030f5908ee11d835705860e121abcf7f057e45ea1aac2ad059d078617681e081ab060406a86550c860d368f582831f89084e1a68355049e084a1aad179045a46121a9c35306aa47ec14091d886ab07a412d91e286a7483c8f5824f240503de32c80f6868f0d1c659434da30e4644110917a868f0a1c5794343868646cc8d3825b237d0d0e1a191d3045e47da1a1c2210582477a134c0b10442447a004c269001108fe11f800882ab05540044205840a002215ac2b500110cf61bf8008866b344c0044333871a0022071c0e30011017602e8008822b0454004432d871e0022195c39b00110ca63bf8008864f49140044185830a00220b9c17300110c961a1800886470fec004415f82be0022081c1030011099e133800883930724004431f8a5e002211bc2370011040608080088227044c00440498092002218ec40b00110c6e9c48008862f43fc00443138ca60022066c0cd00110c2621c8008860f105c004416f82de00220b4c16900110c165e98008800b001400443038f5200220b5c16b00110c0628f800885f312dc00442f789820022177c4bb00110bb627e8008833f067c00442e78a42002216ac41900110b3e2a08008859314f400442b98a76002215bc53900110ab627f800884ab13140044095812a2bcc0dd8caa842700948bb41ab83422382055c0ab02550686109807c815706ac00481a10012053c20c80ab13aa) (q (ReplayFast.packedGroup 6 0x38a201ec5af260a080c023402d802a002c0cf80ab017e082489e81ec804f009c016803d007e00540cf80ab001641f40a5813f22f2430c0cd8040807b336401e403f845a00540cf80ab004e00b401e803f0296066c09f800b19b2084c868804180f2058a01fc00b19b2421201ec00b0053067c13a806f0032071c014402d804e067c0058041005a002c66c803d04e6430c11690d0807b00540cf80ab0016051410986d705f6035a016ccdb04e9009e0cf8019038e002c013827500de00a2013c24f004a00540cf80ab0032071c05780270b5e16ac2d6824b235a08e432780bc804f0054949824f004a006466c81d9222100660578015001600b401e8027033e02ac01f802503d2093c8aa914f00de4e3c101805520da04fc00c90ae80ab01041e892af228a0514857403f802a002c013819f0156454416b822d22c64564037938f040600fc837804107a24abc8a38145216100fe00580ab027e42c400cc19b0031009e01f9151004e3dca01fc025057e3dba01ec00b007a4bd4104403d807a07a401280150016067c05584b5214209d414b85bd21d900f6005803d21424bd413a403d802a002c05f820901c20df40cf803d040602ac11d8351029605340238f40805b002c0168563005a00fc160805525ea459a02ac02d007e0b0c66c81fa807f00b497a9152807b4a14368815e805b005400582750412067c01e915326b216c450b85c911c20acc01f887b07b601541ac802c807b00f40058209033e09d400a822122b64d642d88a170b922384159803f10f60f6c02a821f005900f60058209033e09d400a91b322c24d642d88a1704d2172447082b3007e3fec43d83db00aa00b607e8ba0803f40bc81a82212071006617d812c802b00640cf82fb00320054035819b033e04b200ac00b0032036404b80b300ba067c0a78015003e46cc7fb903921be474c01c808b00c600b48b082390067045c0d386290eae046c05a402d801603647fb808b0072067c3a58a1704d2021402081a5211e03043a78098803f006406c8097016601740cf814f002a007c019902f1fda43148d3808b07ce00f48a9806d0e964fa450b9115046600b402081a50536039483f403d87ce018c11c80b9023e1d643dd80668067006406c8097016601740cf814f002a007c31d8221206a3fc4869808b00720ee402f8033210e010450b915b034e08e418a82650cc6096404e874f0eaa43f439540338032036404b801504423fc41dc80390166017481a801f0016067c0a785c1027a084c01983690e961b5c88f803d06e100ce072808b0032036404b80b300ba005400f81a70472030414d874f04ca027401940198166067c0a7801f0016082400c932c8167002c05d8270802b007c00580d5012e036400a833b14664bd405b401581aa025c06c819f029e005405940d5803e17040cd819f0016082406c82fb04e2053c06a8025045a01e49368159028a04fc10990850dae035e1828dd681ab067c005820901b209c40cd807904120bec936818501aa0bb422e83050d5204540c4808881ab053c11482631a0e34746eb81bb20fa04fc861407984120ccc17d8d8a802b0afc01280d90016082406a8079002a15cc7a740d5a506007a00ac01f00160364104819f002a38a205dc36d00160364104932d003d02ce00f800b041216bc0cf801500324a2c9828e2903d9025e005801f04e20174070819f029e00649c7405d833e053c00f800b01a6082400c83de8067198c12c401f801609d405f806f0709006600f800b002a00cc02e86d100310176005805c806716bc15886e10702336415881390066049a02eccd9047500ce714927a803f002c3648019a27a057a00ac00b04064cb2005c2d5002a054415b801900160a4c941932d02de1b24424400b803209bc0a8800b05aa007c01981ab0cb219349094033803209bc11f401f803209bc11f80df0016007c32c864d02fd007e00c82d504de06aa00cc0df02a2002c00c80b30cb219743268181003e0d34907401f8b16007a00cc19f01be0adc0a8801505da0b5497a803326b6059c89884250032003c02e9299031213bc87c93dc80670adc0a8801505da002c16a826f0cb2008c01881a124f60de400c81e1084a173c37684ee8047197405d4015804609bc11f802305aa09bc0d582d5002a0d84005803302a2196432682348067008c00a826f2255008e0a88033012e008c16a801506c2002c05d800b226619640bc40bb8cb2193490b4097802a007c13782d50342008c1b0800b00664d2c0a8864d1f8a483c01391c88067005416a83610165008e32e800a803f0b54137912f01024c8200ac00b0cba002c1378015247a008c32c801f0c9a485c2c4803280b30bec6eb403382a21b72011c0150016037416a826f0b02160c43d820d0046055c159871d00b1008e15985810b06083413780dd10f6161400a923d00160b5413c8023050e19348e7402384be2e9438e8bd8803f09bc00a923d00160b540118033079a054400f4033804600cc059402384de00cc00a923d0aa2002c09a927b0702006c007819f021202ac326865d07e60ce200ac5530aa209bc1738015040a49cc16c809707fa008a04bc26f002a081406e82e724e60b9416c8859039200cc00582d50c22054407b801fa52a07f406a4015859209bc5e5801f01860b5400c9299040a0cc4377801525ea) (ReplayFast.packedGroup 6 0x54005800901c2012c014801726864c2c2a8828506f20c040aa4017807e005c00d802b265a009c0058015001203841e986710c2e1e8400c831b0336067c098802d13aa1c6428a89e4805b08a408f81a2804f009c015c01b002e0054005800901c20f4c3d08019063600fc0cf828525ea4d6c3d783490cde02ac1148f1b037d00a61b588330509006e00b80150016002407083d3007e0acc0cf801b015608a4013828525ea4d6c3d78f1b0692302a013c017002a16140058009033e02ac11480e1006a17242d8911280370054005800901c20f4c1598017007e067c33a932d159e270c017822905ea3e8200bc03f05662b4c01f8017001600240708015009620cc05483d30f42006418d825d0035009607f8c0680433c5c129801b8ec22f7a00bc00b002a0024070803f07a60acc142836b26b61ebc05483490cde03241288c3c80130054005800906d60d542ab4009802a002c14285850012033c0cd82b3033e005c012801b2686013c02b818700420c1c189802713aa00a41448a590e32288a014ca250e322982013c263045232c469b87191a690086004819f001602ac131822903da34741658d328037002c00a819f0336002400b802505660bb4013801b01021804016401b833600a4010819f0012002c00b8015004a006c1af82ed0056109c83481070d32117a015c00b002a067c0cd8009002e00941598285004e00ac01e8585003a16c40be80150b0a10d430681b9059900f6013819f0566066c004800b002e005401282ed0bda17c4016c0ab04520c6c063402b802a0d7c93140278336002c00a819f0012005c01280cf05da009a014c19f0566066c067800900160a1400b8015004a00a400d813106be16140618613040200ac22c80e925a200b401e804101f61f42020c2cd02f900f600d819f0566066c067800900160a1400b8015004a00a4098835f0c26030c01580e90082080422c92d100a6014418380ab059a00f2029c00b0566033c14280150b0a067c0cd8009002e00941af86130052006c0988201018600ac074845925a200b4188924080a3002c00a819f033600240128285086a0ec2020c00b0566033c1428015033e066c0048017004a0d7c3098029003604c4061802b01d21164968933b077a0d0405080ab0452031a016c5b10482090c09483bd10260d04090402b8852002c14280f105c60bac98682488037067c0cd80170262002c14285ad002a067c0cd8009002e00941af80cf005200ac22c802d01de006c02080ab0da219c43bd8bc3008f4a440be404180160a140208008805b002c0048285005a0106368803d85a2093c1f4402d833e0054005819b0012005c012835f0c260a140678029056602ac3388601005a0afc01e402d805a093c7a9846d144a09744fa402d815e3d4436880731f020a741b7402b801600540cf819b0012005c01282850d9206149754025850a16140a78365032a004c02b8193057e093c79f813f1ea1005e00a800b050a1614067819b033e009418483350b5a01c4094805325be0c04176842509de024c038802b002e0caa012c00b050a0c0400a8155252900260678015001600947d6802d050a3e840048041252a00a47de864f07ca0d5c57f4041801200fe00582028013002c0168285033e00240a78015032a066c2c2836500ae049c1b082ed030a1b5c22f4009801600b414280251f5a033c0cd82b3002a00a47de864f1f42002c7d68fbd07ca002457f8f23019a0c1c300801f04363d940289262803f2e8c5e7871917a100261da800b0012007a014c00b0052198c6188302805316ac15680150b0a002c014831b07ba0ebc318402d80ea4bd49419224804b0094016807520024a0c13f402580160a14012827703c6390c8b0403d85ea07bc0a7803d01610096005819f002a474c0128199005a0bd40f7814f223e00f63008808805b067c17a80aa8053002c2d585cd106e0074173816902aa486a012c0cf1fe2002c8e982850bae196c1dd802515e60ab4013cc31059d009600585d7019e00542c2819f02e60bb41678c3105ea053a00fc00b1f5a3eec7de8fa10b96168c1f281cd0f9e207c10886211eea08cc41a401985da0ab480f4015804a006400a800b007a034c66c801e804b006401280270b5e00a414c802c8053006466c8027804a0054005820901a640cc116902c804b006400a800b004a0afc0138209224a3cb2013c24f004a006400a80d319b240aa00cc015001602fc00c8027004a07a40699030804f006400580bf002a034c1ce4019801602fc00a81b1001602fc00a80d3207e0b048174015807a002c014803d19b2005401f9293004e006402081d9222901060058015007e4a4c013801903b209a201fc03f004e00640e380af002a16bc2d5824b1e360994616864f23c608848e1403f804e00640e380af002a002c11c803f008216bc2d591d3049608948fd4041807e002c00a801925264f5201fc019004e002c0f291f6807b00f4005819f017e082401f82031c524a0a01fc00b017e4cb4104403d802a002c0cf80ab017e08242d7803d024e1b440af8378807b002c05f913d0411009e00c80af002a002c01380bf01c2067c055802d004a0afc0e58015033e02ac00580bf0412071c01e8f4f028a08ec8d180b6805b0054005819f015602fc10485af01c200b401e82d10da21b5c0af9259060a)))) (q (q (ReplayFast.packedGroup 6 0x20e160822121a901ce177825500ae0bdc98580728103064403c85dd019101e603c8ac680f71974848407981f22c2a03ac383054d00a6014800c80e7054400f4029805218fc09d814704ee42e2029cf5704b63d4a014c00d00a618fc09e8f5704b63d42006c029001a422413b9090801b00a4006820f2109009e1e39012803f01ac17b837b004e012c9a1807307a6121c00f40278336067c96f8131090e009a035c07100d501ce0cd819f026101c60b2819b05de0582015c02b06e501ae1bd805a80cf0dfc0da82db041e430a031c27b1e9d017613b832121c1014e7c18f8104b63e1a01cc05304d500ce9ad86728017002c870903b1ff246d48b1808b047200e4019405380a60884160918880a745f412d917680a3002c32e9200808305ec0c88261019100b6016800b0033075c02880190902010413b81ef22450106005802d03ae006424080b103de014200cc04105ee0062028c02d00163e947d8824f033204140058087005a075c0208d851f4a3ec4127819900a2066c070866100a612049858187014a09147e5867100ab0f9457f4053801600b47d28fb1049e0bdc0cc4051809620cc98581eb07910106005802d00823e947d8825b1f850106020820f04ee47a2020d2010642475a01fc1af0ea100b6016834f007e05e40a8803f005a060c0c5403fa65a0bbc004402d805a00fc97a804103c645c2020c051008200b40298087265a4a0c007930b065a0f141014051a5ea0104016803f238e455c028932d0b5e0ca42e440518b0e077488c4041805a014c01f80870082471c2d7913d001646dc097816b00a2053a020c4d1060201041928011001e49ec14f855106c2115419140539e123adc2c281c280a346dc864812f02821b6c091402d805a00fe7cb8009007b0bbc01e402d807e00b2020c1c1253500fe10c85c1007e01041be821480830864107803f23f2021c180833f03ee44da01fc20f02a200f417c848103ee02c201ec2f7006b49f41bc8551071500b610785c102da05448db402b8056096c160907a805742241109080805306dc7a04027804a054407093432702154414c801e804b054402281bd257a4e042a8934b003d008e9a1801f8cea0814003401b872e0e64161827723610036190825b1e81001e91e800900160ae400380d90036016c2c9800c8037002c2c285830ea606cc0eb80f50dee2c72006c00701b2067c055923d0016008c02d858f041a006c00f827704b63f147e18fc707ca003200fc00b01620bd40f88fae8037002c00d82f51f3d006e005805b00120bdc80f80a90192006c10791e9043a448200dcfa5043a3d82003d23d0016001c1ed835d0b0a163c2c98345041a008c159800905de032410f8017818e00560178afe800f002415c82b3247a002c17b82ef002a08ac00b85850ea61b6c00d81b3000e09e400583b71ff6032200dc22b033e02ac159800b15e60324079832f058a025200bc22b0016008c57980c9065e06ec57f4015833e02ac0cd82b3247a002c80b85870b22016c113802306ce0834069874b15e6092c09988a30376003637b8d2c80130054004800d202e208c06c801a801b00240058015008a067c069801701b2055461893810b16137400f800d011a285c01281f10032002400b9391004e093c17f40278016220a012c0190231007e0cd815505ce007c00a8009008a0acc00b8019033e0bec044926d00da009414786e4804b002400b939100320054022800b06a619cc062807b02ee0a8c114826c803f0054005800901b20554618858b033e006405580db00160554004819f015603646188307002a011417389d52702162c26e82b3001a285c00f40218f1e277200fc019001600240cf80172722008438c8a25003e2882010c009002e4e4400c819f00162984527801f805e046444181e905fd006e00480172722002c11583590191006600480190b5600546e8801b00160ab418d9271037a48fc13e401b855a002c33182cf01b230c200cc0150012374400b82ad033e011450b800b0636006c00f80210496006461e82b318821c7460340198012067c00a8045142e066c00b8019118e006c00f8021049602ac9c7800b04520d0c6168b35023a0f5a010c0d30011007e00480d30012067c00d80ab001600546e882ad0636005c00c8045142e06f478d822905f60acc06386ad1c7d006e005801500123744156831b0336005c00c819f008a285c0de82b301a601843bd849902ea41a4358801b1e36007c1148020803f275400f871914421e4c4ee401f93ca1e4c527401b802a00240058dd1033e011450b80d30496018415982ad0636006c4ea877713fd006e00a800900163744338877b221e0364069806105660ab418d8009033e00540228a170496005c9c7800b003e006c1148024803f007c1a18b8a8037002c04187e88033005400481bd1ba2002c00c84dd25d6006c0138699086a19c2013c009002a06f46e8801909ba4bac0cf80ab0036009c1738017271e011450b800b0566034c35080c704520d0c78d83871859009e00a8009033e011450b80d30495006e00c80150012374400d866301b2063a00dc5ab002a00246e8801905ce137c156800b24e23f6a00cc015001205546e8401780120c0400a80170016080c004819f002a011400d934301da154400c401b884a03aa00cd34b01c5005e0aa833c8013) (ReplayFast.packedGroup 6 0x1e00086d9000601741f881b9000a01640a886db05de095417b800700164e44020802a8017002c0208086801701fc161804103e5001e001805900021b6402e83f1037200140a886db04aa0bdc0cd8007008201ea003c05300ba06e40a882ef05ee0644044904e8007066c00382ef2722000c12a82ef000e0bdc00593810566014c0a880010db6019c133807c80170bbc007927c800f000c02c800702a2000436d805b05ee4e040cd815100021b6c02d804f001a0bdc24086d90da60bbc12a80570022002c163811f100d002e005807d20220c5a008c0110051001e001805905ee157c003400b832201e4391817a800f036415980d30336000436d81510da60bbc12a816300ea01f402481130112074c330865d2076017c005400380021b4c17b8007004a000436d80590006001c02881510db20bbc1b3822703361bdc0b18b7d1a8a047403a400780021b6c001815100b6001c17b848102a2000436986db056601441a280150096008a00ac0c905de087c00a8016800f0bdc0a880010db6016c00c81d1011d000e177939105de016417b8003006a00b432b815100021b6436d801b041e063437b815100021b6c17781c906f6001c033401b805a195c0a880010db21b6c17781c906f6019c00386f723960b0c0c640079a8a0474159819b0145000e02c803d00021b4c0a886db05220bbc1be825505ee0dec93e80671c52000c1528f72800704ec84882db20f900060a88001000e095417b80ab00c21de4001801b04ba27ea00dc00304aa000438c80908007001c17b800104aa02ac3bc801f00c20244177932d0d9e1b5400182b3144a2884515802f00360bec8e88dd7033a0bf40bd908c80371c1418580f500361bdc38381f90032025c7d3400185de09540228255003e0004177932d0d9e1b54003800305660bdc0cd8021064e0f6c27283af0b02034c850803103722ecc21a801d0c1a16ac02182fb046e031401c807d010900e603e81ad066e2a8a018c10b022202140398807023a1f62010c0d900030bbc00f932d0daa000c159825505ee018c07a8083007201740858ad90dee041401f800100620082000c2e1000100fe00f82ef265a000c36a80f50566020c02e8ad90dee00642c0800704aa0bdc085819b0d9e0c9c07084e5061a2ecc08080ad00f900e61858063028204f431f8f3f04423cf2010c007014e000c00f80830daa03d415682b304aa0bdc02e80eb15b213bc37b83cb0031007e1778003003e016c1be8d9a803f0bbc00193910042007c03a4021800600840378039066e00fc001802100de001c034803900da015415982ef04aa0bdc5128a21005e036402387790ad9011e177808d03ea076c8ae403f80060084037803900d2003c02a800705660bbc12a82f7007e011c0dc8e6b09d2043450981c5009a00aa010c00305de49f401c825500aa02441598059033619cc19b86170041016612a80aa80ab0bbc9c8825500060bdc01c813d005638a40018039027a05c4015400780b20bbc003837d00aa366a044c11f02362dd202cc2ef00b101f604480c680b34cb40034055800e0bbc9c840078126000c029807d000e430401780590daa43340a88085066e0acc04a8055041a085c86440958d9e000c86786d5219a0acc0308ad90dee4324331804921961c1c657400780b20544029800300fa021419b80930d9e1b5415982f7000e088433090db21ba0d1c0308ad90dee435c331804921b21c1c65b82871949001e17b800721a1024e001805302a201f40428255029e0acc17782bb15a5021685d90b9044242da040c25505ee025203ec0590d9e054412a814f00060bdc03e8085023e020c0498081012b38a40b8408181020cdc15291448127000c177808304aa0bdc3a58831033a201c1628072810b066c1778255029e0bdc15082870579020e19b830a8103460c09e908280fb066c12a814f023e09540a782b305de073a02cc15100a6000c02c807580ea0a9a02cc00302a200e402d8255029e0bdc09e8059005501d60418075218101ce83a9071044241ca02ec25505ee06e408540558b020d2c2e483f100f9014e12a82ef008b066c0984007805e0e42001c25505ee00f40a88007029e07f494a92352536000c006402980a63d42008c05d21aa083c8684007800e00440a882f709020b4c339804b008a038441781fe800f004401e82f7090200a495e858b000e4e2c06c801500a3198402840158192049400a821e80a319640284029807a054400882f70902095402a81b9007e00a49a186370aa20a54714929103fd00a6027801f0051015617b8255021600f40a8801104aa066c03980290155011e048871d025500460cd82f72616003c00980110f3e12040ce81bd0d9e1b540a8803d05660bbc03980930c7e02540658113008e0834016809b0cae0154338882f02f9015605180c70102047400a904c808f1b3c17b930b0022003c04a80cb02260954159803d02a21e7c0de8073012618fc240819d05de025c0238055010a09dc0a381412099021604c8f47010a192c19b83aa81330cdc0bd40558c7e0c64068866100a9011e17b930b001e06f42408046812f16ac98b409585ee06f40a8930681270bdc9858255037a003c24080ab008f171402340898ea2047405140879e7a0b047a2406380c6430c0cb8f5280c7018c13b82c32181021682682771e6d)) (q (ReplayFast.packedGroup 3 0x1b6c8ea86d3045e46d436c836700b60bbc12a82f700d60bec03a819b08e2375c015843d057a294a003c00102a2001436d805b04aa001c12d81f103ca02c43a58374800f000436d800502a2016c12a8007058207c40f280b10e964562003c05b03e20794888874b229d001600382f700021b6c0a88003000a00f424086730cea0f54070882f026e002c7b0825b1ecd002e13b83be800f054400086db05ee000c0028481061e02c2002c55f0ce9000e0a880010db21b6c12a82f700b2000c37683fd0a9200140dc831d041a017416f80070206002c0bd81910e3a01da005d381001e004c2c592bd004e003408282a9055d) (q (ReplayFast.packedGroup 2 0x95417b800b001a088401d843d01ca034c06c819b206e3fcc53e805f01160ee404f87ab0e56261c08e885c801b002c00086db000a054402d8081005601c403a80e5000e1b4c17791a9239a0aac2d380650566034c06c90311fde0f9c045803706ee1ee43dd86290eb224bc12b80b88017001400381510002) (ReplayFast.packedGroup 1 0x2400081510db60bbc0018033000a054400086db00b601c403a80810056001c36c836705de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34353 : (runProg 6 (evenMask 217) (s34353,get4 s34353 0) p34353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h24 h27 h64 h72 h78 h80 h88 h100 h103 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,Z7029,(R u1 Z3 1)⟩,⟨(R u20 Z1013 20),(R Z4969 u100 100),Z7803,(R u20 Z1013 20)⟩,⟨Z2036,(R Z5532 u100 100),Z2036,Z2036⟩,⟨Z2776,Z6194,Z2776,Z2776⟩⟩,⟨⟨(R u20 Z161 20),(R (R Z4139 u14 14) u78 78),Z7251,(R u20 Z161 20)⟩,⟨Z1329,(R (R Z5068 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2220,Z5646,Z2220,Z2220⟩,⟨(R u113 Z2934 113),Z6440,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,Z4364,Z7512,Z495⟩,⟨(R u29 Z1505 29),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R Z5792 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3208 u128 128),Z6644,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4636 u103 103),Z7694,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1817 u103 103),Z5312,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z6008,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3540,Z6830,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,Z7093,(R u65 Z28 65)⟩,⟨Z1127,(R Z5004 u103 103),Z1127,Z1127⟩,⟨Z2083,Z5555,Z2083,Z2083⟩,⟨Z2810,Z6250,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4164 u14 14) u78 78),Z7310,(R u72 Z276 72)⟩,⟨(R u27 Z1370 27),(R (R Z5102 u14 14) u78 78),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2246,Z5721,Z2246,Z2246⟩,⟨(R u124 Z2984 124),Z6533,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u27 Z524 27),Z4464,Z7533,(R u27 Z524 27)⟩,⟨(R u29 (R u27 Z1566 27) 29),(R (R Z5192 u14 14) u78 78),(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u109 Z2411 109),(R Z5822 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3278 64),Z6704,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4692,Z7724,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1834,Z5455,Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z6050,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3591,Z6849,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3888,Z7154,(R u65 Z63 65)⟩,⟨Z1186,Z5023,Z1186,Z1186⟩,⟨Z2158,Z5576,Z2158,Z2158⟩,⟨Z2843,Z6288,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4187 u14 14) u78 78),Z7353,(R u72 Z331 72)⟩,⟨Z1425,(R (R Z5121 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u124 Z2280 124),Z5745,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3033 124),Z6564,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z573,Z4552,Z7558,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5245,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u128 128),Z5855,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3333,Z6756,Z3333,Z3333⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4908 u14 14) u78 78),Z7749,(R Z932 u84 84)⟩,⟨Z1946,Z5474,Z1946,Z1946⟩,⟨Z2628,Z6088,Z2628,Z2628⟩,⟨Z3651,Z6867,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4096,Z7206,(R u1 Z100 1)⟩,⟨(R u24 Z1216 24),Z5045,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2186,(R Z5615 u100 100),Z2186,Z2186⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6406,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4316,Z7371,(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1488 93),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R (R Z5767 u100 100) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6604,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 Z598 80),(R Z4583 u100 100),Z7605,(R u80 Z598 80)⟩,⟨(R Z1759 u100 100),Z5281,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2514 113),Z5968,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,Z6797,Z3417,Z3417⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z4932,Z7777,(R u24 (R u20 Z994 20) 24)⟩,⟨Z1976,Z5498,Z1976,Z1976⟩,⟨Z2754,Z6138,Z2754,Z2754⟩,⟨Z3719,Z6953,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,Z7055,(R u1 Z9 1)⟩,⟨(R u29 Z1051 29),Z4973,Z7808,(R u29 Z1051 29)⟩,⟨Z2044,Z5537,Z2044,Z2044⟩,⟨Z2780,Z6204,Z2780,Z2780⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4148 u14 14) u78 78),Z7259,(R (R Z191 u84 84) u100 100)⟩,⟨Z1348,(R (R Z5088 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2229,(R Z5708 u100 100),Z2229,Z2229⟩,⟨Z2956,Z6496,Z2956,Z2956⟩⟩,⟨⟨(R Z507 u78 78),Z4388,Z7516,(R Z507 u78 78)⟩,⟨(R u93 Z1528 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z5798,Z2382,Z2382⟩,⟨Z3237,Z6656,Z3237,Z3237⟩⟩,⟨⟨(R Z745 u16 16),Z4651,Z7699,(R Z745 u16 16)⟩,⟨Z1822,Z5424,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6016,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3550,Z6834,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,Z7122,(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),Z5008,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5560 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2820,Z6258,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4169 u14 14) u78 78),Z7314,(R u72 Z289 72)⟩,⟨(R u27 Z1382 27),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨Z2253,(R Z5726 u103 103),Z2253,Z2253⟩,⟨(R u124 Z2988 124),Z6538,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z547,Z4520,Z7537,Z547⟩,⟨(R u93 Z1581 93),Z5218,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),(R Z5830 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z6735,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4704,Z7735,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,Z5459,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6062,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,Z6853,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4051 u14 14) u78 78),Z7177,(R u65 Z67 65)⟩,⟨(R Z1196 u88 88),(R Z5030 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2164,(R Z5598 u100 100),Z2164,Z2164⟩,⟨(R u24 Z2847 24),Z6362,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z343,Z4202,Z7357,Z343⟩,⟨(R u124 Z1455 124),(R (R Z5126 u14 14) u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2298 45),Z5752,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3080 124),Z6576,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z580,(R (R Z4557 u100 100) u103 103),Z7581,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5262,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),Z5862,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3352,Z6765,Z3352,Z3352⟩⟩,⟨⟨(R u27 (R u20 Z941 20) 27),(R (R (R Z4913 u14 14) u78 78) u103 103),Z7755,(R u27 (R u20 Z941 20) 27)⟩,⟨Z1957,Z5480,Z1957,Z1957⟩,⟨(R (R Z2677 u84 84) u100 100),Z6106,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3680,Z6872,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4108,Z7212,(R u65 Z115 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5052,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2191,Z5620,Z2191,Z2191⟩,⟨Z2878,Z6416,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),(R Z4332 u100 100),Z7384,(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),(R (R (R Z5156 u14 14) u78 78) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z5773 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6612,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4592 u103 103),Z7613,(R u80 Z602 80)⟩,⟨Z1763,(R Z5288 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2518 113),Z5980,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,Z6801,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z998 20),Z4952,Z7782,(R u20 Z998 20)⟩,⟨Z1987,Z5505,Z1987,Z1987⟩,⟨Z2760,Z6150,Z2760,Z2760⟩,⟨Z3729,Z6987,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,Z7084,(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z4978,Z7821,(R u93 Z1083 93)⟩,⟨(R Z2054 u8 8),(R Z5542 u100 100),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2784,Z6214,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4154 u14 14) u78 78),Z7266,(R u65 Z226 65)⟩,⟨Z1355,(R (R Z5093 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2237,(R Z5712 u100 100),Z2237,Z2237⟩,⟨(R Z2969 u60 60),Z6504,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4396,Z7522,(R Z511 u78 78)⟩,⟨(R u93 Z1535 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z5806,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3261 u128 128),Z6664,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z750,Z4668,Z7705,Z750⟩,⟨Z1826,Z5429,Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6024,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3569,Z6840,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3856,Z7131,(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),(R (R Z5013 u100 100) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2136,(R Z5565 u103 103),Z2136,Z2136⟩,⟨(R Z2834 u103 103),Z6268,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z315,(R (R Z4174 u14 14) u78 78),Z7324,Z315⟩,⟨Z1413,(R (R Z5111 u14 14) u78 78),Z1413,Z1413⟩,⟨(R Z2266 u60 60),Z5732,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨(R Z561 u91 91),Z4532,Z7543,(R Z561 u91 91)⟩,⟨(R u93 Z1594 93),(R Z5225 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2446,(R Z5837 u103 103),Z2446,Z2446⟩,⟨Z3320,Z6741,Z3320,Z3320⟩⟩,⟨⟨Z883,Z4716,Z7739,Z883⟩,⟨(R u109 Z1906 109),(R Z5464 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),Z6070,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3637,Z6858,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,Z7181,(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5035 u103 103),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2177,Z5602,Z2177,Z2177⟩,⟨(R u64 Z2851 64),Z6378,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4224 u103 103),Z7362,(R u72 Z383 72)⟩,⟨(R u29 Z1475 29),(R (R Z5141 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R Z5757 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3087 124),Z6584,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4561 u100 100),Z7589,(R Z588 u16 16)⟩,⟨Z1723,(R Z5268 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z5871,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,Z6770,Z3373,Z3373⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z4917 u14 14) u78 78),Z7761,(R (R Z984 u84 84) u91 91)⟩,⟨Z1967,(R Z5487 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6115,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3690,Z6887,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4122 u14 14) u78 78),Z7238,(R u65 Z125 65)⟩,⟨Z1307,(R (R Z5059 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2209,(R Z5628 u103 103),Z2209,Z2209⟩,⟨(R (R Z2890 u88 88) u128 128),Z6424,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z455,(R Z4338 u103 103),Z7491,Z455⟩,⟨(R u93 Z1496 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),(R Z5778 u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6620,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z606,Z4604,Z7618,Z606⟩,⟨Z1787,Z5294,Z1787,Z1787⟩,⟨(R u49 Z2523 49),Z5992,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,Z6809,Z3463,Z3463⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z4957,Z7787,(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1999,Z5512,Z1999,Z1999⟩,⟨Z2768,Z6164,Z2768,Z2768⟩,⟨Z3738,Z7002,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,Z7088,(R u65 Z24 65)⟩,⟨Z1101,Z4986,Z7835,Z1101⟩,⟨(R u72 Z2071 72),(R Z5547 u100 100),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2795,Z6228,Z2795,Z2795⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4159 u14 14) u78 78) u103 103),Z7279,(R (R Z268 u8 8) u14 14)⟩,⟨Z1359,(R (R Z5097 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2241,(R Z5717 u103 103),Z2241,Z2241⟩,⟨(R u124 Z2975 124),Z6514,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z516,Z4426,Z7526,Z516⟩,⟨(R u29 Z1556 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2396 45),Z5813,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3268 64),Z6676,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4680,Z7709,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1830,Z5439,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6036,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,Z6844,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7145,(R u1 Z42 1)⟩,⟨(R u24 Z1154 24),(R Z5019 u100 100),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2151,Z5570,Z2151,Z2151⟩,⟨(R Z2839 u103 103),Z6278,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4183 u14 14) u78 78),Z7344,(R Z323 u8 8)⟩,⟨(R u27 (R u20 Z1418 20) 27),(R (R (R Z5117 u14 14) u78 78) u100 100),(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u124 Z2271 124),Z5739,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3026 124),Z6554,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z565,Z4540,Z7548,Z565⟩,⟨(R u80 Z1638 80),Z5233,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2470 80),Z5843,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3325,Z6750,Z3325,Z3325⟩⟩,⟨⟨Z926,Z4732,Z7744,Z926⟩,⟨Z1937,(R Z5468 u100 100),Z1937,Z1937⟩,⟨(R u113 Z2615 113),Z6080,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,Z6863,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4084 u100 100),Z7185,(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5040,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2182,(R Z5608 u100 100),Z2182,Z2182⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6386,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4247,Z7366,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R (R Z5762 u100 100) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3094 124),Z6592,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z593,(R Z4567 u100 100),Z7597,Z593⟩,⟨Z1736,(R Z5273 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z5960,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,Z6774,Z3385,Z3385⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4923,Z7772,(R u24 (R u20 Z990 20) 24)⟩,⟨Z1972,Z5493,Z1972,Z1972⟩,⟨Z2742,Z6130,Z2742,Z2742⟩,⟨Z3710,Z6946,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4133 u14 14) u78 78),Z7244,(R u65 Z129 65)⟩,⟨Z1323,(R (R Z5064 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2213,Z5637,Z2213,Z2213⟩,⟨(R u49 Z2895 49),Z6432,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,Z4350,Z7495,Z475⟩,⟨Z1500,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2335 45),(R Z5784 u100 100),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,Z6632,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z610 80),Z4619,Z7689,(R u80 Z610 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5302,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6000,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,Z6813,Z3491,Z3491⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z4962,Z7798,(R u24 (R u20 Z1006 20) 24)⟩,⟨Z2031,Z5516,Z2031,Z2031⟩,⟨Z2772,Z6182,Z2772,Z2772⟩,⟨Z3759,Z7010,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,Z7037,(R u1 Z5 1)⟩,⟨Z1042,Z4970,Z7804,Z1042⟩,⟨Z2038,(R Z5534 u103 103),Z2038,Z2038⟩,⟨Z2777,Z6198,Z2777,Z2777⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4140 u14 14) u78 78),Z7255,(R Z163 u8 8)⟩,⟨Z1330,(R (R Z5069 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2223,Z5648,Z2223,Z2223⟩,⟨Z2942,Z6442,Z2942,Z2942⟩⟩,⟨⟨Z501,Z4366,Z7513,Z501⟩,⟨(R u29 Z1507 29),(R (R (R Z5171 u14 14) u78 78) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),(R Z5794 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,Z6646,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4644 u103 103),Z7695,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1819,Z5420,Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z6010,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3545,Z6831,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7099,(R u65 Z29 65)⟩,⟨Z1131,Z5005,Z1131,Z1131⟩,⟨(R u45 Z2084 45),Z5557,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2815,Z6252,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4166 u14 14) u78 78),Z7311,(R u72 Z277 72)⟩,⟨(R u27 Z1375 27),(R (R Z5104 u14 14) u78 78),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2247,Z5723,Z2247,Z2247⟩,⟨(R u124 Z2985 124),Z6534,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u27 Z531 27),Z4468,Z7534,(R u27 Z531 27)⟩,⟨(R u29 Z1567 29),Z5208,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R Z5824 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3279 64),Z6724,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4694,Z7725,(R u80 (R Z826 u78 78) 80)⟩,⟨Z1835,(R Z5456 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2587 49),Z6052,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3593,Z6850,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3958,Z7165,(R u65 Z64 65)⟩,⟨Z1191,Z5025,Z1191,Z1191⟩,⟨Z2159,Z5582,Z2159,Z2159⟩,⟨(R u24 Z2844 24),Z6350,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4188 u14 14) u78 78),Z7354,(R u72 Z332 72)⟩,⟨(R u20 Z1427 20),(R (R Z5122 u14 14) u78 78),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2284 124),Z5746,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3037,Z6570,Z3037,Z3037⟩⟩,⟨⟨Z574,(R Z4553 u100 100),Z7559,Z574⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5259,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z5856,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3335,Z6757,Z3335,Z3335⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4910 u14 14) u78 78),Z7750,(R Z933 u84 84)⟩,⟨Z1948,Z5475,Z1948,Z1948⟩,⟨(R Z2649 u60 60),Z6090,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3656,Z6869,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4099,Z7207,(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5046,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2187,(R Z5616 u100 100),Z2187,Z2187⟩,⟨Z2867,Z6410,Z2867,Z2867⟩⟩,⟨⟨Z406,Z4318,Z7372,Z406⟩,⟨(R u93 Z1489 93),(R (R (R Z5152 u14 14) u78 78) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R Z5768 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3102 124),Z6606,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z599,(R Z4584 u100 100),Z7606,Z599⟩,⟨(R Z1760 u100 100),Z5283,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2515 113),Z5974,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3422,Z6798,Z3422,Z3422⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z4933,Z7778,(R u24 (R u20 Z995 20) 24)⟩,⟨Z1978,Z5499,Z1978,Z1978⟩,⟨Z2756,Z6140,Z2756,Z2756⟩,⟨Z3721,Z6982,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3774,Z7059,(R u1 Z10 1)⟩,⟨(R u93 Z1070 93),Z4974,Z7810,(R u93 Z1070 93)⟩,⟨Z2047,Z5538,Z2047,Z2047⟩,⟨Z2781,Z6208,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4150 u14 14) u78 78) u100 100),Z7261,(R u1 Z195 1)⟩,⟨Z1349,(R (R Z5089 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2232,(R (R Z5709 u100 100) u103 103),Z2232,Z2232⟩,⟨Z2964,Z6498,Z2964,Z2964⟩⟩,⟨⟨(R Z508 u78 78),(R Z4390 u103 103),Z7517,(R Z508 u78 78)⟩,⟨(R u93 Z1530 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z5800,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3258 u128 128),Z6658,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4652,Z7700,(R Z746 u16 16)⟩,⟨Z1823,Z5425,Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z6018,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3563,Z6835,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,Z7128,(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),Z5010,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5561 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2822,Z6260,Z2822,Z2822⟩⟩,⟨⟨Z292,(R (R Z4170 u14 14) u78 78),Z7318,Z292⟩,⟨(R u27 Z1383 27),(R (R Z5108 u14 14) u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2255,(R Z5728 u103 103),Z2255,Z2255⟩,⟨Z2990,Z6540,Z2990,Z2990⟩⟩,⟨⟨Z556,(R Z4524 u103 103),Z7539,Z556⟩,⟨(R u93 Z1582 93),Z5220,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R Z5831 u103 103),Z2435,Z2435⟩,⟨Z3317,Z6737,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4706,Z7736,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,Z5460,Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6064,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3632,Z6854,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4052 u14 14) u78 78),Z7178,(R u65 Z68 65)⟩,⟨(R Z1197 u88 88),(R Z5031 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2170,Z5599,Z2170,Z2170⟩,⟨(R u64 Z2848 64),Z6366,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4204,Z7358,(R Z352 u103 103)⟩,⟨(R u124 Z1458 124),(R (R (R Z5138 u14 14) u78 78) u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2302 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3081 124),Z6578,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z581,(R (R Z4558 u100 100) u103 103),Z7582,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5264,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),Z5864,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,Z6766,Z3353,Z3353⟩⟩,⟨⟨(R u27 (R u20 Z944 20) 27),(R (R Z4914 u14 14) u78 78),Z7756,(R u27 (R u20 Z944 20) 27)⟩,⟨Z1960,(R Z5482 u103 103),Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z6108,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3682,Z6874,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4115,Z7216,(R u65 Z116 65)⟩,⟨(R u93 Z1286 93),Z5053,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z5621,Z2197,Z2197⟩,⟨(R Z2887 u128 128),Z6418,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4333,Z7386,(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z5774 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6614,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z603 80),Z4595,Z7614,(R u80 Z603 80)⟩,⟨Z1765,(R Z5290 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z5986,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3437,Z6803,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z999 20),Z4953,Z7783,(R u20 Z999 20)⟩,⟨Z1990,Z5508,Z1990,Z1990⟩,⟨Z2762,Z6152,Z2762,Z2762⟩,⟨Z3733,Z6989,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7085,(R u65 Z21 65)⟩,⟨Z1091,Z4980,Z7823,Z1091⟩,⟨(R Z2055 u8 8),(R (R Z5543 u100 100) u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2785,Z6216,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4155 u14 14) u78 78),Z7272,(R u65 Z233 65)⟩,⟨Z1356,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1356,Z1356⟩,⟨Z2238,(R Z5713 u100 100),Z2238,Z2238⟩,⟨(R Z2970 u60 60),Z6506,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z512,Z4406,Z7523,Z512⟩,⟨(R Z1552 u78 78),(R (R Z5181 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2393 45),Z5807,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3263,Z6666,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z755 80),Z4672,Z7706,(R u80 Z755 80)⟩,⟨Z1827,Z5432,Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z6030,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3570,Z6841,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z7137,(R u1 Z38 1)⟩,⟨Z1148,(R Z5014 u100 100),Z1148,Z1148⟩,⟨Z2140,Z5566,Z2140,Z2140⟩,⟨(R Z2836 u103 103),Z6270,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z320,(R (R Z4175 u14 14) u78 78),Z7325,Z320⟩,⟨(R u27 Z1414 27),(R (R Z5113 u14 14) u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R Z2267 u60 60),Z5734,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u27 Z3017 27),Z6548,(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨(R Z562 u91 91),Z4534,Z7544,(R Z562 u91 91)⟩,⟨(R u93 Z1595 93),Z5226,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u64 Z2452 64),Z5839,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3321,Z6742,Z3321,Z3321⟩⟩,⟨⟨(R u20 Z894 20),Z4718,Z7741,(R u20 Z894 20)⟩,⟨(R Z1920 u103 103),(R (R Z5465 u100 100) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2612 113),Z6072,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,Z6859,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z87,Z4080,Z7182,Z87⟩,⟨(R u24 Z1203 24),Z5036,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2178,Z5603,Z2178,Z2178⟩,⟨Z2852,Z6380,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4232,Z7363,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1476 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),(R Z5759 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3088 124),Z6586,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4563 u100 100),Z7590,(R Z590 u16 16)⟩,⟨Z1733,(R (R Z5269 u100 100) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z5954,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,Z6771,Z3375,Z3375⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4919 u14 14) u78 78),Z7769,(R Z985 u84 84)⟩,⟨Z1968,Z5489,Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6118,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3691,Z6901,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4123 u14 14) u78 78),Z7239,(R u65 Z126 65)⟩,⟨Z1316,(R (R Z5060 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2210,(R Z5631 u103 103),Z2210,Z2210⟩,⟨(R (R Z2891 u88 88) u128 128),Z6426,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z459,(R Z4340 u103 103),Z7492,Z459⟩,⟨(R u93 Z1497 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),(R Z5779 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6622,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z607,Z4607,Z7624,Z607⟩,⟨Z1788,Z5298,Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z5994,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z6810,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z1003 20),Z4959,Z7788,(R u20 Z1003 20)⟩,⟨Z2001,(R Z5513 u103 103),Z2001,Z2001⟩,⟨Z2769,Z6170,Z2769,Z2769⟩,⟨Z3741,Z7003,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,Z7089,(R u65 Z25 65)⟩,⟨(R u24 Z1107 24),Z4987,Z7844,(R u24 Z1107 24)⟩,⟨(R u72 Z2072 72),(R Z5549 u100 100),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2796,Z6238,Z2796,Z2796⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z4160 u14 14) u78 78) u103 103),Z7285,(R (R Z269 u8 8) u14 14)⟩,⟨(R u27 Z1366 27),(R (R Z5098 u14 14) u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2242,Z5718,Z2242,Z2242⟩,⟨(R u124 Z2976 124),Z6518,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u27 Z518 27),Z4450,Z7528,(R u27 Z518 27)⟩,⟨(R u29 Z1557 29),(R (R Z5186 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2397 45),Z5816,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3272 64),Z6678,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4687,Z7713,(R u80 (R u72 Z812 72) 80)⟩,⟨Z1831,Z5441,Z1831,Z1831⟩,⟨(R u49 Z2577 49),Z6038,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3578,Z6845,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7146,(R u1 Z44 1)⟩,⟨(R u24 Z1155 24),(R Z5020 u100 100),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2152,Z5571,Z2152,Z2152⟩,⟨Z2840,Z6280,Z2840,Z2840⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4184 u14 14) u78 78),Z7345,(R Z325 u8 8)⟩,⟨(R u27 Z1419 27),(R (R Z5118 u14 14) u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u124 Z2274 124),Z5741,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3028 124),Z6556,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z567,Z4546,Z7549,Z567⟩,⟨(R u80 Z1644 80),Z5234,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2474 80),Z5845,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3326,Z6753,Z3326,Z3326⟩⟩,⟨⟨Z927,(R (R Z4904 u14 14) u78 78),Z7745,Z927⟩,⟨Z1940,(R Z5469 u100 100),Z1940,Z1940⟩,⟨(R u113 Z2616 113),Z6082,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3645,Z6864,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4091 u103 103),Z7202,(R u1 Z91 1)⟩,⟨(R u24 Z1210 24),Z5041,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2183,(R (R Z5609 u100 100) u103 103),Z2183,Z2183⟩,⟨(R u24 Z2856 24),Z6388,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u72 Z392 72),Z4248,Z7367,(R u72 Z392 72)⟩,⟨(R u93 Z1485 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R (R Z5763 u100 100) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3098 124),Z6594,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z594,(R Z4568 u100 100),Z7598,Z594⟩,⟨Z1737,(R Z5277 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z5962,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3388,Z6793,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z991 20),Z4924,Z7773,(R u20 Z991 20)⟩,⟨Z1973,Z5494,Z1973,Z1973⟩,⟨Z2748,Z6132,Z2748,Z2748⟩,⟨Z3713,Z6948,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4134 u14 14) u78 78),Z7248,(R u65 Z130 65)⟩,⟨Z1324,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1324,Z1324⟩,⟨Z2214,Z5641,Z2214,Z2214⟩,⟨(R u113 Z2921 113),Z6434,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z479,Z4354,Z7496,Z479⟩,⟨(R u29 Z1501 29),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),(R Z5785 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3205 u128 128),Z6634,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z611,Z4620,Z7690,Z611⟩,⟨(R (R Z1813 u100 100) u103 103),Z5305,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2529 49),Z6002,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,Z6814,Z3495,Z3495⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z4964,Z7799,(R u24 (R u20 Z1007 20) 24)⟩,⟨Z2032,Z5517,Z2032,Z2032⟩,⟨Z2773,Z6184,Z2773,Z2773⟩,⟨Z3760,Z7011,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,Z7039,(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),(R Z4971 u103 103),Z7805,(R u29 Z1044 29)⟩,⟨Z2041,Z5535,Z2041,Z2041⟩,⟨Z2778,Z6200,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4146 u14 14) u78 78),Z7257,(R u72 Z172 72)⟩,⟨Z1335,(R (R Z5071 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2224,Z5649,Z2224,Z2224⟩,⟨Z2946,Z6444,Z2946,Z2946⟩⟩,⟨⟨Z505,Z4370,Z7514,Z505⟩,⟨(R u29 Z1509 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),(R Z5795 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,Z6648,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4648 u103 103),Z7697,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1820,Z5422,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z6012,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3546,Z6832,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,Z7100,(R u65 Z30 65)⟩,⟨Z1140,Z5006,Z1140,Z1140⟩,⟨(R u109 Z2110 109),Z5558,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,Z6254,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4167 u14 14) u78 78),Z7312,(R u72 Z285 72)⟩,⟨(R u27 Z1380 27),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2249,Z5724,Z2249,Z2249⟩,⟨(R u124 Z2986 124),Z6535,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z534,(R Z4516 u100 100),Z7535,Z534⟩,⟨(R u29 Z1568 29),Z5211,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),(R Z5826 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3280 64),Z6725,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4696,Z7733,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1836,Z5457,Z1836,Z1836⟩,⟨(R u49 Z2588 49),Z6058,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,Z6851,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4049 u14 14) u78 78),Z7174,(R u65 Z65 65)⟩,⟨Z1193,Z5027,Z1193,Z1193⟩,⟨Z2160,Z5583,Z2160,Z2160⟩,⟨(R u64 Z2845 64),Z6352,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u72 Z334 72),Z4194,Z7355,(R u72 Z334 72)⟩,⟨(R u20 Z1430 20),(R (R Z5123 u14 14) u78 78),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2287 124),Z5748,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3042,Z6572,Z3042,Z3042⟩⟩,⟨⟨Z575,(R Z4555 u100 100),Z7578,Z575⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2491 49),Z5858,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z6758,Z3339,Z3339⟩⟩,⟨⟨Z934,(R (R (R Z4911 u14 14) u78 78) u100 100),Z7751,Z934⟩,⟨Z1951,Z5476,Z1951,Z1951⟩,⟨(R u124 Z2659 124),Z6092,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3672,Z6870,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,Z7208,(R u1 Z103 1)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5047,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2188,(R Z5617 u103 103),Z2188,Z2188⟩,⟨Z2869,Z6412,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z408 1),Z4326,Z7377,(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),(R (R (R Z5153 u14 14) u78 78) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z5770 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6608,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z600,(R Z4587 u100 100),Z7608,Z600⟩,⟨(R Z1761 u100 100),Z5284,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2516 113),Z5976,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3427,Z6799,Z3427,Z3427⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z4935,Z7779,(R u24 (R u20 Z996 20) 24)⟩,⟨Z1983,Z5501,Z1983,Z1983⟩,⟨Z2757,Z6146,Z2757,Z2757⟩,⟨Z3724,Z6984,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7064,(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),Z4975,Z7818,(R u93 Z1077 93)⟩,⟨(R Z2052 u8 8),Z5540,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2782,Z6210,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4151 u14 14) u78 78) u100 100),Z7262,(R u1 Z201 1)⟩,⟨Z1353,(R (R Z5091 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2235,(R Z5710 u100 100),Z2235,Z2235⟩,⟨Z2965,Z6500,Z2965,Z2965⟩⟩,⟨⟨Z509,(R Z4392 u103 103),Z7519,Z509⟩,⟨(R u93 Z1531 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2384 45),Z5801,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3259 u128 128),Z6660,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4656,Z7701,(R Z747 u16 16)⟩,⟨Z1824,Z5426,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6020,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3564,Z6836,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z7129,Z35⟩,⟨(R Z1145 u88 88),Z5011,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5562 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,Z6262,Z2828,Z2828⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4171 u14 14) u78 78),Z7321,(R Z298 u78 78)⟩,⟨(R u27 Z1384 27),(R (R Z5109 u14 14) u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2257,(R Z5730 u103 103),Z2257,Z2257⟩,⟨Z2991,Z6542,Z2991,Z2991⟩⟩,⟨⟨(R Z559 u91 91),Z4528,Z7540,(R Z559 u91 91)⟩,⟨(R u93 Z1583 93),Z5222,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2440,(R Z5833 u103 103),Z2440,Z2440⟩,⟨Z3318,Z6738,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4708,Z7737,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1873 45),Z5462,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z6066,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3633,Z6856,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4069,Z7179,(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),(R Z5032 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2171,(R Z5600 u103 103),Z2171,Z2171⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6368,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u72 Z380 72),Z4212,Z7359,(R u72 Z380 72)⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z5139 u14 14) u78 78),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u45 Z2306 45),(R Z5754 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3082 124),Z6580,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z585,(R (R Z4559 u100 100) u103 103),Z7583,Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5266,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2498 49),Z5865,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3359,Z6768,Z3359,Z3359⟩⟩,⟨⟨Z981,(R (R Z4915 u14 14) u78 78),Z7757,Z981⟩,⟨Z1962,(R Z5484 u103 103),Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6113,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3684,Z6875,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,Z7217,(R u65 Z117 65)⟩,⟨(R u93 Z1287 93),Z5056,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,Z5624,Z2198,Z2198⟩,⟨(R (R Z2888 u88 88) u128 128),Z6420,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4334,Z7390,(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R Z5775 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6616,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z604 80),Z4599,Z7615,(R u80 Z604 80)⟩,⟨Z1770,(R Z5291 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z5988,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,Z6807,Z3460,Z3460⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z4955,Z7784,(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1996,Z5510,Z1996,Z1996⟩,⟨Z2763,Z6154,Z2763,Z2763⟩,⟨Z3735,Z6994,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,Z7086,(R u65 Z22 65)⟩,⟨Z1095,(R Z4983 u103 103),Z7825,Z1095⟩,⟨(R Z2056 u8 8),(R Z5544 u100 100),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2786,Z6218,Z2786,Z2786⟩⟩,⟨⟨Z244,(R (R Z4156 u14 14) u78 78),Z7274,Z244⟩,⟨Z1357,(R (R Z5095 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2239,(R Z5715 u100 100),Z2239,Z2239⟩,⟨(R Z2972 u60 60),Z6510,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z513,Z4416,Z7524,Z513⟩,⟨Z1553,(R (R Z5182 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z5809,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3266 64),Z6668,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z776,Z4676,Z7707,Z776⟩,⟨Z1828,Z5436,Z1828,Z1828⟩,⟨Z2574,Z6032,Z2574,Z2574⟩,⟨Z3572,Z6842,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7138,(R u1 Z39 1)⟩,⟨(R u24 Z1149 24),(R Z5015 u100 100),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2146,Z5567,Z2146,Z2146⟩,⟨(R Z2837 u103 103),Z6272,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4176 u14 14) u78 78),Z7328,(R Z321 u8 8)⟩,⟨(R u27 (R u20 Z1415 20) 27),(R (R Z5114 u14 14) u78 78),(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R Z2268 u60 60),Z5736,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u27 Z3018 27),Z6550,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R Z563 u91 91),Z4536,Z7546,(R Z563 u91 91)⟩,⟨Z1606,(R Z5227 u103 103),Z1606,Z1606⟩,⟨(R Z2457 u16 16),Z5841,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3323,Z6744,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z897 20),Z4720,Z7742,(R u20 Z897 20)⟩,⟨Z1924,(R Z5466 u100 100),Z1924,Z1924⟩,⟨(R u113 Z2613 113),Z6074,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,Z6860,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R Z4081 u100 100),Z7183,Z88⟩,⟨(R u24 Z1205 24),Z5037,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2179,Z5604,Z2179,Z2179⟩,⟨(R u24 Z2853 24),Z6382,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u72 Z386 72),Z4236,Z7364,(R u72 Z386 72)⟩,⟨(R u29 Z1478 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),(R Z5760 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3092 124),Z6588,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4564 u100 100),Z7591,(R Z591 u16 16)⟩,⟨Z1734,(R Z5270 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z5956,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,Z6772,Z3382,Z3382⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z4920 u14 14) u78 78),Z7770,(R (R Z986 u84 84) u91 91)⟩,⟨Z1969,Z5490,Z1969,Z1969⟩,⟨Z2731,Z6120,Z2731,Z2731⟩,⟨Z3696,Z6906,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4124 u14 14) u78 78),Z7240,(R u65 Z127 65)⟩,⟨Z1321,(R (R Z5062 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2211,Z5634,Z2211,Z2211⟩,⟨(R (R Z2892 u88 88) u128 128),Z6428,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z462,Z4344,Z7493,Z462⟩,⟨(R u93 Z1498 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),(R Z5781 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z6624,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z608 80),Z4608,Z7625,(R u80 Z608 80)⟩,⟨Z1789,Z5299,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z5996,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,Z6811,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z1004 20),Z4960,Z7789,(R u20 Z1004 20)⟩,⟨Z2003,Z5514,Z2003,Z2003⟩,⟨Z2770,Z6178,Z2770,Z2770⟩,⟨Z3756,Z7004,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,Z7091,(R u65 Z26 65)⟩,⟨(R u24 Z1108 24),Z4990,Z7846,(R u24 Z1108 24)⟩,⟨(R u72 Z2076 72),(R Z5550 u100 100),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2797,Z6242,Z2797,Z2797⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4162 u14 14) u78 78),Z7307,(R Z270 u8 8)⟩,⟨(R u27 Z1368 27),(R (R Z5100 u14 14) u78 78),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2243,Z5719,Z2243,Z2243⟩,⟨Z2979,Z6520,Z2979,Z2979⟩⟩,⟨⟨Z519,Z4454,Z7531,Z519⟩,⟨(R u29 (R u27 Z1564 27) 29),(R (R Z5188 u14 14) u78 78),(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u45 Z2398 45),(R Z5817 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3273 64),Z6690,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4688,Z7714,(R u80 (R u72 Z820 72) 80)⟩,⟨Z1832,Z5442,Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6046,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3579,Z6846,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7148,(R u1 Z45 1)⟩,⟨(R u24 Z1158 24),(R Z5021 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2156,Z5573,Z2156,Z2156⟩,⟨Z2841,Z6282,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4185 u14 14) u78 78),Z7346,(R u72 Z328 72)⟩,⟨(R u27 (R u20 Z1421 20) 27),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨Z2275,Z5742,Z2275,Z2275⟩,⟨(R u124 Z3030 124),Z6560,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z568,Z4548,Z7550,Z568⟩,⟨(R (R Z1654 u88 88) u128 128),Z5236,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u80 Z2476 80),Z5848,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3327,Z6754,Z3327,Z3327⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4906 u14 14) u78 78),Z7746,(R Z930 u84 84)⟩,⟨Z1943,(R Z5471 u100 100),Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z6084,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3647,Z6865,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4093,Z7204,(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5042,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2184,(R Z5611 u100 100),Z2184,Z2184⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6394,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4252,Z7368,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R (R Z5764 u100 100) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6596,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4575 u100 100),Z7599,(R u80 Z596 80)⟩,⟨Z1755,Z5279,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z5964,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3390,Z6795,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z992 20),Z4926,Z7774,(R u20 Z992 20)⟩,⟨Z1974,Z5495,Z1974,Z1974⟩,⟨Z2749,Z6134,Z2749,Z2749⟩,⟨Z3716,Z6950,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4135 u14 14) u78 78),Z7249,Z139⟩,⟨Z1327,(R (R Z5066 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2217,Z5643,Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z6436,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z483,Z4356,Z7498,Z483⟩,⟨(R u29 Z1502 29),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z5788 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3206 u128 128),Z6636,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z615,(R Z4624 u103 103),Z7691,Z615⟩,⟨(R (R Z1814 u100 100) u103 103),Z5308,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2530 49),Z6004,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,Z6815,Z3496,Z3496⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z4966,Z7800,(R u24 (R u20 Z1008 20) 24)⟩,⟨Z2033,Z5519,Z2033,Z2033⟩,⟨Z2774,Z6189,Z2774,Z2774⟩,⟨Z3761,Z7016,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,Z7054,(R u1 Z8 1)⟩,⟨(R u29 Z1050 29),Z4972,Z7806,(R u29 Z1050 29)⟩,⟨Z2042,Z5536,Z2042,Z2042⟩,⟨Z2779,Z6202,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4147 u14 14) u78 78),Z7258,(R u72 Z178 72)⟩,⟨Z1347,(R (R Z5072 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2225,Z5652,Z2225,Z2225⟩,⟨Z2953,Z6494,Z2953,Z2953⟩⟩,⟨⟨(R Z506 u78 78),Z4378,Z7515,(R Z506 u78 78)⟩,⟨(R u93 Z1527 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z5796,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3216 64),Z6654,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z724,Z4649,Z7698,Z724⟩,⟨Z1821,(R Z5423 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6014,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3547,Z6833,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7101,(R u65 Z31 65)⟩,⟨(R Z1142 u88 88),Z5007,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5559 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2818,Z6256,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4168 u14 14) u78 78),Z7313,(R u72 Z286 72)⟩,⟨(R u27 Z1381 27),(R (R Z5106 u14 14) u78 78),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2251,(R Z5725 u103 103),Z2251,Z2251⟩,⟨(R u124 Z2987 124),Z6536,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z542,Z4518,Z7536,Z542⟩,⟨(R u29 Z1569 29),Z5216,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),(R Z5827 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3284 64),Z6734,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4702,Z7734,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z5458,Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6060,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,Z6852,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4050 u14 14) u78 78),Z7175,(R u65 Z66 65)⟩,⟨(R Z1195 u88 88),Z5028,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2162,Z5586,Z2162,Z2162⟩,⟨Z2846,Z6358,Z2846,Z2846⟩⟩,⟨⟨Z340,Z4196,Z7356,Z340⟩,⟨(R u124 Z1452 124),(R (R Z5125 u14 14) u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2290 u100 100),Z5749,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R Z3051 u91 91),Z6574,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z579,(R Z4556 u100 100),Z7580,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5261,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),Z5859,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,Z6760,Z3351,Z3351⟩⟩,⟨⟨Z936,(R (R Z4912 u14 14) u78 78),Z7754,Z936⟩,⟨Z1956,Z5477,Z1956,Z1956⟩,⟨(R u124 Z2665 124),Z6096,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3675,Z6871,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,Z7209,(R u1 Z104 1)⟩,⟨Z1254,Z5049,Z1254,Z1254⟩,⟨Z2189,Z5618,Z2189,Z2189⟩,⟨Z2872,Z6414,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),(R Z4330 u100 100),Z7379,(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R Z5772 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6610,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z601,(R Z4588 u100 100),Z7612,Z601⟩,⟨(R Z1762 u100 100),(R Z5286 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2517 113),Z5978,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,Z6800,Z3432,Z3432⟩⟩,⟨⟨(R u20 Z997 20),Z4936,Z7780,(R u20 Z997 20)⟩,⟨Z1984,Z5504,Z1984,Z1984⟩,⟨Z2758,Z6148,Z2758,Z2758⟩,⟨Z3726,Z6985,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,Z7082,(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z4977,Z7819,(R u93 Z1082 93)⟩,⟨(R Z2053 u8 8),Z5541,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2783,Z6212,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4152 u14 14) u78 78) u100 100),Z7265,(R u65 Z221 65)⟩,⟨Z1354,(R (R (R Z5092 u14 14) u78 78) u100 100),Z1354,Z1354⟩,⟨Z2236,(R Z5711 u100 100),Z2236,Z2236⟩,⟨(R Z2967 u60 60),Z6502,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4395,Z7520,(R Z510 u78 78)⟩,⟨(R u93 Z1533 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z5803,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3260 u128 128),Z6662,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4660,Z7702,(R Z748 u16 16)⟩,⟨Z1825,Z5427,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6022,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3566,Z6839,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7130,(R u1 Z36 1)⟩,⟨Z1146,(R Z5012 u100 100),Z1146,Z1146⟩,⟨Z2133,(R Z5564 u103 103),Z2133,Z2133⟩,⟨Z2831,Z6264,Z2831,Z2831⟩⟩,⟨⟨Z300,(R (R Z4172 u14 14) u78 78),Z7322,Z300⟩,⟨(R u27 Z1385 27),(R (R Z5110 u14 14) u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨Z2260,(R Z5731 u103 103),Z2260,Z2260⟩,⟨Z2997,Z6544,Z2997,Z2997⟩⟩,⟨⟨Z560,Z4529,Z7542,Z560⟩,⟨(R u93 Z1593 93),Z5224,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2443 64),(R Z5834 u103 103),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3319,Z6739,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4714,Z7738,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1905 109),Z5463,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z6068,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3635,Z6857,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,Z7180,(R u65 Z70 65)⟩,⟨(R Z1199 u88 88),(R Z5034 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2176,Z5601,Z2176,Z2176⟩,⟨(R u24 Z2850 24),Z6374,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4219,Z7360,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1473 29),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2308 45),(R Z5755 u100 100),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3086 124),Z6582,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4560 u100 100) u103 103),Z7588,(R Z586 u16 16)⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z5868,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,Z6769,Z3372,Z3372⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (R Z4916 u14 14) u78 78),Z7759,(R (R Z983 u84 84) u91 91)⟩,⟨Z1963,(R Z5486 u103 103),Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6114,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3689,Z6876,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4120,Z7219,(R u65 Z118 65)⟩,⟨(R Z1304 u91 91),(R (R Z5058 u14 14) u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2199,(R Z5627 u103 103),Z2199,Z2199⟩,⟨(R Z2889 u88 88),Z6422,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4336,Z7490,(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R Z5777 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6618,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z605,Z4600,Z7616,Z605⟩,⟨Z1786,Z5293,Z1786,Z1786⟩,⟨Z2522,Z5990,Z2522,Z2522⟩,⟨Z3462,Z6808,Z3462,Z3462⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z4956 u100 100),Z7785,(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1998,(R Z5511 u100 100),Z1998,Z1998⟩,⟨Z2764,Z6156,Z2764,Z2764⟩,⟨Z3737,Z6995,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,Z7087,(R u65 Z23 65)⟩,⟨(R u24 Z1096 24),Z4985,Z7833,(R u24 Z1096 24)⟩,⟨Z2070,(R Z5545 u100 100),Z2070,Z2070⟩,⟨Z2787,Z6220,Z2787,Z2787⟩⟩,⟨⟨Z247,(R (R (R Z4158 u14 14) u78 78) u103 103),Z7276,Z247⟩,⟨Z1358,(R (R Z5096 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2240,(R Z5716 u100 100),Z2240,Z2240⟩,⟨(R u124 Z2973 124),Z6512,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u27 Z515 27),Z4420,Z7525,(R u27 Z515 27)⟩,⟨(R u29 (R u27 Z1554 27) 29),(R (R Z5183 u14 14) u78 78),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u45 Z2395 45),Z5812,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3267 64),Z6674,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4679,Z7708,(R u80 (R u72 Z808 72) 80)⟩,⟨Z1829,Z5437,Z1829,Z1829⟩,⟨Z2575,Z6034,Z2575,Z2575⟩,⟨Z3574,Z6843,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7139,(R u1 Z40 1)⟩,⟨(R u24 Z1151 24),(R Z5017 u100 100),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2150,Z5568,Z2150,Z2150⟩,⟨(R Z2838 u103 103),Z6274,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4182 u14 14) u78 78),Z7343,(R Z322 u8 8)⟩,⟨(R u27 Z1416 27),(R (R Z5116 u14 14) u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2269,Z5737,Z2269,Z2269⟩,⟨(R Z3020 u60 60),Z6552,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z564 u91 91),Z4538,Z7547,(R Z564 u91 91)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5231,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u80 Z2468 80),Z5842,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3324,Z6748,Z3324,Z3324⟩⟩,⟨⟨Z908,Z4730,Z7743,Z908⟩,⟨Z1936,(R Z5467 u100 100),Z1936,Z1936⟩,⟨(R u113 Z2614 113),Z6078,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3642,Z6861,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4083 u100 100),Z7184,(R u1 Z89 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5038,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2180,Z5606,Z2180,Z2180⟩,⟨(R u64 Z2854 64),Z6384,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4240,Z7365,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1483 29),(R (R Z5144 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),(R (R Z5761 u100 100) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3093 124),Z6590,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4565 u100 100),Z7592,(R u80 Z592 80)⟩,⟨Z1735,(R Z5271 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z5958,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3384,Z6773,Z3384,Z3384⟩⟩,⟨⟨(R Z988 u91 91),Z4922,Z7771,(R Z988 u91 91)⟩,⟨Z1971,Z5492,Z1971,Z1971⟩,⟨Z2734,Z6126,Z2734,Z2734⟩,⟨Z3708,Z6918,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4130 u14 14) u78 78),Z7241,(R u65 Z128 65)⟩,⟨Z1322,(R (R (R Z5063 u14 14) u78 78) u100 100),Z1322,Z1322⟩,⟨Z2212,Z5636,Z2212,Z2212⟩,⟨Z2893,Z6430,Z2893,Z2893⟩⟩,⟨⟨Z473,Z4348,Z7494,Z473⟩,⟨(R u93 Z1499 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),(R Z5782 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3169 64),Z6630,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z609 80),Z4616,Z7688,(R u80 Z609 80)⟩,⟨Z1791,Z5301,Z1791,Z1791⟩,⟨(R u49 Z2527 49),Z5998,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3467,Z6812,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z1005 20),Z4961,Z7797,(R u20 Z1005 20)⟩,⟨Z2030,Z5515,Z2030,Z2030⟩,⟨Z2771,Z6180,Z2771,Z2771⟩,⟨Z3758,Z7009,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,Z7092,(R u65 Z27 65)⟩,⟨(R u24 Z1111 24),(R Z5002 u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5552,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2807,Z6244,Z2807,Z2807⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4163 u14 14) u78 78),Z7309,(R (R Z273 u8 8) u14 14)⟩,⟨(R u27 Z1369 27),(R (R Z5101 u14 14) u78 78),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2244,Z5720,Z2244,Z2244⟩,⟨(R u124 Z2983 124),Z6526,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u27 Z522 27),Z4462,Z7532,(R u27 Z522 27)⟩,⟨(R u29 (R u27 Z1565 27) 29),(R (R Z5189 u14 14) u78 78),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u109 Z2409 109),(R Z5819 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3274 64),Z6692,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4691,Z7715,(R u80 (R u72 Z821 72) 80)⟩,⟨Z1833,(R Z5454 u100 100),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6048,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,Z6848,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,Z7152,(R u65 Z62 65)⟩,⟨Z1174,Z5022,Z1174,Z1174⟩,⟨Z2157,Z5575,Z2157,Z2157⟩,⟨(R u64 Z2842 64),Z6286,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4186 u14 14) u78 78),Z7348,(R u72 Z329 72)⟩,⟨(R u20 Z1424 20),(R (R Z5120 u14 14) u78 78),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2278 124),Z5743,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3031 124),Z6562,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z569,Z4550,Z7555,Z569⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2479 80),Z5849,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3328,Z6755,Z3328,Z3328⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4907 u14 14) u78 78),Z7748,(R Z931 u84 84)⟩,⟨Z1945,(R Z5473 u103 103),Z1945,Z1945⟩,⟨Z2626,Z6086,Z2626,Z2626⟩,⟨Z3649,Z6866,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4095,Z7205,(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5043,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2185,(R Z5613 u100 100),Z2185,Z2185⟩,⟨(R u24 Z2859 24),Z6396,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4314,Z7370,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1487 93),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6602,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4576 u100 100),Z7602,(R u80 Z597 80)⟩,⟨Z1756,Z5280,Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z5966,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3413,Z6796,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z993 20),Z4931,Z7776,(R u20 Z993 20)⟩,⟨Z1975,Z5497,Z1975,Z1975⟩,⟨Z2750,Z6136,Z2750,Z2750⟩,⟨Z3718,Z6952,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4138 u14 14) u78 78),Z7250,Z141⟩,⟨Z1328,(R (R Z5067 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2218,Z5645,Z2218,Z2218⟩,⟨(R u113 Z2933 113),Z6438,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z488,Z4362,Z7499,Z488⟩,⟨(R u29 Z1504 29),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R Z5789 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3207 u128 128),Z6640,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4632 u103 103),Z7692,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1815 u100 100),Z5309,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2532 49),Z6006,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3514,Z6829,Z3514,Z3514⟩⟩,⟨⟨(R u20 Z1009 20),Z4968,Z7801,(R u20 Z1009 20)⟩,⟨Z2035,Z5520,Z2035,Z2035⟩,⟨Z2775,Z6190,Z2775,Z2775⟩,⟨Z3762,Z7017,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34353 ok34353)
