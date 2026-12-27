import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s28911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495806578716) (lf 57349) (lf 57349)) (node (lf 35737416622125) (lf 7895990176750040891422) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 137999850078246) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 7305703376888051138596) (lf 7852679219) (lf 7852679219))) (node (node (lf 1712271) (lf 1008901984982138926) (lf 1712271) (lf 1712271)) (node (lf 7010591510958326464662) (lf 9371954890327439704108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 138001997561926) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304358953199) (lf 1153035864956862502) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1946329101) (lf 783713199668314136) (lf 1946329101) (lf 1946329101)) (node (lf 12953559221) (lf 9371954895824997842998) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 792710506137124876) (lf 1843297) (lf 1843297)) (node (lf 3277113) (lf 1153030368606601272) (lf 3277113) (lf 3277113))) (node (node (lf 1450149) (lf 6420178592157042720796) (lf 1450149) (lf 1450149)) (node (lf 12027736542807803314182) (lf 1062934733740933134) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 7231952420594004721684) (lf 15638257863) (lf 15638257863)) (node (lf 3162487) (lf 9076861048134287851600) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1543626759) (lf 1008892084880957468) (lf 1543626759) (lf 1543626759)) (node (lf 3691421747) (lf 864777994706092062) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 936845489918836784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 882795692824231972) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 105564055601216) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719541) (lf 7896071250339426730030) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1130533262801600592) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 1153022671488221232) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459918) (lf 954857684640038936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341871) (lf 1144026463994478664) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 1153051256375050252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293511) (lf 891820484265033796) (lf 3293511) (lf 3293511))) (node (node (lf 8633859947400709554314) (lf 7822194192156302082076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 1130538756333289492) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 9076861015148939018260) (lf 16040943787) (lf 16040943787)) (node (lf 3359103) (lf 1153055660864077932) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9887797121270128132100) (lf 86866250981406) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 9371900839435329765406) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 891813891691561016) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323383) (lf 1062939679261392932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447000599) (lf 116553870278723) (lf 47832447000599) (lf 47832447000599)) (node (lf 516123) (lf 7084369478396991160372) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 1062977065811017832) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 936845485422542896) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 954862082686615576) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 792718755963994124) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 7674674275065304383502) (lf 7315726437) (lf 7315726437)) (node (lf 3178841) (lf 8781695121958818873412) (lf 3178841) (lf 3178841))) (node (node (lf 130304812916909) (lf 7527091322972686172188) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 140754333909014) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307430383788) (lf 8707655918795945803798) (lf 130307430383788) (lf 130307430383788)) (lf 94562496643096))) (node (node (node (lf 1215997189164187654) (lf 864785690951942188) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 9371756731943835041836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 107762542116932) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753864818872) (lf 7305739406784581795878) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 3825410071) (lf 1144031961552699459) (lf 3825410071) (lf 3825410071)) (node (lf 2056371) (lf 9371864822732938641460) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1130538762373087342) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 1153051258790969392) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 112155286896664) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1130485979371716622) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1098956382189322254) (lf 15906676901) (lf 15906676901)) (node (lf 3195235) (lf 140750776631366) (lf 3195235) (lf 3195235))) (node (node (lf 61026049810447) (lf 9371954881531346681884) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132620) (lf 1071946881670430756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 8707800033984021921814) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 112155286855704)))) (node (node (node (node (lf 155659) (lf 810733699330375708) (lf 155659) (lf 155659)) (node (lf 1369129474381430828) (lf 810734799177547806) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510223433) (lf 1130533259983028262) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 8707655926492527198244) (lf 16577880243) (lf 16577880243))) (node (node (lf 14027202701) (lf 864790088998453300) (lf 14027202701) (lf 14027202701)) (node (lf 9076653869361651826838) (lf 8264952088618760306734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 1130533262130511942) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099197104318) (lf 1107976775717814310) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990878240020267148) (lf 86866250678296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 1008911876090298432) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 8707691942095406694412) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522875) (lf 1153035866164822072) (lf 3522875) (lf 3522875))) (node (node (lf 15637881009) (lf 711654507863588892) (lf 15637881009) (lf 15637881009)) (node (lf 126458200121538) (lf 1130538755930636302) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911015) (lf 882786896731209748) (lf 16040911015) (lf 16040911015)) (node (lf 3309943) (lf 1071986461069115480) (lf 3309943) (lf 3309943)))) (node (node (node (lf 4764917767) (lf 774708756708950046) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 8265006123018195828766) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 1044931880975925296) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798732086116386390102) (lf 891802892078989348) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99516339626131) (lf 918839882200670272) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 963865983540854830) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 140751448268880) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 8560172052492199690288) (lf 3195149) (lf 3195149))) (node (node (lf 6509813789) (lf 810743593928343576) (lf 6509813789) (lf 6509813789)) (node (lf 12953575583) (lf 8265096220299510841420) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 6493929531958414721038) (lf 1876163) (lf 1876163)) (node (lf 3391821) (lf 936856480538820676) (lf 3391821) (lf 3391821))) (node (node (lf 26941055082509) (lf 6715398554930970476572) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 1130500273559961622) (lf 13758980235) (lf 13758980235)) (node (lf 7315742765) (lf 738672808166719510) (lf 7315742765) (lf 7315742765)) (lf 3473791))) (node (node (node (lf 95118293049483) (lf 954849988058832926) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 6715398563727063498796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 1130531062167699512) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896681) (lf 140748494929956) (lf 16577896681) (lf 16577896681))) (node (node (lf 84023517546408279848181766) (lf 139646433034307) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584834534455200006170) (lf 9371765743541136310324) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820749) (lf 1130537662458789992) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 1153035865627951152) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 864791188308672536) (lf 1400995) (lf 1400995)) (node (lf 9445602264933595545776) (lf 891797947766325260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852630117) (lf 7305793436785970806798) (lf 7852630117) (lf 7852630117)) (node (lf 3359067) (lf 1153052359644790852) (lf 3359067) (lf 3359067))) (node (node (lf 8707709976289488486564) (lf 7822284264148849655836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 792723704772952100) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735143) (lf 7674674279463350894614) (lf 8523735143) (lf 8523735143)) (lf 98966985670680))) (node (node (node (lf 11745222795) (lf 918828892922937388) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 864785691287486508) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804653068439) (lf 1062957274601717828) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852630077) (lf 1153022670817132582) (lf 7852630077) (lf 7852630077))) (node (node (lf 5972893717) (lf 774704900767711256) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150015983770) (lf 864791188845625398) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 140754334679156) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 7674728341350577111096) (lf 3457327) (lf 3457327))) (node (node (lf 10847144912193109418018) (lf 139646433034264) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 55531042086981) (lf 1130500273023090702) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 1153051256509267982) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211625) (lf 1153051260267364422) (lf 3211625) (lf 3211625))) (node (node (lf 131403519221927) (lf 774706002158518302) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 140748495478820) (lf 14027382927) (lf 14027382927)) (node (lf 7449944145) (lf 140747555405846) (lf 7449944145) (lf 7449944145)) (lf 117653516083224)))) (node (node (node (node (lf 1335443) (lf 864776894858919964) (lf 1335443) (lf 1335443)) (node (lf 12953460911) (lf 8264952079822667284510) (lf 12953460911) (lf 12953460911)) (node (lf 15101206733) (lf 1130538757541249062) (lf 15101206733) (lf 15101206733)) (node (lf 7852679221) (lf 7231952429390097743908) (lf 7852679221) (lf 7852679221))) (node (node (lf 1543675923) (lf 1008905279020490804) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 7527091332868290822190) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 1130538759688732742) (lf 778333) (lf 778333)) (node (lf 141304358772929) (lf 1153055656166457382) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1302559) (lf 1008893184392282136) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 8265060184905422045248) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 891789697939456012) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 140749837107256) (lf 3522881) (lf 3522881))) (node (node (lf 1400875) (lf 8264852999531353325596) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1130500273425743892) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 8560226080294565445652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 1108016358136594520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597722763) (lf 810737553727979550) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 1008893184392626206) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 1130533260654116912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 1153030367264423972) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516703378) (lf 963877535526600768) (lf 98966516703378) (lf 98966516703378)) (node (lf 1515701) (lf 8265060175009817395246) (lf 1515701) (lf 1515701)) (node (lf 1826971) (lf 138004547862616) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 1153029268558086192) (lf 3244303) (lf 3244303))) (node (node (lf 4362313753) (lf 918829986595848216) (lf 4362313753) (lf 4362313753)) (node (lf 17114325175) (lf 9371909876321398472788) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 738668410120208398) (lf 1892547) (lf 1892547)) (node (lf 3375445) (lf 9076734940747651481668) (lf 3375445) (lf 3375445))) (node (node (lf 90673421238059478307651620) (lf 7822203199355556839452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 1130517865746268182) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7231871356900223533078) (lf 7315497005) (lf 7315497005)) (lf 123156241842243))) (node (node (node (lf 13758734477) (lf 1008913529518686238) (lf 13758734477) (lf 13758734477)) (node (lf 103916265447589) (lf 8264925065921484406828) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 1130538758749208632) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577798329) (lf 6789194543922755797030) (lf 16577798329) (lf 16577798329))) (node (node (lf 118209782210711) (lf 1008918473160097859) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 7896071253637961613364) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 1071986464089030764) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 1107982273275953200) (lf 3326245) (lf 3326245))) (node (node (lf 55528894341157) (lf 1008906378532012056) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620096901296) (lf 137998105247756) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564517) (lf 891790797451083790) (lf 7852564517) (lf 7852564517)) (node (lf 3490139) (lf 8707800060372300988486) (lf 3490139) (lf 3490139))) (node (node (lf 8707709976289488437388) (lf 918820090991411228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 891802896575283236) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826438291503) (lf 7674728322658879438870) (lf 69826438291503) (lf 69826438291503)) (lf 105557411520536))) (node (node (node (lf 1433743) (lf 1008900880973979692) (lf 1433743) (lf 1433743)) (node (lf 65424633258023) (lf 9371810775139363586092) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 1130537660042870852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914457788476) (lf 8560172046994641551398) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 253979) (lf 864776894657298456) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 954863182198407222) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 6789140486433576091660) (lf 17114603743) (lf 17114603743)) (node (lf 3424565) (lf 9002893914660080746552) (lf 3424565) (lf 3424565))) (node (node (lf 15503646887) (lf 1144026463994478616) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 891797947900542990) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 8707601874500905631764) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 1071971067906162768) (lf 3285391) (lf 3285391))) (node (node (lf 131403384938639) (lf 8264916051025648255006) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 1130504672680280102) (lf 13624729743) (lf 13624729743)) (node (lf 7315726385) (lf 1153052356557783062) (lf 7315726385) (lf 7315726385)) (lf 123151745310744)))) (node (node (node (node (lf 4630618117) (lf 954852741669879836) (lf 4630618117) (lf 4630618117)) (node (lf 1450157) (lf 7527091324072197799966) (lf 1450157) (lf 1450157)) (node (lf 14295916691) (lf 882802294390292528) (lf 14295916691) (lf 14295916691)) (node (lf 16443662549) (lf 8707691955289546227748) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013723795) (lf 918834390481076278) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937331252) (lf 9371765740242601426990) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778315) (lf 138002668650576) (lf 778315) (lf 778315)) (node (lf 3285391) (lf 828759094365454384) (lf 3285391) (lf 3285391))) (node (node (lf 122606218043535) (lf 819749693805658136) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 8265105220901695832128) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 1044912086343942156) (lf 942181) (lf 942181)) (node (lf 3293509) (lf 1153051259327840312) (lf 3293509) (lf 3293509))) (node (node (lf 11611234443) (lf 6715389547731715719196) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 137998642118676) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908965) (lf 1044916484390453268) (lf 1908965) (lf 1908965)) (node (lf 3441021) (lf 9076861061328427384936) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155085) (lf 864777994168983582) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 8265060166213724373022) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 1130538758212337712) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 8781587017975575740452) (lf 16577781975) (lf 16577781975))) (node (node (lf 116560313417877) (lf 1144019869408149568) (lf 116560313417877) (lf 116560313417877)) (node (lf 499755) (lf 9371900848231422787630) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 138005219033176) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 8707755012281399296048) (lf 3391773) (lf 3391773))) (node (node (lf 1297089471254331416) (lf 1144009971319816216) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1581121) (lf 698136016963354636) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1153012773601722382) (lf 1925283) (lf 1925283)) (node (lf 3408215) (lf 1098986069003272260) (lf 3408215) (lf 3408215))) (node (node (lf 90673421238059478307602444) (lf 7084360458003596869660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 1130534358420930582) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233580) (lf 1153012774138593302) (lf 130307833233580) (lf 130307833233580)) (lf 89620801110040))) (node (node (node (lf 25840603750411) (lf 878297596391964716) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 7527082324569524437036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 1130512371275055172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760913526968) (lf 8707655927592038826022) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117659959279767) (lf 1008922871206674499) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564827) (lf 963869282075738164) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 1130538762238869612) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 1153049059767681072) (lf 3260711) (lf 3260711))) (node (node (lf 12148121765) (lf 954868679756480536) (lf 12148121765) (lf 12148121765)) (node (lf 614467) (lf 1071941932861472780) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 9002947934765865107470) (lf 15638241477) (lf 15638241477)) (node (lf 3440993) (lf 1044943972181147718) (lf 3440993) (lf 3440993))) (node (node (lf 26941189316623) (lf 8265060165114212745244) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 137999715860516) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 1153029266813255702) (lf 17114718439) (lf 17114718439)) (lf 10939334680))) (node (node (node (lf 11745353871) (lf 864786790463569966) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730988573316399126) (lf 1144008871808401452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603593) (lf 936857584546742342) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563640382) (lf 8560181054193896308774) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302683) (lf 963856087935844376) (lf 1302683) (lf 1302683)) (node (lf 499765) (lf 8265060179407863906358) (lf 499765) (lf 499765)) (node (lf 14967038111) (lf 1153012773467504652) (lf 14967038111) (lf 14967038111)) (node (lf 3506487) (lf 8560181064089500958776) (lf 3506487) (lf 3506487))) (node (node (lf 15637733541) (lf 1008923970718318616) (lf 15637733541) (lf 15637733541)) (node (lf 125358554259650) (lf 85221681332238) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986798631) (lf 6789194534027151147028) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 8707908152260916215888) (lf 3482023) (lf 3482023))) (node (node (lf 8781505959783715651726) (lf 7084333437505344225310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 1130512369261789222) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1657385143260282928) (lf 747687704002871332) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 734173611149213724))))) (node (node (node (node (node (lf 155653) (lf 783715955829489692) (lf 155653) (lf 155653)) (node (lf 3288719405) (lf 8264925058224903012382) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 1044926383417786406) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896947) (lf 7674638258362913259556) (lf 7986896947) (lf 7986896947))) (node (node (lf 14027202703) (lf 1008901980485607470) (lf 14027202703) (lf 14027202703)) (node (lf 9076653869361651925158) (lf 7084360467899201519662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1044943975603830854) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358887615) (lf 1044926379995103270) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 85837127663780156267462668) (lf 810734797835190296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 918839882200711232) (lf 12953559213) (lf 12953559213)) (node (lf 6510288977) (lf 1153018271025725452) (lf 6510288977) (lf 6510288977)) (node (lf 3359035) (lf 936849883469054008) (lf 3359035) (lf 3359035))) (node (node (lf 1515685) (lf 6641539521041959993372) (lf 1515685) (lf 1515685)) (node (lf 98531217821732469624815622) (lf 1130533258372415502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 8707691946493453205524) (lf 15638257831) (lf 15638257831)) (node (lf 3211639) (lf 1153051260938453072) (lf 3211639) (lf 3211639)))) (node (node (node (lf 2617368583) (lf 1008913529384468508) (lf 2617368583) (lf 2617368583)) (node (lf 3557187603) (lf 7527136360068471586846) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 1130517867491098672) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 8560172045895129923620) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190542357) (lf 105557948653632) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 8265006131814288850990) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1130534362313244752) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 963864884028997656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 1008922871206674504) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 1153055654421626892) (lf 1892581) (lf 1892581)) (node (lf 3342663) (lf 8560181070686570725444) (lf 3342663) (lf 3342663))) (node (node (lf 1417261) (lf 7895981168451274506268) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 140754333892628) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 9003083046053221351444) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707))) (node (node (node (lf 10537246859) (lf 107212987498526) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864341) (lf 8265105202209998159902) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 1130512370469748792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 1071946878650351652) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836371463) (lf 117653516124227) (lf 47830836371463) (lf 47830836371463)) (node (lf 417835) (lf 819754093060210740) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1130533264412213352) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 8560226095687728234544) (lf 3211553) (lf 3211553))) (node (node (lf 319523) (lf 963869282075574296) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 1130504670935449612) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 828740402667782158) (lf 7852597349) (lf 7852597349)) (node (lf 3277145) (lf 1153049061109858372) (lf 3277145) (lf 3277145))) (node (node (lf 130304007577741) (lf 8264961085922410414108) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 747687708499165220) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 8781442895090918227990) (lf 1957999) (lf 1957999)) (lf 107213926793240))) (node (node (node (lf 1215997190170861578) (lf 878307491996762156) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 138001863344196) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 7674674288259443916838) (lf 2089211) (lf 2089211))) (node (node (lf 5972893719) (lf 1144037461594194016) (lf 5972893719) (lf 5972893719)) (node (lf 1400987) (lf 8265096207105371308084) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 140754334629998) (lf 8523620447) (lf 8523620447)) (node (lf 3457325) (lf 1153052358302613552) (lf 3457325) (lf 3457325))) (node (node (lf 30239724199943) (lf 116553870278680) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 1130493675953225742) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1107963581578280974) (lf 16443547845) (lf 16443547845)) (node (lf 3309923) (lf 8707908146763358076998) (lf 3309923) (lf 3309923))) (node (node (lf 61026049777679) (lf 6420241643651337650206) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 1130534359360454692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 1153035863883120662) (lf 7449976937) (lf 7449976937)) (lf 112163272884248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752848519196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 7527082316872943042590) (lf 11879702701) (lf 11879702701)) (node (lf 15101206733) (lf 1071947981182058534) (lf 15101206733) (lf 15101206733)) (node (lf 16309182643) (lf 8781442902787499622436) (lf 16309182643) (lf 16309182643))) (node (node (lf 1712305) (lf 954862087988478004) (lf 1712305) (lf 1712305)) (node (lf 9076653868811560468630) (lf 9371756733043346669614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565912) (lf 1071965573368102982) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9408965512754617893054) (lf 140748629147686) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282651873428) (lf 918821190502694936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 1144019866924679232) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 1153022669072302092) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 1044936275599753272) (lf 3350935) (lf 3350935))) (node (node (lf 1908913) (lf 7526983236581629083676) (lf 1908913) (lf 1908913)) (node (lf 44535120453701) (lf 140754333843470) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 8560172037099036901396) (lf 16577781959) (lf 16577781959)) (node (lf 3342711) (lf 1099008059235991640) (lf 3342711) (lf 3342711)))) (node (node (node (lf 4765048839) (lf 774706001822973982) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 9371810767442782191646) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1130531061630828592) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 8560181053094384680996) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108525670547) (lf 918841539252813888) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515703) (lf 1008901980485648430) (lf 1515703) (lf 1515703)) (node (lf 1827027) (lf 140754334384208) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 8707746005082144538672) (lf 3244301) (lf 3244301))) (node (node (lf 4362330137) (lf 819750793317302296) (lf 4362330137) (lf 4362330137)) (node (lf 17114341567) (lf 9371900864724097204300) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 8781325797102559870990) (lf 1876131) (lf 1876131)) (node (lf 3440973) (lf 8560226106682844512324) (lf 3440973) (lf 3440973))) (node (node (lf 59926672416805) (lf 7084333436405832597532) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925323) (lf 1130504671606538262) (lf 1925323) (lf 1925323)) (node (lf 893005) (lf 9076536757075279380502) (lf 893005) (lf 893005)) (lf 3506559))) (node (node (node (lf 112710479093899) (lf 963857187447791646) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025196665124454420) (lf 7084333445201925619756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1130533261190987832) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 9003074047650059616292) (lf 16577896633) (lf 16577896633))) (node (node (lf 100615985488019) (lf 954875276826345539) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 864790089333997620) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 1130538761970434152) (lf 761941) (lf 761941)) (node (lf 3227941) (lf 1044931877553242160) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 100060390408216) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 1130512367516958732) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 882783598196326414) (lf 7315693637) (lf 7315693637)) (node (lf 3391835) (lf 1153055658179723332) (lf 3391835) (lf 3391835))) (node (node (lf 8707655931444491223180) (lf 7896071240443822080028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 1130500274499485732) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 828744800714293270) (lf 7449927727) (lf 7449927727)) (lf 98960543219736))) (node (node (node (lf 1171595) (lf 918841537910636588) (lf 1171595) (lf 1171595)) (node (lf 31339772698647) (lf 7527136367765052981292) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1130533261996294212) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790492) (lf 7305793449980110340134) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 48932092846101) (lf 783712100156669976) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 7527136373262611120182) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 140754334695542) (lf 8523603999) (lf 8523603999)) (node (lf 3178801) (lf 882806687940509752) (lf 3178801) (lf 3178801))) (node (node (lf 10847144907794593103878) (lf 954875276826345496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943860034904130) (lf 1130504671069667342) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1153055654555844622) (lf 1892455) (lf 1892455)) (node (lf 3260777) (lf 1153055658313941062) (lf 3260777) (lf 3260777))) (node (node (lf 131404458762415) (lf 7527046288075924013086) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966988943) (lf 140754334023716) (lf 14966988943) (lf 14966988943)) (node (lf 7449944113) (lf 1153049058022850582) (lf 7449944113) (lf 7449944113)) (lf 117660831105048)))) (node (node (node (node (lf 1597587) (lf 85766739353628) (lf 1597587) (lf 1597587)) (node (lf 1450159) (lf 9371756724247253647390) (lf 1450159) (lf 1450159)) (node (lf 5839167571) (lf 140748629696550) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 7305739405685070168100) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 864791194952532022) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 7822239238048180518958) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 140750777180230) (lf 761931) (lf 761931)) (node (lf 17248821441) (lf 7231952435987167510576) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080563215) (lf 1144001175226662936) (lf 2080563215) (lf 2080563215)) (node (lf 4362592303) (lf 9371864829330008408128) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668560) (lf 8560181039900245147660) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 8707908139066776682552) (lf 3547567) (lf 3547567))) (node (node (lf 3154485291) (lf 9371657643955939688476) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 1130504671472320532) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 8707800032884510294036) (lf 1908841) (lf 1908841)) (node (lf 3375485) (lf 140753461166168) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13624254603) (lf 810734798842003486) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 1144001175227007006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 1130534360165761072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 936838888352776228) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558702747794) (lf 1008911880586788928) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581241) (lf 9371864819434403758126) (lf 1581241) (lf 1581241)) (node (lf 1728715) (lf 138004682096728) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 7674737344151785357360) (lf 3162391) (lf 3162391))) (node (node (lf 6509797401) (lf 954858784151683096) (lf 6509797401) (lf 6509797401)) (node (lf 12819226783) (lf 9371954912317672259668) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1153011674090078222) (lf 1892515) (lf 1892515)) (node (lf 3391829) (lf 1153035866970128452) (lf 3391829) (lf 3391829))) (node (node (lf 90673421184014633310388236) (lf 7895990175650529263644) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921869) (lf 137998776336406) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900154029) (lf 7674593214670058078230) (lf 130307900154029) (lf 130307900154029)) (lf 89620666875928))) (node (node (node (lf 112711552966797) (lf 1144003926154002462) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996881045) (lf 6715425585324827770924) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 140749837656120) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248985321) (lf 7231916401692590342182) (lf 17248985321) (lf 17248985321))) (node (node (lf 100066162565266) (lf 1008918479804039244) (lf 100066162565266) (lf 100066162565266)) (node (lf 2056381) (lf 8265006135112823734324) (lf 2056381) (lf 2056381)) (node (lf 761885) (lf 1130534364192292972) (lf 761885) (lf 761885)) (node (lf 3162407) (lf 140749300236336) (lf 3162407) (lf 3162407))) (node (node (lf 10773348927599370608674) (lf 1144014369366392856) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1597507) (lf 1044920335097200652) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 8560181040999756775438) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 9002947965552190685254) (lf 3318163) (lf 3318163))) (node (node (lf 1433647) (lf 1008892084880998428) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1130512369127571492) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718443) (lf 882787996242837526) (lf 17114718443) (lf 17114718443)) (lf 105564055535640))) (node (node (node (lf 96217938911371) (lf 1008913530458210348) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 918828887084433452) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 1130538759554515012) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711431637323710524) (lf 1153029267886997542) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 221203) (lf 85766739034136) (lf 221203) (lf 221203)) (node (lf 532541) (lf 963870381587365942) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 7674584201973245181964) (lf 15101321375) (lf 15101321375)) (node (lf 3506485) (lf 1153029269094957112) (lf 3506485) (lf 3506485))) (node (node (lf 127005875364007) (lf 963886874261880856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839618) (lf 1130512367651176462) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7047274535) (lf 7231871355800711905300) (lf 7047274535) (lf 7047274535)) (node (lf 3375473) (lf 1098992666073038928) (lf 3375473) (lf 3375473))) (node (node (lf 7010555477762724118670) (lf 9371720695450234617886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 882796796832153638) (lf 16040648847) (lf 16040648847)) (node (lf 7315529777) (lf 1153055655092715542) (lf 7315529777) (lf 7315529777)) (lf 123158389325848)))) (node (node (node (node (lf 2483200005) (lf 954848888547205148) (lf 2483200005) (lf 2483200005)) (node (lf 12953460909) (lf 7822239229252087496734) (lf 12953460909) (lf 12953460909)) (node (lf 16309215443) (lf 1130511270421233712) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 1153022670682914852) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161207443) (lf 954863182198366262) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423445291032) (lf 864786790799114286) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778267) (lf 1044949473161969744) (lf 778267) (lf 778267)) (node (lf 3293443) (lf 8707691961886615994416) (lf 3293443) (lf 3293443))) (node (node (lf 855771350710796430) (lf 864785690750451736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309023) (lf 9371909865326282195008) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 1062926485121859596) (lf 827459) (lf 827459)) (node (lf 3342661) (lf 1153052358839484472) (lf 3342661) (lf 3342661))) (node (node (lf 15772000427) (lf 7084324429206577840156) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 1130531059751780372) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 1062930883168370708) (lf 7449976939) (lf 7449976939)) (node (lf 3473789) (lf 1153051262549065832) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42334217805837) (lf 864780749256523806) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 9371864810638310735902) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 140749300785200) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 9002947946860493013028) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1144019866924638272) (lf 1237015) (lf 1237015)) (node (lf 499739) (lf 8265105211006091182126) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 17180590107) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 9002902917461288992816) (lf 3490077) (lf 3490077))) (node (node (lf 1297089473536049176) (lf 864790088797028376) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592313) (lf 738675560435449868) (lf 4362592313) (lf 4362592313)) (node (lf 1990819) (lf 1153018271159943182) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 1107993268392230980) (lf 3424599) (lf 3424599))) (node (node (lf 97318390292621) (lf 8264952078723155656732) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 1130537656955863062) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 6789194535126662774806) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 86865915133976))) (node (node (node (lf 25840603750407) (lf 810742501865848876) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759956) (lf 7822230229749414133804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 936856485035114564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999134904) (lf 9076590809066900946982) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1677910037) (lf 1144030862041055299) (lf 1677910037) (lf 1677910037)) (node (lf 2056383) (lf 1008905279020531764) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 140753326931995) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 8781713125362212110384) (lf 3309863) (lf 3309863))) (node (node (lf 15369412773) (lf 963875879145439256) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 1130537656284774412) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 9076734911060837531662) (lf 15638241445) (lf 15638241445)) (node (lf 3490145) (lf 1062958370959065158) (lf 3490145) (lf 3490145))) (node (node (lf 61026184060967) (lf 9371864809538799108124) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 1130531060825522212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 1153030366324899862) (lf 140203773452463) (lf 140203773452463)) (lf 4832387096))) (node (node (node (lf 1171597) (lf 95668450951214) (lf 1171597) (lf 1171597)) (node (lf 101717107859607) (lf 8265060173910305767468) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1130517868967493702) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884563509310) (lf 1153030367398641702) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269907) (lf 1008892084880637976) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 9371864823832450269238) (lf 4094009373) (lf 4094009373)) (node (lf 2089183) (lf 6789194529629104635916) (lf 2089183) (lf 2089183)) (node (lf 3522871) (lf 8707755016679445807160) (lf 3522871) (lf 3522871))) (node (node (lf 1450151) (lf 1144031961552699416) (lf 1450151) (lf 1450151)) (node (lf 1026937276964839618) (lf 137998239465486) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6912794663) (lf 7674638249566820237332) (lf 6912794663) (lf 6912794663)) (node (lf 3195253) (lf 8781695128555888640080) (lf 3195253) (lf 3195253))) (node (node (lf 8781505959783715618958) (lf 783713201413275678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 936839992360697894) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657385142991847472) (lf 1153012775078117412) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 711654507528044572))))) (node (node (node (node (node (lf 90119) (lf 878297595318222876) (lf 90119) (lf 90119)) (node (lf 4362477615) (lf 9371729702649489375262) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 1130531060959739942) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 792723700276658212) (lf 16577896691) (lf 16577896691))) (node (node (lf 1450125) (lf 819754099167117364) (lf 1450125) (lf 1450125)) (node (lf 9076653869361651925142) (lf 7527082325669036064814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 1130531063107223622) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106334) (lf 1062940778773020710) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103914386137229) (lf 819741997224149016) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 954868679756546112) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 7231952416195958210572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 8560226100085774745656) (lf 3391803) (lf 3391803))) (node (node (lf 1908901) (lf 6715326497336932417564) (lf 1908901) (lf 1908901)) (node (lf 12027736550504384708614) (lf 1071941932995690510) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 1153022669609173012) (lf 16577847527) (lf 16577847527)) (node (lf 3252619) (lf 1153055658985029712) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764852231) (lf 1144003926019784732) (lf 4764852231) (lf 4764852231)) (node (lf 7717953587) (lf 7822284265248361283614) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610181) (lf 96767425839152) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 1153029267752779812) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 107215269199936) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 9371810776238875213870) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1130537660848177232) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 7674728336952530599984) (lf 3547567) (lf 3547567))) (node (node (lf 2080612377) (lf 1008900880973791256) (lf 2080612377) (lf 2080612377)) (node (lf 12953575607) (lf 1144030862041055304) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 7231790287708884205582) (lf 1925349) (lf 1925349)) (node (lf 3375433) (lf 8707755023276515573828) (lf 3375433) (lf 3375433))) (node (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679563) (lf 1130493676490096662) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 1153055654958497812) (lf 1941613) (lf 1941613)) (lf 3408255))) (node (node (node (lf 11610988683) (lf 918823944785068062) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 9371909846634584522782) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 1130517868027969592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372058511608756486326) (lf 1098968476817227812) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447049751) (lf 123151745351747) (lf 47832447049751) (lf 47832447049751)) (node (lf 417819) (lf 7896026217641687826484) (lf 417819) (lf 417819)) (node (lf 794717) (lf 1071984265065775208) (lf 794717) (lf 794717)) (node (lf 3326241) (lf 8707800048277673082928) (lf 3326241) (lf 3326241))) (node (node (lf 1351843) (lf 1008905279020367896) (lf 1351843) (lf 1351843)) (node (lf 141300197695665) (lf 882790748511567884) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 8707691943194918322190) (lf 7047258181) (lf 7047258181)) (node (lf 3293529) (lf 9076861041537218084932) (lf 3293529) (lf 3293529))) (node (node (lf 130304812884133) (lf 864776895194464284) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 1130494776941264932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735147) (lf 9076590800270807924758) (lf 8523735147) (lf 8523735147)) (lf 95668450738200))) (node (node (node (lf 1215997190170861574) (lf 94568939323436) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 31339772796967) (lf 819749695013699628) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068487) (lf 1044942876092203076) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 828753596807315494) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846103) (lf 1144037459110920259) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056363) (lf 8265105214304626065460) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1130538762775740532) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 1153055656837546032) (lf 3359023) (lf 3359023))) (node (node (lf 56628540203047) (lf 117653516124184) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 140747018534926) (lf 16443547813) (lf 16443547813)) (node (lf 3342691) (lf 1153049061244076102) (lf 3342691) (lf 3342691))) (node (node (lf 91277957943850287122169894) (lf 6641602572536254922782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 1130537657895387172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 1044917583902081046) (lf 7449976913) (lf 7449976913)) (lf 116559171977240)))) (node (node (node (node (lf 1204363) (lf 819740898585133084) (lf 1204363) (lf 1204363)) (node (lf 106114751783085) (lf 7822230222052832739358) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712333) (lf 1130534359494672422) (lf 1712333) (lf 1712333)) (node (lf 9224480056519836713138) (lf 9076590807967389319204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114361021612172) (lf 963869282075697204) (lf 114361021612172) (lf 114361021612172)) (node (lf 1515577) (lf 7084369475098456277038) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 1130534361642156102) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067233) (lf 9076861025044543668262) (lf 17249067233) (lf 17249067233))) (node (node (lf 990895282651873420) (lf 954849988058529816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864795044384964764) (lf 7822338327135587500096) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709958095056) (lf 7305793435686459179020) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375425) (lf 1062950674377670712) (lf 3375425) (lf 3375425))) (node (node (lf 1908921) (lf 7822131141761518780444) (lf 1908921) (lf 1908921)) (node (lf 48933166964805) (lf 1130493676355878932) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 1153030366190682132) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 1108015258624950360) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 878296495940796446) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 918821190503039006) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 1062946276330831899) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 8707755005684329529380) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283283) (lf 954868679756505152) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 7822338317239982850094) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 127553751547992) (lf 1827019) (lf 1827019)) (node (lf 3293453) (lf 9002893910262034235440) (lf 3293453) (lf 3293453))) (node (node (lf 6509813785) (lf 864786790262095896) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 9371954907919625748556) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1153003977508569102) (lf 1925351) (lf 1925351)) (node (lf 3457357) (lf 8707800059272789360708) (lf 3457357) (lf 3457357))) (node (node (lf 59926672416781) (lf 783712101901647900) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663115) (lf 1130511268676403222) (lf 1663115) (lf 1663115)) (node (lf 892973) (lf 1153011674626949142) (lf 892973) (lf 892973)) (lf 3539327))) (node (node (node (lf 11611119757) (lf 1008895937332641822) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740197) (lf 7822203208151649861676) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001705) (lf 9076861023945032040484) (lf 17249001705) (lf 17249001705))) (node (node (lf 118208171532435) (lf 963882476215304259) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 7527136372163099492404) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 140754334580840) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 1062946276331159600) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 918834384642424856) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 936833944040112140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 8560172033800502018062) (lf 7315693605) (lf 7315693605)) (node (lf 3440987) (lf 936857580050448454) (lf 3440987) (lf 3440987))) (node (node (lf 8707709976289488486540) (lf 8265006121918684200988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 1130504672546062372) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 8707691947592964833302) (lf 8523735087) (lf 8523735087)) (lf 100066497314840))) (node (node (node (lf 11745353871) (lf 954870334929666092) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508519) (lf 7896071249239915102252) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 1071964473856475204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914994790460) (lf 7674728331454972461094) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 5973155865) (lf 810733698323546136) (lf 5973155865) (lf 5973155865)) (node (lf 4362575925) (lf 7896071254737473241142) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1152999579327774732) (lf 15101321431) (lf 15101321431)) (node (lf 3211569) (lf 8560172056890246201400) (lf 3211569) (lf 3211569))) (node (node (lf 10847144912192639614982) (lf 963882476215304216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 882790748645785614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 6493929535256949604372) (lf 7449944167) (lf 7449944167)) (node (lf 3309929) (lf 1044949469739286608) (lf 3309929) (lf 3309929))) (node (node (lf 131403384971407) (lf 7822194193255813709854) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730767) (lf 792724797103849499) (lf 16040730767) (lf 16040730767)) (node (lf 7449747505) (lf 9076861016248450646038) (lf 7449747505) (lf 7449747505)) (lf 123151745048600)))) (node (node (node (node (lf 106663500726410) (lf 918823944650850332) (lf 106663500726410) (lf 106663500726410)) (node (lf 12953460911) (lf 7084369466302363254814) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 140754334040102) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 7674674287159932289060) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 864791188510081078) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 7896026214343152943150) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 140754334302278) (lf 761883) (lf 761883)) (node (lf 141304291655872) (lf 7305739412282139934768) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 6375596047) (lf 783720896249823256) (lf 6375596047) (lf 6375596047)) (node (lf 4362592287) (lf 7896161332227578953792) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652176) (lf 8707754992490189996044) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178821) (lf 9003074058645175894072) (lf 3178821) (lf 3178821))) (node (node (lf 7181017131) (lf 6420241642551826022428) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745223) (lf 1130511268542185492) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 9076734914359372414996) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391869) (lf 140753863868504) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11476787339) (lf 819744752982736926) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 7822338308443889827870) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 1098975073886666779) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 8560226089090658467876) (lf 17114783959) (lf 17114783959))) (node (node (lf 116560313360530) (lf 1008911876090257472) (lf 116560313360530) (lf 116560313360530)) (node (lf 516157) (lf 7896161322331974303790) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 138005084799064) (lf 2056403) (lf 2056403)) (node (lf 3277079) (lf 891809489148756016) (lf 3277079) (lf 3277079))) (node (node (lf 6510092317) (lf 963865983540641816) (lf 6510092317) (lf 6510092317)) (node (lf 17114325167) (lf 9371954913417183887446) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 7674593210272011567118) (lf 1990891) (lf 1990891)) (node (lf 3424597) (lf 1044942872669519940) (lf 3424597) (lf 3424597))) (node (node (lf 90673421238059478307651596) (lf 8264925057125391384604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710789) (lf 1130531059885998102) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 747680007421476886) (lf 130307497500845) (lf 130307497500845)) (lf 85766403489816))) (node (node (node (lf 918828892453707914) (lf 1144001175226966046) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322458773) (lf 7084360466799689891884) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 140754334187576) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985273) (lf 7305703377987562766374) (lf 17248985273) (lf 17248985273))) (node (node (lf 117658348609682) (lf 1144026463994478659) (lf 117658348609682) (lf 117658348609682)) (node (lf 1564851) (lf 9371810779537410097204) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 8707908134668730171440) (lf 3211559) (lf 3211559))) (node (node (lf 10773348923200854310916) (lf 105557948629016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 1130531059214909452) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1153030365788028942) (lf 15906709733) (lf 15906709733)) (node (lf 3375457) (lf 9076734941847163109446) (lf 3375457) (lf 3375457))) (node (node (lf 26941189349415) (lf 1144000075715379228) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 936838892849070116) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 8560172038198548529174) (lf 140203773485231) (lf 140203773485231)) (lf 105557613084696))) (node (node (node (lf 10671480971) (lf 1144008871808360492) (lf 10671480971) (lf 10671480971)) (node (lf 93694038668630720082395158) (lf 963864884029227052) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 140750642962500) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 7674737338654227218470) (lf 2089087) (lf 2089087))) (node (node (lf 221195) (lf 918820090991050776) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 1008906378532159542) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 738667310608580620) (lf 1827031) (lf 1827031)) (node (lf 3359031) (lf 7674737348549831868472) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981531652258) (lf 1008922871206674456) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 116561924366530) (lf 936833944174329870) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449927719) (lf 7674593213570546450452) (lf 7449927719) (lf 7449927719)) (node (lf 3408241) (lf 1107999865461997648) (lf 3408241) (lf 3408241))) (node (node (lf 8781505959783715651750) (lf 6641611579735509680158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 1130511269750145062) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7047094321) (lf 6494001601647080685604) (lf 7047094321) (lf 7047094321)) (lf 139648916504600)))) (node (node (node (node (lf 4630683653) (lf 963856087936163868) (lf 4630683653) (lf 4630683653)) (node (lf 1581233) (lf 8264961087021922041886) (lf 1581233) (lf 1581233)) (node (lf 14430134419) (lf 891809493645049904) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 7305793448880598712356) (lf 16443547861) (lf 16443547861))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405158271937331224) (lf 7527136368864564609070) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 680011) (lf 1130531063778312272) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 9002839867066505691184) (lf 3350935) (lf 3350935))) (node (node (lf 999886538786652302) (lf 94562832187416) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341879) (lf 9371954901322555981888) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 140746884317196) (lf 827427) (lf 827427)) (node (lf 3162439) (lf 1153055657374416952) (lf 3162439) (lf 3162439))) (node (node (lf 11745452171) (lf 774704902646890524) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 1130533258775068692) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 8781713109969049321492) (lf 16040960235) (lf 16040960235)) (node (lf 3506557) (lf 9076870070726705397868) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9887652997285959254020) (lf 864777994370547742) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64324987412517) (lf 7896161313535881281566) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 140754334122032) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 9076734923155465437220) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650343447) (lf 112161125400648) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 9371909855430677545006) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 17181139032) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 9076689893756261417008) (lf 3359007) (lf 3359007))) (node (node (lf 1297089473536032792) (lf 98960878764056) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362575929) (lf 747682759690207244) (lf 4362575929) (lf 4362575929)) (node (lf 8929278100447367282850) (lf 7231952417295469838350) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490135) (lf 140750642413636) (lf 3490135) (lf 3490135))) (node (node (lf 130303739125925) (lf 7084369465202851627036) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 1130538756467507222) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833036972) (lf 7305703369191469744150) (lf 130307833036972) (lf 130307833036972)) (lf 107212987154456))) (node (node (node (lf 9961448981879698046982) (lf 819749701120606252) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 7896017206044386557996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 1130517868833275972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135256306679992) (lf 1153018272770555942) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 31337759301653) (lf 1008923970718318659) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 1144013269854912564) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 140754334613612) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 9003074054247129382960) (lf 3326247) (lf 3326247))) (node (node (lf 125906229502117) (lf 1008911876090232856) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 140747891376140) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1044913185855569934) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 1098987168514900038) (lf 3514795) (lf 3514795))) (node (node (lf 61026184060943) (lf 8265096193911231774748) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 1062939682415673380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 936831191771381782) (lf 16040911023) (lf 16040911023)) (lf 13086818328))) (node (node (node (lf 11879440525) (lf 107214061240366) (lf 11879440525) (lf 11879440525)) (node (lf 135802102669463) (lf 8265096202707324796972) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 108857557303323) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884026638398) (lf 936839987864404006) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1269899) (lf 1144000075715018776) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 8265096208204882935862) (lf 499757) (lf 499757)) (node (lf 1826975) (lf 7231916387398939181068) (lf 1826975) (lf 1826975)) (node (lf 3178809) (lf 9002902921859335503928) (lf 3178809) (lf 3178809))) (node (node (lf 1515687) (lf 1144037459110920216) (lf 1515687) (lf 1515687)) (node (lf 1630279) (lf 1044920335231418382) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 792714904183635988) (lf 16040927463) (lf 16040927463)) (node (lf 3277173) (lf 9076843033735778336848) (lf 3277173) (lf 3277173))) (node (node (lf 8781505959233624260750) (lf 7527055295275178770462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 1130517866820010022) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657384043480219696) (lf 6789194542823244169252) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 878288799225069596))))) (node (node (node (node (node (lf 548871) (lf 810737553593761820) (lf 548871) (lf 548871)) (node (lf 4362477613) (lf 7084360459103108497438) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 1062940781927301158) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 8560081973902582349860) (lf 16577880275) (lf 16577880275))) (node (node (lf 1712269) (lf 864790095440904244) (lf 1712269) (lf 1712269)) (node (lf 9076626847213796245654) (lf 7896017207143898185774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 1062958374113345606) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099733975230) (lf 1098969576328855590) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846763051944411276) (lf 864777994168942616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 963875879145504832) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 7305739392490930634764) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 8707800052675719594040) (lf 3506491) (lf 3506491))) (node (node (lf 1515697) (lf 7084261378811794538524) (lf 1515697) (lf 1515697)) (node (lf 15503909063) (lf 1130534357884059662) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 7674728321559367811092) (lf 16040911047) (lf 16040911047)) (node (lf 3277175) (lf 1062977062656868440) (lf 3277175) (lf 3277175)))) (node (node (node (lf 2617434119) (lf 1144000075715338268) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 7896071241543333707806) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 138000521166896) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 7674737337554715590692) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 918839888039215168) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 954858784151896110) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 1130538760359821392) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 882802289893998640) (lf 3178765) (lf 3178765))) (node (node (lf 4362330141) (lf 1144008871808172056) (lf 4362330141) (lf 4362330141)) (node (lf 12953575599) (lf 1144037459110920264) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 6124994650483552600078) (lf 1990885) (lf 1990885)) (node (lf 3375437) (lf 1153030369411907652) (lf 3375437) (lf 3375437))) (node (node (lf 59926403964965) (lf 9371720694350722990108) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 1130494776001740822) (lf 15772262603) (lf 15772262603)) (node (lf 893035) (lf 7674584207470803320854) (lf 893035) (lf 893035)) (lf 3441023))) (node (node (node (lf 13758472331) (lf 918821190502998046) (lf 13758472331) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 9371954882630858309662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 138001058037816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001717) (lf 1107975676206186532) (lf 17249001717) (lf 17249001717))) (node (node (lf 84023517546404981246148614) (lf 123158389325896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 352283) (lf 8264961099116549947444) (lf 352283) (lf 352283)) (node (lf 6510321693) (lf 1130534363923857512) (lf 6510321693) (lf 6510321693)) (node (lf 3178789) (lf 8781587024572645507120) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 1144013269854748696) (lf 1368227) (lf 1368227)) (node (lf 869299194305118384) (lf 1130511268005314572) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 1153022669206519822) (lf 7047258149) (lf 7047258149)) (node (lf 3342681) (lf 1153051260133146692) (lf 3342681) (lf 3342681))) (node (node (lf 6936768500368374268044) (lf 7527136358968959959068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 792723697592205339) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960495) (lf 1153018271696814102) (lf 7449960495) (lf 7449960495)) (lf 107214061027352))) (node (node (node (lf 10671480971) (lf 107213927022636) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796951) (lf 8264961094718503436332) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976533143) (lf 1130531062973005892) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 8707691956389057855526) (lf 2056427) (lf 2056427))) (node (node (lf 3825410069) (lf 711654505045000216) (lf 3825410069) (lf 3825410069)) (node (lf 2056347) (lf 9371954894725486215220) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 140753864188020) (lf 8523604055) (lf 8523604055)) (node (lf 3408175) (lf 7305793459875714990136) (lf 3408175) (lf 3408175))) (node (node (lf 10846928735012479320070) (lf 123151745351704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 1130494775464869902) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 9076861011850404134926) (lf 15369543845) (lf 15369543845)) (node (lf 3178857) (lf 9076861042636729712710) (lf 3178857) (lf 3178857))) (node (node (lf 91277957943850287122169870) (lf 7084324430306089467934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730823) (lf 1130538757407031332) (lf 16040730823) (lf 16040730823)) (node (lf 7449976881) (lf 1062931982679998486) (lf 7449976881) (lf 7449976881)) (lf 116553870237720)))) (node (node (node (node (lf 1335435) (lf 864780749122306076) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 7896017198347805163550) (lf 11879702701) (lf 11879702701)) (node (lf 1843409) (lf 1130537658029604902) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 1153018272636338212) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1008905283517022260) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 819750794525327406) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438467608) (lf 1130537660177088582) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249067201) (lf 1153051258119880742) (lf 17249067201) (lf 17249067201))) (node (node (lf 8117414155484147122316) (lf 963857187447488536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 7896125303430559924288) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 8560172032700990390284) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 1071957873766629432) (lf 3408193) (lf 3408193))) (node (node (lf 1044936280432230564) (lf 7895918118056491204636) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259987013) (lf 1130494775867523092) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 936830092259754004) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 140753326932056) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006739467) (lf 783715955963707422) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 954849988058873886) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 1062946279485440048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 9076689887159191650340) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136348821) (lf 963875879145463872) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 7896125293534955274286) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 138004279394392) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 9076680886557006659632) (lf 3162383) (lf 3162383))) (node (node (lf 6510092319) (lf 95662343831576) (lf 6510092319) (lf 6510092319)) (node (lf 12819292319) (lf 8265105231896812109908) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 7674584203072756809742) (lf 1990887) (lf 1990887)) (node (lf 3490125) (lf 9002947964452679057476) (lf 3490125) (lf 3490125))) (node (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 1130512368188047382) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 6494001593950499291158) (lf 7315497005) (lf 7315497005)) (lf 10939293720))) (node (node (node (lf 13758603405) (lf 1008893184392585246) (lf 13758603405) (lf 13758603405)) (node (lf 99517816152213) (lf 7895990184446622285868) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1130537659237564472) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249001657) (lf 1153051257985663012) (lf 17249001657) (lf 17249001657))) (node (node (lf 118209782145171) (lf 1008918477656555596) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 7822284277342989189172) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 1071986461069115419) (lf 761933) (lf 761933)) (node (lf 3309861) (lf 1098975073886994480) (lf 3309861) (lf 3309861))) (node (node (lf 29140078338053) (lf 963870381587218456) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231119024) (lf 85221547114508) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 1153029266276384782) (lf 7852564549) (lf 7852564549)) (node (lf 3473755) (lf 8560226107782356140102) (lf 3473755) (lf 3473755))) (node (node (lf 8707709974640019669132) (lf 9371810766343270563868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 882795697320525860) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 1153022669743390742) (lf 69826438324271) (lf 69826438324271)) (lf 100060054863896))) (node (node (node (lf 1302671) (lf 1008900885470511148) (lf 1302671) (lf 1302671)) (node (lf 65424767508503) (lf 8265006130714777223212) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917328870719638) (lf 1130534361507938372) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914994659388) (lf 882796792335859750) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 237595) (lf 819740897712504856) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 8265006136212335362102) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 6789077436038792790028) (lf 1843423) (lf 1843423)) (node (lf 3244337) (lf 8707746009480191049784) (lf 3244337) (lf 3244337))) (node (node (lf 12282355879) (lf 1008918473160097816) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115941660810297348) (lf 1130511268139532302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 7674584206371291693076) (lf 7986815079) (lf 7986815079)) (node (lf 3342697) (lf 1062963868517204048) (lf 3342697) (lf 3342697))) (node (node (lf 131404458746023) (lf 7895981169550786134046) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681671) (lf 1130500274633703462) (lf 16040681671) (lf 16040681671)) (node (lf 7315726417) (lf 1153051257046138902) (lf 7315726417) (lf 7315726417)) (lf 123156241842200)))) (node (node (node (node (lf 2483134469) (lf 918820090991370268) (lf 2483134469) (lf 2483134469)) (node (lf 12953460909) (lf 819741998432305182) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 1130504673351368752) (lf 16309199059) (lf 16309199059)) (node (lf 13724904574675183108148) (lf 828752497295687716) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161191059) (lf 100066497462326) (lf 14161191059) (lf 14161191059)) (node (lf 11511056563710617616408) (lf 8264961095818015064110) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778323) (lf 114359611883600) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 7674674293757002055728) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 810742494416699416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523358271) (lf 8265096213702441074752) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 1153030365653811212) (lf 843877) (lf 843877)) (node (lf 3195205) (lf 9076861034940148318264) (lf 3195205) (lf 3195205))) (node (node (lf 11745468587) (lf 6641602571436743295004) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 1130512368053829652) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908967) (lf 1153035863748902932) (lf 1908967) (lf 1908967)) (node (lf 3416479) (lf 8781713156148537688168) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7453250302387237781643) (lf 819741998096760862) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 7896125284738862252062) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 1130537658700693552) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 8707800041680603316260) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087519248530) (lf 1008913531800387648) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 499763) (lf 8265096203806836424750) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 135247849783323) (lf 1728667) (lf 1728667)) (node (lf 3326231) (lf 8560181059691454447664) (lf 3326231) (lf 3326231))) (node (node (lf 6510092313) (lf 1008901980485435416) (lf 6510092313) (lf 6510092313)) (node (lf 17114325151) (lf 16845045787) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 747675609374965774) (lf 1925315) (lf 1925315)) (node (lf 3359063) (lf 1062957271447437380) (lf 3359063) (lf 3359063))) (node (node (lf 90673421238057828838834188) (lf 9371729701549977747484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 1130533258909286422) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233612) (lf 8781397859094644441110) (lf 130307833233612) (lf 130307833233612)) (lf 107212852920344))) (node (node (node (lf 1171471) (lf 783720904101576748) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 810742495758942252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 891820488761327684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248886969) (lf 792724799788285990) (lf 17248886969) (lf 17248886969))) (node (node (lf 117659959222418) (lf 963886874261880899) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564843) (lf 954862082686779444) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 1108015261108060268) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 8781695110963702595632) (lf 3227943) (lf 3227943))) (node (node (lf 10773348927598900822020) (lf 918839882200645656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 1062934733606715404) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 936826793724870670) (lf 16443580645) (lf 16443580645)) (node (lf 3408225) (lf 1153035867104346182) (lf 3408225) (lf 3408225))) (node (node (lf 26941189349391) (lf 7822338307344378200092) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 1130517866685792292) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 8707745990788493377558) (lf 16040943791) (lf 16040943791)) (lf 107215269134360))) (node (node (node (lf 11745222795) (lf 864786796906020910) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1008900880974020652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 140754334285892) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 891803991590617126) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1286299) (lf 954848888546885656) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 1144014369366540342) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 1153011673955860492) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 891813887195267128) (lf 3424567) (lf 3424567))) (node (node (lf 1368229) (lf 1144030862041055256) (lf 1368229) (lf 1368229)) (node (lf 125358017388738) (lf 1130517865209397262) (lf 125358017388738) (lf 125358017388738)) (node (lf 7986798663) (lf 747678907909849108) (lf 7986798663) (lf 7986798663)) (node (lf 3457393) (lf 140751447720016) (lf 3457393) (lf 3457393))) (node (node (lf 8781442908838841073806) (lf 6715398556030482104350) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 891803996086911014) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1657385143260479536) (lf 7674593222366639472676) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 139646432993304)))) (node (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 9371765731446508404766) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 1130512369932877872) (lf 16309182611) (lf 16309182611)) (node (lf 16443547829) (lf 7674728330355460833316) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 1008906378532118582) (lf 1220629) (lf 1220629)) (node (lf 1405158271937314840) (lf 7822284274044454305838) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12765570287955020955674) (lf 1062963871671484496) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3449251) (lf 9076626843361478115376) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459926) (lf 918828887084204056) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 1008918473160097864) (lf 4228243487) (lf 4228243487)) (node (lf 942183) (lf 9076861010750892507148) (lf 942183) (lf 942183)) (node (lf 3260743) (lf 7674737355146901635140) (lf 3260743) (lf 3260743))) (node (node (lf 15772016811) (lf 7527046286976412385308) (lf 15772016811) (lf 15772016811)) (node (lf 12101460473106039095364) (lf 1130537656821645332) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726091) (lf 9003074038853966594068) (lf 15906726091) (lf 15906726091)) (node (lf 3539325) (lf 1153052362329145452) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9887797112474035109892) (lf 89620801454110) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638464533) (lf 8265096195010743402526) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 1130511270958104632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421687) (lf 1153035864822644772) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836387863) (lf 112163272884296) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 9371954891426951331886) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 17181925464) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 1153030368069730352) (lf 3408159) (lf 3408159))) (node (node (lf 1335331) (lf 918833285130780696) (lf 1335331) (lf 1335331)) (node (lf 4362543153) (lf 1130494775330652172) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 7305739393590442262542) (lf 1876069) (lf 1876069)) (node (lf 3539287) (lf 8707908145663846449220) (lf 3539287) (lf 3539287))) (node (node (lf 103915728511117) (lf 819740898920677404) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 140747891458070) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 792716003695263766) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 94568939094040))) (node (node (node (lf 1215988393071165446) (lf 864785697394393132) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9002857884217955877012) (lf 8264952087519248678956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 107758045659163) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999036600) (lf 7231952430489609371686) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 48929945346069) (lf 1008923977362178134) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 8265060178308352278580) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 1130537662861443182) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 9076861030542101807152) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682631049378) (lf 1144019866924613656) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 140754333827084) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1062927584633487374) (lf 15906676933) (lf 15906676933)) (node (lf 3162467) (lf 1107994367903858758) (lf 3162467) (lf 3162467))) (node (node (lf 25841409253391) (lf 8265105201110486532124) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 1130533259848810532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 8560226081394077073430) (lf 17114718383) (lf 17114718383)) (lf 112161125400600))) (node (node (node (lf 1450127) (lf 918841538044854318) (lf 1450127) (lf 1450127)) (node (lf 135801968320663) (lf 8265105209906579554348) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 108862053744710) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884494345342271550) (lf 8560226090190170095654) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1286173) (lf 774706000279355416) (lf 1286173) (lf 1286173)) (node (lf 499741) (lf 8265105215404137693238) (lf 499741) (lf 499741)) (node (lf 17114587295) (lf 7305703363693911605260) (lf 17114587295) (lf 17114587295)) (node (lf 3211577) (lf 9076689898154307928120) (lf 3211577) (lf 3211577))) (node (node (lf 1908903) (lf 6346391615862070296604) (lf 1908903) (lf 1908903)) (node (lf 12027736550504451858498) (lf 1130531059349127182) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 8707655917696434176020) (lf 16577798375) (lf 16577798375)) (node (lf 3342709) (lf 8781713142954398154832) (lf 3342709) (lf 3342709))) (node (node (lf 1450033) (lf 7822203200455068467230) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 91269867700262) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986913395) (lf 7231916400593078714404) (lf 7986913395) (lf 7986913395)) (lf 774708756574732316))))))
set_option maxRecDepth 524288 in
private def p28911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x437671a818d1c4e38cc71a8e1502fe37dc015857b219a38f4226826d20d21b74385878b21b943368668e34a1ff0e9425e43fd8316380a1fcc3f9095a0ff287ec78f0d5d43ee08980648e071e8c38182c8a1a7050c86950f981820e0a87bc44f06ae15ec86390f584d64352868c02b21a24352224c63d050d111622284a3089143ae01590eaa1a3434436e50dd8c5617fc86e50f38606071a878c0e91add42fe225844d217e035a877c35d06f143b60768e32a18f431c1c150e389ba0422870c2cf03e51ace3c786b28a3b147428b90af84d605b228dc35d21c5146628d85190a2e1154857826f0e42438431550eba19e431c83450e9874a0fea834c14320d14366136826b21b238f2873c5310a660052872c35704e642bc86a90c7a18e1c82871c3d706ed18b6316853ca1c31d4c3c447818f1e1e0286fc003018d437671d86531c7d41a62bc9068a1b7195c71f50d988d6369a86bc19f05d143560a1857b02d9434e0ec816aa1a31c2c3918682a19f0d5c2bb844d070543363268e3ea1970cdc864c4ff023d06fe2ff862a837706fc0dd82e8a18f1d4c36d50c58a6a1782861c5410b2943062ca904b0ecd42fe13e8e3ca17b076c0b550bb86aa153c212836ea17305fc0bd8e35216f17ac701447586be0de2239c473095611d285ac41508e1181630285630a7942ce213836e9f830d747e050b184e642b2857c57708aa0e0a144c58b07110a1e14382d5051140fe0a0903ea15b050c85250ab80de0362854c14303b205ac02e90a78dae1e1435850a58ae6009c0b650a38286024406e826b02da031c36c87710d694286207904084c318d431b80d884bb0984166825ca13f13543c1c4ed0a191d8627785108c53148431487610f221e0a7f8c3351fe142761d283f68b83024c05845bd89aa1432292c5c10a4a16f284dc1b521331e6c371c7790dc5425e2b88594a12b191c71f50938ace057a848c4370979048616882cb09e6048203ac075002905d6197833302e9423e4838903051e2412846c32d0501422e04980d4a113148c29285e0a10f1a4c28950818abe0f5c2e04fb99f72079a370d0810dc142162af8fe482ab050400b81af02a9420e04980b49d8f13d425e4ec59d8a3b1c2f18ec2a0ab0b2482a8792a1031e5c3d2507f8b1a05d283ec4d720810f2619383c8a0f3128483c507b89de143483cc4a507e91456159834e8a2714542508512a0ef1eb4384c2c90e261c2283ac27720e71e9c37bc78d0ded3fce1998ff28d2f1a5c3b3410d81ee0432838c2b3068d41be279850ca0db105c306477b8f221dea835c14903320052834c26d02d9419e1938346a0cb1c741c046838af60e061ab838083d707ac34185e0a0c70d5c0158382a0c31b343bec7710ef9417e0a385890a791a5e34b871d07011bbe3c286eea0bb3ef43b3505b989e08fc5cf5059885a415e3cc87358f1a1cd2303c53d0cca181c25e50558f461c0a829c31306814146179866ca09f1314335436d86aa0db2826c35706fd412e3c7871ca09305040aa5047938a262409588f2a08b0d542a2839906d9410e1d283dca08313bc286503f847e151c00d8156a07b15141cd8594a077050c013826b02d640e614d90378da61e3c37e5035812602ca819c4ff066e1a22817c2fd0b6219c208fc0f9023d124e278902e8793065c10681f887870f0c24983c8a063130424185049f63133c2d58fb0a05f198c348902d86561a221a8c3ab0cce13ec2e9868905ae168a1a7c35105960d3a815c6630c5a1a1c255860ca0533eb43aa5027841a3f82812c3350d151c062a381548d331bf438086970d321e043b590238c5614642ca5021845e0ba280fc4db07c14076310865ca037089c14150198d921bfa80bc78f0ecd405634c87430919404e04980d68d17198c34550118ee21c02807c35d201b051400a500b882a12f2804c55f07aa0dea803c4db09792e165c38b8509791c663a987188d931e443645005812a0ba2368c09304aa02d234ec69d0da100de07e8036a0071dc43a1500189ae0e9420583dc9fff0fa41f381f89ffb198c0ba85890b1a1a2a7fdc14702e93fe604c80d29fef024c06946bb89b21aea7fac0ab00293fce27e80f900f204827f6c0f71fd93fc633184fb0bbe1a227f7c1470b1e05d2355c7850d553fae07b8fea8e2f1e4438b47378f461cda39ec7970dc11cee3ae873c8d3f1a7c39d46f98e7a1d7437c4fed89be3fae182810c9fd31c643a986ce9f47137c7d14007800e00042a2836d0b2a3f9e38b87910ed13f962ce85b88eef1ddc2fc47a18de21e343cc47778f421e8c3b946a18d421dda7e7c2fb1f9d3f8e7d687929fc30c0c1a34fdf856e09da7eec14902960ba27edc19703993f0e1888fc28d731e5c35c4fd99f8e0d027ebc159060e071a7eac36106c612f27e9c41308b53f462d681b49f9f134c7e6c5ad0ce13f2e1138fc9832e0c1c1744fc78f2a1c3a7e2c10d02120c2405a4fc3844209da7e0c56306f13efe3638fbd8f1e1b4a7ddc7ad0e230d04352c6a50e211d7e34b875f0a413ee633e87a90dd31de437446e58f461b927dbc09300293ed607c81209f6710542214fb18bf219c43ba87958f2e1e5235ec7a30d793ebe3d586c18eba1b027d6c7a30f413eae1a382cd05053ea61568fa786020d1a7d2c30703913e8e07b80530d770c2c08646a38d461aea085c0f70215) (ReplayFast.packedGroup 6 0x24c3a18015091a108c81a80430119012e001858f219a0d7c1c4846702fa0ff42c98bd517ae07bc32e400987fa37dc2b9800317aa2f5c025844b08c611ac2338e331c7a072c70a80091a5e0fc425e80c71c3e0e6c89482b11ade024c05b40098046000c1fe85730012098c0638e1f073640f48948767030e35bc3c78e031fee1abc0ec811100c9031e0c380c6801305d41fe857302862f545eb803f001205b20e5c00308d638f4719846708960ff46fb8593051a43640e5802303a234ba144c39b2251074603f818e83970ff40ba857317aa2f5c892906900130e6c36e8e1f0e1607bc3c580088097012c70a835f0712161c71c83fd030e42da025c35f0712161c71c82891c7a37dc0258d2f07fa17ac0e5404b87fa008c0f190690dae1e1435885eb0096380a0e5c07f1c0505d65ea83fd17ae150c2a28e3b03de387a05bc5c109ba02d2025c085224100fe2b9814320ba05b2001cda7007e385407080031b4e0ff402580290042389c697817b016d032603580148097012c719409183960b3c0e8404b8192012c6978bd717aa0dec01f80910006163c1af838909ea0ff41cd8e1f03de369c2c981750226241431e865c886b12941fd404b80060ff40bd8e0300960dea0f7c35f0ac611d41bb8439086a43fa064c03f01220ff41cd8e1f06f6000c2c7835f071213d470a8da704de38f40bd8461018f380c1af8bd507fa2f5c2f885eb1c6e38e42af83ef08ea401c1bb403f82fa000e6d38df7007e000a05bc04b1c05023e24f82c90e0e1d4201fc02706f60ff40c38e03007e34bc025c3f3224500fe1fe80270ae6050c0ec90fb02d500260df8e3a8007369c6fb802706f60d7c1fe85731c2a024413590ad0daa1b7436986d90f221c2c3c787710d521d1c37e86b51c6603941cd829d0536387c11a81ef214603240638d6f011e000c004812f024e122c211837508ea02dc1d8852b007e00540258cf283df0d7c0f740919c66369c1bd835f07fa385407280911bee050c2b9826b214a1b7438587470ede40f42ca8e1f0a7e11d4211848d03df112c22882891c7902461fe8e151c66369c07281ef0ade11441378699222a0a6c38582350d6e02440638d6f011e02d4211848d0e861d143b887530ed61e2481141ef9c2a0dec2c78e331b4e03941af8e3d0712119431e8fef00e207bc85c8e3883df34bc6d38bd503de048c08989088853007485943d780e202321bdc4291c6643c438e8da707fa2f540498e3f0a7e150c2a085451c7638dc70f843d06ba02cc1bd900907ae3f1271fc71d1b4e024c1fe8e271c660e5480b8e3ea12b1284848c4a507ed405e2b89095202e425a38ec3fd1c4e38cc1ca8e3f0852039438e90e5223a385228dc55f0a351c760a1857106ae425c3b3878f0da61c7487c816c9f970cb47e547078eba1c1a71fcdf702fa10a48768e148e8308d405a45198e161b72214c51907fa389c71983950ae20d5c84884291b4e113c1c187210ea61b6c1fe90b11c7d10a684883fd1c4e38cc1ca84290ae20d5c04990bf07061c743c78741091a108c15880b4a12314641fe8e271c660e542b883571c2a42446d3844f218e42ba848ce271c660ff41ca8519085215c45ea8093219e380c84a878f0ece40f486d90c31c3e38ec71b835d212210f48048fc5206942560a183570da61c7484a816ca19f0ff428c81610b2607fc0c7509587061a5e131844b01ad14666fb817d1c4e38cc2148e150d2e369c1fe857106ae0e5422783830e421d4c3b690970a32446c71e46979c66389c04990950e421d4c3b6869707fa0e542b8903d212e436c86185eb1c3e14fc71d8e371c720d7421e859d016a186c82f509587fa0e542b883570706433c2258e3d04fe035a83fc093206a005402784df07520f8234bc17b1c0510a67138e330d2e35bc2148e3fa22638f2214c3fd072a1134867871d0f1e1d0424684291c7d41961d283e08d2f389c71983fd072a385434b8df721d638f4832878f0ece436c84a506587fa15c4832469787fa0e546b7857106ae051c8938e3d0b1a1a5c6d3844f07061c8438e871f0ea61e3c3b8876d0e821ad42468091084e098c70f907f06ba05ec8878e028d2f35bc8938e3d0b1a051c1fe83950ae20d5c88b817b1c0644a470f835d0d2e443a894c01d207a3f9c859512787fa0e5422690cf0e3a1e3c3a0848d084610a42138e3b1f82387a892d06920bb41742ca4175828e05d408d51238bd638e2890c061005e33ca88fc7570e671e5c39950b386aa1514859511d8a8638f43258e3aa21b0d5c88650918386420221dc43b2121446e1fe85950a86425684a8e3aa22b15bc88a436f86aa0dba88cc14302d942be0a18573215d445e0a3827f20fd44563b7878b2045443e1fe903d221e387a71fce3b0caa38fa889c64f1c7d444603b8014a21f0ff42f585951c72150c2eb86051c7544362278382a17b050c85e51018ae6434a019c0330979436e2a19096a04b16742db4e358bbe40921fece3521b60ff2048c09101be031a86ec6dd0a421c2c3b250cd86be11ac1c443fda20237dc8668e3d0af2385486e8e350b020d7c1c490d90896050c71f86531c7617fc31587870ee21b640b68169004634bc1f98e3903b60ff2885c0272145442626d8442a20f40dc14e51058f0e1dc436c9068a2070de41bb843b21fd44060bf8e34a1f71b5c3c286b121f5)) (q (ReplayFast.packedGroup 6 0x3b419f8395123a255432e82030aca24bc0af813b864e3ea2031cf8d0d5a02047c0806300f600fc0a680911dbe347c0d486cf1ece0e44281835d052e219453b8ded027603a46d08d2f213e41fc13d46cf807e0fcc76f906d1f011ab6031803f1dbe335c7c086ad1ece40b42068da88d5b359c66b8f81010e347c017803f1dbe06a400b80631f1a00943788f991b520ec402086a70d5a3ef436790490a2e434c82e46f18a8e1bc41ca8cd98d921da484b4cd79ace018c66c8cd71f31336601f85f51dbd335e7c6803f1dbe336466b85591b5243bc26d83a50e321c847b383910ede417238cc4151d8d0a5e05d8f8d1ece11cc227839114e904ee7c0891d073a0e447cc8f670ab236a423a84db20c9018e09d8ded1f1a018c7c080e3052d018e09d8ded1e8a007c2a9814d1f1a00fc76f80871a3e02440d480e320921b1c36590fd0d561bbc031891c852f3d147c68397027637b401f829700f6359c08985031bed0a5e2008f45029a3b7c68f809107be06a41dc891e82773d147c6803f1dbe1c6468f80871f020e5c28190091e2e0cfc07690930d861bfc7ce813b01fe044484882971b41424600f8553212208fc38d869d02ad0a5e2e08ff7046a098c14b5093803e154c38b86c921220dbc0ab8da1084608d484150099f0200fc76f85f5031a3e627cec33f01da04f238cc03f1dbe007c2a98f8d0352412436386cb0d9e43f435586ef0e32018c848836f06da368421183b9206a3e0407f8081007a00bc6b340639f1a00fc76f838d072e40247b38f811ace00bc1f3803d1f3a0774104812700c54246213836ea0db17b47ce502d9f3217d42f5902d1f0141760bf8e8ca08b154c8248fe906dd40ce2fa8f80a02b0c0c1a382d703991c7e7e8844f202a1c7a816c3e71f3900fe01f8f8c8e8313d4236403f80fe359c04580851f02347c0c5817b030e060410e8f991d1a3c5c726839d004615cc0768547002e1d044aa803f0ed20a3c3648156a0130e5c1c690091f01409e184902389be042a804c3e91ecd1d060c08e4d0a8e16521f2c01f06de055c211874087bf0f7c25283e49ffb15ec01581db0a3134be0498075211533ce679844f1a5d38ee71d904c9fa300a48864fc5876216da032c19f0a79018e032800500c53f0e2aa90248a5b14b42db4fc186520d3271fc43f016938f619882e89c77400c38f4e39859e043271bc027215d110626a84409c6b03941378451129d38ce82583ce9c5f13fc7da4e278a8a165270fc4d707b538562a185948ee300643b84e038a9e0dba6fbc96712ca24226d5c137146136a62ac81ca80c307640304da7860a042a6b7c329023534be22a8e4699e736a42268daa97af08a404e4bd5828e005202fd0fd00bd2f4622784511c5d2596279811c8f47157c8324797887a3f023c8cbd117a612f23c7c43d0cb91e3627e811c8f1709ac1368daa8f13008c88047878b0e07c23c2c02303b21de60b590a700c91dc61dc90448edf009439145198a320f3a3b6c55f03951d96049872e8ec70cb4141475d808600523adc693069d1d4e197875189e63ed23a7c4d9061204323a6c68d0a251d2e26c810880c30184853816a8e470f3c2bd81d90a331c8c28c816a8e93410427784348e8f1d1c714838b1c411d1e1cb83911c391d1627e83371f691d0e4ae8911024e23ea397c0d501ae0cbc27e8fb48e5b194c1a747298b1e07c2390c58103e11c7682084ef21211c4e1ae91028e17008c854470781ee3f12382c02b21ed1c060a38ffc8df70bf47e840b786ba02da28ec0270a3918161ae86048deb00ac87a46f182821c020a9c14102a5055e0a08156820703bc081436b86aa0daa36ec28f1f85045e078811682cf050c0b3438386ae0e0a0b5c14302d505a60a18168870b0d5c1c24429873610a2369c7130df518363ae860c8d8b1d743ad46bb8eba1cba35bc70b0d89002e3a9800a8d6b1d4c39046ad8ea61ab2358c7790e591abe3c686f08b471e5c2d142c98f2e0b22354c7970e511a0e3d186828d371e8c37a46998ee21e1a344c7910d5114863b285208d0f1d8c290449f8e9a127a342c74f093d1a0e3a4849e8c1b1d4424f45a38e96127a164c7050591002e34d800a88cf14d42dc446181ee438a21cc4d920dd108601590d487fb051484943f18cca41b20aac54d02a90f3e015868287130c9c813437f8cc640b21bdc0f70d75027607d809c86f3199430641a1829206821bbc6630d090dd6331868686e7198c344410781ee041a084c0f70211043e07b810e82bf05140af427b86ba0dd2119c6670b4507c61af838883df052c11941d186c6108208ec0f90239048e07c8122823703e408d41cb86ba0dda0bac35d06e505b627d8e348193162c86640c78cc640ca05bc3cf06ed012e16e82d70505000e02584f5000638ca004c57106ae43041bf40038896000c0048e2706f60094697802b1bee05ec70183fd0ae20d5c1ca837f0e421d4c3b69097207a17ac29f8e1f1c720d740f88379222e1054236404b8012389c1bd80251a5e000c8558e3300060024713837b005637dc13f8e3d04f638541fe8395089a03b44b24009801205f470a8e3301da0d7c00183fd0012051c2c790cd1c7a38cc2b780b70096387c1cd91291ade024c06440b787fa000c004858f219a38f42b7835f071238cc22581470096387c1cd903d22521dac0bd8d6f0ee2) (ReplayFast.packedGroup 6 0x15c08b51738f4e19ea8b8c04f0211288627583230c4e28828b7c203032616bc01d81b4a26f44dc3cc516d8b9a45ae19184eb0cf945a611b8702a2cb0eb401b5163864e08541a351618b56431620387768a5f14bc862515f864a0d1a7d7c4cf0ce13e760c98f9c92c7080c4b14b2786020d2a510c0c50cfe3ebc08b42499312092451085150d261a3c593515d8e061b7c0d84b27860a2c9c48e896712d20bf426285ad09ca0c8c15986710f2608747d683470cfa0c9c2e6892e964f0c140968a77164e0bf42d6832309d60acc10e8347064e2aac2e6867d0f4a1cf43ca91590ce200e425f810ca2a313644b050af855e0d2a510c989144228ce3498515843a1452510ca2111e604a44b34a21824a04b44e94989a2a228841598988942f1a3c7f843c5878a126428249e9860a027c0834989849227a42d682fd22a228848af834f142e0d1c1878327065628cc85787a50f2a19c47e79163131142be4fd85cd0cfa138c8b04a31881a023250bd16514664544510915f049227a418289891f9e1e4c3728fad059e0b2c1668a31142e45741418625215e459e0389092a15f27ec85785cd0cf145760b0816f13f642bc0c9820322b928c68b28a3322a228848af834f049227a418289891f9e1e4c7d680ef0602282416782cb05fa0c741108703032627ec3498a3109c619f42e1807103f145968a88a2122be1a3c1a75163897e133c086804f145945863498a30a2bf454410e8a209fdb013c7f6515d8b9a07928adc4070a0945660c982030369455e267902ea2ab0e941ed5153844218543d051518672411c4848137229628c28a7c5c30cf9452e26c90a09b57136449ec68d0a2313c42884249927a092419c9047121244846d551378e6a10c287bc3ad226d41f60058686945f0c5c33d42b5882241f2124c93d056a26241248a3102662422124c93d056a2624510830309a6086c34990ed069e0d3450b828d055e0b5c5048221049243ec517484380e207ca41fc32b0606086c88142b5927a28841818fa3229612fc26c84dd146228bc10d90f7056a443451942b59f4628b42038303009a041c10d8909090a138c41f85050eae1e548a6867114120ad433e82af0b9a0e244fd483f89c6210c41f87a50f561e543628505080202340358015015228248a6c2f90c2a19ba8a5c303214d116e39d845aa2930a9c1a351478b9a3ec2288c40f0a21451620884d70a19450e0cb820f00e2177c19a81f8a28301c43a4513f82b2095a89ec5cd0cf944ee0228014a2731a34889513780d600da89ac22704b544ce25683e0a263157c877512b8c1a1e72591cfd90cdd24f6591912b025e259c49e9121208d44be2d5912d86823f1c33846f98df209da895c93d16462552894d0a9077d41ce839867aa24f16ac1df511586164452892c2210f430be43d0866ea2430c2c890512389e2143204ec4190139448626c90a6a23b056412c50bf8606083485f511b870e14f288ac04d020d444e2078512a1f7135485049638b9a1dda4b0c4ef0a1d24f610d8b230606444c4b3812911e6429c0268fa309ba25844b185ab127a44344b4493d89ca0c0c19190fb0cfa1e943ca904f0c2a24f4157834722030b5c7eb50fb8b861734887892ea1f31e7486cc6c50a092c8e0958125025a43e487d821b16463e8c88989d296472c8c4e89101163d2c8e86c8b230436444e3498514a21f01c41e44b2393a6429c02684bf09ba041c591809f0b56443c275832304360d1c1c482d71556173433e87a50f2a19c417c8fd715b5443e14682a9055e2bd456d822105f218543d08670a1f7411c87d84d91611436610d90d9164e443619591038d1e0d3286cc21b21b22754880c04d20fd1dde3bb867ca1f743e48539046a1f30c0c1859047a08e43e40988127121143e64aa8125144143de2d58a2ca1eb16b47e790f1a13206c2863c6270442431a876c32505520d2a857c321064627ea379c333215d092617c8615014e092437986af0d461e640818673007216940e647a18f420922872c2dd0391438e1a390db85ae072286cc32b0d220d3286ac0af0215433e39d867ea19b0d9c23c8f3aa18f41dc33f50c1842a42fe193834ca17b0c9c0fc50b98c4e19ea85bc69321593b1e76383bea167029c08150af80da1d42856c4d50a1d1cee39d87aaa1531aec3ce50a7809a0432852c1c72147066c2db4fa7864a0a847d3509382de07ca83fc4d91fd541b626c810ca0bb154c66b4d679bee09046b34fe9803e37dc7f490baa06715ec0b54095812a07ba701c1a3041110ae2158e02a05b15cc2ca50098ae640f27cec7030dbe06d27ccc3e707c13e3638187930cd93e062b390ee87cb154c1f24f6789f23ed27a2c73908ad3c5e2a38cd6834316840d04edf8ab202da763c6b10d093a362a88cd69c9b15d485e4df7848237da1b6c55306d937de2a881569bdb089c1424da182ae359e80c829a9a3f044c50a4cd980461bc266bc017035241221c2c44b07092196013826b22311bc601780608d9f1cd424f429f867e0a7a356c01f071e33640ab4297894211c2031c05107bd00fe14b80631c9a00fc76f818520590a5e0318e4d007e3b7c7b3829703461ab47cc857102ee060c7468f170d9e359c04090328d9f00ac01f8edf21a6076436b86ef067e0822356c063030a393214bcf6700c639347c6803f1dbe060c0c28f171f32))) (q (q (ReplayFast.packedGroup 6 0xe6c63f46f198ae31941ca8c60896f200464143ff81f603f41ff85290a5600521ffc72305c603ec16880fd1672005429b83ff030a417a1ffc0fd01f62ce400a85370e4616ec59e80fd01f62ce400a835f0e460fd45b28b3b09760b8c16884b1038e05dc0c1887d096e315c5f9857100560ffc5b28bf307da1bc45b6487d86be300c641857b005621f41f686f116f921f61af84bb09620ffa25bc35f05c60b645a281f5010212dc43e838f18512d161af82e305b20fb40f98b45071e2fdc5b88b498ae633625a2c2d105b221f4102834711492cf607e80fb1672005429b835f0e460fd45b282e305a203e45a28b490b76071c0c28f9916a52ce639182e305a2051429c905e90030e3465643ff81020ffa1fac801028e2d3439183f50b3a12ec25483dd05c603ec16880fd02ee071c00a85290b750fd640084bb09620fd44c4c14701f603f41af801490a30d7c1fa482d814a2622400c2e305b220b440081f5183a0d7c07d80f701fa03e400a882f100604943e24801811a2cec4008b3910a2326a416c08d1672200459d8b5910a22cec400882d05a20b8c0e38b3d097612a45f081db178606a480683dd18162fca5f0c4bb09522f840d4900d07ba31b4605c3b923212d6664d8b59180617ac6054b5983b617d46624b3d967a076c5ac500da1ce2d3264dc3f30bea320a5a6c0fb01fa0d7400a4b3986fa200460e885110ce0e4c1c88cac90a31c8c2ce82d105c620b40e38b388b7f14e42df482d81fa03ec80784bb09520f74416872290471fcc411812510a120b607e80fb028a005429b85610b6d200607d80fd105a31e41af900d100120b607d80fd1002403c62d80f9193520065a68b3b05c603ec16880f701fa03e40e380030352439c00a882d100204943e150e781ee03e441487ff024a1efa82fc1c70b75326e0c28c9b1f330e3c1244cd18aaa3f92645c1c70a4901860118060990f0a9412d4c759f7e05aa614c5eb1915307625d84b107e92f762ce905e979f05140a3818e9677309459d8c290e4603e4124839b073a30646108b658abe2d925c2c56f0b292d961e681ca968315542db4b3b81fa03ec59d801506ba30641af8c1d184a0e344334b3b8e46051416882e3038e14e459cc5550b7122fe4268127116521fe07d80fd21cd219e07c824890b300bc02048058d921bb2391c0fb01fa1c8c42c8145201e22fc00a8867100a06b45a04805895212ec1f182e301ee0b645ab8cd1167207d460381db10fe00ec4024b3982f217ac660486785a20b8c0e6885901fa03ec0a280150a52057c07b82d901f220b44008fa9024e218a42cc72305a20b8c0e680fb05b203f459c918f1676464442c81f5028e00544338b41077a2f3a433cb3b10cd216659d80fb01fa21645b28b8519a2076c603814710ce00525c2d191077a03ec07e8bcf002a14ac0e58b84979f0d745c2c5e718d92d965ab8b418bce2d6259dcb3b23122d5a59dc1a9035a2f7225bc4b703ba076460544b7897612c425484b716ca076c5c24b3985a20b8c0e684bb095230bc59c8b408e470b4417181cd097612a43918c2f168222fc59cd18d179206bc07d80fd23220ef48cb8c18917f2d0461784bb01f612a407e8145201e00541f18c1906be0ef460e88bf071e0614614472385a20b8c0e684bb01f60b6425480fd179e321c8c981f316760514807801507c60d7c63a8b3d16722d145a480230e460e3c0c28b5298eb06b47cc885896770b6416882e3039a2f3c8c981f3190e12ec07d84a901fa2cec0d68c7510b200541ae83e31f3346441de8bf303b22db259dcb3d16722cec0ec81ab10b131d616c82d105c607345e7919303e6321c0d68f99035a216429c85330a561784102885f081a46440e583bd0d1e31d27ccc2d105c6073464391930a5612ec25884a907c20fdc8c88f992315464e64382d105c6073425d84a907da0f841f680fb01fa464c0d691912316465e1ae8015232b14ac0e5519387da17cc5a6519181f603f4434886b0029462e8c583bb076e2d128c5cb4d077a316a643c2d105c607345e780fb01fa462c00a8c8718d214ac0e5918f897612a48c6c40d07c13e6625d84a91f32072a643c2d105c60734603814517ba2d5c0d484bb09520d9482e83e30d8e21a47de83b9193e46341f38c86a31b15ec015918ca3170b4417181cd179e301c5ab84bb09520d741af83e318d2321c00c857b0056462c5ee81a90aa621ac82483b90d8e327c7de918da1a60fb45c0518ba3160614660518b980e0d7c643802b0af60d74634838f23161ad41c0518b8db61e242fa8b810102327a5e7c0fb01fa051c00a8bcf16ae462c0bb8bdca31706a4433c86702fe3302433c35f190e0d74634838f10cd2f3e25484bb06ba0f8c5e784a909760d741f181ab0b5621aa5e7c35d231606b443583bd179e05e42f88c64a3172cec0bc85f116a5216607d80fd10b2215c00a518983562cea8c3c4f90c7a0344238517f8292051c0f95057819a005215cc32f09f2034408f41b989c2138c58d41b383720ae40d9504789c613945154989899618543399057230509261249047131246048a5917ea30b0a446e65183882611ec2185181825a04bc4aa517f961204ac4b3517985de08048bc517d881a410a0fdc63509ee0dd20fbc1fb05ae07da8bdc63502d940be26190f9205d45e60c981b4a2ef44ac33851758176) (ReplayFast.packedGroup 6 0x18fe19884fb0c7e174c34551f58c6e1a2a8f9c303221947c61488276a1db1a3c876463f89f614f431f85d90d15182e305841d03dd45fe1178282886b128421a441f883e0de203cc33300f245fa866c627219947be332823105d11e8630a84cb014a1e82838c291048d082e1938303041641c28a4c325229119fe273867ea2bf0aac181821722bd47b615c8b18a3d702944ee51d985f2327a161c2c3043e47628f4c5230bc1479e0609074869b0c0c1a651e58b9a3b8a59ac4e91669069e0d39076a3370cc48cd51e3864a0a9c1a451e18b0214f20f6c1ed16f9477e198863723bb1a3c1ba51db82c2015c0f941ed85ba300a01ac1ed0069431e18c85cd09ce431a8ecc28302c2079283ac31d0c4e41d45ff51d7845e0fc630c83f08c3b173478d45db8c3a14f22eac5d50bb542a617781b487870f0c8549156a3ab120458c51d3818202f452151d1a13219b28e7ce9b1bfa06bc67d467f8c4e19fa0b9c2270c3e186c0b950d78cce435a8e6c5d70bba14f2822c0cb0029402e33290448343136c8054035806a06828e5c41d0979466627e8fd5233147260a2814b04b1446e1fd83f90756446a8e3c4e70c4e2ffc23d84130182116a8ddc62109ba46ea8c9c60f2325471612b856504b533061138cc0a3870964174814d032206c28ddc0af1f6512762438367085a12741df507d9ff6063a138d1bb0ce1059619086e504e1058e0b2816320f9470634791a6a37f0c6438151bd864217340f343db89b60f6a8ddc4910cf946e61328702a36f0c7c1908a46a36b065c10581c886970ca41a551b38b1217828d8c60f04b118be20d862f0c3608aa8d7c227050146b63c991ab9f5a2ffa5b6c55d012118b627d8b6d0c5a0dca127c24f05d105760ae8b70a353085c7d451a78c6e2de28d2c4251de5468e2738c689fa711ec7e951a18176047a7ccc4dd1f310eee26783bb0ce1467e26f9064a32f089c8c68fcb0cca465a8ced0610c2d1c0627f83370e0108a6114809304ad466e321868aa33301d47da5197844e3f2c196866702e5465630f815b04b9067e0cf8232a327053412c44b3894612cc1f1519182961962899c4a12265463e333819b05d14636183815d0c3e0962138c27103c9462e2d681930361043e029810e9c5f0cdc02b8e2e9f9303ec1148fc8a313053412b514d86260c54501513da0ae047a88ec30705ba093c0e350f585ba0b3c1718064a1cf25e40628910a1cb0b74167825880e701cc00a50d592a22bfc05f8a1c845708ac1bc50d390de21cc29e50b98b5a29ea815c22b0c3640aa853c4cf09a62762119c3ab0465196611480148c83187c32c410f89be043a31fc6410c7d424e054801480cb3f7403282e8a11b0c541888a1ca0bf0c4c1888a96a08b08ac1745033899e233a428c36110a1403e00680d6849b0934174500d89fe0cdc3454faf89963f327ccc0af021d176e2ed853c8c7f18fc29e4c1989ba3062662c63702d9330619782e8995b1b8c8bc4c218612308264fc5ab1f5d326e1138c9782de0a0a0b9c53d190605cc1414c878b5a3b82641c6310c7614f263fc309021531e627a83fa92c70c844b14c6d85fe43d2356c5530d59302e3108c0a98d30c8489e47a3874a1e8a5c0c4e11701219e2a88866905b0be44164c61860e447262dc01f2089315e01190d2980f13ac6034bff863a2ffa617c4ef17e52db627d8b6c86db007c1b64c29805640ca215c4cb2299007600e842a984b0c2c8534c2189ba435260ec3290ea1048e27e81229833042c08680311fe9302e11380af190d301e191867a980705bc8464bff89ce42e25fdc4f106620dd2091c33300f2048a3d1c7a307b92fde31b8284969f2d445a784bc97e7135c205850a84e33eb433e8679093609c43814be185ae0b2c10c81c897ab13f45e1c06f1f692e0623b8fd296fb0cb48494b7989fe0cdc1ba4b759f6a09225b8c30721ca44725b6c5d90c660dda5acc63506ed10ee21d913096af137c086462d8ba614f21eac6330c590f2e1e583d509792d4e15d868487cb1c5c36483e4967715640e590ef0e4222f626d83a50e31219e12281568e47157c2dc44b18e4612ec43382e301f612c416c84a901fa0fd4043851b0a1a2d4c1af8b3b002a07cc45e8b57183231845b68bf30a0607644404b5785b20b8c0f98397184a2de45ff81d90812220245ec2d905c607cc07b80f9117a2204417812910052d4e5a98c7f18f20e5c62b4b5396a631841c88c5a96a70e341c58c968a3300ac28c48bd917a30825a6c0510b6d2d1600f855320912cf609a812f11cd2ce609488f08a3315ec28c48bd97f607645ba487d854a0362391c07b00fe0fd225dc87d0e4612ec0458c9e90ff10340e5487d8976021c64f44bb897612c420088bd07ee2ce41ae88bd1702100417180fb01ee0b6407e80f91676301c00a887f03e214ac877887d185e07cc0ec8803105e427c0928129126d21f643e808516ad2cee07d80fd17a92ce659c8401095212ec1ed887d16ae0b8c16880f701fa02140e480549673051420084bb01f612c407e801506be0fdc45ec87d00f62d5a43ec8bd170200e443e48bd880212ec254803907c212c402b83f7167231a41dc872306be03ec07e8015117a062c1cc8cc0967346545a6487d80fe1c8a400c4d305fe19c2378c7d3024a20ea1ffc27315290fd61fa840d07fd12de37884b7071e)) (q (ReplayFast.packedGroup 6 0x166432886490afe193416986650cce32fc6748cab0a7a0e440a28147239232545f58c150e420324120863d17820f36135888480830d742cc857f0c9a3b7c02083e90d2e2d7416d82d30cca0b943338b8b07ce14f40e58ce3028a051c1e681cf17d630540fe8cdd035e078c42b4b5d9dbe2d740c583f496bb2cec020469780823b7c3268b5f16ba2cea020cedf00421924326817f030a062c5b280411a46345c67b8d031a4233e412085510af606ac0a986c71f7a315c0408cec808336a41d88b65030a062c326817f008239746fd8e8f002e06a40aa86cb0d5621640408d38808336a41d88b65030a062c010864d00821a5c0768ed29a7735940728d2c8d2f03b47b08f8f1c9215ec0d780171b0a02046b240419dbe2d940c2818b01220084328864d0082005c7278e0f035a0d3c19f891a808336a41d88b650316193432480210d2e01047b58fa11dca15ec0d78d85010235aa020cdf70d961aac7808ee1035e0204020802f1a753c061208df71de71b34734d011053d1a5e6d483b116ca06140c5864d0d2e393c707857b035a36140408d329c373594709c3ed1f25361662b88590d561b5a6a3d039084133ce6798f571e4e0e5c7b04d0b9da63afc1c68eb099e733cc79e838b1eed33ce1be839124b5316e6798e4898a7013c1ef471f9d7e30ec61e8b3a8d2f2fac5f48b3b1c61008634b80210ca219347888c5318aa2cec0c2818b02fe3c0470d8ea11cd20e44015857b1e122d9476f8f191a1605543638fbd18ae39346a383ed1e351a5e01086510c92193478e8c5318aa16646d48b3b21de3c0438f8dcf030a062c0bf8e1b1d4239a42a88c5b012636146858cd70d8e3ef482584210d2e1c6a6c2cc5518a62cec780807b0ede351a62dc4db1e3a36148848fb3083e106406b86c704c63ef4210471f8c9a194462a802118a62cec78085991e22316c0bf8e690af6038c38f4c5b884643ba010c64d0ca200840c58ea08e3715ec83140218c9a194401086491e3a3bcc7888e130b32498478c81851c36007c85d87150e363ef434e817f18b639a40d18fe51e363ff47268f01004e032492652618c9a1944930864d0c9219447888e131de6008462d81ab24c3061470d40218ca219243268f1d1de6153c7888397071a3c2478083e90192351c6e783e700423c6c0c58ea1030a05fc70d8e691c9a1b543648cd7010e342a92fcf01071a3bca92ecef5071a3ba292dcf33071a3d5a92cc2410356054a92bcf47071a3da292acef31e9638946ec92551ce549366f98dcf249a36b292ac0e504d6090414d52538c2e147c43252518be63b4a927ce411e1a3e2c926c01f1bed41868308156a497090479c51a5866e047a709d1a51e393846708838d1c25492673d838d1ce52df61828b7c895712ac285524780063e141208f0899e738c41c68e24837f391c67981bea1bb0ca486e51e78442479a8f7c207068144de1478340a0ef064c83b8c68a14f10ac30a913698170c8c08b461986361862433c4c5214d175e1848c0a883f006c43342318462107a0cfc5d7033d0b8e17184b10b4a0b440e650178056405a8bbc2f322ed1ff63fe8b05090a25523fec489090625623dec0fb23dd1ede3db87fd02661ef23dbc129025a1eda922c9930266244a0aec55702b9490e80d80c9235d490618b831306222a6291fc9050266261291ec79704ad488e09b87b8a44304bc9104b3d967a488a91dc4e309ca13845225239895e12e41fd523789ea11ba91ac58f0a7948ce3878340a463148c0f8522f85aa0b2c12c522d812e02ca914c145245148ae2268008a0cf0c048334f9986123e62660c0f9198148a60a481c8a0e7130c2608b0c8ab7155c2ad825884f30c748398278962b48a44ac847f162948a6242847712b5489e184919104b609640a29092a44b445c23645bf8a5616fa911c83b0252203a59ec12f026a1fe259cc2cb0d15094659c82511672241c0998986967304dc59e4251825a2ce20bac55f02e90936128824c9c7b198c1138e3c8cb30c2407b8fdd0cb20ba25abc04f16ad488609687d2a43f1e548ab4d019a0206bc7024f0f9d3239940ed8f0ea43b1384817445789c2115a90dc91b22ae255a90cc4dd1849186627480c5022d176e30c85daa42f0e94028840d203d1b868ac86e118d148561978bd4a4270c5c18a8a46a3a701bc3a24fc193e20494492409981323f028d3cc69232b3f8c64f4bc389fa0ca45e150d59fc619c25bccb7921a92c9e1958b2696fb1374086416f855605bc0258b7ca21b15840af50e7860a44325bcd1d321cd0d2e29485b684fb0ac48ca41bb866e469c0fd80d681332de4182834b066e13fc08f827d0e8a031c07b866301320ba401a81bb020e07ec809434d86560d321bfc4fb07ce0dfa04cc0990c1207ba859c2f7099a42ca908c0ef01e226427ddcfbb17fd483e179828f085648367e39052a34313f48d0520b8b26197a8f5c2af128944f60629074964f0ab4593461d8c3a47e478c50dd89f244f2087c30b021d19fe18e867e9f1b02848f541a585ea069412082371f19050e0a190dd02d14826544828f152d481e17986708c0f162c303520586360c8c580520383260bd41644fc1860a3f02339c2f90ce54806291856120f947fe0bf865ea3fb1e54336823d8e7a0b2411e81b0a3f7125433851f99fca16748f450b98b5642e28fbc2ab0505) (ReplayFast.packedGroup 6 0x1bf60c2817703060b8416d828306be199c33281450cba159429e8387215515067de82db05c22fbc60b85730a820a0c61c826d20d210840b48023183e2da433183f315ee173461945419f7a305c71b8ba920960f3c0648c1e8a33060c0c08177030a05143b3851918562fbc60b85411872309c2b98e15186e199c8048c1b21861814618858516ca1b3661985e9184515062b98595218615146188c1b0a922d946138c2321d617a460f8587186514663b38715030606040bb818508d231246028541190a14648758cae8a3306140bb818103061d9c23487150a823214366851918091b360c28ccb02ee3014333866303a6076c34b8cc68a93199c332814506ba159c29e436b8a9210941db836a8a8306140bb8c050306060433382e509720b9c25782db094e12d40a2835f0d9a319c2a08ccb0c0e1594657843f1992109485d801916aa01ec0f98b7f03b22a9a2a0c18502ee06040c186cd18ce0d541af8c051892199c33282db05c20514312857904da0a0c2a0853d0a7e15842b28cc3199217fc0a18cc70dfa1bfe0ec83f316fd1bf6602826d0af205a436c86990c56166e22587868287076c2cd81428a83301413682e505b6161c2a046cd86be3014624866705ca12e433282e7095e0b6c25382e1028a159c303853d19960a0c2c3826d0a8307d466381db151d11a63338665028a11a41af85410ace14f42c385f10bd617d46698b65194515061af86670cca05142a0853d0ad6161c713862d8bd631ba2a0c5610aca15042b985f1181115062f88e1519a911a617282db0c5a150423481d303e61b342fa83ed17f91b3628c8c5920123202234c46918862fc42fa8c4507da1dbc5b546b38ae215cc5fc44698cce198c23486978b0a1782234c4690d2e31cc8048cb88d2f09b4816854521a23162234cbf908d22fd22a0c6670cca05141ae85670a7a16142a085f118122d94304c5f517f9150634b85410be217d430490eb19122d9463d4609807e2d94653454198a22e142a085f50c111a5e2f885f50afd18b631686518bd63232316c5eb0be2334c2348c6f16ca17d4651460998962d94622457f99622d9464c454f8af6315c7df8b448a3f06ac824451d835633d2234c545071e425a232c305020d10de212854f0c2d0f3608f824885a30cac8ee429f89e60ca408f4119874a401a020c0210c9219340208119030a062c0bf8e731d223a2c6fd8e5d2492007c1208df701921b346dc901101ca0a7a08cc64d0c921944010804102320b441e6818b02323ccc75880811a9e07640768f4b030a389412084371e4e03246ec83e7207615d47a44437985239a436c43cd8c9a192401080410ca20464168838d079a03246798f6b030a062c2a7842518b6342c00f82411bee1b1c3668fbd0efa185c28f8c57010235521e6c3cd030a10da1e6c64d0c920084020865102320b441c681611ed63e146f983e904d603940c587211ad60f3477244378c9a192401080410ca20464168838d084a10dc62d8ddb0482119221bc64d0c920084020865102320b44212854f086e007c1208df708ca1b1c3668de31f7a1df41f4818b0c2e34b46e3851f18ad10de326864900420104328811905a205846d6800304d603941f4818b0e4234cc70783cd87ce18f40ec81f712550b4679e8f951eee06140c58e491da6007c6fb86c71f7a0b440648f610af600ac62b8e4d1c350b466fb86c71f7a37a437a826b004e3d846b3816707d2076469d4119880233cc0c2818b02fe1c84064844b02320b4479e8f951c923b4c6f4801f04d6009c6fb86c71f7a39340b38f9303b20fcc6b242d1872e3d2c71292551bb21bf4135802701ca1acc86f8d66823339cc1cb8e8a80831934020869702320b441e5c17f1d150b461688391079605fc73d43cb82fe304c59d42d182fe3a0208cc697008200842cc86510c9219341688185031636a48778423079a04647bb8f850006491c7ab8ec9079611946f188bd086d11960728464886f404c13180ed1a8d0f2e7c28f771b2e03ac779841e8233193402082d1079a36a42cc90ef09b6062c0c286970042192408c8f951ec2392476982410aa210dc3638fbd08421bd41318de90796110c7d9841901ad0f2e1e59012886f054c66b81ab1a3a146c7c743cb8c9a19247ca81851c920084120818b08460f2c2348de901c211921e5c4371b520f2c9288f8e8233010432682d11b52166487784db0846062c0c28697004219241c88f6b0e3e38c412085510afe1b1c3668fbd0efa185c28f88651bb60464234851d1f6504661c88e311ed609042a8857f0d9a404408c8d8d01d60a7a08cce31048215442bf90ef0846046428e457f82a6335c0d58d170a363da208cc6c70d9a3ef43be86170a3e219462b8ddb1aaa0464845451da1de10dc38983cd9952324c1c88cbc85a31a5c324864d079a0b4428e818517d1147634b8b3a88cb09ac14d86fd0afe3ef428e43cd99ce2cea168c64d0d2e032423283cd05a22cea2bfc6ff0dfa1dec7de925288cb2efc59d43cd8c9a15fc32486510b321a5c0b0814d00420f34232826b16b911961ae825d245e096492190ef039610dc16f860909b614f41d384bd08ca18b43224b5d8e42008412086970082193431e8465167612a4654850b08122b1a1e6c14d0192052c0f890ef039618f445e82d119ce2efc12c824107991a5e020835d0042)))) (q (q (q (ReplayFast.packedGroup 6 0xa400e8007030606040bb818508d21acc0b3836b19023e046218bf9175e3244228910b0f1e2e5a234c177030600a400e8007030212bc25a84710f0e07c4291846888d70e6c1ce8c5c88d30b8416d828105a612bc1a3811f08d20fa443f846b073630046138c4719722ecc5bd833f04da347a234c2d305b60d1c17282db03ea0b841408469073a30046138c47197232cc19f826d03b62a32234cbb118462ff42348c4488d72eb45fa8c3f183611a671b826b01c20cfc883442984a21d0c05bc0b7025604944e640b7945204c44c84029816e001c01480c906be00740c18181030a199c33281450cba159429e858708520e6c1c244298c5a306a05bc029003a06042a48587016e0e1661385eb196502de1728181005215242c380070ace11d40c180c9003a0614169839d08522d9405b81cd070910a661183fd8bd6328a1c2d01d02bd00a60c081770306001c00e802902ce152425784b5070318e4236402980520b8416d828305ca0b4c0b3856706d6310c60f8bf919223204136839d18f62d9405b8347191207345a5833f035a298a1b5c3950726309c2f8857e8053059c2a48029183e0e54613416782ce0e3c1ca8c6282cf32041cd8c5880530b9416984a7096a148c2c2802919020e6c1ce863b18b231ec809838080530b9416d81f505a60e3c1ca83931802311c64c8cb318c6076c5b280b70afe0d1c0e68b51067e06b4525401d800e060c0c08177030a31246028c2b003a3214015857b0052059c131826d19960dac2918585198e393436d86b5070a404c17282d3094e12d4657838d0722319c64e83819f022d9405b8443039a18841fe416782ce31221b5c54918ce0e346574167980a321421086d9202230ac19f829d01da32ba014c18502ee301400e8c850302060c6248bb50dea09ac36c90111856312419f80e1053900760c08185185605dc6028183005200746028c49176a09ac17082db05020b941b583f303ea059a1b5cc0518922ed413582e105b60a041728380805306140bb8c05030631240c082e505b60b840648ccb050609b4014836b070307cc0b3cc2b18920b4c16d816686d700a40c28177180a060c62480c9199609b417082db0506060461582e505a60fcc0fa8167868e0cfc5464029830206146158177180a00760ed801c800f06140038167005232120b3c007030a14640bb8e33180900a600381850a323ef40c18c4902ee30140c08c2b00522ed4332866306d62dfc0ec802318ae059c834856b04c611ac665436b830a05dc0c08183000e30ac1af85191f7a3124602866709720b9c25784a7028a0fcc663857503b605a41b5826d0c0e332a1b5ccc7185615842f38cc28053009c37a826b1c9a32140b3801d8dfe331a003c51920963ef40c1818102ee0b6c170854108d21da438b8007050200742b987890052009c4328e4d16d631346238fd107e6310a014c665095e198c25a8bab16c22ecc0148bbd06d62ebc237802b0c8a39342c28bb886d7199c25c82e7095e129c0a2835f0b16181c2a485610aca2eb45db8bbb06d60fa45d84029976609b48758169175e076c1f98bb8803b05dc003851920962e9c00e86b317f200a41c0401d800e05dc5d3818317e20b8416d8281030214642a084690ed6400c3c084af096a00742c58c11180211c471a401d88520d7c3338665028a152429e8bf50aca303c00e8c1104de17fc3158451180100763328663003a1912214c35f0cce199433181450ad615bc2a4853d18222fd42b28645181e00762258c01084a0394246400782ee06040c185190a8211a43b48717000e15ac2b9801d0d65001e0bb8181030614642a084690ed6400c7de86650cc6001c21487892232098c368848f0b1611ae2358644891f412c7de8e4d2232098c38a87890cca198c24786450b0a0f3c646448f88960e0c6408b73191a03b41f6848f0a0631ea38ac6650cc631342c28645089611ac1c18c428da314647de8e4d03061b445b58c4d07e638cc62146d18a323ef4726904b20d22e2467083f30c130f3c6484429800e05dc28c904b08520e045fc442982ee060c0c085190a8211a43b48717003a161c38a401d82ee0d7c3338665094e12d40a285490a7a2fd42b2815b181e00745c780931c7d001e00380c9000e00040bb8181030614642a084690ed21c5c7de876f00561df421486d103b632342c2854918b20fb4304877100f62d2a368c71f05a60b6c1a38545867e2a6a214c2e505b607d42c2854918b215141b78c81084610a485d8b970da2323a3b7c1770306060428c8541209605143b78bf9004a2d9c38f82d305b60d1c19f8249114a019c822476f97f21c7c16982db068e0cfc3bd400782ee06040c185190a8211a43b590112096001c3b7477d8f1200ac5b9476f8e3e0b8416d828305a60d1c19f876f17f21dee4aa80e7171e404c225904c8edf00ac648826d053a03b4640471f988600ac5f8460997fa00ac63d400782ee060c0c085190a82001c30483b68e2b17ac60646fd8c1e1694335460987d218241f486fd0e2717d462246fd84da17d465343b7895e0b6c5ba400786be0b8416d817703060a0c0c085190a823ef433382e50cca051437e81f3151e1c4c3c481db170e161c2a4853d16de15841f3800717060edc5bb471386be199c332814516ce077460685870a9214f45fa856107ce001c60483b717f9) (ReplayFast.packedGroup 6 0x1741c68397030a1d1c0c6835d06be1acc92e405d86be01741ae818d1dce3c7c00c805f0a0603b43f990870fad017602e835f06ba33ca02ec35d00be0e441af865724ba0064329818502fe193479787471cda3cc4120802b037d00660b5805f00ba0e4400c814302820d741af865724ba062c19f8ea48287017c02e8395003205ac1ae808b010e050c14c8653067e03b43268ead19fa3abc0c2817f1bfe394c00b877a85330cfc75441438116021c1fa808100be01741ca801902d60d740a1818d02fa319c7548d4d1a1e39c4283802f0af61c2c095812f0fe5050e043808101160d7c1ae81431a0a34f4749818502fe194c7088e5f1de215ec62b8fbf1d1901761ae801906be0174791829906a63b9c0c3818302fa3a8c70e8e6b0ae602040438d490ede34321a9c01905320d7c1ae808b067e3a8a02ec01906be0d740c5818d00ba3a8a14cc35d00320d7c0b5805f0282062c751865700bb0cfc77340198032017c1cb839b071a0d7c0c5808b1e9d00660b5805f071a0e6c1cb835f00ba0a64043833f01da3adc67f80190ca606140bf864d1d76380472a877b1d790a6619f8eb280bb017c1cb839b071a05ac1af805d1e9e195c77a405d80ba017c1cd838d06be3a540c68eb680bb021c040805f07360e340b5835f053206346898d53003200bc0c1817d1c5639e40d4905d0046076436386cb21fa1aac02e812700790a66043808107360e341af835d1df2341c69f8653030a05fc3268efd1c22398477f8e8d040a008c2bc8c7482d7017c0b5818d03030d740c0416b80be0d7c1ae816b067e342c0c5818183020e341ca8f4283030d7c1ae8f2707363d920b5c35f06ba497a0a1c35d02860e341ca8eec82870d7c1ae8ef907363b9a0a0c35f06ba0504791839d1e3d05061ca83911e55017e0c0835d00be1d040bf81431cde00ac0c68141030a1d1c1af816b19e60d74329864d1e723cec12081bfa0d209b481b829882d70d740c0805f0e8206340a0818b067e1d7a0a1c35d0302017c3a0818d028206143a3817f06be0e2c00f8e7d005633cc02086531eea154c7b941419dd60e2c781405f8282017c0c28e49030205ac015814302821e1c1ae8f3d1f1e169c28f86c71aca3ef47268e1282d705041e5805e8287050402f818b1da5050602f818d02fe06140c5818106ba194c32681411d4e3a647028e571d9e3b4400f802b0aa5050602f864d0ca606340bf818503161e1c0c0835d028215ec0df802b0aee05ac36a86c9028638847758f390a9a49620a1c05f031605fc0c6864d03021e1c0c28653028215ec0df802b02d61b54364835d0aee0d4c2a585a71a62385c7228e470bfe09b41f681431c85169e0d58b4482d739340b585a720d23c3c1f68d428b4f3e441f68d628aef3cdc720803f1e1a3e2c00f85538da241a20dfc1810f0e017c0c2817f031a194c32681410af60d7462b86d50d9206fc9278f36837f06043c3805f030a05fc0c686530c9a05042bd8c570daa1b241ae81bf0a9a06ac0a9851f24963baa0dfc1810f0e017c0c2817f031a194c32681410af6315c36c869900ae004c70b8e451c8e09b40df85ff0c56112c397451f8356153a0a0c35306ba39bc6fc8e851d0e3a240a08553003e147c2ff85770b4e1b1a02fc0810f0e06041ae8087081a1dac207878f1e6a35747c38d19004a00640d683bd005e21643f188d30d4e04b402f478f83020d741c785f11e6d1e1e206834a8ee31edc41141818a6e14a41af835d1e42060473b817b02ee05fc75a8e291eb2007c1cc8f4d0ee21b2c3558081010e354468885f1035221647e28f5a8ee30d7c78b80871a211dbe3b78c5683030d7c1ae8f21030238a400f87711e9a0e647ac818b031a3ad477b833f1ec201043298f5f1eba09b41208df720320a623b8c35f06ba3c840c08e290aa61dc47ac818b031a3ad477b8081010e3544688833f03b206a466b877d900a08223bdc26d1acd1dc61af877101163ad23b8c35f030238a404080871aa234443c4876f9f7e3c5a0c0c35f06ba3c840c281811eb23ad41cc85731e9a02040438d5119b234423b5c74101163b2c1c78ea68ebf3b041c58ea68e8f0d7c1ae874700051d0e0d48d1a8e831d04794838f1ed91d061c9838b1e691c7e1af83630e811c56205834b8a6e0d2a2d3c5a70ebd1bfe1998fb48ddb13bc42846eb89de12f2283c36106c6141c28484bc8da33efc6fb46b386be0d7478f839b1e9e33cc32980411ea63d5412084378bfe10da344c4d322522002328c21902b2024222aced108aa36fa0b4c26d03b605a221bc551003e418421b451785fa16b4262867085370c1460c402781d60a6a002c1a9002e1bb437586890d923ef466b851702d605a4002802704c600f46ea81011fee362a31dc59d23d216da1b7c01f06dd18b62c586048c0f3f445d545678a1a1a522b2cc1f1872113461345498bc632322a0d0bb1fce40f20f4c6670cc607a48d94519990232bc1c9857e891f17c465044698cce19941af9234870b1994331858d04fe19121b5c5f1191100a62fa8c5c803b199c332835f23c1001e33384b905ce12bc253814502ee06040c18007003a00a41b5846906be162c30385490ac211ac1f3838488d711ac631839919310e161c2839b183617c4635446985c20b6c1408665095e198c25a846f0c8a16142348651183d11a61ca838486d7)) (q (ReplayFast.packedGroup 6 0x151c0e98cea83130e7443f8caa82d300846758169199a001c5f585470312074e5c287671f7a1da43648027000e2fac0be8c15030e30f43c48f17171601ec5af418982d233341ce85a7195505a60028021004e199c33284af096a156429e81cb03e230bc23881690022062415580d28313074c2448189056630f403c88b3040a22020e9c189056630f403c87d3040a1f120b4c011004e062461e82ab0566034c4508079040a21ea010c027051a05a40108ccc82d332fc015839d07361a9c655402b819205a2013c027182a0a0432f802b028e074c2344281804e30541408041004e3054140802b028e32fc3338ccd073631dc316866085030b6c25783cd028e00ac23480c90cbe074e2ab865a805700140a38cbf000e2fac62a8577187a0b4c16d83490cce0b9433284af096a3254015816903a611b42c6827f0a7a05fc330855d0ac6333466e81c918ee06ac3568a65051e29a20e9ccbf192a00ac0b4838523fd05a625782db079900ae00281470cce19941ca838d199a31dc2c185590a79009e65f8c550aee009c5e0802b192a1bd438286d50d92074a015c0051782315413582db05c2058414086670cca00ac2c581690082166444b853c82d30584003818e8057058400384af096a11c4390818e804f058462a8577187a0b4c16d834905c205a436c8699004e032467582830af209b432f80050cce19943908581089618ac2ff8ce90aae14f419f8892804f31542bb8c3d197e05a436d86b50db2404436a86c902c20b4c16d834905ca3254013802b19c607d40ed854503a7001c5f58391072a0e346558ccd18ee3b7c5b28b5f02aa3372013c161197e31540038beb095e0b6c17084b519d60a0c236826d20262e8c11f8026805700ac2bd8c3d03a6098c19f80ed0539074e2c286650cc619142258383072a010466641698cce198c0b48c95005630a4726906903a6338c34b8cea82d30324675857902d2315c67183f317151a9e63b85a787ce2d9467185e319b915de0458c550aee062c666865f0b4e05ec60a45a7800e2fac2a385730b2a1da43b386c91f7a40fc71b8ba31782024c0649017192915de655818b199a0e7465f443b882a10fa1f0c3e10876410a2a9c005065a3f2c7e480fd0029153600280470029152e002875c8a6f0014298c015008602c228fcb150a3d14a6002856117b9147e58b8b1908f62572284c50912fe04cc47f4509825204b447445078e6a1caa25bc625170100660cb820f03f10016002801888ab102401e8c68837f13e4036402f89e20dda00cc02f037e006445281370fb90a8619282a087eb138c63443eb809a071a150c2a11bd90f8e108835280332f0c00c43d3864241da1aec2e506b90f467f191568797132c20980a5214d0ef6197811e86c718546d2406d80da1bfa1b0c2fd06bf43548b5435d800e07221a9c305068d0d2e036874485330bcc64f41bb83764692104c193040631b20dfc005118d050618081408347137c8b84181844e0cc45fb416b85e62c8a0afc2f91fb210aa0a0c2270542096a02fc329215d01762718a2e807b40a4282402f89de14dc298835f06c2103c1fb86ed00e21d342f04019800a0922009c4551d6900161ae805f00320174017838d072a0504009808b0102021c60e83f502be319c7548d4d1a1e00f40c1817d1c4639c40d481d9000a08220afc05d0026022c0a0818d0eb5004e02f801302be1fcc24088de82bf11f424487ea80270d7c1b18013246d050e1948f668027050438f863d00262f0c06941418032017c0a1805f0032050445884810fad050600c835f0282017402f835d02be142426b88ab0b56495a0afc36306be00bc277846d00be0e541c6835d02be010425b415f86c20d741b184bd0082319a0a0c1410e2a01720a0c0190286017a017c05d0032017c01781410816050e45b84890fad00be01781418696050a017c15f060600bc02e8143030a06340c583d30281057e29481430a6e16e20a1c14300ba00bc0c6818b00be0d7c1b0835d02d606140c083f50532057c60f8eb919fe06fc0d1415f82d60604017818502be017c1af80ed0f8616b471681a91a290a6600c815f00be03b43eb41bf9d7238040d78cfe82d700bc02e818b02d6021c048416b830a00ba0afc02f030a0d7c02e802f031a310c0c58e951882050c00c805f06c20d74708815f02d63bec0c080911a0e218c0d1c3bd007a21ac43983e30906136c4364181810e01720b5c05d005e06340c5835f1d2a057c0a1801f168a1b2c355834b06be310c62083b107a60f446838fd510b20fac69f415f8a6e14a41af81a3035606a477d8d0707a616ea0a1c05d005e06341af835d1dce062c751801900be02040438d491a1a03b40c2817f1c3a39ac3eb81a903b21f0c1c487c6805f017400c805f06be0d7425b8143005d00f6283834e805f0d7c1ae80871a1a02046a4802f01163a8c7918c590a62057c70e8f170352005c36386cb1f7a1aac3778789007a082473580ff03a606047fd8507242a1dc20afc35d06be35247518f2302ee2d24735414380ba006402f852906be0e6c0458081010e3adc6a98d13028639e40ec816b1c56060c77c80ed0fae1f1c1c4906702bd05ae0d4877d20b9050e1af8d131d6e05f40bb8ef91c5603b40d487d70f860c0c0a0c34705ae071a02ec05f06be01740a0838d07360e5c7a7405d80be) (ReplayFast.packedGroup 6 0xff430f83e487fb30dc66f85f507ce32920b4c11302ce009c014814708d2164c1a283b90e52163c01084af05b608d40b483e5a12215740028667095e12d432385db08e2420c1eecb9d0be22e421dccc71183617c41ee4345895e0b6c30781698cba03241e641678052044c0b4846b02ce0f9c1dc839b02f60d1460d43b982ce11ac1f3817b068a309a0b4c021004e044c014814702d20f94234855f077232c21f2c5930a320ee62f185f1196607a46134169872a0e740b48c7b16ca32242a481e90be2307a0b4c39d028e11a42af83e502d20ee40bd85f118450ee616982db0cc60ee20b4ccd307ce05a21f2c14708d2157c16982db0cc6178c0b483b982f60ee21eec5630aba31aa1e7cfe3180d00a60898593004e001c014818e87730d1c207869482d332c41ce8ca08227044c0c58168876f311c1208cb48393323c1208c4282d3044c0138021000e0b4c17081690ca609620b4c021004e044c0e4865305a6129c25a81690ab236a4877844316ae17020b4c64d0ca605a425a84a7087e0ee41e783dd07ca0edc19f8c4687cb0cfc62743dd867e30fa1dbc42515ae222c1c683b7067e310a1e7c0071796309c61b8c39086e306a1dcc4b5094e10fc16d82d3068e2b3c16d82d3068e2b2c443866315aa12bc17084b5076e11b456884791972189c560817f23ed0ede2cc801c83930084329802702d20b6c1698347095e129c33182e1096a193414284710d2a14341dc843f076e072456a8ac115962b44567862708f232e20e4c72107ba07221dbc4b5095e11c417082db050a305c5d48c27076e30e20e4c00705ca0b4c2058207079e072452e43dd896a194c253843f000e0b9416986630aca102c1e781c9040e294c52b8a6114b6433452c43cf8cce2d021dcc4111b5105a611a8653053a0b4c25384b50c9a05a404985c1016a2d5c6d4843e82d3194c16d82d3068e12bc2538663096a11c439086950a1a05fc25a84af08e20b8416d828507720b4c1a3800702d20f3c5ec8ba5178a2f4419f878b15d905a625a84af08e20b8416d8285175602040b443cf896a12bc2388241196a2eec6078ce5067e09ac2288aec8773001c60b8bcb048230da1dbc26f08a22b1214ec007053a2f345f2824317190a7682d8241048a2e4a0e9c00717ce08fc5d0416985ca0b6c0f98c5116d6311c60b8bf108a207641ff4113804e00a408981691736001c17082d304ae30ac62482db068e0cfc073893a82d3044c6158c49067e0b6c1698347000e2f6c17284af094e05a40e9808701022d540e3810d1f6a06a44cd891b024a279a0e9cc671856312419f82db05a60d1c0038bdb05ca12e42538c9d03a601ec5aa81c707ba06a41dc8a6a83a7327463384af05b6074a0b4cc2b18920cfc16d82d3068e001c5ed82e102d21e5c12c8a55076e06ac14e411398922f3c16982db068e30ac19f800717b608fc5cd8235095e0b6c1db807b16fe3ed429b8093176a03840898906876f30ac19f800717b60b9416984a716aa071c08681a90b82246c0708bb486930054140c03116e900a601084af094e198c045821d0acd009e01380290502061c0408c2b000e2f6c17282d3095e0b6c253808716aa071c0868fb50352103c1b5429d8a36330a140c28100520a741a483e9076d0dae2848fc113490d261f383458bd617c46598cd307362d94637429d850200a414e816708022d941b583950be215fc0b3429d850205f401480210caa193c1a2829d0ece412c1a4860918210d26003829d0ed21d9c364834917a63c5c0438b4a8693412c1a48e3318010d26003844d0e362f140438f17167d0a060148021030e0a040be8bee85030a042b983490b2a1d9c82584af05b62dd41e783e9183d0d2661383950736307c60d83e716ca30cc2f18c30850319541a24195832a16a48fd870280530d240108027005205f414081870d990d260148027030e30aa140c2811856308c1a4839d184d0d261408c2b000e2f2c2a38bef0ae612bc16d86550c9e165461b8c390ed21d9c3648fbd083e42c45c88ba901260aac80b80d3183e0fcc7da4345800e151c2a18be4853b40b42ca856f18210a2e90f870e850312bc2538663068a159a014c02700520a041458c9d0be6330a145c2810bea123a140c1ff02d2199c3914169800e0b9416981c70a360d72014c02702d23274633802905ca07fc1698007038e12bc16d807b03a7074c5ba4029804e05a46338c9d0052074e1cb8cae8053009c0b48029193a198c12485ed198e3fcc8fc4169805207fc2fa83fd02d2001c17284b905a6129c1ee8c8a82d30b9416d81d300f605a20e9c66323f2198c028863a82d305f40f94029804e05a40148c6682d3009c01081690be217cc64e41699942330c1cc8655000a330c00386670cca15a466a81690ad615cc29e8147181105a60038bdf003e150465840278cae00860108ccd031a009a010c021192a001c5f58547197e0e540b4922b19d505a60108c95197e009c1ca8571000e2fac2a3864b0b2a33a43b487670d92412c20f8fd117462f04049901702fa3052010ccbf004233ac25782db05c212d40b48c7703a62f0423884510e523054145827315e60e6c3908ccc83a705a40108ceb004e074c0c68ccc83a7001c5f58c770ade0e6c144903d17461da40c4c09307c905a60b485230b0233340c4802102d216040038beb199a))) (q (q (ReplayFast.packedGroup 6 0xd3c29c852b0b72194c00880b10ad2051407387c9047e090c7254569828a366c2b380ed0f91159e6c18d9f048235c22b2c5ad10dd158e59e88bf103d157e147822120e915262a481370266203a2a4c81f026222ca2a2ca3306c514c627790b6857f1e6c3cf86e30d4a42a415f834086c7452c1b18011016215242a2880f052a04ac3fc86f310060c4c102815f21f614c22a2c131024a20ec0dd85450aad06ee34681ba8a8b04c4092883b0de621dc05085390a6614ac33a85cd2142178426b85448aaf22e409888248a93221c09888068a8b16dc45385ab1b390d8e29c853300221f243e982ed06c61a343fa914b01621ecc09387b909e61bcc3e285e1040a17342a285bd080210447d887de8a8b1f24295853b0c461f9405386151b450d8e8a887c90a56004429d80b10f66049c3dc84f3215a188c3f280a706c506ee00884f30375150e29c852b1f460c2c2db92288a83051c0a587628a7f0ad485084d9102914f627691448a6f135449e453182622062294c217038d146628c8291051e1f4a28cc7c90526221a288c0110296051412c82570c4202ca25cc85b0f7e02843ff44b5844247c2257c4cb0b4512762798bf287cb1a34278863506ee24f428984a307c9123e2069064891b01bc3c6446b89921272234c20120a5110e2648367078d084619382111f510f8e19383e2800b019c00243ff860a136483683ff021510de27e842582d23ed21f1c2b307c5107e006834487ff0a7c1e68c1c87fb08f43394077832e07cc7ed8529038d01260cb804900ee45921f2c3e708d90dd6278869106560dd21bbc4f706ed0f7626c8510838b17642e98026837b06f40e282e884df37dc2ff86c70f0218aa135c26f04d6396a1eacdc504da36ba0e1c4a70b6e16e40e19042838307047ee43cd806200121dccfb5076f0b2c08643858c6e2fea1c1c59d0b0e009a1b7c31709ce433c22f436d881610e21aec41309c21162002c0051f6d0a6e002829a8693001486e4345800a489a170c00523210a760028658851300148494281800a176a13fc0052089099e002863e82e700140b941e9800a47320e9c0050ba90726002911a834f00148884075800a01d2032c00500c9062600290f482e300148cb4169800a30620b3c00507a905560028c828247001482b4113800a3fd2039c005227500ae0028d2e805300148354027800a14f200ac0050029009627b8b58804307c423a88bd0395007e209801b8996429a004c01f0052051c0898593004e002423485630cba00240b3802a80130014010801f02ce00a40a381130b26009c00386670972199425784a7096a006c3c885710246002411a81550b1a14f4302853f053a425c3b3904b1fa20e0c5d28025222e09fc0498b6300e63fda0aac4b50972001c25784a70f22048c5e686650cba158c3cb8623171a108c0758e3b091900260148021003612d425c8007095e129c3c88123004e044c00f81670b260b4c17080090c4a11b456c923d0cb9002600280290042006c25a84b9000e12bc25387910246044c0b381470cce19945f3858d0a7a14fc0044123800e112c226844f17ce0e145d2401b800a009c0898029003e059c0a380070cce199416984af0cc60b8425a85470246158c3cb853d04ae15ac2c6859508da1da4364815515ba2b640ab817100362b0c3138ba082ab00140898547004e00a40b386650cce051c00f81230ac614f43cb858d004205549158c43047e2e5a0aac1d318a1048e0028113004e00a400f81470b26199c33281230abe14f42c6865c8247009c0898547005200840b385930246312c6448cd50ae2425c12087690ece1b24825865d02ae3f440008bb70706112c1c24123800a001c17082d3004e09640898547005200840b38147095e0b6c09181c9053a15c484b87690ece1b2482581551fa205a45a18bab01260d220b4c005028e09045ad8bbb012614c2091c00705c20b4c01382590226151c01481670b5a054c52b86c906ba1da40f490970a91008600f81670052044c0138007097212bc25384b517b2311c2a380211902425c3b486c9207e2e643cb8cb5076e37dc0a98017169e05ec28d8c27035632c2010c113000e2f640138c47166e007c0b38029028e164c169866305c211a4394855f0ac632c412c8cb5076e2b74334865d0c7a18940648fef15862ecc09191b5063a099c5048a57034e301a00fc1670052044c013801f18c600840bd8c270bd632cc1f385f5193100860038bd90a8e199464086ad212e08d41db87690e2e1b241b7836d168a108c311855d0b6232c200fc00502ce00a40a38113004e008425782db003e05a42a38189187e31642b890970ed21d9c364904b207e3f445ca8bad012605ec00a8c1b1e2e0a045a34189868a310c2b88547212e0a243b48767172606248258606868b3fa42a383b9191e0d143b48b850c8e32421a2d091068a2e5a1dcd0911fd2151c33286ad212e08d43b4871706de108c1a28b9f0c4605ec2ae83dc868b12bc16d8189079905a6003816902f62f2a0b4c007179a0b4c16d81ff068e03b419f8954803f00a40898007003e05ec5e585eb0bea2f8c1f38002803f00a40bd80290226009c3338663003e305c0b485eb236631320b4cc1705ca0b6c7ff8712803f044c014814708d214fc394858f02ce164c0138021068a0ee400f816902ae1b243b4903d0ada) (ReplayFast.packedGroup 6 0x84c31141c3a442488a0e0c83b244222ca010c5390a56072c2db821d0a32072c10e808500fe022c29c85330a560f7c01081c3208610d42dc81eb03810f7e84e84fb09de1a52010c5330a56002401041cb810a01fc04585330a56072c83283df094e12a40109094839708740e5851981f203dc24e41cb8432087425c860505962f5424e82cb00fe022c299830902a613ec0e583f90d1618d40f841cb830e022c0a3814b0d020a0c28c8f0717aa14ac0a3814b0d02061c0c582830396092428c8eef07323c4a302c08500fe022c29c85330cb2043421a81eb0c09196610e807f0a7214cc0048fdd03d612743a283d50d29192e4598407114d16ee29585390b7612e466e4645905e04bc440463f86260c54417463b90be203c01d88a685170c5409783410516233a316c829025e21ba311c87710be229c0c982fd0b62426c8ab453b8a7214cc295853b025e049c31190d322961ffa29fc845025e049c29f88ce8c470bbc0ff831505160d0230bc2fd22ae16c48784613908a455c414461189fa43a2304c66306623f72303c4c52065181625384a91fb9144628885448bb7131487c842a8bab088416445bfa3721e4a2d4c30b039d169e14085a68703105427a83870701169e26e81131f65105e45e87288233105c08c43c38b620f0a1dbc11d023612841db4173854a05ca1aec47706b906f600381bc80bf0c0402f45958522479a2c7c32d0b1d162e101858a8a171354285443b89aa10ea0c0c2a503010e162758c0a83130b5c0c442c38d1a0e1211ec007179506be17a823c834b06bc0d242bd857a0b0a2c9c0f9233105ce1968172839313d40e4458f8426459a2c6c5552401162e17e918a82e30a940b84583984209ea0aec55502b90936003824c83130b940c440fd917a03f407d80148ae30e942068c788ad70cac34781fa800b432400287448ad3200c43b8135008222022abc3030aad0fae18583ea8aaf14e42958149028a071c5a692288a930ac42a24521844244f224ec49d0aae1fe409587b2893b1bc440740f581ea15243e9436390ee173445c41638c2618442904041808204c419c836302c61444165849d0081058e19c81628acb101412445578262049c3dc45418546326a24ec12717aa1ee2079c147029207fc07943d580de06ee207874882d713cc08f40418f660bcc19c85390a6605ac1b1804102561fe437981bb1006155c2f085cd032a20547d88401214201bc21a419589e64512020c041060e0ac4288416b867203d20b1c2b106c5054e1b18694808307fc007c00f048601041b180f4827f194c32a8bce81eb15243d981350fdd010600782b1179e04fc29c852b0a2216e41658235028e00440a280410ca6193412e901b0166108c07a8e9d1d3637f474f85510bfe185c3bf869d0b5a054a07ac5390a5616e4121814702c63b3401f8e5901da09b43e640418a7214ac28885b90596090c0a380111d423b840b191af203618f402080d50fb203d424e854882c716b42b5413f8a220b2c1218147029203ce42183d2801f090c008800f01e60ac41848bcf068a2d5c329864901ea0f4c2a0807901a616fc19f8f191e22373c2d680e30f7d03d62df8ed31d423b8407685ad0f7d03ce1ea824306c6160c07987c9026e223a079c0f3048614e429581450b7203d43df85ad0ae215a207ac5390a5616e409b829510de081c2b28e9a81e7051c09f8145051a0aac0b58137025621bc3d8889d109a0c4411080790b1622041a081930e1a1c3c381879501e603d461a8bed178e0654309861102c505ae0a3813f028a1f343df87af0fde0c44110812f098a1ee403c87c50402064c829816b0e1a1c3c30986110e061e5407980f517da2f1c0ca8163829e058a21ec2210f410f56295853b0c4616345e7865307aa14ac21e81a303950f5629c852b0b720f542068c5287ab14e429585b904860d8c1ea458d84860d8c14682ab0caa163402785bf07ab163c09b87bf0b5a0f522c7c5bf10de42e41ea458d8a5614ec31184dd0c1e043423082cb013e16343f7812b17aa21322c6c1370f921f3426291248b1721bc10088808b0b02ec22c450b89da142a2c1c2ed05de216a2bfc4e30cf915ee0c985778b9a05922b8c7d3040e1efa2b4cedd1c12090474d45198a3215a22b5c85f0f7e0a4c42e4569910a224c14a87cc87ab081c77043d384e6215c103887684e7080c102885e8487052c0a2824305960f4c15782590e5a15a2135c56b04d60f546dd426b84e609ac728456b9d3e09ac6e243d38ad6090c19583d30ae204b43fa457187a615ac1218571064e04b43e245718ad60f4c2728c6907a615ac2b8812d0f9115c63d2879504860c942b8885d22ae22643e68fed0266202a2b8c7a501e2090c1878221240604b43df43d38ad6090c193832506560ca44188853106a138c4178853105214e4299852b0b7217841e985cd0b5a333a2b6c19320a915ae2a28243064e0c94195832910de238c426889d1102223c07884eb07a7088417c83d284870acc12182d3068d15a61568bce897316b42d5886884870acc1a3830504860d3c34984b8848716b412144b98ffe21bc09987be848712c47ee8301060a0acc12142459c323a6c0d48d0884870d3c29c852b002205141218bcf0b72194c0588f151c323a6c6c184b9048a06a440387c91a120494099807b106230744474243979e)) (q (ReplayFast.packedGroup 6 0x10ba133c333028e22bc13388bb09ce0eac451847906b60d5c1b18459107a02ec06084f30a91099e29883ab0666051c45788a308f20d541ad840b107a432c3a2826710c2132c17e842f0e6a1e647e6453189b20eac0a3809f014a31fc444440b87560ccc0a383d3115d0eae2058147075622ec29b88ac881714c42054511985e235225cc35b06ae1442205c3ab11b6102c40d8691092613c4077833311ae421c200850f09ae232c29f84e910920fb460e440b8d2645421d5c3ab028e28cc4568811028e12e441e84ef01e20ccc0a388af09ce16f4200853f081622a225cc147184222243ea8439080213cc1998147115e165444a832f023e1d4413388610b5a12a425c454d899e117a2a5c33309ce13ac40e81d310950eae1d580ef066614c446b88c10fce14ac273812510920a7c05d84d308bd0eae07f80ef0666051c1ad8359115e139c15a88a909a218343ce83aa8a930ef444a43ab828e0eaa2a2c4e708bd150e5e188468a0f13241e08507085d14fe1aa835b06b2133c29f44b9856a22a2199d14b066512a61aa8359099e44a48ab4333856a051c19984a910210cce15a83330706235425c882687071a448894333856a0e0c0a3853b0a860ccc254c8a3095222a2199c2b506662f0c42384a904910cce27583330f4a1afc19184eb09da103c85084a30cf645ac31285c308e245d43a44543828e14ec1aa835b06b2204c40b8811080a2f0c3fd84eb0a7f16ac763453b81de03c429cc81117861fea22fc35b06ae117a286c06700e6068a0a3c5392296051c207850d0262205c3fd84d720dd14e60a382b50fc114ce5ab851906122232295c52b090e120446b452b8fce11e43f4451986aa0d6c215861520b114461998f448a1b049c09587b4893b1b3c2174147828e0dee1aa835906f5051e0a381110ac9051e28684f3093a0d541ac85ab099e0bcc64f879b0d620efc1e384050072204c26c81468a1b0d541ac8841080a0dea25cc4a91191127609885ab093a1f6a254c5ab093b0d541ac84050d110dee17984cf0939099e26c830b06f6099c085449d8b5644a464f445f86661ce422c4437a2ae16c4212c79b0d620f1a208d1d310790f4e27480f106b60d6423d84af07a50ffe1ad83570c4e117a1efc4d90f050f4e39c8362879b136428643ab86e620421c1c4d3099e205a1b9c5ab10010d8e1ad8357017e11621a4c38109ba03dc004871907560eb4007433386b20d6c2d1429ba45e46ba145c1c91c7200da144c4f302d2047a0aec59702b23e940ae8b710336186c013428185de47ba13fc30b021900be346802e84e31dcc3ba8fad0f2a09c20abd19d02ad003e00785a684e7003c21b40fd801e03f2002c00f0009099e00783cc8487003c1c141c5801e07120f4c00f0849074e00783fe839f003c2a941c9801e152a0e1c00f0a990706007829a834f003c1a4401d801e00720b9c00f051105c6007828082d3003c13f4167801e099a0aac00f02e5054e00781e88293003c0e94145801e0722091c00f0b25044e00781a680eb003c03a4101801e05c207ac00f02d103ce007816681bf003c0aa4079801e048a039c00f0225010600780728057003c0154027801e009a00ac00f002900860808cfa8023037c0758dba801f0104008800f01ea00840a4814507d601e41e9400f80420524020814507d603cc00880f502a6008429c852b001e217c2dc8c8682a7140407a91d30d29052e31a900c827f0c847dc40f38022010407984d901ea00840a581450a8a15241848259027e070c83740f381ea22cc0108543001d0046079840f0082004407984d9224503ce02080f50381004602080f50042052c0a2801102a60c24158813f04b100462958539004201042a185b901ea0044007883b10be16b477083d301e60cb43e980d3112602f46f741c3810e073a0e0c1c30381073e29585390042150c2dc841120da12e416580f31dc103d6010854304850106020849d004203d2020c021008203d62ab82428083008403c804110ee03d42a281950a92144418382730c76188a020c339008203d20e1c1c3109a0704910812b0fdd072e1848b568047064c8de40218042008c10e85390a5608642dc81eb185e03d20dac04f09be13f40a3c06f0771008e10e80210396008c8a8821303fe14e429581470b6e073c25c8e8f051600e403e86231ad20bcc322862d03be06d430386e30f36481a145c021043a072c011828b05d60b2c29585390b6e073c8a881ff066613ec1b983630b86229c3258fb086c707fc10e80210396008c29585390b6e073c25c8cdb028a393c690828b05d60c241b191510c7e04bc1ef862d034a223a1efc1cb0a5614e42db81cf0042008c29d853e86c720ec4148613106218fc3cf81a50e210a2e29585390b6e051c0e784b91d1e336c2dd80f703fe3f74836810d061e12fc10983330c12070414581c310990a2e17986450c5a04bc9038193051616fc44e4333897214ac29c85b70a6617847cf83630c8a1734471812f10a5073e0a48145009a16a2011c5390a6614ac0a38149028a04440378ff323a62f542f082cb0b6e008c25c804d039d008e7478d691f3e008c2ba81e30ef1072e10e80210a7214cc2958147039601bc8e98bd50666178410c85b9097215a47478d6903c63e7a0e5c21d039507ae206804f233d072e10c81cb0082158a0e5c1ff0c76) (ReplayFast.packedGroup 6 0x455c100920c86eb045447283451fda22ec09781b510a90d7620e80cd01522f5a1abc5c300e215c21a2c11510420cce19983450ff604b43da4345822214e2199c115104204dc3da42c586aa0d642129206858304542628332857716c43418727078d070608a81c111b2132446842a180ea0eda14fc35506b210da142c82b086e211a13bc79b22ad070626084c3119506a62658518828304540a087f10f6a131408a87f109c2112c1ad83570382189422b81a90fee0d641ad87390b4603c43dd84ff058a0aec160873f0da61e5431282a1017609dc3f38c21028e1f2c3ea86dd242a1f3a13bc66f0c1e02ec31285190f9618dc3e7900f04ee0a341a241a9822a1fc40e086250351070608a87f106ae0d6c0e084570e7213841ac8cb70b4507060e087f706ba1f3c14f80bb05090a7e08a87f109c20d6c1ab82a108b2031414f435d83821fdc08a87f1050a0d743dd812f0faa0c14876435d8176432c3fb42a186b60d6439c85a301e20a7e86587ba850b04543f884e108be03c48e987ba838304543f8835506b60d5c31387cf03821f9c28c87cb06120a9414280bb06ba1ce4399842f085a027c3079134850b089c08a87f1050a0a8419787d5051704bc3dd41c1822a1fc40e087d5025e48543dd411b865e137408d8fb5019612b40e4828b06fd070608a87f10bae1f2c17c84e106b60d6419281c10f7603c4191860d08161eac3ce87550cfa19c42f2850483830c1413941a989c20d6c1ab845709721a7c160917282830a7c05f81410ff60304406832f234105060d4829f028202fc06081c1026e02ec41e83751129070605f8fed0382212442384dd24323fac415803906aa101c1e141c181760c1406083291ade047c25081c11fd6226c03e9148853f05040d4829f073e0d5c1ad84e108b21a7c3ac87390f2a1aa409b835506b20ef4424883d09ba13147f692191fd6211c41580390b620f1a1dec4e1178622b461084c524322224282886105f210048ab8671115216945ab804f0a1a0b2c8998fb4875713fc0a342d18a1a1d1214fc39f053e1fec26283ab104e13fc1ab835b09c2116439f86d30d1e4704168880d0c4a12e416084b500be20221d5c3390a7615121cfc4e101e2131422f41a98282045441088d9035223948e9884f01e204ac27480bf116a0c1408a8b570a9a23421bfc07308c106a627384dd022a06a442780f1025602fc22f88b51fd6013c199c4cf11a1091e273831d0c4e03041ff829104421be20d4c1151842224426e81a90b2a227c19781a30156143408d8fb502d212b414541a9822a234426781151842224417c84e706aa0d6c1ab8359243221c42d881e9116a0c5c14a91570f261e643cd879f0e6e102c35786b10d4a116416283c70682036c0d4824683d313747f58da7008601ca0a3c305065207a20a0c115066620840a08115028e132c2c185191121051e08a8b5706120f2c4484141828e0dfc273835506b6132c0a0437f86aa317a199c14706aa0ccc62f81470666108c225835718fa48c423a437589fa0ef2199c4c109ce0d541ad81418816117c398814083a713041aa835b08ca027c217911f0a09051e1e9811506aa0d640e9884f0ff6138409b84c1107a3fb44238147224e0454203884e828f0d541ad83570e4e1cac39b8735028d0a7e09b881084cf017c04c41d3822a074c8e988e483a704dc8e98bc31175051e22c814181b610ba08ac26703a605042a48531028e0eac08a882709b241fc6d38039013e14441aa835b06b2141a08ac147092613c413381d30a9214c41ab851307ba143c26b83ed06fe205c3a28d5118fa14fc08a87fa84cf074c0a085490756099c23c88c907ba204a133c1d30282152419988e107ba20720e9c3ab08460ccc0e988c30a56074c1998147028223841d584cd0a9214c41aa835b06b230bc46685ab077e1cac5938735111a029c21741d38282074c2748267053e0dd405f87f686eb0eac26680ef08bd0a7e27483ab099a03bc0a3841106e9099e08883ab08f209220e9c1d304ce21020e9c3ab099a05042a48531028e0d541ad835706b211e40e9826710aa0dd43128c2f108e16ac1df87270e6e117406087ba83a7051c5e181d284cf2f0c0a341d38282051c42a883709e2477a0a0c14707560d541ad826709ce074c07784cd08161cc41cf83c108f2151425c842f085a02ec313809f014e183c14f8837028220ca1e0c1470756210414f80bb0a8a11ec3ed439f822209240e9826707561334077840b0e4a14c41aa835708f20e7a0e9c549185e099c0a383ab0782205c0e9884707a61f821e0c3c104ce139c0a383ab06aa0d6c2a580f10aa61c9c39587370e6a155c26c81d31b4e210404f8479085d155e0a383ab06b60d5c40987fb08f2161414f45538a620d541ac91268a97099c27385310a7d0f062a484bf12c1099e2a4814707560ccc133881d0a960f04264855287830ccc0a381d3109603c483f80390a9214c41aa835b06b21a1435883c10aa730bc466426784ce03bc2a48531066630bc29f88cc84cf0ccc13381468a931a4c0a34531828e1a4c20085128823189425c426789d62f0c4254147828e1f540a38333115e099c40880ef075613340518355114611e41ad842f0e62102c45d83d30821102e1ad835909ce1a0a133c3ab0666051c45788a308f20d541ad853104ce1ce439983638996))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43947eb44259266120c497441da262410a06ecd7d1d3203746df44119fee0a5a205c1cd0ac2071a1aec41506b90ba627a840b00120ba2205c60b1ff211c21eec3dd02250ffe317827d03890f7607d91ca80a7014c08743d38b56481a029c0f709be014c1d283e0878f0a941988643061603dc71e8ded03320f060678014852f128c14b43bd8b6a16cc01343b78c8e193c12d424f800e093a1d5c079005200da1b1c36312a60a3c4a3437b870e18e4239437589121214592436385260a54564435d8616128c20e80b502150d6e124840920610d66201903086ab183c917434587ea121401e4333838e02442aa90a285b746541fa42d1880e176a162c29108790b061fa8407007905464bd84851661053e7f98aa08017053c0a8800a857708b400a42a18a4e119a14fc5cd032605943c941d3862e074a145ca0f0c2a28f2123c2470b9615bc2fd42899f9e09ce84c86fa8017002c1394097812e02d2142c4cb240d058e33290208087010c0b1427380861a1a005c0430015091e0218628845f132c30a867284570bf47d741759ede05d47944031861200c20d7c795240e414424a81ae83a70c4c55e41bd86561a3c85740779fb6071c03b822f03790706271916083533f3c7e38280806300c483641a7840a483464f4031865e0a24018875082870c148814141855e0d4a091c325054e0d4a08ac693185d04263468ff0820b083409d409985e608147d8406d80da009a021c043013204cc09a87d51786010c04c813302521eea057c4fd00de02ae20690e8813304543f88099116a04c40214099822a1fc408a804317860494427408f80764562036c41b0455010e03681150086023c46c87f1090e2312047c11500da208426e808f1b4e22d408481a311a20b040a1408f822a01b4410808f020a02bc44887f10156048c427807504e61d14019832f11ca026446e4123811e00e408a806d10421fc426e835506b60d64078812b116a0344612804f11ca21c446882c109d60aea068c68f0a29023e08a806d104213740478feb11690266123889e811f01b408a87f1011e237404c812b109d026608a806d104202ac26e81a6811f04540368821015e22443f880ab09ba023c4728663022a04ac42783370245023e08a806d048e04ac44f9215109d01b6199804300da023c04c80d1090a11fc46d856b11ad03463fb87e70ad611dc3f44099811e02643ea87e708ee1fa414582b90f9e0c441bd87e11f46072c3e087cb040e0a3c0af4099890a0dd2047c08f184203443fb856b0d1e1fa404c847d04910346244847f025a0344425856b10a903461d588c8811f140c0688489011d03463fb87d5025e1eec90c82d10f8205043f04005866e0012036c04300da034423e847f0fb5034606881c11199034628184e3098a16ac1aa835b06b20efc358879b16a619c2036c04300da12141a480d1025a2122068c485026e2f0c456408f826e228a019c4f9082a137407b811d1f6a0ee403c82db006501b603687e1011e03443e081418b6212a2068c04324321f9c24187da811f01b420387e080db3fb43ea81b50515010e0a0834501a201b4162808f008606a488a87c08353010c0d187e109c640bc20187da8087138c04f804303a61f9c0d4836301e21f2c3dd826786ba13e403a811d1f6a01e416b81c922c9074e26e80ab0faa04bc3dd81a789f201d408e82670771010e26284e306b60d647f6804301e21a0c3aa915b0fc1023e162808f025a010e7f684c506aa0d640e98039009a010c0d3828483a73fb42a18feb09ba138c5e1884903a6100c124408f825a0b1404781a9026e20f444484f906120d745ab88a9053e043425282a0853f131401c804d053e2182047c08f06eb04dc456408f898a04b416284e30cea04541ad8359026e308441e8889057206fc90c82f9112a21e4430831d0442064c047869519750b16162884b025a1fa2162cbc3115e04dc3f441c18fd23fb409b88ae80db03441a28141022a237403687f08287045401c804d06ea0b12036c11500da22d40a1887103822f0c42741c1822a0d541ad835901e213ac7f688d1058216c43418727078e00e47f5846509ba027c0e04143822a01b445a8fa30286213c07884eb243201344f481c0828713e40a18329023e033403a406d822a04ac1db884f09f201b444183bd10e20c2c90c804d184a236408384a50352224405482a180ea0a847da807905ae00da1dec2f3062e045410083410e1e1e548ab81b511a1070608a835506b60d6446c81c109390ede08a82930256227c15c884e86c70d6c1ac84cb0d9e0d541ad836286eb16c44384267808601e2068c345028204541ba80d104ce23742b588b484cf0edc457868f0fd204b4133884a876f15ac262835b06b2474c41e80f109ca1a0c3aa87930a0a145c20388611f4622a2068c115076e237408a80d1109e04ac3f840d18c6a0bcc08a90cb201a03440df87450b861fc444f905f1106015c149820520a61c3438786e50f2a079c64f819311a23e8c43843b7876e0dee203837a876f04bc26283b723a6211c1a488490a32072c41943b7919a212c168853311ad0dd61a2837511aa045447284c506aa0d6c1ac83b711762f0c42a80f109ca1a1424f86b10e6a0ef47f5846509ba027c21788da877b045447284c506aa0d6401c804d078e16c443a43b7822a239409b87f6873f) (ReplayFast.packedGroup 6 0x458a2b4c2b306a5158e8bd801a809304dc0244541861601341078fdb0b6e0c2c0cb804d081512660cb83ea809312640968541003645ec00d904706921ff4512840709f2176c185804d0092281c0b981068887110c124407780e2006619680f70616065c026820f00ee006215dc0690575150624c825089f340bc4f3449980360f8c2b5801b042a1404099812d1326138c20385ab08b20dac81784838912092222cc4b1064e0c0c0cb8105217e0e248a482e8884b04cc096899286eb101c817414780aa023200dc01b0ad6051a1acc359121604a447a4359826604b44c543558442126c8df414780360d541ba8359126204cc09689af13fa099c27c82b9150a051c54882c515590dd61aa801b12e204cc09689db1476099c27c82b915c2051c57d82c516550d6600d8bc306b20d54485812911ea006c1fa87a50f2a145c48f921912d610ac2b1893e86b30d54099812d1316138c1fa87a50f561e5436284c50a2e27ac90c8a35090a1164282435580360d541ac8939026604b44db8a0504ce13e415c8a8b028e2a641628ab886b3006c5e1835506b2240409488eb080e138c1ba8915205e0d24212437586b20d5400d8901025223ac20384e3243224cc2b184250bb624a21acc355025a101c271835913c615048174359825a0d5400d813313020c1410d9219229227fc4fb82c50ac627d21aac01b178612641ac8407122613941aa801b0906249c0c982030a2e40bc3cd86e30df600e45be8374890712641ac84071226139400d8355243225dc2b183750bb6251a1acc4e309320d54261840707ea17343d487ab0d421b1416d850506b2469c17c891718422484241824886b3138c1fa87ab0d8a12641aa801b243209248d383590ac60be44a04563809a119410d82af01520d4c16b8555a1ee005224cc01b1786158c1aa849900350f1626186c50d760f1224cc12d080e130c2d5854b13e6150c0c982030f361b8c35886fb00722df45208485205e12641df83670491152e182821b009a48648a485550a95158e271812d06aa130c00d840707ea17343d387a90f561bdc35086c505b6141424280e301da158c4f691a723760be44f2456386420c1410d8c25009a48648a48465143610448d386251fbd1556157910106a50d5600d8555178614042a684e30642144447384070b5645b42e681c1234e258c3d281ff05f20dac3ca88ed02b2413c15683551f51144627185108aab2f0c2aa45618b9a080c0e045578b9a149a2aac12d026614044c984070b56138c19083f50b9a469c0e085270f4a0bac29c81ff06d61e547d48159055a413c16a91b08aa723b409489028a9b23f409489128a97290450982c5143d00f6271803d0ced14ce11485328a93086c8a4454580722df22a1d15713e51506480848913f514e617f82f9130514ce0ac80410a6114be10e8fa8884b10942448485154d0dd61ba8969090625da1d8c96906ce25da00dc01b076214e42008137025e04d4498890b11ea48540378267091a2534019893f019a25ac90781c903fe023222cc40914590576158815c87630ec429942438a5e090a129c5f308b1093e129824e8047080c01141198cca04621e5c47b079506f618081bc849b0cb42a0420d8712065c193820d05c60c0c12642bf85de0afa09fc057027d14fe1898317062a281229dc313062e2aca29cc01b0a6610245814533880e006a296c95502662712274c50109d114ae20389568a33169432844c18526091a25cc4c3098225aa234c21908590f1e1b988ea86d3028c56742db8b5e12e200dc01b026e04bc1b482511216240417983c705b6244a1e3c2f3062613d431a8205193e3ec42d5879b0f3e170c37186a523361a2c1a082cb05ae423c1e388ff009a08647eb43c7a2b200e4083841102190da61b4806f17aa123416b80cd0392459403c439f92a6251c907897686d3006c09b813511ea23ac8e988fd068b138c17991a6861f0bbc234424785e60e7a00dc51904a214ac09689f91446130c00d904714560d241a28a248037288c26184f5089618d41a48a25090a0f1c24c84970936091c1858c25009a041c04f801b0a5a281a123ca230b5619d441c89e70a4a064c8ab82fd0406149c01f87930f36170c2e386b10d421a2c1df830f06d21c0c3018246878f18d481785db13ce281c1858c25009a0f1c20881068a5714641288957125a241c18f84e50a56257c2d585cd234e258c0e082eb05f2246c0ff893b02b20ac40268531887a2db4216452b920e139431a834912b214ac48d830b184a013408387fd0bb624ec296c3c7082114ae3fe902e8a4f0bf41018fb08a332f5424682d7019a14640e490f700f1146628c848d019a2f5418782d70266140427489c71356138c2d585cd0382469c4b181ff05f2266c4dc80411fad14668e9895f09c624b44ab851904ce24ec291c2f9234d14664ab892d23a6257c27188f10a230bfc8d345078b860e841fd44ff80820732274c9cf099b474c21444b9840617e225ac12d144512b6317861f004d090e84482428953193c23842e98c9e0ba224fcfef246e3fbc912449d8c72164224ac029038d124e2ce857d0bc1097e2ae825e849b09340e3447989ee466a239c1cd081616da233c58d2049117e291852c88bb3b1422c8f790bd63dfa22cc5e70be23dea22bc0fb200910f68528090886f167c63c442d82b2)) (q (ReplayFast.packedGroup 6 0xbf41af8459055e19542e485c5128a010c76e426983ce285c0b141e7924a24dc4b785af02c603444be85cd099e0bf41af835882c7058c0f38ff30851079e0b1857504d1058e4ae893712de058c4be85cd013210144b34163926e13344ae82f3040a25bc14e879f0d4a414c3c986e5062609a407b830b009a30942508351066218dc0b1868b058e03c42e181e71c5e24421a8c28d04d225744a8828f0432251421681590c3e10f20b1c28d05e60c4c10283310c6e1a2c2e182bd0e1206442e985d902c6009c10c840a84d325744b789250b5e081c13483510a4a1a541098ee086a309a44ae8925040e25bc2d7834b22f605b413086370a4a2de41098dc084d3257449282ef040e25bc49b819306a23eb4134897d0b9a45b40b28911242a2542134c26923a624421a8c793053909a649b895d124a0bbc4b7811101e210a4134854312f909a649289370326257418982ef040e25bc2d7829d0a4a185c12387930e0605341468237043e251418482590c3e186c0b3895104d200fc323835101e5059e31b81668a8713ac8d3452b9256189c49a44b591de189c47c410d861231fc05481c90219120e4788959014e24ea22cc20307c624da1dbc2b320290d665e1891084bf10f416e825e866f0d645ff833712a10d664bc86f312690cde379892a85c33f8c1b9429d8532257201ac35909060f1400c801b09f2116425a802b8612198c19b802b21961d1480782e1053a05cc01a80c7076e403227cc359037a0f121acc35923a60f121acc483078a006400d80d906b204dc0968a371432282c51184f9058a28d490c852513d616b43478dee89f3030405f8a1886b300641ac4483a42a120a065d0cb0e8a032c03a44e9898a481a25ac1370969120e22c8019026e04b42128a2288d3189415e4459878a00648e98358878b00641e28459026e2c4a22cc019078a04b45e18a3a878b138c00c801b026e04cc09683c5161e288c4e3921515d62ffc2ca80c10c4e1e9c566869f18423f4c58643d19fc6145a1e2cbc3025a0064271801b06b228dc1e28a1917fe165406086270f4e282c34f8c211fa628d21e2c30506ca27ac28b87931f5a0fd42b189fc80932ffc060804886571e9c34f8fd285170c14860411b818202fc50a40f58182189c7e9409d8236019c07a837f00e60b340e481690139006609b80188287081c4f1402b8616013401540198032474c00d812d02860a2c513847f09c2101c27c428b803206f400d80190516138423f812d0656101c23f921c8657130c1e889e485b7101c87c428b837a04b44f784590b5e101c8ab87990f3a1cd424186c5098614141e28497007211945be809f147a0a2c2184143828611a400d80190656308458a8307025a130c0268107000a289c270840705b61412234c143025a00641958019003648648e98a07144e0f2c512432b826619d427441438032006c0de814306550f4620390f923b10cae5e1812d09861164270847f080e43e4295402ba1961d14015810685b71d5c3ca84c30b5619ac30782b108d1050e195821b028509fe181821b0d1e478a08ec4a1015201d408e4029809a0c2c13f8107094e02a40148cc0829f0f4402e4019826e006205ac45701690126313845a8033006c0248019029e06e458d847f080e0b6c29c902f14e114e62468bd5059601bc0268765020d0b6e0248019029e04b4515414f9786006c91d84c3080e053c23f85050eae1e54096854b025a150a0a7c12d1489006602484c30036138c2a480190ad2101c0a7847f0a0a1d547d683f517fe14e20a7c14f080e138c261850107ea17343d487ab0d421b1416d850514da486428f456989c6130c203856908fe04b42828a1523561d5200cc5490092006c90a84e30986101c2b4847f025a14143aa8fad07ea27e4038801909f115a60968a268a93012409685691786138c26184070ade11fc28287551f5a0fd42a4456f803615bc1f18a008adf101c27184c307ea17343d487ab0d421b1416d850513de121490c8a3c8ad31094024454997fe0f8c4fb4425843a048a1b2c3050a9101260248365178604cc4e74365884a11fc270804909862f0c09984070a0a1d547d68bff06c914e67f98a8c884b006c2128133139510965e18049884a006c91d845904a2130c096847f0266101c28287550eae3eb43ca804907ea14e44c04563842a452229cc2151f4e14ae29c8c9e88b304cc096898e823b404c08e44279fe626aa1e1c59513090d9690a89bc809304b45ff8984803701241b283c312ae006c09781bf1215073e08082e7039d0f0e09b801b00920d9409681bf14450e0617782f1133d0d961b283e300350d96024801b037e0d62024c01b1fe6158c024852b06ca006c4838913062e14041c088ff0b62455c3c9879b0f3e3eb435086a500ba189434a84070502081c146920b0bf90e0648384c307a61e4c1288fad009a0c2c612805d020e189403b841086cb15ac29580490036085419385ab08b223fc29283650ad2239a1b2c5170f3a1a8c203891309c640bc17e84c300760f0c0818365013e109c486819f088a0e040b844598036085422c452b803645ec09784e50092006c2b782510a5615d448d902f06921ff22bac20f009a0c2c24c85411fb61674038817703ed15be00d804907c6085419385010a9a16ac22c836b0a2e1e4c7d6916b0b8601c40fc82cf0566) (ReplayFast.packedGroup 6 0x84c0ff8295229a0bb411b81b101e224420d8c1930b5a06c21acd14d05da0d04387823706b20df62d68193035d08de501812b126d06c60d88237034a0e821acc9f10256249211cc4df06a100ce28680328363457411c91d10361040610e80430202086410983e106fa48541d9410184260efc34a804303fe08641ef90b919b60d6414a8a6f16222a8c58e83f705ea455c0c9832102010d6685c840b14f62c441798ab10a760d640c9841b835e1c3a205d0b908160be4267841b0ce21e4c3cf86a506b229bc5518b1d0af62bba20dc2f9099e19c43c9879f1f5a1a941ac8aa3163a468c8f6440b85f2133c33887930f3e3eb4352835915462c748b68a2887ef29bc1fb8b10877f474c1df868f0a2a0efe042818b0432022c0c390b900860f7c124817b08160df4198863700960a0c116855486fb0efc1be8ad288173c4c783839d1e190fde55181930c2d0f8652f8adf1512091c56943df8432149207ac0f50e7619fa1e4d1d516110f1e03e8744877f0a4c14a8ac6877708140f240f589ce03d21d9cad3025628420a9c07109ea054a1d8c2fb22dd0e861018f9c873f3eb4372870308d219e219fc4fb067d0df61488aee86df165c0134153874a15c425e841b02a50d8603784fd081a43a4121909c86b30d048298317157d0d4e2758b34815713ec03880aa86a313d402780f7067f0e9420683e08157177c055433d85260b8219bc40508d50bc6179828f035e48ca170c3171f750b1e267912c857f0cc48fa42ad9dc20cfc78c427d833243da134ca6f00762732047c2f905fe23b2021c08f1466010a11fc3bb076644aa09cc5b10272455a0d9d1ad22ad069e0f89078827332b43cd4101a2d21e4a047c043011e040409c8957224223d407786f3126213cc8e9848d00de103c90a826912e202ec2de894d12da17344b586270cfe134c27384130f4a0dbc2d1837d07420fda09cc1390086023c08091d312be448447886f3125a09a44ad813f85fe139c8d341218ea204844b282d7019a13fa09cc08f008604048e9813900861bcc49c9121242a09a41e38fe3066d04e6890810109e6103c90a85bd027209a45ea82cb05aa48542468205027e06cc47c897305e2483c0d3828d047d09a6207806f091a1e0c06684a500820eaa11fc943206a44fa0d9c0bb09ce469c15b833d20e904fe10288fd073e0bc41b9879f0d4a414c146821902b214ca09cc9530b9a0264202894a820344840808957120e23c426785ab05fe44e44af84eb06be469c2e1892d00e206ea080d12103660bcc89084cf0b56327c3c9879d1f5a1a8c89c84ef081e16f411f88e712262434134813f041e01c4258808d007242cc0818903013e040409c8bff121e1e0c317843504fa054a134c2f3040a15948a3423f824e23f4134916d027d06ce485812711e904fe480812711d504e6482812711dd031e34680c6811f010c04786f30272255c48d892d05fa079c8e9895f228e10144aa41398086023c379811105e606cc48f8931040e16b40c991d312e2173409f894d02ca1b7c386879322f2162c1878fcf0cda005c09c8df70d921b0a0d9c043011e0bcc37991d30366249c48a85cd03ce3ec4202891c83670bcc64f879f0d4a1e74351879b0dc61e4c2d584cf0de6081c11f921517aa490416a82cb05020a3415688eb125600ec081828f0366027c8c48928855b081c0c99179007623bc2bb88fc847f0bcc64f879b0dc61e4c7d685ab09b21bcc279840f242a01bc3c183b90072456419b8938827f1bcc49882b9065e25b43a884e7027d023e021808f12ae247c48582f30b5a049c47a84d9047e24c407884ef081e042403885bd0f0625c44b5896d09d6132c209835f0a0e45da11fc5ad09de103c2de912312d625c4265823b8b9a0d7a047c043011e16ac11f891b125a08ec478803b05fa241c26784ef081e042403885bd12be25641af91570b861e6c1fd86b10742110a11dc08f125a246c2d5852505fa455c3cd86b1120e133c277840f047601c42de835f049225642e1840506ce0fec1d083be847f16ac021808f099e0bcc1e9879b0f3a1b8c35182ad058e23fc48088e7040e00ec08182bf0366027c146814d047e103c038890304ba186c30f81530e910b1e26785ab024e23ac134c0f105e613bc207810900e216f447e88f709d60d7c2e1843507f61e0c1d0826911f10ab68a5804284d3104c8bb408f84d2133c2d585cd011e246c1b08906811f17342d584cf05e60f4c04c91a706be1e6c20084e70dc6243c1ef808e84d314942d582691236257c17e8dab11e200ec8ac829d8dc61e6c7e742698b56133c17983d30f361b8c134808f024e44e447e42698b5608ee26c84ef081e448c2de82490762101413d8f2c811f23fc04788e683cf0814101891a82c7056415691a917c21bf4917413d81b2371a021c163008625bc09e83e311f62f0c8a18071122225f41e485c305c245aa09ec93702c6010c10d896f1786244409e897d09d616ac26791a718d20be417f87a5128a23ec3ca804d0cd6183c157842c827b058c41f8043924a25bc02188fb00760bec26880ef04d225f40f38163042a0c9c2d78bc300e224441918c9f06be1e4c3cd879d0b861b8c35181f9020606441678703036e458c11d91ea8087058c19c80ff027a1adc0f3828b042a0c9c1a9826912fa25bc49285af0fda2f0c4888525099e))) (q (q (ReplayFast.packedGroup 6 0x244c8d6890482a3243c23e89088197032c0a84409921a11dc48743dd817612da0cec90b22ae23fa034c19d00d20ea40238036876713d41d283dc868b001c12c42d9898e130c47a41f383ee07cc2be818882e70d144af40ad815a005200cc2d9023a00a40b983b3025206f400c840911fa468c3d28795098a145c0b188e8881305cc1d9831f037a00646108fed098a102423b80cb12d6468c2b087a508fe2482204c173003213140de84e10812456c3aa8fad23461d5c3ca8fed098a06f4610816309fd10267f684c509c225c48d187ab0d8a14142048248876700640de891323461e943d587950d8a0ecc47384d106e6242a268c8e7055e1344400821b00a2169480a43b389c230847f6890d098a242c23b915a82e70064270844b0a0209441f08c21076604bc4ab851f025e0c241ba891b009a041c13e8172876714041f08019098a094461084e1120e242c1d9890c80330064096850d037a04cc4c984c523461e943ca816309d1143600c81bd1fda0f1200cc137025a14041f08019144513fe270897101960dd4493406b80d6005222cc66309f643fa01ec957007a257a1adc35b025a04a447c42d985b2116408e802909fe04b409485190a1914ce0288a308a33086c18088f91fda0134083911d055e46340ac843c8a1b13fc0968129063e248c47c8fed12da1584286451180ae28c2286c1bd12f50fee1ac83fa89ff13fc7f6835b931e04cc48742d98a1a116408e8029025a006c7f6812906b623dc20582d90a5d0d6e096801b1fda04a42b588fd22da1eac36284e506b5143622c811d0052006c262856b1fda49141fa87a50f2a145c0b1850884e7064c10182730a2d141e00c895a89f300d44b6441d89be07ac027841c88b3116401484f909fe04bc26644ff806a243a27cc459005213e409781cb0252272a27cca27039604d44c744e98a2e25fa268c8e71f9e23fa22cc02908b108ee2d682fd0475116622c801a899b00d44ad4485840a080c4f343d397fe189c06283d288ff1e540b1447585ae11ae0288fd688d313841ba43f7898a145c20490f8823b04744948029025a27d21a8c351021d0476234802908d624042728475003624c449a84c3080e04a40de88eb1272308408e902f0a0a24543aa83651f5a0fda23ac46b120204a47f688ea88d713e40e5844288d311a40148901025e24b2234c0350052116628083e0888704b4099898087c3072c21442db840e2652015c2db06e500a6015802907c22f0c54143e188862f0c1f044439786072c4d5813312590f864968019153900a68e98bc3005200ac56a83f50f4a1e5449d83c50a2e29547d181331371052e2e1814a80c744340c74029a3a600ac0318bc3088623c40e5895704ce256c4af802908b2246a01ec91b0642079c1f040299842072c83989570a02099c28f895b005225242e684070c4e00f222cd1570f2648547d68344888713141e281cb139e0fd43d586c50396273c27184430a0a12244e2444388122712031c02b00c60f142168bc30a22255a1a2cbff1291018e0158133085a0c845e184c705fe138c20683450b8619f43d287950ce2169427e806f213a161c07c90891f9e246c08c8062885b2f0c4af440b801222f2065c47f08ee25da015c0cb005604dc49443fd8b8602ba1a2c06f0c21032e8e9802b01960f144a38345127d0f8627185cd0b5e4312065c135005606d409b88ec8057032c1f0801b026a0ff4015803511d50ff61e288eb126224d449c8c210986138408e84070a0a1d547d6805d242a14aa1fbcbff12550f860e580cb026a04dc475411d823a11fc2428ab4823b24cc23b89348197474c08e402b819600aa0b2c035026a23f208ec135026e047447e84c505e6099c61081cb12f625dc4b8840709c211dc87c8c9e823b04d409b816509c60bcc1f0801b07ee00a488a811d18490fde8d388f487c301441fa87a50f2a146427443bf80a201bc20682190119059609a813702ca249c47e82671842072c4bd8977077e25c20b2c135026e059447482671842248c4909215091a0f8448c416582ca0ff46108137242a123405d85cd0036064c10082ef062615fc3d287a70f521eb43ca869f0dd21a948ab81e520a625344b683f712d50ff600d8135026e23d48ab87931f5a017490a84b482cb064c10082ef026a04dc0da806f09fa103487492150b8623bc0b287930a2d0fde1368b8087c302ec3138bff07a71cec5c043bf89c211dc1ba43bd8c62475a1d9c4770743101c87c83d286fb25444be862712f10a7617a831f036109e627580c50c4e09e211bc18903e900860108d788203087410c829d00de08dc569829d14de040417c81ff0e8a2c740da8ff3242a27345518aef053e3f3a14ec2190539046690b811907790a76109829c867f0be48fe429d820208dc56982f914de2a8c14e8a2903fe03c418f81b10b5a0cfc0c386950c3a2c7214ec5ad0072013c8ac829d13990cfe3318101085203dc26f833f03450d661d284db203e4214821433b85f21e541fe406388ea018a11bc237067604040da89bb0262251219dc2370766251211bc219046e3fcc11b810103fe0d64147837d036a0cea1bed21514cd0cee19d828f05da0df40d880ef242a270a1bed21524110d660da8359134a04c4492435985da0d64189905306fa1c3a1acc9b5026224da11bc1ff0432084c1ac8295124a) (ReplayFast.packedGroup 6 0x144106403d8032046409488ec806b24340978958805706d4005401b91fe04bc48d400b80160344005802b09ca044400d8035007a13e41ad897b07c6006449a8523128500f6005805907c6016401a854b0056139400c803d127e251c08e8323080e45b42b087ab122e1b1490c850508ee250201ec0350a96002c015803d126225c417c823b04f2247c8af894c807b01640058035007a017449c892709fe1514139405d8056139401a82f900ba469c48a81b312550176212800a807b0164005802b006a457c90c804d007a119404f805d003e25da02ec0350a9613948d184070f5605cc86c4059805604a401a854b0016139447e88f500b2017423f88ec80bb08542d591d905f21e4c1af8fad0b862ffc477807100b714ec8a44059803223ac04791a6807b24e449583d31265002e005802b022200d4280812f0852255c2668059066a016c07b8197009a0c2c107803d020e093c49d4059806a00ac0978957080e130c26681110a0210a400580f1003224b449d831f007a079c48d82f5032616bc27d8c9f0a4e0cec3c985c30eea0afc0eb8948801700ac08880350a0204bc2148957099a257c005805900b7246c201918080b313340158035243201dc4a483d312b1002e01a802b025e257c0888501085200d400c893b125a00ac1918957098613343e884e501e20be401e891b2436064c2d887930f360d7c35e8fad0e061b8c2e885cf180e08941118059022e11440618453205e1a0c11f83a3001606da02cc19300b2016c0ee800b0c2d00f6026830b2432041c4ac809f003d00ae015821d0056084c00d8035007a01748e9819c80bb00f401a805d0056006c90c80671216243c47f84e102a20dd2033c745078e019c1bf403d806a046402e802b0036027425c803d12161024480891324760b0201ec1ff003600d4085803d12da4854091403d807a0bb400d80350272050c28191470195050e01a801b091a485405d81b908d20f7209cc933126a11dc0a1410b803614e204ec035023201740159219007a027448588ff1202244c29f8560813b486401e81ff006a140404e81b90216048c0a792410d2a0f7c0c985b1048e04e466d81a50c2d053e493891b0a0e2462091c97112ae141c4a6410b806a053c49c405d84a23fcc01581ff05be00d416c83eb02ca0c842e681c08057006c01a810b0972017401583051786242c487840909c20a2c86084070a0a1d547d68123120a2ffc3478912851700d400d8bc3121e1384204890d12160b4408c417385f200d40b98477234e24ca015c0350216006c145890b121e102447384e100550a2e5e1805d806a042c00d805d033b242c48789070812050e27083a080bb3fcc085805d23a6050a0b9c03509ea25aa0a1c0350232006424692150176050c841911480bb474c02e410b821605cc7f9834d24320c14145868f006a006c0ce434d82163fcc01a88e70036243c270890b02a200aa0b9c10b003600d42808ff31216243c214921911fe100c12441438a4a140434a801b006a0f7428b85ad0f263b847d6820702e5042e00d80350232042c485890f120213840a191d90f361b8c1a682f9234e239c8738912869b0bdc8d389130d1e0d341d888fe828700d40858901121604642808429120e486418982ed028623fc2d78525185a06c4123410b9786474c00d805d09ba02742468bd5201e0b2c039810a829f00d40a78930807b00d401e892c80bb00d41f5840700b911f64ad813511f10fae47a813512ad059601a816512bd05ce0b984cc87bb249c491891b0abe246216fd1d304a10b6647581351259067648791490339053e00d8035125a2454295814e8373006c01a893512b6248c27c81d3129e064c2d8820105e1046600c80291205017616c801b006a094402e81350a5a13340dc84d10a0a1d547d6921502e5017612882d9003600d447e88f911e623c4271847d0a0a1d547d6921500b903ce3ca86b905fe200408185a500724052015c4c7005501ae27d8051081a136c90b83dd0f4616cc03580f321d217640e2811905be0fc213cc5cd044203c4863827903be28820f0c21907d5075e35e831f01e2088430c870303ae07842fc455585e644ba201c4e108051076206841c899b006c26643bb86260eea024c4e7009115462659152890b0bb424244f9803613e21eec4db07b912e625c804285b300d416c4499860a458a1a9c4e506a5083e10784988a9713140214549823a2a2200cc235003109f6022827c875703341d541578aa2055a1fbc4e107ed0fee27d83a509b610341ee806b07f514ee16790bc8a3b14ec68081ad0a3914ee72087431d99100e201847d205d121618891368743130c1d04143890a050a28cc5ab14d50fde23e83f68a0f0bb414782e0803f11dc00f44f588ee176a16dc20505b5017609a84f500ba23f2126c507003600d423f824d0a02143447f890f121610a420384e118421024817450d846a3fcc00c4507846a006423f85011fe60f8227ac135026e12d447e44d1891211f44ad419d806a06721a2c345238512de7f98028849b1394094812d025e093448d88f10396308400d8957162a0dd2126c1bd025e04b411a847f096e072c610801912ae257c4ac801b2436141c3c983d30e6e2524152824c896f11fc088825088ff08d418082af22c600621eec0fb08321162126c227049a0f74601419d833a)) (q (ReplayFast.packedGroup 6 0x25fc2798059133623a402f90b70d26268428783cb058a128c4d191871331017e02f899b00b30bcc20189a7007a25fc0b98ff3132a0b6c2e682b5133e01644ce432b89ce0cac517405f932e00f44bf81730d26017a201c03d23a625fa01ec17308061a344d384eb0d26266c17990a1081e0ad425f899f0b56469c1af803d1329100e8898172845708ac10643fd8b5a267a1fdc5ab0b5a27aa1fbc351058a15221fac323090e0b7a1f5c221014241c20adc0a9204d01b60ad806c84a7094c22e85ed0bea3e5a1f0c27306e609421bec3df04df0bcc896400184da17fc137862b00024412005c00b06f90f7e005914c87bb002c7c643c980160f22080c00b0201010e005804284d3002c13440b7801602da1e9c00b16f10f460059212878f002c90843c5801648121e1c00b21710ede00591b6876b002c84643a98016417a1d3c00b15fd0e8e00589108743002c492437f801629421bac00b14050da6005893686c7002c245435b80162cba1a8c00b152d0d3600589c28697002c563433b80162be2191c00b15e90bb60058aee85d7002c58042e980162ca2173c00b147d0b8e005897485bf002c57e42d980162c5a169c00b156d0b460058b328583002c53f429d8016290a145c00b13bd09e60058b1884e7002c4c84251801628e2127c00b143909360058a10848f002c51442458016257211fc00b162108be0058b08844b002c52f422380162b7a10dc00b128908360058ae283fb002c57241f980162b4a0f3c00b15cd075e0058978839b002c4a841c1801625f20dfc00b11f506e60058966836f002c53341ab801627c20d0c00b14f506760058a6e82f7002c53e4173801626920b2c00b1399054600589e0829f002c4e941438016276209cc00b137504de00589dc826b002c5584133801626d2097c00b157504b60058aa28253002c58e41238016291a08ec00b165904660058abe8217002c54040f980162c7a065c00b15b503160058aaa815f002c53b4073881e427a033c4050b5e1494796405d8cca199c013405b83fe09140d581ad19e101662028fb08053031435e869b005100f62e19140806b03c414e4033a29e43a2015c00b14be057c53e40298c32007e8ed82748037132c30a87330f2a12bc21983b5045d00662d685188017006409a812f026e002c00f83170052239c00d870d1f5a0ff42bf401b803204d40148137025e239c00d88f9037e23ac28688ed057223bc10284848053002c0da800b16ae0b4c0d1801b003204dc0978072803f006c0058019026e04bc09a801f11fa244c4bd81cb034600cc15c8947013e25dc4a983630aa1006e0058019026e0ce4280806708523e8c01a801a803300ac5e1801f003204a40998913005200ac193800b01fe00f42848fcf0f263eb402c835b0566458c166805b015e0c741ab857e80b718f464b4059803203fc02e803d8052082c015c029003204cc07f85010852019c0df847c805300ac5e1801901fe04a40998901005600a400583f50f4a1e544008fcf0b4a048c284402b803204cc07f803d0a0210a403380f9125a00a400583f50f4a1e5421581188053006409980ff003e10b42a640198056032c00c802900b22f0c085405980160164126402997860064005805b025a0854014835b023a48fc16281171319047619382a90c7a45241668c968053016c096801f13260064014805d806a142202dc01900b606fc03388f880b7239c00f88fd05f2002c00c84c500b60d6c02e88e90b5a0d5c1af405d80b60d6c11a8019042a002c19380510606065c1c490bf22be0b8c174405b803e23f4473832309c60be400c8215098a112c01488e90b5a145c1af87930b863eb433d807100b612d2014c38922be0a3408e4019803204b409c802900b904e65e182f9003204b400f83c50886007c4c984e3098a31a43d287950ce213a42d2812380a2023e10d83b680330064475803d1786023c47380f10016007c47e84e30642131463485cd04761e941af85090b4a014410d8303202a073415481910baa23ba065c02b0a0210a4213802b003e273c27188f1098a14b42448454805700ac1f1802b1fe6002c7d180cb025a279c0d18b5705a600d411c8a268197002c7d1801b120e2d5c16782eb0596048c01584c50b5a0d7c2e1807103f205ec0fe402b819600ac0058fa30286048c00f9047098a04e409689e707a231a20a1c92d025a27e209cc92d120e08ec48d4123803e28ac096895e823b0474477852111cd047609683c28233256c2058958822f102c17380fc803f045c00f80d10a020f84005401f803e04641a580288233007c08c812f026e240a08cc01f01a2281c096893a822f007c25b40538cc613ec2068052803f474c00f80d104a1007e8e9801f025e04dc0058fa311fe068c331803500e708e4487403587ee092200fc00b003e00d4007c63509ee03dc3318415034211b41d383a9001e01cc2c38b392045025e11c81a2806b007c31a84f7001608d401a84df009e03dc0f5809722fa408c8428b38806b007c00584df0cc60d4200fd1d30016013c035800b01a2068c04f8035025a289c00f8a24806b00d400f895a812f025c22c410b8aa604cc096898281973fb400540c396ae10a2057c129247d0276241836900ef028405289c880d701ac1fd4067801602bc27e840d00de166c84e405d8a0210a423f898280b3) (ReplayFast.packedGroup 6 0x99e20c801484cb03641e98dc084bf0734147821a834f07e413c81a7025109261b38048846f16b403c41bd83560bf41f18375040610947f680d1049e094409184cf006d05060de8375043a0c9c0a041bd83561094127820318420b9c17e84cb006e06f4091422f985e010a053c4a30955017e02f81bf0436029c171405f87ba017c09c4223944e04944e540498092092210ac4f70e02127c04d80d283e7001421441d386d204ac1ba41b984d208fa0dac2f305fa06720a4c335029208da036c30901ee089c71e864308f2012c2c485a1095a01b412c41a78b2a0bb209fc51d01da04fa032c05d00c906661129157044505a61538327042a0d1c167858e829f06fc1d081c1079e3f3a0a5ced50bca3b5a050c0ff0206028406e413f80b6473a06ec24d024a04e204ec4d7074a1baa008c0dd002235b40728d7880ef027403b89b8800315e400040cb85260a541a540c583f20b6416282ec815f02bc0968321025102be18b83130231028e162834c80eb0da41fb82d280bf028c10640378b5a0a7c3384005978600dc02f819d000a01d40b281cb04ce48548e9823f04f20bb40d9812880eb017c5e18037033a0bf47f9812d00ce3f3c3c991d3242a04a42bd82ec80bf01d4057805f018a3f3c09887931f5a075c8d191d30381031602f80370189017e01b8bc31fe6019c90a807505e6017c145834d23a605441708293037d017e00281cb1842017c26584cf05d1017e00280cb006e2f0c7f98067015e0c4c90a805f0b5a01d41798671014a1e4c1d38fad2346474c175405f85e608d402f81b70396032c1e181a105260b1a065c14f037d02be00280371fe60dfc057813303960da409a84cf014a48541a840af9fe602ba03ac0cb00ea0014133813105720d3405284cb10ce045c09b40cb80ea16b4002826705e62f0c7f9803700ce06fc1b480ef09a63f3c1898193225a1e4c38186e5057207342bd82650382052c1dd4075806e0e840028235006e099c098805e800b00148e98074817716b4098813302720a5403cc3130326106c187407582022f0c7f9803700ce1a540da83611dc216b4065803c800b04045e18ff3006e019c1e18525000a1a547704045834e0592002cbc31fe600dc03383c30a4a010c0808045000a35fa022c10101d23b3201bcff317860efc8e981f3006e01e403a81b9008500de03c8bc31fe60efc8e981f300ea00dc022848d02d20ea402180bb026206640e94075825a08fc0948279027e059201bc3bf091a086401b8159060e024412f81c6806f0c1c049821900ea00dc00a41f38a7201e613e80790919074e43382f3225a16ac0988142837304c40d3c2f310ce04cc0a18139040a0c4c2d5829522590666149834c832b08647f0417382e6262c0988a2282eb069c3b04173825605ca07acb0d15d62c4c07a8b0e82e704944e340378332011401b83af08e5053e0e5804281f30814098813280cf019c0ce820506fd03361b482030741032e0ce80c582620e8205dc205026602be098836880cf080c103812c80b305fc0f94049a3a6019c02c80cb009202ec03380310b9a0c4c10282f3015e0d043868fad0cfa468c062849106821c3c3ca8299225a16b453a8a7309ae1e0a057c0cb00920bcc05d80670062173490a8313040a13cc1498295158629942d682710bf210042de8af1099619c4057879304ce3eb48d18af28197012490a8067224202bc0339121009200c4189820501960bcc1a0870f0f2a0a640ca89d0819704c402440c5881e019a05dc067009202ec89089d5026225a205dc0c513aa29e490a8af70092134c05d40c5818a019c0188a790326485457b8049062608140e58add0b5a0bc2062ca79242a2bdc0248b21099e02ee0528968809348540338bc312aa00c458585cd091a1bcc05d80cd0092135c1b081c3091d01260338bc3081e123458580310b9a255405d909f160a452c4e280a300de2c0c26487830092129417f879b0f3a1b8c35183b1020629a401c83aa8177103c57484f3160e03d42de8b04815f0a4c09889be80cf019c7f980c4814b16b417e8311040e0292033d21506460c64033814f178608bc10280bb015e064c2d682f10196072c0dc84c101f102ee033814f178608bc1798205242a0c8c18c8c251f4612fc07c81b90b560296149912c80cf2f0c1178131037101265818373138900c65e186f3006201248e980a5157224cc54f8ab500ce48545494067862e0a4c5ff87ad0d4a04c41408067136102962798073881e16f2024c0310de601240398a9e80cf4484526404980621bcc207914b213e26c409889328063029402491d30062019c29e804280cf0294379914b081e06540988423135e26b42d5848706ce10140ba40318de624d40e9806713664484527803105021c3c0da879505322aba018c293052a2a540188a8680cf1bcc09889348093474c0248059832a010a024c0a50de60124098914b136d0126052847b091a02ec2259215081e104c21186f3009204c44d4836d22422a4413d805902e60d9c03340a5a42a12348e980a50de62a344968aa50656471c550432b8de6065454e84cb125a099c4d582ff01460dcc3ce86a3020600e401d806f2142292c25283aa814b1bcc4968a83014a2a34148855082e72aa45478a9b09ce104c313845b145d01665248a4f018229245278a4d0c4e0caa01ec173007a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e44ed8131008501e603184f301060f32022c0170642173402280f500f1020e03184d909e6022404183b881eb018c27981ff05e609c42fc8401079901e6031804509b21734190801709e6087410c81ff14d60bf413885f9080216f43c18043242a03d2022c017043a08640ff804514d6271c17d80ef032617342698fcf006e1e4c57582ab065e0662022c5cd0642018c00b84f3043207fc1c082710bf2100402185bd026200f44eb84cb242a00dc4e04017843a08640ff814102ae011451189eb13160e040c985cd064206a4138807909a6082414481310bee00dc00b85471b41011610e821903fe01140868a6a82af087451d89db024e2c4a0a0d14b00c504360c985cd22d61e943ca873d01e20c8417e823b067e162c37d82c90cda042626580170c02055a019c033021207740ec8db68213349c0ed8d2a806736bc6e181e31a5100be1738167028227b4103802f14820c5c0868a0d05ea0b9c2d6807913fe04241a0826f0e1a124426784ef081e01c47d68033146904260868a0d052a243203cc5ad040e0c5c0c98079035e057c3d2849b18d100be173802f021227fa017c2e7001e1a340dc85c3005e18cc2078174837306e451282e70d1a13c45f98a35013309a404c41b987060b9a0a0c2e7224226340a08166821b0b9c086816794662892086c2e70282263426c810c828304c4486410184d2451a054cf51046e3cb2031c29f099605040dc82ef067204040318227059e108c10c81ff00860f0c05480050f321e6c39a86e3054a084c1be812b016e03b4073825106ea0c242c5814d04b2183c30f861b0862059c24b91a7024506e60a0821902ab001405d414184320b8410c82cf07860a7c26582fd0ce21e6c371852509760404031822703fe050410e812d03e60cb418490d7054a05541a2414184320b3c1e1829f09960bf4338879b0dc645640a0821d0371050600281010432095c0a0824684af04041848219059e0f0c14f84cb05fa19c43cd86e30b16053402187990e6a018c11d821d044e04a4151800f04b20c4c12b4063843a018c1788005048d0bc603182cf05e20014127829300850bc610c82cf00c607fc14f84cb000a0fec1da826e80c7086414f82cf043a018c18880450a4a0f0c265823b02520bc40214313813e183c8c1827885e30bb405e81110846003c178431180c6087414f8213025a0d4426580a506d10bc628f80d91bcd018e10e821900c6067213bc6e304ed0b8610e819c859f08740f981cb02010a7e080821d000a0b3c17082d903960a7a170c21d05c20402167c21d02020b3c170cc2103e50b3e00282d9008a0b9a163c2ff05fa00f215ec00502f60b9c16882fd0a8608ec1748fed00490ae6104836a853f04dc09382e68533111420a91091b5109f610c827c80930e6c024428587320122131c4810091097e1ca804884b70e4c024425587220122120c38f009108de1c6804884670e2c024422b873a01220a0cbc3028101de03b8482842b0bdc1f541fba22600120d8c55921dd00c6018800483330c841cf415f85fa06c2090c31105e1032e10c8120818b036c0738dc880db0e5c024400f87ca003a029c3a3026209ca020c0cb04bd00ae0628244801f45ec00740258996134c09b400f80820bcc00283df004a00ac12683a306ea0a54102813120a6057c139870f05ce1e54007829904a100ae0028041005615ac0228053085101160958042808300ac0028025020213dc2b58635048e07e4122804508f2010416c861508561e643cd87350d6204940b28053047e16ac19b8048808342d420a80cf08da01041f983e7011901162b58245004a00140628349085100ae015856b000a091c033812d033a16b4078831f032600940fc833f0dce00d4122819905da03141108117069201b402241998ad6091401281f9000a18d419884790556170c21482bd06921e8416c402b800a00ac05dc1ab00c704ac1d0402b8332009400283df0402064c03182630b5a0bc410d80cb0055018e01281990402018c1a581cd052a00aa031c00507be00940cc81930402040431a833108f20aac05d85ad00c61b7c3c9858b0df6414400b82411ace04ac12640638b860bcc37282bd07761c0c0b08c2d19a2018a0e2c035046d066600281d28177001401281d30056086c11b83a0805700141ef856b036a0d043878795004a00ac11281990456003c05d402b8ad606d41a0870f0f2a0a640128237026200ac201800f03410096158802481530a641e1828505d1009631a80a906ee13dc34582cb004a0b5412d8653238a095c16b917b07ca18bc2b581f3204e0714013823302b214920e2c479070e0dec10a849c815300941ff406d85fe15b47e74025a2f60f942b58005085200941f28005081a02a431a806d0822309429281fa815300941f280050ad610a40438635203a0f94002806d0152104438340258c6a00940e285d90ba612b432e41c58c6a00941f28479000a18bc32e861f04aa05147fb807f06f641f2012c02509ee18d432981c50d16061491741c58c5e07120fdc62f09ee18d40e2868b05aa0b2c16b855b04660dba0e2c599038900963178635004a07ec16a82cb038a156c3204281890e0122009c013089e11346e242539b7a004c2288ebc822b0454021414b84a611740a5845d0bd217bc76d40d781ae1d4c06a427d80821252134c4050091) (ReplayFast.packedGroup 6 0xf44d5808b139d01f603f801700c613c434682c301322fcc06c80b900f90226092807e804b009406b807f002e08640318141007a260c2d6882d21f600ba012c0d7002e087410c8063004a279c4c384d903961d3c17e8a230112448c51584e7234e046a012c23501ae005c10c806301820b0c179811f007a264c2d6831709ce084c4c0819318d21b843d2873d0f2a00942c586710212414208fc11f00c5030600b807f0562018c0ff80c1023f02143a740c185e6112c06c89850526030419e8dcf0d1a264a06bc0d7026201fa06bc017043a08644f380d71456139c7e787931f5a31a408dc21313f1035e10e8017089601fc031868d0586026406c811b002e00bc03184f1043a08644f385ad17e61494511827b0492375a062c2b500c5026629b8062811716b4086407f8332018a03cc01704320062018c0ef1e7d006600c83fb024e044200bd1d30116018c15a804300de00c403c8219087206ec2e18099002e04c41fe407980c6103c03c80c50062018c0ff91d300de0ad403f878305fe006421a80170b8609a47d8407f80c6474c15a81870062086403185250032010c00b82691e0e03840738de11b2601fc04980d6818b474c10e8063043200f401889cf056a271c13485568117103c031407d843a0864031852500fa01fc04289650e9605cc045818704d203146c9407d8432018c00c812b02620fec4b2816b00fa0b2c0838111807a16bc1fe4019843a086400c4105805e03fe092812b139103ce6cd80e71e19036e6e980e11dd5031e07380e901b6372a051c3c30a4a019c770405f824a0912014c52507863b8200fc00504e6007c0b2812b037d007e10e801e804b1e548fd82c8803f0344014828d02a2007c0998bc304e645b43d28fad0f2a028c09c8fa905aa017c63081630c420092051c0c7069a0a440df402981e60544063834d003e04cc01482b7044204e41578fa922da150c16b8fad028611ac02f4029805204e40a884eb0222031c1a6801f026606fc08f82f918d203c418c87a50f4e1eac16486f70d8209d40ef8384805300a416a811102a2031c1a6801f02660c64157834f22da1e9c7d686f700be06fc08f827502c205646308653031d017e16582d5007a0b1c07f402980523ea409c4029837e054400f8133018e0d3411a82f9006a017c2a18142803f031c1a68327043a041405187930f3e1af434d8211027208847f983c704e60c6c3848191005205440df8291023e007c1c24029820a031c1a68211027208847f983c701461e7c139831b0e1206443c9821d064e1a3c007834f05160a34014410585f20b1c08281388147031c1a6813b007a42fc0df81050d1e04e401a815123b2028c0a1413b8b5a327c3388143004a087409d80c7069a04e402f81be81e72f0c13940c7818e05a409940c780c603cc0a6803d1786031a0a6c30300c64522063c193040616b4139831f018d03fe2d686df0f26162c8c9866c818f0f1c19f87a522da031a079cfa7027103be02482371ec501060208157048902861e980a1001e048a050c0ff01e603fc0f98063049e0c7417f84d301de053c1268103044209441f087930f321e7438186af0d46064410a80a1029a00e401d90f306d5053e07f81f31f5218841578327245e0dd40a68159057103ce002811f024a036c07181f3006a0c04002802f049e0bfc26983d300c6003c157812322c60dd401b836b01e6053c3d2825107c231a43cc84970e6a09242174037840600da0a7c06308ea3ea209bcfed009a0cca08fc34d017a09ca08ac22901a5040e01a809500bf07cc02f81250146031e06881508147165408b828a80bf07cc00280d10246165408b829c806b07cc01a809500be04dc0928005005d025600280dc80bf028c0928005058a093a01ac05f024206fc0e682e304360c7407784d305ee08842a8861508561e4c3cc879d0e061abc35181910496040c0a681a500720e841818528804314d404a918e8017002c08a81d70086031c01a81cd17fe1eac36080210746186402b821d0a65008619484fd0042047a01ad15f0017045402183a11fda2f0c0df83a309a6031c005816904760da2005c115018e19d45e183a300863fb4005814e8043010c08a8005043a3fb40cb80d907463e9c0df85c1074205a410d8369019a05d401a8039054e00820cbc303000a08748a480d8816b065c1968fcb016904860d480c70d1a08ba063c0c7035207041d0812101a20da41d18245040207740e2821a83bb0e8c0218127039606fa090c3a3008603441228127037e072c1d082070b5a018c19a800f03ae086c0908cc50399048618a8221051e0484242819100521c320e0c1a9018e06e602183a3107e091409381bf0616030a063c1a9000a1d1402184d722460fb406341a98382066615a804282eb064c101828882bf0b2c870415780820bb414881f881eb381407a8e0104be381c70781570cae37f20abce0501ea380412f8e071c1e1934706817f1bea09b42108e0501ea380412f8e07046e37fc707864d1c1a11340d884230db2400c076836281eb03d400183e702ae07c41f4857102be381c7028e0f0cae37f40b3c0ed0085055e07a800307ce382c702858102ae381a0afc0f500060f9c7058e0502af01246ff8b650bc6382207ace05047a2f24036822b1bfe2cec7034083808601160958250802f087400b80451626)) (q (ReplayFast.packedGroup 6 0x10348be8ec9210a17a4771400b8012005c01b8043048a00fc00583a1040e048433a86951dc63b642f4840d1d91002e0218fa3001500fe021800b1f46170c01b824505e6002c021804f000a0e8c18a83a1040e16b409084eb06be1ddc265840106b20b8a01bc00b1fda010a005c00b003e00141d1812109a607cc192816905520da411d81950741004e2f5835e8017004c090800b0cea001a009c01f0242073401b8013074100de26982ff008600141d185ad006e0d7c1ab83688027134c17f8121000a0e8c0078007002616941af85c30b9a443c1b4401380860144007808f000d00260bf80088023073c8a18006801300240028185002206e441f80b7002e0c2c0268fa3066500460c280090b3206340088007060609f400b8137069e0e240ca80bf0ca60b5c9178493038e00d4043807b0a36106421a843e8023012c0f0915f03e500260088515031a004c00880170012112405d872100ce028c75f840d1da6095476440098026004400b803f019e18f4004811302dd002600b80a3001207ca01fc0130022001400b908b01aa03ec116809b007e0b2c19680a3204607ca01fc005031a004c00885970b32061400b828301e6192407e804100ca01640c4830d00f600fc0d1846119a20f0c08780a48083005c05181f322121072009c0110b2e06342cc8005002e004c0038675001e048402283d301b2019c6e78335029240ac0ab40138a2a00460c68185002e194c32680c1019a00448738fed093207a403c83c30a4a36a4021807500620af41408ecd1d0a076c7c44011831a193406080cd0ca6165c2cc8005002e1a5433a800f02421c841e980d90026019c0a4823103920cd400880408027005c1358013074d0106326865305420fc41bc81b100fe12cc0314011800a063432680c1019a1a5400780d907a619d409080f70b2e166416682dd0022072402e82a12016010408d8dcc80bb005c0a481ef00ce3e6413583f51b7d004616e82cd00ba005c22b87bd0022052403340cd800a0a1c21286950662003c141822d01a90306326818d002e03040f983251f55030600f864d0ca6165c2cc805d031a0614002811f0266049c0f98079006a0304081812501ba0f0c29280a1230903060028043019a002c06084db0765049e00f8005024d04ce002801704d6049e12781250399047e00280d91fee097414c80348237005c6dd8cef035a372c13182c081af081406b41158566001a087c0170559017e02f82468213486405240fd84ba422c14d40f38c6245fa06fc1cb005502ee00b8c03057607b2052c245010209e2048c005018a0c3c0d54083802e0f5a015c0050105009600280968013045c20e40078d2a00140158009085210340f5810f004a08e4172800703c1009600283d301b201146f185ed0bea37c46f58493030a083a004c025033a04a401580170b5a12c40f981eb001247e4096806723c90026122840d09be013c3d180090396054c0d34025805600140488025040e02ea04bc12b035500962068017187a30ec02281f309be0092048c02b002e019c61e8045012e07ca022c005002e0f4c09e4025809e0092015c005008600ac06f802b008a010c002812b0356094426780a4805701140da8043000a005c1768129048e08fc0ce80bd099e16c429280a300560d7c7708def00e20ac42e185eb085207dc7cd830902f20452022c045047e010c00b802b05620564183809105fe007c026820f0ca2163421e4091800a091c0948543025a083c214402b800a091c01581a7024a0d2400f4045808600140228043012203be0028205085204ac90c824f005e0dd4162820f02b20932048c043000a024414980df8256093a048c09101af133c2aa4091800a0242062c295000a0932054c46516fa420a01dc1ab00760942025c19b01be012a048c3c507a2091a045c13504920b4a044c08900da012476140899d4a08ac754408185b20f2c0fc407f8502098c1ad405b825600bc14e83cb0499004e0098252808f117c045403f831605fc0fa4031831a00c402d8185007e0fcc1f7807f0e42020404480090ca6059c62980fd1c3e455402381c30c9a0a5c04983c104ba00d2044c031007e3e0c0368f4681033c1c0368eee807f00c402d81850e42112c720818d02fe3a147868f8f0c9a00fc32980011f1501fe00b808c80b7016c054806d04aa3c9202dcf6f1e6e08cc7ad40318062005c04381850122103c1f3808902fe0014040818d00b6010c06080cc80b7016c0768089027e01fa018c3e70061030600b815f22c6030a018c0c101de00c412f8f2481833cdc7c382411eb502fe10b90e28133350469a8d590002356a045c2cb21b502267558eb9046e3b3203fcf371c823d6c6af854f1d0901f60768ecc80b7399c77d8eef1c323a6c6a2805b0a9d01e6917852e80c70f0c6f3403d85f2150a00cc2fd0a85005e00b807f003200f410e8141044604ac098898e807b018c850821900fa1494031914b081e01fc00b821d09aa01e401e808584d205ca01ec07f002e087401e8f6e80f301f4031914b00f101f629e8062807b0a0408240258f46054a00cc0c5007a005c10c8063010a1d3c00c8063007a02143a78219018a149403f8025017e112c00b808900fa21f484580f28113098c03f407d8432149400b80191bcd00f60a0821d042607fc03f8025043204ac225807d0112) (ReplayFast.packedGroup 6 0x18e2fa85f31f0d017e031822b00bd018e031825500da3c8a031c0631e5501960328ee880cf3bac1428f0a80cb3c140248f0280c708dc7a7405f80b2097c0248f1e80b7195c00d401180b6017c12a801080bf3ba411b8ef480bb0224765405b9dee3c0c1198eea80b301647948f2104b63cd202cc0591e9a09047b6405984660a147ac400588820012029c0a70009014683d8004809f0274002404da0020012025d14b0009011e0dd8004808b451400240418196001201fc3d5000900f62858004807710ec0024039a10e001201bd121000900d638e800480674284002402fa13e0012015d041000900a62de8004804f13b4002402589de0012011c4d5000900863468004803f1a4c002401b8a26001200cc4d90009004e26b8004802301b4773400f856a0012005c199000900260398004800f103c002c005000e082c00940058012001c007800506ea004c005812522be007c90c8074801f004c0038009001e3fb4008915f0069004608b8010801f001c00780130016006400d801f06ca486401082f90046150c17582c505a1008e005833b058a0ba2010c0070026006c00f804d08ca003c1b28005001600247fb8c25094200441ae8019002e0d2c0f380bd22da1eac28a86c108de12a41c28fef202a015c233803280370064092800a8033003c00283b70026001c18180090016005c091824d04a20be464f91a70f261a6c00c801f2292093c050822105220d5413a81d5020100660048007000a0934008801300160d941a4824f058a00ba003c00f0012004c005800503e63e8c00380af003204ac01581d3018a035a00cc007002607cc7d1800f00120014123812903f208fc01e812c800f004c0f9830b009a041c61284a701ee486400780b5000d004600580110256004400480130016049400f80f70616013490c8b57020e029404f83650046006400d83f7064e00842a040238012002c0fe83a7058a0d6a00dc00f00220d4c078800900160064209802322da471c3d2834b00360cea011c00f0012002c1e581e68033003c004800b05a208342ca82de8023003c004801300160014091829d049a0f2c2ca802f049e00448af824680230014009921900a5003e004801300160014008827f03e6003c90c805b01490046009801723e6004c8a1800b001e004c00880ef0032002408480128033002c002801f01f2017a008c00501b20f4c0f980171b7e004c005921900fd0026158800900260564011804d03e5002615780171f4e3ea400c8011002600240ac804720f9008e00c8013060e005c29840198026005c0288fd705ae3ea40098307000a030a008c2110022004e00280130b4a0f0c0f585ad06d5004e011801900260094014804f004e0452014c40d01060062012c013081a00640388017011a004c01180170032013c012802720ce001a013c16903e50096009804f081a005c258801900e200a401281f72472105c1fc40258026013c0148117003e009484083d9003201a400580051fca15741338447211602ec01b402580260e94206801900160024002801703d6067c0a5801f0bba009401483db06e2009c1de8037824a040c1274029803207cc0b48034804b00640f5801720ce07ca009c0230032005c00983271f52006400480170a4a00940a585dd0046004c28a819f00e200a4159801922c6004a014c01902d214940058005002e0c141a1815f028e00d40bb800d02e202c40698095018e159a012c02300260064292801700e200a424c802502be021c00b800b000a05dc09f836a8053008c1598012804b458c00c40138a4a00940048005002e091c11f8695025206d42678ee100263e6a011c019004a002c00280ab02da149450b800f0c6e09841e483d31bcd006601b8025002e0064033812d0b5a12c40118039005207ca01cc025000a091c00784fb03260c7c07885ad036a005c292823f04ca327c1988637057e1e4c2e186e50e06079410f816123ed00a627d8025001e09e4331800b09be013c0f583a500d612f4150808102b60742011c067002e1a540144019806e002c00280170032007c09283751f9e05d43c9803900761b9406881230a22008a00cc037002e3fb418283c30a4a452400c803f21ce046201fc135000a0dd41a884cf05fa002400b835f036604bc1a4808b00ea160c75585eb1e7d006600b8fed0a4a0f0c01b82031dc21a3c0208019021a047200cc041002e3fb41e18525006e080c770868f060a452401f801905d5010600281bc807f005c7f683c30a4a00dc101800b04ee02f46e0803f0406064c05480390df500fe00b8fed0786149400582af00fa3a6a01bc00506fe0dac012819d1fda0684267852507860c1400281ab0016005c8a481b7017a0344085854322da0be43d2822505661e5461085830cd605ec3078249083e034c6eb402983e600dc0514025800a00fc1ef80250016055417781310052007c020824f06ea0a4c0c99053008a1c3a014c339005207cc0078155000a00fc1ef80250016005c2d6804106ea064c022870f061e02440738181039614948458d7e808b16b417780050f2a06bc64f80df04990106095800a807f00a46628025007e00140aa8029002e16b413280ab0a4900fe8bd8028804b002c10380248053002c0028029040e025a014c3390d2a005c01483390d2a07cc01bc04f09be005c0048ed903d6))) (q (q (ReplayFast.packedGroup 5 0x3b3c07a80011d3100b60088057008e003c7e185f30061009e003801a802b015c00380348023001c02b8035002a001400380111b1e015c00e40158042001c00280171d820764005816100ae3db403885730dae1bbc025878500c2003c01681470256380a008c0070016006c32b80e71e0500160138011002a00140058007002e35ec075805b1d2d00160138011002a00ec005828101d2002c01080071b2a15e4002804b007203fc3c2403b800e01a200ac011004e002c00380e900cd0046013802100ae001c00b801100b2022401d80c901260054016803f00923df42bc8060807f001c0498015005a0084795857300c100ee0038027001600ec0718dd08077001c02b80270022002c02480e31bbd004600e800b000e0042013c00b00ae001c0298075003a00460c680ed002100760058007002e1c84013803b0096166405980b9245a40d400e80fb0c5e013c238814500d619340ae803103f600fa03ac053045601b4005803301c6006401190351ba9014e115806d0016014c0748d8a80a7002c0768074800b1114002865300a501d6036800b00b603a46c0405b800e016a010c007004201cc005807500da08ac12a8e711cd61c8401d804b00ee03a46b94077831a40d472f80e51b6101d6003800b1cda012411b8e7f1cea1c8401d804b00ea35d40c690351cc603946d9407581d2002a039c075045601b4005807302fe362c075817d1dd901ce005800702fa05fc776805918ce31940728729004a3754025807280eb001c005817f00b21ca4012804b00ea019c0be806501ca262402c8077009232740398dde80ef31746e8807388c640d42e0802300e501d6075817d00c9019e6c380491b210086003806700ea39f40bf872902fa001c005804b00ca01dc6ee802f206a008203bc0e1001501d6033800700ea0a1400580771d061ca4025817d1e1600bc02180e1206a379203bc18d001601dc0bf8e6501c236d203bc0670096001c390803b001605fc732903501ce35da03ac0671cde012c394817f02fa002c003802f008640d406d4067800e0164033817f1cdd019e033800700b208cc0bf8e7680cf001c02c817f1cf901766a58d510466355a028c007002e01741428ea6807b02e403b803c8087019c073803d9b320a146c4402b800e00aa01dc03b007900fe1fd8125022100de75485ed1e8100860738d8e8013001c00f802100a20094004876d0a4a00dc021803f00bf05cc082808500bd00fe7f98243007d01463b680591f860142039c4bd000a0eb405640719eda3b046ab87891cf901ae2db9025086d017e12482811e51016602f80588057008c015403b8ca600ea034c64d0035) (ReplayFast.packedGroup 3 0x260028007002e0164004800d00da08ac6a683f3006d00360048007001600cc00c802301da03a40328067056202e2004c00700b2001400b80091d82355c7b683f30bd63dc2004c007000a0144006807b00360134004400d9aba0a146a54005800e006c0038057002e003c002808c801300240314005802a060c008800b000a00cc02180190046004c05980b9001a056402a400f802a001c02c8057001e161c023400f800e00840b08015002e01640f8804b001e00bc0c780090022001400a80510016015c003801f0562017c01e8ff3008204c416d4015800a008400b8185002a1c8422580270ca6193432b802d1da2)) (q (ReplayFast.packedGroup 2 0x40038029008a09ea000c00d000e006c0018009000a017439081850ca6112c698817f0c9a195c6b08d371ac600046a14003800e006c0058263001e002400286530c9a195c0c28003001a01cc04c400f801609540368009000a00346a4801d01d23492006c007003601ec026800b0056012c037801f00bd) (ReplayFast.packedGroup 0 0x4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28911 : (runProg 6 (evenMask 217) (s28911,get4 s28911 0) p28911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h68 h72 h80 h84 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1203,Z5229,Z1203,Z1203⟩,⟨Z2030,(R Z6424 u108 108),Z2030,Z2030⟩,⟨(R u49 Z2902 49),Z7503,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z4402,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1407,Z5502,Z1407,Z1407⟩,⟨Z2251,(R Z6576 u108 108),Z2251,Z2251⟩,⟨Z3242,(R Z7611 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z682 16),(R Z4923 u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1527 93),Z5701,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R Z6975 u108 108),Z2435,Z2435⟩,⟨Z3585,(R Z7704 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z5059,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R Z1788 u39 39),Z6150,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z7238,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3850,Z7810,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4171,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),(R Z5258 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z6462,Z2133,Z2133⟩,⟨(R u124 Z2988 124),(R Z7524 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z471,(R Z4514 u100 100),Z471,Z471⟩,⟨Z1440,Z5536,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6612,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,(R Z7642 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z774 u80 80),(R Z4959 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5760 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R Z7030 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3649,(R Z7734 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z1091,Z5095,Z1091,Z1091⟩,⟨Z1871,Z6228,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z7285,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3880,(R Z7847 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4215 u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1322,Z5297,Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z6498,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3043,(R Z7547 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z522,(R Z4563 u100 100),Z522,Z522⟩,⟨(R u29 Z1475 29),Z5587,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),Z6654,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,(R Z7660 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4984 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),Z6054,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2523 49),Z7120,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3725,Z7755,Z3725,Z3725⟩⟩,⟨⟨Z1136,Z5129,Z1136,Z1136⟩,⟨Z1946,(R Z6292 u64 64),Z1946,Z1946⟩,⟨(R (R Z2786 u120 120) u126 126),Z7338,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4327,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1359,Z5442,Z1359,Z1359⟩,⟨Z2229,(R Z6542 u108 108),Z2229,Z2229⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7579,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4691,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1495 93),Z5624,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6696,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,(R Z7681 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z936,(R (R Z5012 u76 76) u100 100),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6108,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7155 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3767,(R (R Z7781 u64 64) u108 108),Z3767,Z3767⟩⟩,⟨⟨Z1164,Z5186,Z1164,Z1164⟩,⟨Z1974,Z6386,Z1974,Z1974⟩,⟨(R Z2835 u120 120),Z7372,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4087 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4139,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5237 u100 100),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u56 Z2047 56),Z6432,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2934 113),Z7507,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z395 72),Z4427,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1411,Z5516,Z1411,Z1411⟩,⟨Z2260,Z6584,Z2260,Z2260⟩,⟨Z3261,(R Z7616 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4927 u76 76) u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5712 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z6987,Z2475,Z2475⟩,⟨Z3596,(R Z7711 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z1033 84),(R Z5063 u100 100),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6164,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u113 Z2614 113),(R Z7250 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3856,(R Z7823 u108 108),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4194,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),Z5263,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,Z6470,Z2152,Z2152⟩,⟨(R Z3020 u60 60),(R Z7532 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z491,Z4519,Z491,Z491⟩,⟨(R u124 Z1446 124),(R Z5545 u100 100),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2317 109),(R Z6626 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,Z7646,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z781 16),(R Z4966 u76 76),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1582 93),Z5797,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z7056,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3672,(R Z7741 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z1107,Z5103,Z1107,Z1107⟩,⟨(R u109 Z1906 109),Z6248,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2743 62),(R Z7313 u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3884⟩⟩,⟨⟨⟨Z281,Z4227,Z281,Z281⟩,⟨Z1330,Z5419,Z1330,Z1330⟩,⟨(R Z2188 u108 108),Z6512,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7551 u64 64) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z537,(R Z4587 u100 100),Z537,Z537⟩,⟨(R (R u29 Z1483 29) u61 61),Z5597,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2334 45),Z6664,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3489,(R Z7666 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4991 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1654,Z6066,Z1654,Z1654⟩,⟨(R u49 Z2527 49),Z7128,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3733,(R Z7765 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z1143,Z5141,Z1143,Z1143⟩,⟨Z1950,Z6354,Z1950,Z1950⟩,⟨(R u56 Z2792 56),Z7345,(R u56 Z2792 56),(R u56 Z2792 56)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u72 Z329 72),Z4334,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1364,(R Z5454 u100 100),Z1364,Z1364⟩,⟨Z2234,Z6550,Z2234,Z2234⟩,⟨(R u62 Z3176 62),(R Z7587 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4906 u76 76),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1499 93),(R Z5653 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R Z6708 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,Z7689,Z3540,Z3540⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5020 u76 76) u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1729,Z6124,Z1729,Z1729⟩,⟨Z2574,(R Z7166 u64 64),Z2574,Z2574⟩,⟨Z3794,(R Z7790 u64 64),Z3794,Z3794⟩⟩,⟨⟨Z1181,(R Z5212 u100 100),Z1181,Z1181⟩,⟨(R u103 Z2010 103),(R Z6398 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2846 56),(R (R Z7382 u64 64) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R Z4099 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1232 84),Z5242,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u72 Z2071 72),Z6444,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u62 Z2953 62),Z7512,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4451,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1416,Z5523,Z1416,Z1416⟩,⟨(R u45 Z2297 45),Z6596,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3300,(R Z7631 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z724,(R Z4932 u76 76),Z724,Z724⟩,⟨(R u29 Z1554 29),Z5720,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),(R Z7002 u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3619,(R (R Z7717 u64 64) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z1042,Z5068,Z1042,Z1042⟩,⟨Z1823,Z6188,Z1823,Z1823⟩,⟨Z2626,Z7266,Z2626,Z2626⟩,⟨Z3868,(R Z7828 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4202,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R Z5272 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2159,Z6476,Z2159,Z2159⟩,⟨(R u124 Z3029 124),(R Z7538 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4532,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5554,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2321 109),(R Z6636 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,(R Z7651 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z789 16),(R Z4970 u76 76),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1592 93),Z5842,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R Z7088 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3707,Z7746,Z3707,Z3707⟩⟩,⟨⟨Z1117,Z5108,Z1117,Z1117⟩,⟨Z1924,Z6264,Z1924,Z1924⟩,⟨(R u62 Z2754 62),Z7322,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3955⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4236,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1344,Z5426,Z1344,Z1344⟩,⟨Z2199,Z6528,Z2199,Z2199⟩,⟨(R u124 Z3087 124),Z7567,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z557,Z4603,Z557,Z557⟩,⟨(R u93 Z1487 93),Z5602,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6674,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,(R Z7671 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z901,(R Z4997 u76 76),Z901,Z901⟩,⟨(R Z1658 u80 80),(R Z6076 u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2531 49),(R Z7138 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3739,Z7771,Z3739,Z3739⟩⟩,⟨⟨Z1147,(R Z5148 u100 100),Z1147,Z1147⟩,⟨Z1964,Z6366,Z1964,Z1964⟩,⟨Z2805,Z7354,Z2805,Z2805⟩,(R Z4077 u76 76)⟩⟩,⟨⟨⟨(R u103 (R u72 Z336 72) 103),Z4351,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1375,Z5463,Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z6560,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7591,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4910 u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5665 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z6948,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3566,Z7694,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z971 84),(R Z5028 u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1755,Z6134,Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z7210,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3823,(R Z7799 u108 108),Z3823,Z3823⟩⟩,⟨⟨Z1193,Z5217,Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z6408,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2853 56),(R Z7394 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4103 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4162,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5249,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u109 Z2116 109),Z6454,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2975 124),Z7517,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4478,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5531,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2303 45),(R Z6604 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3324,(R Z7636 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z768,(R Z4954 u76 76),Z768,Z768⟩,⟨(R u29 Z1564 29),Z5738,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),(R Z7016 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3639,(R Z7726 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u93 Z1076 93),Z5090,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R Z6208 u108 108),Z1830,Z1830⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7272 u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,⟨Z3876,Z7835,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z247,Z4209,Z247,Z247⟩,⟨Z1311,Z5280,Z1311,Z1311⟩,⟨Z2179,Z6488,Z2179,Z2179⟩,⟨(R u124 Z3033 124),Z7542,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4550,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u29 Z1470 29),Z5571,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R Z6648 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,Z7655,Z3452,Z3452⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4978 u76 76),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R Z7106 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3718,(R Z7751 u108 108),Z3718,Z3718⟩⟩,⟨⟨Z1121,Z5116,Z1121,Z1121⟩,⟨Z1937,Z6280,Z1937,Z1937⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7331 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨Z314,Z4316,Z314,Z314⟩,⟨Z1355,Z5434,Z1355,Z1355⟩,⟨Z2211,Z6536,Z2211,Z2211⟩,⟨(R u124 Z3100 124),Z7573,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z4655,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u93 Z1491 93),(R Z5611 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6684,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3503,(R Z7677 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z920 84),(R Z5005 u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6086,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z7149,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3760,(R Z7776 u108 108),Z3760,Z3760⟩⟩,⟨⟨Z1154,Z5160,Z1154,Z1154⟩,⟨Z1970,(R Z6376 u108 108),Z1970,Z1970⟩,⟨(R u103 Z2830 103),(R Z7361 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R (R Z4082 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4379,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1386,(R Z5472 u100 100),Z1386,Z1386⟩,⟨Z2244,Z6570,Z2244,Z2244⟩,⟨(R (R Z3233 u61 61) u64 64),Z7599,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4915 u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5675,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2421 109),(R Z6970 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3578,Z7699,Z3578,Z3578⟩⟩,⟨⟨(R u84 Z1019 84),(R Z5042 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z6142 u108 108),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u49 Z2590 49),Z7227,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3830,Z7803,Z3830,Z3830⟩⟩,⟨⟨Z1198,Z5224,Z1198,Z1198⟩,⟨(R u103 Z2026 103),Z6416,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7494 u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u56 Z1205 56),Z5230,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2041,Z6426,Z2041,Z2041⟩,⟨(R u49 Z2908 49),Z7504,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u72 Z389 72),Z4403,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1408,Z5510,Z1408,Z1408⟩,⟨Z2253,Z6578,Z2253,Z2253⟩,⟨Z3246,(R Z7612 u108 108),Z3246,Z3246⟩⟩,⟨⟨Z696,(R Z4924 u76 76),Z696,Z696⟩,⟨(R u93 Z1528 93),(R Z5708 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2453 16),(R Z6981 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3589,(R Z7705 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z5060,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1789,Z6152,Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z7243,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3852,(R Z7811 u64 64),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4172,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1260 29),Z5259,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2136,Z6464,Z2136,Z2136⟩,⟨(R Z2997 u126 126),Z7525,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z472,(R Z4515 u100 100),Z472,Z472⟩,⟨(R u84 Z1441 84),Z5537,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),Z6616,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,Z7643,Z3337,Z3337⟩⟩,⟨⟨Z776,(R Z4960 u76 76),Z776,Z776⟩,⟨(R u29 Z1569 29),(R Z5769 u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),(R Z7035 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3651,Z7735,Z3651,Z3651⟩⟩,⟨⟨Z1095,Z5096,Z1095,Z1095⟩,⟨(R u45 Z1880 45),(R Z6232 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2731,Z7287,Z2731,Z2731⟩,Z3881⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4216 u100 100),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1323,Z5298,Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6500,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,(R Z7548 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z530,(R Z4567 u100 100),Z530,Z530⟩,⟨(R u29 Z1477 29),(R Z5588 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6656,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3470,Z7661,Z3470,Z3470⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4985 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,Z6060,Z1645,Z1645⟩,⟨(R u49 Z2524 49),(R Z7121 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3729,(R Z7758 u64 64),Z3729,Z3729⟩⟩,⟨⟨Z1137,Z5133,Z1137,Z1137⟩,⟨Z1947,Z6350,Z1947,Z1947⟩,⟨Z2787,Z7339,Z2787,Z2787⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z4328,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1360,Z5443,Z1360,Z1360⟩,⟨Z2230,(R Z6544 u108 108),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7580,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z572 16),Z4706,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1496 93),Z5633,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),(R Z6700 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3531,(R Z7684 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z953,(R (R Z5014 u76 76) u100 100),Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6116,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7156 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3773,Z7782,Z3773,Z3773⟩⟩,⟨⟨Z1167,Z5208,Z1167,Z1167⟩,⟨Z1975,Z6388,Z1975,Z1975⟩,⟨(R u56 Z2841 56),(R Z7376 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4088 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1228 84),Z5238,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2058 103),Z6434,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2939 113),Z7508,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z4442,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1412,Z5520,Z1412,Z1412⟩,⟨(R Z2265 u60 60),Z6586,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3263,(R (R Z7617 u64 64) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z720 u80 80),(R Z4928 u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5716 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u108 108),(R Z6991 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3613,(R Z7712 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z5064,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1819,(R Z6168 u64 64),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7251,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3857,(R Z7824 u108 108),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4195,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),Z5267,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6472,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z7533,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z492,Z4520,Z492,Z492⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5546 u100 100),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2318 109),(R Z6628 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,Z7647,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z783 16),(R Z4967 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1583 93),Z5801,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z7064,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3674,Z7742,Z3674,Z3674⟩⟩,⟨⟨Z1108,Z5104,Z1108,Z1108⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6252,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7318,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩,Z3885⟩⟩,⟨⟨⟨Z282,Z4231,Z282,Z282⟩,⟨Z1332,Z5420,Z1332,Z1332⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,⟨(R u124 Z3082 124),Z7558,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z550,Z4595,Z550,Z550⟩,⟨(R u93 Z1484 93),(R Z5598 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6668,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3491,(R Z7667 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4992 u76 76) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z6068,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),(R Z7130 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3735,(R Z7767 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z1144,Z5142,Z1144,Z1144⟩,⟨Z1956,Z6356,Z1956,Z1956⟩,⟨(R u56 Z2794 56),(R Z7346 u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩,(R Z4071 u76 76)⟩⟩,⟨⟨⟨(R u103 (R u72 Z330 72) 103),Z4336,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1368,Z5455,Z1368,Z1368⟩,⟨Z2235,Z6552,Z2235,Z2235⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7588,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z581,(R Z4907 u76 76),Z581,Z581⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨(R u45 Z2398 45),(R Z6712 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3545,(R Z7690 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R Z959 u20 20),(R Z5022 u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1733,Z6128,Z1733,Z1733⟩,⟨Z2575,(R Z7171 u64 64),Z2575,Z2575⟩,⟨Z3797,(R Z7795 u64 64),Z3797,Z3797⟩⟩,⟨⟨Z1183,Z5213,Z1183,Z1183⟩,⟨(R u103 Z2012 103),(R Z6400 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u56 Z2847 56),(R Z7387 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4151 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5246,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u45 Z2084 45),(R Z6446 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2964 62),Z7513,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,Z5525,Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R Z6598 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3309 124),Z7633,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4936 u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1555 29),Z5724,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7003,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3620,Z7718,Z3620,Z3620⟩⟩,⟨⟨(R u29 Z1044 29),Z5072,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z6192,Z1824,Z1824⟩,⟨Z2628,Z7267,Z2628,Z2628⟩,⟨Z3873,(R (R Z7829 u64 64) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4203,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R Z5276 u100 100),Z1304,Z1304⟩,⟨Z2161,Z6480,Z2161,Z2161⟩,⟨(R u124 Z3030 124),(R Z7539 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4534,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5558,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2322 109),(R Z6640 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,Z7652,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z790 16),(R Z4972 u76 76),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1593 93),Z5846,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R Z7094 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3708,(R Z7747 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z1118,Z5109,Z1118,Z1118⟩,⟨Z1928,(R Z6268 u108 108),Z1928,Z1928⟩,⟨Z2770,Z7324,Z2770,Z2770⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨Z293,Z4250,Z293,Z293⟩,⟨Z1350,Z5431,Z1350,Z1350⟩,⟨Z2205,(R Z6530 u64 64),Z2205,Z2205⟩,⟨(R u124 Z3089 124),Z7568,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z4604,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R u93 Z1488 93),Z5603,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6676,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3498,(R (R Z7672 u64 64) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z905 u20 20),(R Z5001 u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1659,Z6078,Z1659,Z1659⟩,⟨(R u49 Z2532 49),Z7139,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3756,Z7773,Z3756,Z3756⟩⟩,⟨⟨Z1148,(R Z5152 u100 100),Z1148,Z1148⟩,⟨Z1966,Z6368,Z1966,Z1966⟩,⟨(R u103 Z2827 103),(R Z7355 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨Z340,Z4352,Z340,Z340⟩,⟨Z1380,(R Z5464 u100 100),Z1380,Z1380⟩,⟨(R Z2239 u108 108),Z6564,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7596 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4911 u76 76) u100 100),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5666 u100 100),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2412 109),Z6951,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3569,(R Z7696 u64 64),Z3569,Z3569⟩⟩,⟨⟨Z980,(R Z5036 u76 76),Z980,Z980⟩,⟨(R Z1759 u100 100),Z6136,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2579 49),Z7217,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3826,(R Z7800 u108 108),Z3826,Z3826⟩⟩,⟨⟨Z1195,Z5221,Z1195,Z1195⟩,⟨(R u103 Z2022 103),Z6410,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2856 56),(R Z7396 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4163,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u72 Z1241 72),Z5251,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2121 109),Z6456,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2976 124),(R Z7521 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4487,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5532 u100 100),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2305 45),Z6606,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3325,Z7638,Z3325,Z3325⟩⟩,⟨⟨(R Z771 u80 80),(R Z4955 u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),Z5742,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),(R Z7017 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3641,(R Z7729 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u93 Z1077 93),Z5091,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,Z6212,Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R Z7273 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3877,(R Z7836 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z267,Z4210,Z267,Z267⟩,⟨Z1315,Z5284,Z1315,Z1315⟩,⟨Z2180,(R Z6490 u64 64),Z2180,Z2180⟩,⟨(R u124 Z3034 124),Z7543,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z512,Z4551,Z512,Z512⟩,⟨(R u29 Z1471 29),Z5572,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R (R Z6649 u64 64) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7657,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4980 u76 76),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u16 Z1612 16),Z6046,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2519 113),(R Z7117 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3719,(R Z7752 u108 108),Z3719,Z3719⟩⟩,⟨⟨Z1124,Z5122,Z1124,Z1124⟩,⟨Z1940,Z6284,Z1940,Z1940⟩,⟨(R Z2783 u120 120),Z7332,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4055 u76 76)⟩⟩,⟨⟨⟨Z317,Z4318,Z317,Z317⟩,⟨Z1356,Z5436,Z1356,Z1356⟩,⟨Z2212,Z6538,Z2212,Z2212⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7576,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4671,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1492 93),(R Z5612 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),(R Z6685 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3505,Z7678,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z924 84),(R Z5006 u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6092,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z7150,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3762,(R Z7777 u108 108),Z3762,Z3762⟩⟩,⟨⟨Z1155,Z5164,Z1155,Z1155⟩,⟨Z1971,Z6380,Z1971,Z1971⟩,⟨Z2831,(R Z7369 u64 64),Z2831,Z2831⟩,(R (R Z4083 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z4382 u100 100),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1394,Z5476,Z1394,Z1394⟩,⟨Z2246,Z6572,Z2246,Z2246⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7604 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4916 u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z5679,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6971,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3579,Z7700,Z3579,Z3579⟩⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R Z5046 u76 76),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R Z1763 u66 66),(R Z6144 u108 108),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u49 Z2591 49),Z7230,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3843,Z7804,Z3843,Z3843⟩⟩,⟨⟨Z1199,(R Z5225 u100 100),Z1199,Z1199⟩,⟨(R u103 Z2027 103),Z6418,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7500 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4136,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u56 Z1210 56),Z5234,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2042 56),Z6428,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2921 113),(R Z7505 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z4422,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1409,Z5512,Z1409,Z1409⟩,⟨Z2255,Z6580,Z2255,Z2255⟩,⟨Z3258,(R Z7613 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z714,(R Z4925 u76 76),Z714,Z714⟩,⟨(R u93 Z1529 93),(R Z5710 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2456 u64 64),Z6982,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3591,Z7706,Z3591,Z3591⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z5061,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R Z1791 u39 39),Z6154,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),(R Z7247 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3854,(R Z7816 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4186,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1261 29),Z5261,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2150,(R Z6466 u108 108),Z2150,Z2150⟩,⟨Z2999,(R Z7530 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z475,(R Z4516 u100 100),Z475,Z475⟩,⟨(R u124 Z1443 124),Z5541,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2315 109),Z6620,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z7644,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z778 16),(R Z4961 u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1580 93),(R Z5773 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z7043,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3652,Z7736,Z3652,Z3652⟩⟩,⟨⟨Z1101,Z5097,Z1101,Z1101⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6240,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R Z7291 u64 64),Z2734,Z2734⟩,Z3882⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4218,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1327,Z5302,Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z6504,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3051,(R Z7549 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z531,(R Z4571 u100 100),Z531,Z531⟩,⟨(R u29 Z1478 29),Z5592,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6658,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3475,Z7662,Z3475,Z3475⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4986 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1650,Z6062,Z1650,Z1650⟩,⟨(R u49 Z2525 49),Z7123,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3730,Z7761,Z3730,Z3730⟩⟩,⟨⟨Z1139,(R Z5138 u100 100),Z1139,Z1139⟩,⟨Z1948,Z6352,Z1948,Z1948⟩,⟨(R u56 Z2789 56),Z7341,(R u56 Z2789 56),(R u56 Z2789 56)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),(R Z4330 u100 100),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1362,(R Z5444 u100 100),Z1362,Z1362⟩,⟨Z2232,Z6546,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7581 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z575,Z4707,Z575,Z575⟩,⟨(R u93 Z1497 93),Z5638,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6704,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,(R Z7686 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z954,(R (R Z5015 u76 76) u100 100),Z954,Z954⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3774,(R Z7786 u64 64),Z3774,Z3774⟩⟩,⟨⟨Z1170,Z5209,Z1170,Z1170⟩,⟨Z1976,Z6392,Z1976,Z1976⟩,⟨(R u56 Z2843 56),(R Z7377 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z4094 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4143,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1229,Z5240,Z1229,Z1229⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6436,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨Z2942,Z7510,Z2942,Z2942⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4447,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1413,Z5521,Z1413,Z1413⟩,⟨(R Z2266 u60 60),Z6588,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3296 124),Z7625,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4930 u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1552 u126 126),Z5718,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6992,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3614,(R Z7713 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z5066,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1820,Z6180,Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z7264 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3861,(R Z7825 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,Z4196,Z194,Z194⟩,⟨(R u93 Z1292 93),(R Z5268 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,Z6473,Z2157,Z2157⟩,⟨(R u124 Z3026 124),Z7534,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z495,Z4527,Z495,Z495⟩,⟨(R u84 Z1450 84),Z5552,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2319 109),(R Z6630 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3378,Z7649,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z784 16),(R Z4968 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),Z5810,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R Z7067 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3675,Z7743,Z3675,Z3675⟩⟩,⟨⟨Z1111,(R Z5105 u100 100),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6256,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7319 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4234,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1335,Z5424,Z1335,Z1335⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,⟨(R u124 Z3083 124),Z7559,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z551,Z4599,Z551,Z551⟩,⟨(R u93 Z1485 93),Z5599,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),(R Z6672 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3493,(R Z7668 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z883,(R Z4993 u76 76),Z883,Z883⟩,⟨(R Z1656 u80 80),Z6070,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2529 49),Z7131,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3737,(R Z7769 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z1145,Z5143,Z1145,Z1145⟩,⟨Z1962,Z6360,Z1962,Z1962⟩,⟨(R u56 Z2796 56),Z7348,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4344,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1369,Z5458,Z1369,Z1369⟩,⟨(R Z2236 u108 108),Z6554,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7589,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4908 u76 76),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1501 29),Z5657,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z6900 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3546,Z7691,Z3546,Z3546⟩⟩,⟨⟨(R Z960 u20 20),(R Z5023 u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1735,Z6130,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z7176,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3799,(R Z7797 u108 108),Z3799,Z3799⟩⟩,⟨⟨Z1190,Z5215,Z1190,Z1190⟩,⟨(R u103 Z2013 103),Z6401,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2850 56),Z7390,(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R Z4101 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4154,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u72 Z1235 72),Z5247,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2110 109),(R Z6448 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2965 62),Z7514,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4471,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,Z5526,Z1425,Z1425⟩,⟨(R u45 Z2301 45),(R Z6600 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7634,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4952 u76 76),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u29 Z1556 29),Z5732,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7004,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3632,Z7724,Z3632,Z3632⟩⟩,⟨⟨(R u29 Z1051 29),Z5088,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1826,Z6196,Z1826,Z1826⟩,⟨(R (R Z2652 u20 20) u60 60),Z7270,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3874,(R (R Z7831 u64 64) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z5278,Z1307,Z1307⟩,⟨Z2170,Z6481,Z2170,Z2170⟩,⟨(R u124 Z3031 124),Z7540,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4535,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u29 Z1468 29),Z5566,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R Z6644 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3427,(R Z7653 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z793 16),(R Z4973 u76 76),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1594 93),Z5856,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z7099,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3710,(R Z7748 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z1119,Z5110,Z1119,Z1119⟩,⟨Z1930,Z6272,Z1930,Z1930⟩,⟨Z2779,(R Z7325 u108 108),Z2779,Z2779⟩,(R Z4051 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4251,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨Z2209,(R Z6532 u64 64),Z2209,Z2209⟩,⟨(R u124 Z3091 124),Z7569,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z4619,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨(R u93 Z1489 93),Z5607,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,Z7673,Z3500,Z3500⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5002 u76 76) u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6080,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7144 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3758,Z7774,Z3758,Z3758⟩⟩,⟨⟨Z1149,(R Z5156 u100 100),Z1149,Z1149⟩,⟨Z1967,Z6370,Z1967,Z1967⟩,⟨Z2828,Z7356,Z2828,Z2828⟩,(R Z4079 u76 76)⟩⟩,⟨⟨⟨(R u103 Z341 103),Z4367,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1381,(R Z5467 u100 100),Z1381,Z1381⟩,⟨(R Z2240 u108 108),(R Z6566 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3211,Z7597,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4912 u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5667 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6952 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3572,Z7697,Z3572,Z3572⟩⟩,⟨⟨(R Z988 u67 67),(R Z5037 u76 76),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6138,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u49 Z2588 49),Z7219,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3827,(R Z7801 u108 108),Z3827,Z3827⟩⟩,⟨⟨Z1196,Z5222,Z1196,Z1196⟩,⟨(R u103 Z2024 103),Z6412,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2859 56),Z7489,(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5253,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u109 Z2122 109),Z6458,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2986 124),Z7522,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z455,Z4494,Z455,Z455⟩,⟨(R (R Z1438 u20 20) u60 60),Z5533,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2306 45),Z6608,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,Z7640,Z3328,Z3328⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4956 u76 76) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1566 29),Z5746,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3642,(R Z7731 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5092 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z6216,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z7283,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3878,Z7844,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4211,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1316,Z5292,Z1316,Z1316⟩,⟨Z2182,(R Z6492 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3035 124),Z7544,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z518,(R Z4554 u100 100),Z518,Z518⟩,⟨(R u29 Z1473 29),Z5576,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R Z6650 u64 64) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,Z7658,Z3460,Z3460⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4981 u76 76) u100 100),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1618 16),Z6050,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2521 113),Z7118,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3722,(R (R Z7753 u64 64) u108 108),Z3722,Z3722⟩⟩,⟨⟨Z1128,Z5127,Z1128,Z1128⟩,⟨Z1943,Z6288,Z1943,Z1943⟩,⟨(R (R Z2784 u120 120) u126 126),Z7334,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4322,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1357,Z5437,Z1357,Z1357⟩,⟨Z2213,Z6540,Z2213,Z2213⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7577 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z568,Z4675,Z568,Z568⟩,⟨(R u93 Z1493 93),(R Z5616 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R Z6688 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3506,Z7679,Z3506,Z3506⟩⟩,⟨⟨Z927,(R Z5007 u76 76),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7152 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3763,(R Z7779 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z1158,Z5173,Z1158,Z1158⟩,⟨Z1972,Z6382,Z1972,Z1972⟩,⟨(R u103 Z2832 103),(R Z7370 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u72 Z382 72),(R Z4384 u100 100),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1396,Z5489,Z1396,Z1396⟩,⟨Z2247,(R Z6573 u108 108),Z2247,Z2247⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7605 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4920 u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5688,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6972,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3581,Z7702,Z3581,Z3581⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z5050 u76 76),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1765,Z6146,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z7231 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3847,Z7806,Z3847,Z3847⟩⟩,⟨⟨Z1200,Z5226,Z1200,Z1200⟩,⟨(R u103 Z2028 103),Z6420,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7501,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4138,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u56 Z1216 56),Z5236,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2044 56),Z6430,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2933 113),Z7506,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z4426,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1410,Z5515,Z1410,Z1410⟩,⟨Z2257,Z6582,Z2257,Z2257⟩,⟨Z3260,(R Z7615 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R Z718 u80 80),(R Z4926 u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5711 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,Z6983,Z2469,Z2469⟩,⟨Z3595,Z7707,Z3595,Z3595⟩⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z5062,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u103 Z1808 103),Z6156,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z7249,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3855,(R Z7818 u108 108),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4187,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),Z5262,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,(R Z6468 u108 108),Z2151,Z2151⟩,⟨Z3018,Z7531,Z3018,Z3018⟩⟩,⟨⟨Z478,Z4518,Z478,Z478⟩,⟨(R u84 Z1444 84),(R Z5544 u100 100),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2316 109),Z6624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,(R Z7645 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z780 16),(R Z4965 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1581 93),(R Z5782 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z7055,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3671,(R Z7740 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1102,Z5101,Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z6244,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7312,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u72 Z277 72),Z4219,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1328,Z5306,Z1328,Z1328⟩,⟨Z2187,(R Z6508 u108 108),Z2187,Z2187⟩,⟨(R u124 Z3079 124),(R Z7550 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z536,(R Z4572 u100 100),Z536,Z536⟩,⟨(R u29 Z1480 29),Z5593,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2333 45),Z6660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3488,Z7663,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4990 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1653 u80 80),Z6064,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7127 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3732,(R Z7762 u64 64),Z3732,Z3732⟩⟩,⟨⟨Z1142,Z5139,Z1142,Z1142⟩,⟨Z1949,Z6353,Z1949,Z1949⟩,⟨(R u56 Z2791 56),(R Z7342 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u72 Z328 72),(R Z4332 u100 100),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1363,Z5449,Z1363,Z1363⟩,⟨Z2233,Z6548,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7583,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4904 u76 76),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1498 93),Z5646,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),(R Z6706 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3538,Z7688,Z3538,Z3538⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5016 u76 76) u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z7165,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3793,Z7789,Z3793,Z3793⟩⟩,⟨⟨Z1172,Z5211,Z1172,Z1172⟩,⟨(R u103 Z2009 103),Z6396,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2844 56),(R Z7378 u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z4095 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u72 Z1230 72),Z5241,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6440,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨Z2946,(R Z7511 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z406,Z4450,Z406,Z406⟩,⟨Z1414,(R Z5522 u100 100),Z1414,Z1414⟩,⟨(R Z2267 u60 60),Z6592,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3297 124),(R Z7626 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z722,(R Z4931 u76 76),Z722,Z722⟩,⟨Z1553,Z5719,Z1553,Z1553⟩,⟨(R (R Z2484 u80 80) u108 108),Z6995,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3615,(R Z7714 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u84 Z1037 84),Z5067,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1821,Z6184,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z7265 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3866,(R (R Z7826 u64 64) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4198,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z5270 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,Z6474,Z2158,Z2158⟩,⟨(R u124 Z3028 124),Z7537,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z504,Z4531,Z504,Z504⟩,⟨(R u124 Z1452 124),Z5553,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2320 109),(R Z6632 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,Z7650,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4969 u76 76) u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1591 93),Z5838,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z7087,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3677,Z7745,Z3677,Z3677⟩⟩,⟨⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R u109 Z1917 109),Z6260,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2750 56),Z7320,(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R Z3899 u76 76)⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4235,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1341,Z5425,Z1341,Z1341⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨(R u124 Z3085 124),(R Z7560 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z554,Z4602,Z554,Z554⟩,⟨(R u93 Z1486 93),Z5601,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6673,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3495,(R Z7670 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z900,(R Z4996 u76 76),Z900,Z900⟩,⟨(R Z1657 u80 80),(R Z6074 u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2530 49),(R Z7136 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3738,Z7770,Z3738,Z3738⟩⟩,⟨⟨Z1146,Z5147,Z1146,Z1146⟩,⟨Z1963,Z6362,Z1963,Z1963⟩,⟨Z2802,(R Z7352 u64 64),Z2802,Z2802⟩,(R Z4075 u76 76)⟩⟩,⟨⟨⟨(R u103 (R u72 Z335 72) 103),Z4350,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R Z2237 u108 108),Z6556,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7590 u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4909 u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5658,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6921,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3547,Z7692,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z967 84),(R Z5024 u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1736,Z6132,Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z7207,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3800,(R Z7798 u108 108),Z3800,Z3800⟩⟩,⟨⟨Z1192,Z5216,Z1192,Z1192⟩,⟨(R u103 Z2015 103),Z6404,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2852 56),(R Z7391 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z4102 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4155,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1238 84),(R Z5248 u100 100),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2115 109),Z6452,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2970 u60 60),(R Z7515 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4474 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1434 u20 20),Z5527,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2302 45),(R Z6602 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,Z7635,Z3318,Z3318⟩⟩,⟨⟨Z750,(R Z4953 u76 76),Z750,Z750⟩,⟨(R u29 Z1557 29),Z5733,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z7008 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3633,Z7725,Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1070 93),Z5089,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z6200,Z1829,Z1829⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7271 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,⟨Z3875,Z7833,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z244,Z4207,Z244,Z244⟩,⟨Z1309,Z5279,Z1309,Z1309⟩,⟨Z2171,Z6484,Z2171,Z2171⟩,⟨(R u124 Z3032 124),Z7541,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z510 u66 66),Z4536,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u29 Z1469 29),Z5567,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),(R Z6645 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3430,Z7654,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z796 16),(R Z4974 u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1595 93),(R Z5926 u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),(R Z7100 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3716,(R Z7749 u108 108),Z3716,Z3716⟩⟩,⟨⟨Z1120,Z5114,Z1120,Z1120⟩,⟨Z1936,Z6276,Z1936,Z1936⟩,⟨(R (R Z2781 u120 120) u126 126),Z7328,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨Z300,Z4314,Z300,Z300⟩,⟨Z1354,(R Z5433 u100 100),Z1354,Z1354⟩,⟨Z2210,Z6534,Z2210,Z2210⟩,⟨(R u124 Z3096 124),(R Z7571 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z4651,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u93 Z1490 93),(R Z5610 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z6682,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3501,Z7674,Z3501,Z3501⟩⟩,⟨⟨(R Z907 u20 20),(R Z5003 u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6082,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7145 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3759,(R Z7775 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z1151,Z5158,Z1151,Z1151⟩,⟨Z1969,Z6372,Z1969,Z1969⟩,⟨(R u103 Z2829 103),Z7357,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u103 Z342 103),Z4378,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1383,(R Z5468 u100 100),Z1383,Z1383⟩,⟨Z2243,(R Z6568 u64 64),Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7598 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4914 u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5671 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),(R Z6958 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3575,(R Z7698 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5041 u76 76),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R (R Z1761 u66 66) u100 100),Z6140,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u49 Z2589 49),(R Z7220 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3829,(R (R Z7802 u64 64) u108 108),Z3829,Z3829⟩⟩,⟨⟨Z1197,Z5223,Z1197,Z1197⟩,⟨(R u103 Z2025 103),Z6414,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7493,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,(R Z4119 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,Z5257,Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z6460,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2987 124),Z7523,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z459,Z4495,Z459,Z459⟩,⟨(R (R Z1439 u20 20) u60 60),Z5535,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6610,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3333,Z7641,Z3333,Z3333⟩⟩,⟨⟨(R Z773 u80 80),(R Z4957 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5756 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2496 49),Z7029,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3647,Z7733,Z3647,Z3647⟩⟩,⟨⟨(R u93 Z1083 93),Z5093,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1840 u4 4),Z6224,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2713 113),Z7284,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3879,(R Z7845 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4214 u100 100),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1321,Z5293,Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z6496,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3038,(R Z7545 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z519,(R Z4556 u100 100),Z519,Z519⟩,⟨(R u29 Z1474 29),Z5580,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R (R Z6652 u64 64) u108 108),Z2329,Z2329⟩,⟨Z3462,(R Z7659 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z830,(R Z4982 u76 76),Z830,Z830⟩,⟨(R u16 Z1623 16),Z6052,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2522,Z7119,Z2522,Z2522⟩,⟨Z3724,Z7754,Z3724,Z3724⟩⟩,⟨⟨Z1135,(R Z5128 u100 100),Z1135,Z1135⟩,⟨Z1945,(R Z6290 u64 64),Z1945,Z1945⟩,⟨(R Z2785 u126 126),(R Z7336 u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4326,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨Z2215,(R Z6541 u108 108),Z2215,Z2215⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7578,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z569,Z4676,Z569,Z569⟩,⟨(R u93 Z1494 93),Z5620,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z6692,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3527,Z7680,Z3527,Z3527⟩⟩,⟨⟨(R Z934 u66 66),(R Z5011 u76 76),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6100 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7153 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3765,(R Z7780 u108 108),Z3765,Z3765⟩⟩,⟨⟨Z1160,Z5178,Z1160,Z1160⟩,⟨Z1973,Z6384,Z1973,Z1973⟩,⟨(R u103 Z2833 103),Z7371,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4086 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u68 Z385 68) 72),Z4388,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1406,Z5494,Z1406,Z1406⟩,⟨Z2249,(R Z6574 u108 108),Z2249,Z2249⟩,⟨(R Z3237 u61 61),Z7606,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z671,(R Z4922 u76 76),Z671,Z671⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5693,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2424 109),Z6973,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3582,Z7703,Z3582,Z3582⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z5058,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1786 u39 39),Z6148,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),Z7233,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3849,Z7808,Z3849,Z3849⟩⟩,⟨⟨Z1201,Z5228,Z1201,Z1201⟩,⟨(R u103 Z2029 103),(R Z6422 u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2895 49),Z7502,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4130⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28911 ok28911)
