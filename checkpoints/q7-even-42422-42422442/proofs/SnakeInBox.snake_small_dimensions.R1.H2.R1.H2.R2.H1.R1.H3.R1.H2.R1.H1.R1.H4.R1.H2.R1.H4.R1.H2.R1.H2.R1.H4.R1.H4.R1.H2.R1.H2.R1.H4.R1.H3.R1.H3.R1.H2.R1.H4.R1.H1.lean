import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s31794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 1107975676206120996) (lf 57349)) (node (lf 56628540203047) (lf 774711497837576208) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 810743597954924590) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 107762542051396) (lf 6912794663) (lf 6912794663))) (node (node (lf 4899282953) (lf 3252619) (lf 9003056051943247773766) (lf 4899282953)) (node (lf 34637770711055) (lf 6641584557038233780252) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400632852) (lf 9298122883533751631926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 8707529810309797806088) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 954849988058832926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 7527046288075924013086) (lf 135801968320663) (lf 135801968320663)) (node (lf 794713) (lf 1130481580922486792) (lf 794713) (lf 794713)) (node (lf 974953) (lf 7969660049559096819724) (lf 974953) (lf 974953))) (node (node (lf 1261056277933621256) (lf 1144024264971190339) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 7822338331541218279556) (lf 7896107275837910876200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 137998641856532) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3293511) (lf 891820483057057848) (lf 1597587)) (node (lf 57727112241189) (lf 1008901980485435408) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 954858786031042606) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 138003205521488) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 85766403489808) (lf 9076861052532334362712) (lf 11476787339)) (node (lf 1071952929991475342) (lf 9371720694350722990108) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206549) (lf 8265105225299742343240) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 747672308692598792) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 918841537642201128) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 9371765731446508404766) (lf 516157) (lf 516157)) (node (lf 680011) (lf 972862740790706184) (lf 680011) (lf 680011)) (node (lf 13872483031964266987576) (lf 1071933684510556172) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 14832345237) (lf 1135023662652096579) (lf 14832345237) (lf 14832345237)) (node (lf 8486466154191170060422) (lf 963862686750916648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958095064) (lf 1130512368188047382) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375385) (lf 9003083046053221351444) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 1062977062656868408) (lf 10000375941)) (node (lf 1044928033423917192) (lf 954873077803057168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130856783528078) (lf 9371765743541136310324) (lf 130856783528078) (lf 130856783528078)) (node (lf 9224444023324234301610) (lf 1062977065811017832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 7516741648) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 9371765730346996776988) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 9298122895628379537484) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 882780299124572168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563207) (lf 1008913530458210348) (lf 2080563207) (lf 2080563207)) (node (lf 4094074909) (lf 9371909846634584522782) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 698140415009931276) (lf 2056395) (lf 2056395)) (node (lf 139105000063196) (lf 9003056020057410568204) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 15033680028) (lf 1144037459110920259) (lf 15033680028) (lf 15033680028)) (node (lf 48933166948361) (lf 810742498443296812) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 1130537657895387172) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 8560172038198548529174) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 1107993268392165444) (lf 4765048839)) (node (lf 11068532865973856059428) (lf 1144031961552699408) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839167571) (lf 9371909858729212428340) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930598604) (lf 1130538762775740532) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 954848888547205148) (lf 11745222795) (lf 11745222795)) (node (lf 134152566751380) (lf 963856089681149980) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061472918) (lf 1144030862041284692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 1107960283043332104) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870385950048390) (lf 98963563241524) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 7379508369780556333096) (lf 1630403) (lf 1630403)) (node (lf 16980386013) (lf 1130538755796418572) (lf 16980386013) (lf 16980386013)) (node (lf 1024113) (lf 9002983963562884136974) (lf 1024113) (lf 1024113))) (node (node (lf 88255274414891845003001860) (lf 900805692213133328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 9298077842039919706156) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 138001997414456) (lf 15638241477) (lf 15638241477)) (node (lf 3440941) (lf 747687703466000420) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 91264834273318) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 918826688060915728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 9297978763947629002798) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 1130531062973005892) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368171745412) (lf 3187075) (lf 1062968266563715152) (lf 92368171745412)) (node (lf 11142328850567594852390) (lf 7895963154052764991516) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704738771155) (lf 9371954895824997842998) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584211053) (lf 7231799291609604079624) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013723795) (lf 89620801781790) (lf 12013723795) (lf 12013723795)) (node (lf 135252212498582) (lf 9371720695450234617886) (lf 135252212498582) (lf 135252212498582)) (node (lf 123709622509769) (lf 1130485978969063432) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986815033) (lf 675616913677795340) (lf 7986815033) (lf 7986815033))) (node (node (lf 221203) (lf 1008918479804039244) (lf 221203) (lf 221203)) (node (lf 1630279) (lf 9371846801737359360040) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1130531059751780372) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 8560181044298291658772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 108857020432440) (lf 1409359877)) (node (lf 31338833158153) (lf 954862082686615568) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472097464460) (lf 963865985285799982) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 128108541542568) (lf 138004547862608) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 15944059559947) (lf 95668450738192) (lf 9076861061328427384936) (lf 15944059559947)) (node (lf 1417385) (lf 9297942725255005323292) (lf 1417385) (lf 1417385)) (node (lf 9003002018649834406036) (lf 1008916275210747976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 8560036922513145774088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 1008898681950724136) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 900806794409476126) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1062934733338279944) (lf 1827037) (lf 1827037)) (node (lf 1007723) (lf 882782498147827724) (lf 1007723) (lf 1007723))) (node (node (lf 10551816850382935736334) (lf 117655261069379) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729259987013) (lf 9298167911833444024360) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 1062934734277804054) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 747680005273993238) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 1108015258624950328) (lf 13221666949)) (node (lf 3154468875) (lf 1144024264971190288) (lf 3154468875) (lf 3154468875)) (node (lf 62127843418185) (lf 900818889037381684) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930637) (lf 1108013062084804712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891447050372) (lf 139648916504592) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864341) (lf 900805694897848348) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881943) (lf 9371954907919625748556) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980596) (lf 9002893888271801679880) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 30238650327059) (lf 963865983540813870) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107741) (lf 1134993975838375966) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 882790748511567884) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 8559955861018387841038) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 138551552344176) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 819749697698054188) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 137999849816102) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 8560181045397803286550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 9003056050843736145988) (lf 13355786375)) (node (lf 11611234469) (lf 138546787516432) (lf 11611234469) (lf 11611234469)) (node (lf 14295916691) (lf 1135006070466281524) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 8559919828922833928200) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206178758790) (lf 89620667564060) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 9371954913417183887446) (lf 5973401685) (lf 5973401685)) (node (lf 140204310192311) (lf 9076770936559321677832) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5972877333) (lf 1008913531129298998) (lf 5972877333) (lf 5972877333)) (node (lf 46734412161093) (lf 810740299420041256) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 137998239203342) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 675621311724306452) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499013) (lf 1134992876326060048) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044945627757707400) (lf 9371900847131911159852) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676901) (lf 118755510911032) (lf 15906676901) (lf 15906676901)) (node (lf 3408175) (lf 891802890870915108) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1071947978161717286) (lf 1138823)) (node (lf 6715398561535624495238) (lf 1144006672784883728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947084) (lf 900815590502498350) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 1130537660042870852) (lf 16577781959) (lf 16577781959))) (node (node (lf 109962438189190) (lf 3441021) (lf 1099005860212703312) (lf 109962438189190)) (node (lf 11745452199) (lf 9371702679952213475356) (lf 11745452199) (lf 11745452199)) (node (lf 134704470319253) (lf 7822338331533634011208) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584211025) (lf 8559964864919107715080) (lf 7584211025) (lf 7584211025))) (node (node (lf 3556941843) (lf 1134993975838007326) (lf 3556941843) (lf 3556941843)) (node (lf 3825655861) (lf 7379508364282998194206) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687688) (lf 85221278416904) (lf 123159866687688) (lf 123159866687688)) (node (lf 958521) (lf 738667310071709708) (lf 958521) (lf 958521))) (node (node (lf 1269899) (lf 1135019269370642508) (lf 1269899) (lf 1269899)) (node (lf 14430052551) (lf 918826690477129768) (lf 14430052551) (lf 14430052551)) (node (lf 17114587295) (lf 1130534358286712852) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 1062930883168305172) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 127550328799288) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 1144013269854748688) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13624729743) (lf 9298167915131978907694) (lf 13624729743) (lf 13624729743)) (node (lf 128108407095464) (lf 138005219033168) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 24740152582149) (lf 112155286855696) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282405043) (lf 7822230220953321111580) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1144024264971518024) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 74772159856648) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087519248530) (lf 1144006675268616232) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558540946620442) (lf 9298077834343338311710) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 1098963530357309448) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 972854491232206860) (lf 2056427) (lf 2056427))) (node (node (lf 86441664369572064459407374) (lf 123156241973344) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120453641) (lf 9372080988917983051816) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 1107970730551590934) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 82468741251094) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 8560181070686570725444) (lf 1006706695)) (node (lf 15772000427) (lf 1144026463994478608) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418129) (lf 8265060178308352278580) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016382146554406048989228) (lf 1099008061853302892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17043571204107) (lf 711654507528044572) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593337364) (lf 8265060165114212745244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 8265105231896812109908) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 8560181037701221892104) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 1008913530592428078) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 7379472340983537303592) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 972854493581082636) (lf 6241820749) (lf 6241820749)) (node (lf 140204511707358) (lf 747675607227482126) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1466531) (lf 1144052854756982908) (lf 1466531) (lf 1466531)) (node (lf 119310502125765) (lf 7822320301741961707564) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 972868789379727398) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 1098960780235767830) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 972886377069412422) (lf 11208417415)) (node (lf 11611185293) (lf 6346391615862070296604) (lf 11611185293) (lf 11611185293)) (node (lf 8929188018558074372242) (lf 900819988549009462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 639585917635510280) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361882121) (lf 1134992876326379548) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 9372080982320913285148) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 1135030259722092640) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280234678) (lf 8781713103371979554824) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3825377289) (lf 918844288233209928) (lf 3825377289) (lf 3825377289)) (node (lf 97926681115941660810297348) (lf 7527091329569755938856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9298167940976408625308) (lf 1130531059349127182) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3293443) (lf 738671706507608084) (lf 3293443) (lf 3293443))) (node (node (lf 8412490009117514285188) (lf 810734797835190288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679563) (lf 9371909854331165917228) (lf 1679563) (lf 1679563)) (node (lf 1892455) (lf 129752774836280) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 1062939679261130788) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1062940778772955174) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1008900880973791248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 918829989012013102) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 1062958374113345606) (lf 1908841) (lf 1908841))) (node (node (lf 5033287691) (lf 3359103) (lf 1108015258624950352) (lf 5033287691)) (node (lf 16040452263) (lf 7527046286976412385308) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 9371864833728054919240) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584161873) (lf 738665111048454152) (lf 7584161873) (lf 7584161873))) (node (node (lf 5704491029) (lf 819747502097350696) (lf 5704491029) (lf 5704491029)) (node (lf 3825639465) (lf 9371756724247253647390) (lf 3825639465) (lf 3825639465)) (node (lf 761931) (lf 891797947497889800) (lf 761931) (lf 761931)) (node (lf 860249) (lf 76971183112204) (lf 860249) (lf 860249))) (node (node (lf 10478164998020038606868) (lf 1008922871206674499) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118210990497927) (lf 954855487496159272) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510288977) (lf 1130494776001740822) (lf 6510288977) (lf 6510288977)) (node (lf 3457297) (lf 8707908119275567382548) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 1044953867785797688) (lf 9463472261)) (node (lf 15637749927) (lf 100063074762768) (lf 15637749927) (lf 15637749927)) (node (lf 16040845455) (lf 9372080992216517935150) (lf 16040845455) (lf 16040845455)) (node (lf 15906726091) (lf 1130533263338471512) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 123156241842192) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 9371756723147742019612) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 9298113888429124780108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576213) (lf 1071931485487300616) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 900814488306475052) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 9298113863140357341214) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 698136016963354636) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 8560262104693537964044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302685) (lf 1135030262339436640) (lf 1302685) (lf 1302685)) (node (lf 48933703852101) (lf 9297942734051098345516) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 137999715598372) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 1107967979624529942) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 972885277557784644) (lf 2617368583)) (node (lf 1417261) (lf 1144030862041055248) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 9298113875234985246772) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590605) (lf 1108015258960576620) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603766799) (lf 819744752848519196) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 8265096193911231774748) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 1008922872280514644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 972852292208951304) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145159) (lf 1144009973803499566) (lf 118209782145159) (lf 118209782145159)) (node (lf 581699) (lf 774711502401011752) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 1071941932861472780) (lf 6241755165) (lf 6241755165)) (node (lf 8523849825) (lf 1062927584633225230) (lf 8523849825) (lf 8523849825))) (node (node (lf 29140078338053) (lf 756690501989793808) (lf 29140078338053) (lf 29140078338053)) (node (lf 119310502125705) (lf 9371846803936382615596) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564517) (lf 1130533259983028262) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 8707908120375079010326) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1140924421) (lf 3309935) (lf 1107994367903793222) (lf 1140924421)) (node (lf 1062944631225090188) (lf 8264852999531353325596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610133) (lf 9371864823832450269238) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773485231) (lf 666607515399782408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080250851336) (lf 810737553727979550) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104703966975552176150) (lf 756691606333358110) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 129752774959212) (lf 6510288981) (lf 6510288981)) (node (lf 974965) (lf 666609714423037964) (lf 974965) (lf 974965))) (node (node (lf 1261038683465875464) (lf 1008916274136809539) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 125908377247941) (lf 9297978760649094119464) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338079) (lf 1130485979774369812) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 972858889278521364) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 1008893184392282128) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663115) (lf 1135001672419770412) (lf 1663115) (lf 1663115)) (node (lf 7449927751) (lf 134148673929272) (lf 7449927751) (lf 7449927751)) (node (lf 3506485) (lf 1044925280483409956) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8560262117887677497380) (lf 90117)) (node (lf 88858040197222780681601030) (lf 810740295393411088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 9297969756748374245422) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 138001863278660) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 9076843028238220197958) (lf 79791760605864921497911300)) (node (lf 61027123585063) (lf 6715371533333206204444) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762974708232082422267924) (lf 9371909859828724056118) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718383) (lf 9002677715489687502856) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 963857187447791646) (lf 10134659219) (lf 10134659219)) (node (lf 100617260679318) (lf 8264916051025648255006) (lf 100617260679318) (lf 100617260679318)) (node (lf 729161) (lf 698139315229851656) (lf 729161) (lf 729161)) (node (lf 974937) (lf 8559955859918876213260) (lf 974937) (lf 974937))) (node (node (lf 1269787) (lf 954875276826345539) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 8265042157312772997160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843423) (lf 1130511268542185492) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 882786896194338836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 107757508788280) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 95665028186128) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097464516) (lf 9298113871936450363438) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 128108608430249) (lf 127553751547984) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 86865915133968) (lf 9076897081329353392216) (lf 13624270987)) (node (lf 11745468585) (lf 7527055294175667142684) (lf 11745468585) (lf 11745468585)) (node (lf 134704470204565) (lf 963880278936961096) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 7305658325498614562824) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 963877533915988008) (lf 117110136283283) (lf 117110136283283)) (node (lf 499763) (lf 7527172388865490616350) (lf 499763) (lf 499763)) (node (lf 1007699) (lf 1130522262853320712) (lf 1007699) (lf 1007699)) (node (lf 1024123) (lf 1098955282677432332) (lf 1024123) (lf 1024123))) (node (node (lf 14832345229) (lf 1144030862041055299) (lf 14832345229) (lf 14832345229)) (node (lf 1646665) (lf 9298122875837170237480) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 137998776270870) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 738672806019235862) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 1071984262045827128) (lf 11074117765)) (node (lf 1400875) (lf 1008916274136809488) (lf 1400875) (lf 1400875)) (node (lf 130856783495310) (lf 7527172400960118521908) (lf 130856783495310) (lf 130856783495310)) (node (lf 1941613) (lf 1130533264412213352) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 13087146000) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140480991253) (lf 7527172387765978988572) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415315) (lf 9371909871923351961676) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664330421) (lf 7969876220142187741192) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691241495) (lf 94568939651116) (lf 3691241495) (lf 3691241495)) (node (lf 8389107765) (lf 1008893185466564638) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1130494775330652172) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703836) (lf 9003074034455920082956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 9371756731943835041836) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1107975678689460260) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 8707745990788493377558) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 8560262135479863541828) (lf 9597689991)) (node (lf 11068532857727317475340) (lf 123152819290128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 1008905280094470196) (lf 5704933395) (lf 5704933395)) (node (lf 1135037413930598572) (lf 5460866824533992112136) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480967) (lf 963856087936163868) (lf 10671480967) (lf 10671480967)) (node (lf 1098977826827436180) (lf 9298122869240100470812) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 9372081013107238862932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 8560262102494514708488) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386419851398) (lf 918834384642531382) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1663171) (lf 7527082322370501181480) (lf 1663171) (lf 1663171)) (node (lf 15101304989) (lf 738675560569667598) (lf 15101304989) (lf 15101304989)) (node (lf 1024097) (lf 8707908115977032499214) (lf 1024097) (lf 1024097))) (node (node (lf 99517413531813) (lf 954848888546885648) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906121) (lf 9371864818334892130348) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 10402529336) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 7969741127546529169444) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 972868784883171366) (lf 1204357)) (node (lf 127005875314855) (lf 1008898681950502928) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947140) (lf 9371765740242601426990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 3219847) (lf 1098997064119550032) (lf 109960357789828)) (node (lf 11142328842320922066958) (lf 8264898035527627112476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311307530389) (lf 1135007169977909302) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946257) (lf 7305586267904576503816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 86868935335966) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 783713204097630238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622493385) (lf 738675560167014408) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986683961) (lf 7969669056758351577100) (lf 7986683961) (lf 7986683961))) (node (node (lf 1286299) (lf 112157702848579) (lf 1286299) (lf 1286299)) (node (lf 12027736542807803314182) (lf 7822338313941447966760) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 14967038111) (lf 1062934734143586324) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 8707754996888236507156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 1044943972181000248) (lf 2483101701)) (node (lf 57728185999397) (lf 1008905279020367888) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 9298122879135705120814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 138004682096720) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740152582155) (lf 98966985670672) (lf 9076897090125446414440) (lf 24740152582155)) (node (lf 11678351528) (lf 9371729701549977747484) (lf 11678351528) (lf 11678351528)) (node (lf 9003002017000365523092) (lf 9298167929425630068808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 8707610875103090622472) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 1008913530189774888) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 9298059819944828796958) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1130533257969762312) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 7969876222341210996748) (lf 2072827) (lf 2072827))) (node (node (lf 10551960965571011592206) (lf 1135024762163740739) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 9371954888128416448552) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 1071941933532561430) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 7305658333195195957270) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 1108019656671526968) (lf 13221798021)) (node (lf 7181033515) (lf 1008918473160097808) (lf 7181033515) (lf 7181033515)) (node (lf 44535388905489) (lf 9298059832039456702516) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727060930605) (lf 1130538761970434152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453707914) (lf 139646432993296) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987297813) (lf 9298059818845317169180) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 1135019264605814860) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513849524) (lf 9076680864566774104072) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447049751) (lf 1008901980485435427) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 1144001175227334686) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1130511268005314572) (lf 6510321741) (lf 6510321741)) (node (lf 140204310388959) (lf 7969669057857863204878) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1351843) (lf 139648916504688) (lf 1351843) (lf 1351843)) (node (lf 57730333745161) (lf 9297978762848117375020) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 1130511269750145062) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 972859988790345750) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 9076843027138708570180) (lf 10134610055)) (node (lf 11611234445) (lf 139646433361936) (lf 11611234445) (lf 11611234445)) (node (lf 16309215443) (lf 1144013269855240244) (lf 16309215443) (lf 16309215443)) (node (lf 1135037413527748780) (lf 8707493781512778776584) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9346855575561) (lf 85769423708188) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 9371954881531346681884) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 1135024762163953750) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 8707908112678497615880) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3825393673) (lf 100066497790006) (lf 3825393673) (lf 3825393673)) (node (lf 55531042086981) (lf 9297969753449839362088) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353229) (lf 1130511268139532302) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 675621313334919188) (lf 3187075) (lf 3187075))) (node (node (lf 125906229502117) (lf 1144000075715018768) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262138234951729288) (lf 8265105209906579554348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 138003205521464) (lf 16443547845) (lf 16443547845)) (node (lf 3440943) (lf 90165322645540) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1098969576328593446) (lf 1204359)) (node (lf 8486322024707362447522) (lf 783720896249823248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939107644646129676) (lf 9298059828740921819182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927))) (node (node (lf 109962438189188) (lf 3473789) (lf 1108013059601662032) (lf 109962438189188)) (node (lf 11745452175) (lf 6420241642551826022428) (lf 11745452175) (lf 11745452175)) (node (lf 134705007239381) (lf 7896125307828606435400) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584194665) (lf 8707538817509052563464) (lf 7584194665) (lf 7584194665))) (node (node (lf 29139004465171) (lf 1144001175226966046) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655849) (lf 7822230222052832739358) (lf 3825655849) (lf 3825655849)) (node (lf 123159866671304) (lf 137997836550152) (lf 123159866671304) (lf 123159866671304)) (node (lf 7852597337) (lf 8560027917512914272268) (lf 7852597337) (lf 7852597337))) (node (node (lf 1286173) (lf 1144026463994478659) (lf 1286173) (lf 1286173)) (node (lf 15503794375) (lf 9298077839840896450600) (lf 15503794375) (lf 15503794375)) (node (lf 1843297) (lf 1098963531162615828) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 1098959680724140052) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 129749620490296) (lf 2483200005)) (node (lf 10920940896786378424328) (lf 918834384642424848) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16040681615) (lf 9371954891426951331886) (lf 16040681615) (lf 16040681615)) (node (lf 7449976939) (lf 1044953871208480856) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957921293) (lf 112163272884240) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 8264952078723155656732) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 9372081006510169096264) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564533) (lf 972852292208754696) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087049461892) (lf 1144021519011135528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 9371864810638310735902) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1130537656016338952) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 1044912086343876620) (lf 2072701) (lf 2072701))) (node (node (lf 10671546511) (lf 123152819290179) (lf 10671546511) (lf 10671546511)) (node (lf 57730333745223) (lf 7527055302971760164908) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 1130538756467507222) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 972859988790149142) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 8707755023276515573828) (lf 1543577607)) (node (lf 11745452171) (lf 1008922871206674448) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 918833287546896436) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 1130537662727225452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25839664226315) (lf 756694358065217564) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593222676) (lf 918820093407363100) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 963886876006727764) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800691) (lf 8707754990291166740488) (lf 8523800691) (lf 8523800691))) (node (node (lf 100615985488007) (lf 95668451278894) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341871) (lf 7527046293573482151976) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 1130531059214909452) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678942) (lf 78070694739982) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 1144052852273938499) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 7896107278036934131756) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1044926383417786406) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 8560262110191096102934) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3539307) (lf 1044943972181082182) (lf 13355901063)) (node (lf 15906218149) (lf 6641539521041959993372) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 9298059833138968330294) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 8559928836122088685576) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1224988445433233416) (lf 1144003926019784732) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93694038668630720082395158) (lf 6346436652957855711262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401673) (lf 1144037459111051360) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 9003074032256896827400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972860937) (lf 954873077803057219) (lf 5972860937) (lf 5972860937)) (node (lf 117111747322053) (lf 7896026211044618059816) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 1062934733740933134) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 738671708118220820) (lf 3326211) (lf 3326211))) (node (node (lf 8412526037914533249156) (lf 819741997224149008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772262603) (lf 1008900882047959084) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 138004547862584) (lf 7449944167) (lf 7449944167)) (node (lf 3391797) (lf 882795692287361060) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 8560262118987189125158) (lf 1335435)) (node (lf 1384489) (lf 94565516541968) (lf 1384489) (lf 1384489)) (node (lf 130305886871693) (lf 9298077843139431333934) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161865) (lf 1130533262130511942) (lf 7584161865) (lf 7584161865))) (node (node (lf 9597722763) (lf 3383707) (lf 8707908156658962727000) (lf 9597722763)) (node (lf 16040452239) (lf 8264916049926136627228) (lf 16040452239) (lf 16040452239)) (node (lf 134704738771093) (lf 954873079682203720) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992464) (lf 7969732104954111623176) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704687637) (lf 900812295390167080) (lf 5704687637) (lf 5704687637)) (node (lf 3825639465) (lf 7896026205547059920926) (lf 3825639465) (lf 3825639465)) (node (lf 778323) (lf 1130512367248523272) (lf 778323) (lf 778323)) (node (lf 860217) (lf 972854491232010252) (lf 860217) (lf 860217))) (node (node (lf 10478164998020038606860) (lf 1008922877850550356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503909063) (lf 9298113868637915480104) (lf 15503909063) (lf 15503909063)) (node (lf 12986944728738600517712) (lf 85222217941014) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490065) (lf 9003056024455457079316) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 1062968266563715128) (lf 10000343173)) (node (lf 11342749833) (lf 1135007169977434128) (lf 11342749833) (lf 11342749833)) (node (lf 130856783528134) (lf 8264961099116549947444) (lf 130856783528134) (lf 130856783528134)) (node (lf 15906726059) (lf 1130534362850115672) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000833945388945089052676) (lf 123151745310736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16308920467) (lf 7527091322972686172188) (lf 16308920467) (lf 16308920467)) (node (lf 103367511405016791359471638) (lf 9371900864724097204300) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664576181) (lf 1098953083654176776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080563219) (lf 918828892922937388) (lf 2080563219) (lf 2080563219)) (node (lf 2056347) (lf 9371900839435329765406) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1130481581190922252) (lf 1728715) (lf 1728715)) (node (lf 139104664527069) (lf 8707836057283482812428) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15100797085) (lf 1135030259721961539) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874309) (lf 9371729710346070769708) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 972867689868099620) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 7305793441184017317910) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 1044942872669454404) (lf 4764852231)) (node (lf 33538124849165) (lf 1008923970718318608) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716473473078755400) (lf 9371900851529957670964) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127590573) (lf 1130538762238869612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448974183116652550) (lf 900805692213452828) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 954848890426392604) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 9298167936022699835476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260727) (lf 1044909887320621064) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 819742003734659206) (lf 819754099167117364) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 614467) (lf 9371720700947792756776) (lf 614467) (lf 614467)) (node (lf 8389369885) (lf 1130534357749841932) (lf 8389369885) (lf 8389369885)) (node (lf 1040497) (lf 1098956382189060110) (lf 1040497) (lf 1040497))) (node (node (lf 55528894341157) (lf 783712100156669968) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147913) (lf 7822338316140471222316) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 1130537658029604902) (lf 6778560549) (lf 6778560549)) (node (lf 3457321) (lf 9003056025554968707094) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2751602697) (lf 3457393) (lf 8560262136579375169606) (lf 2751602697)) (node (lf 1433647) (lf 711654510547943452) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 954863184077553718) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040943791) (lf 666607517010395144) (lf 16040943791) (lf 16040943791))) (node (node (lf 1225023080250834952) (lf 819741998096760862) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407757334) (lf 9297915704756752678942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 698134917183275016) (lf 5973385289) (lf 5973385289)) (node (lf 7986913385) (lf 7231790286609372577804) (lf 7986913385) (lf 7986913385))) (node (node (lf 1261056275651919880) (lf 109958679560259) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 117111747289221) (lf 9371765736944066543656) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604055) (lf 738675560972320788) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 1044916484390191124) (lf 3514795) (lf 3514795))) (node (node (lf 25841275035655) (lf 86868935032848) (lf 25841275035655) (lf 25841275035655)) (node (lf 15772246155) (lf 1144008871808729132) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 138005084799032) (lf 7449927719) (lf 7449927719)) (node (lf 3359031) (lf 1062939679261327396) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8707908128071660404772) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 819747494782369808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 8264961095818015064110) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 972885279906660420) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111943) (lf 3449251) (lf 9076861042636729712710) (lf 110512261111943)) (node (lf 61026049777679) (lf 7379454319987958022172) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400518164) (lf 1008906379606097974) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144045712696983726) (lf 6124994647185017716744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 1008893184392585246) (lf 12013707411) (lf 12013707411)) (node (lf 135252212596902) (lf 774706004842872862) (lf 135252212596902) (lf 135252212596902)) (node (lf 123709622509781) (lf 1130484879457419272) (lf 123709622509781) (lf 123709622509781)) (node (lf 974905) (lf 8707529812508821061644) (lf 974905) (lf 974905))) (node (node (lf 237595) (lf 963882476215304259) (lf 237595) (lf 237595)) (node (lf 8412670170696942895236) (lf 900812291967615016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114603743) (lf 137998642053140) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 8560172037099036901396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3375433) (lf 1044942872669356088) (lf 1089541)) (node (lf 57728185999399) (lf 1135002771930857488) (lf 57728185999399) (lf 57728185999399)) (node (lf 990904631520952460) (lf 9371900848231422787630) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 128108474212521) (lf 138004279394384) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 94568939094032) (lf 8781713156148537688168) (lf 7453250302387237781643)) (node (lf 1433773) (lf 8264925057125391384604) (lf 1433773) (lf 1433773)) (node (lf 9003002018649834406084) (lf 9298122893429356281928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 747672310303211528) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 1008898681950502947) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 7822320294045380313118) (lf 499755) (lf 499755)) (node (lf 679963) (lf 1044920334828765192) (lf 679963) (lf 679963)) (node (lf 1040507) (lf 1107962482066391052) (lf 1040507) (lf 1040507))) (node (node (lf 990878240020267148) (lf 1008923970718318659) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 9371909852132142661672) (lf 44535120453701) (lf 44535120453701)) (node (lf 827427) (lf 1044920335768289302) (lf 827427) (lf 827427)) (node (lf 3424537) (lf 738672807629848598) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 1099005860212703288) (lf 13221601413)) (node (lf 3154485291) (lf 109958679560208) (lf 3154485291) (lf 3154485291)) (node (lf 1071978770662473870) (lf 7822320306140008218676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727060930667) (lf 1130534363923857512) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774704907278172292) (lf 138549404860432) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638464533) (lf 7822320292945868685340) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1008918474234003532) (lf 119311441748119) (lf 119311441748119)) (node (lf 134705544077493) (lf 8560172030501967134728) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5838725143) (lf 94565516730412) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 9298167906335885885470) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 85221546852364) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 9076861010750892507148) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 138549404860528) (lf 319523) (lf 319523)) (node (lf 57730333810761) (lf 7527091331768779194412) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 91263223513115) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 891795194960723990) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 8707836088069808390212) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 1135030259721961488) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430150867) (lf 9298167918430513791028) (lf 14430150867) (lf 14430150867)) (node (lf 1067481769849749676) (lf 630578718380752904) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 1008892084880957468) (lf 11745222791) (lf 11745222791)) (node (lf 134152566636692) (lf 9371909845535072895004) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777753) (lf 1008923971792142422) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 8707836055084459556872) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1543675913) (lf 963870381587324982) (lf 1543675913) (lf 1543675913)) (node (lf 1728707) (lf 7822230227550390878248) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 1130494775464869902) (lf 14832804045) (lf 14832804045)) (node (lf 8389533793) (lf 9003056021156922195982) (lf 8389533793) (lf 8389533793))) (node (node (lf 125906229469349) (lf 1008892084880637968) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044953874296258756) (lf 8265096202707324796972) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443613413) (lf 16844980280) (lf 16443613413) (lf 16443613413)) (node (lf 3506477) (lf 8560036937906308562980) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1044926379994841126) (lf 1335429)) (node (lf 127005875364007) (lf 92366493253648) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344237589254090412032012) (lf 7527172397661583638574) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812293645844612) (lf 3391869) (lf 1108004263508508752) (lf 900812293645844612)) (node (lf 11142328850567594852366) (lf 756690506821730332) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704470319301) (lf 1144014369366868022) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211049) (lf 675614716265152520) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161436819) (lf 107212987826206) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 9297942726354516951070) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687700) (lf 747682759421771784) (lf 123159866687700) (lf 123159866687700)) (node (lf 958569) (lf 8707538819708075819020) (lf 958569) (lf 958569))) (node (node (lf 1302683) (lf 112163273179212) (lf 1302683) (lf 1302683)) (node (lf 98531217821732469624815622) (lf 7896125290236420390952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2089183) (lf 1130533258775068692) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 972858889278717972) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 1062958370958917688) (lf 4630585349)) (node (lf 57727112224777) (lf 98963563118608) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097415308) (lf 9371909855430677545006) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1049465172316979368) (lf 138005084799056) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42332338626571) (lf 109955995164688) (lf 9076870070726705397868) (lf 42332338626571)) (node (lf 1466419) (lf 7379508363183486566428) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 9371954905720602493000) (lf 1761367) (lf 1761367)) (node (lf 7852679221) (lf 882780298319167496) (lf 7852679221) (lf 7852679221))) (node (node (lf 810733704834072708) (lf 92369916395560) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007679) (lf 9371846796239801221150) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1071941932593037320) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 891789697402585100) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777399830) (lf 1144031961552699459) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933703852103) (lf 1134999473396514856) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 1098963531296833558) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 747680006884605974) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3473751) (lf 891820483728162884) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 112157702848528) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 9371846808334429126708) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722466349) (lf 1071986464089030764) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828892453707908) (lf 139651063988240) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93089501971846011145191444) (lf 9371846795140289593372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441649815) (lf 1144026463994773580) (lf 119311441649815) (lf 119311441649815)) (node (lf 1103514964915290292) (lf 891787498379329544) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488019) (lf 1008901984982138926) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 9372080983420424912926) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 85221547048972) (lf 8389402717) (lf 8389402717)) (node (lf 140204511772910) (lf 738668409583337486) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1368227) (lf 139646433361987) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 9371765739143089799212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 1130512369261789222) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 1044917583902015510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 9003074065242245660740) (lf 11208351879)) (node (lf 15906218155) (lf 1144052852273938448) (lf 15906218155) (lf 15906218155)) (node (lf 14430134419) (lf 9372080995515052818484) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 5534662808028219293704) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 107212853608476) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 1134992876326748188) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 1144031961552912470) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365782) (lf 9003056017858387312648) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5972877321) (lf 918844286085726280) (lf 5972877321) (lf 5972877321)) (node (lf 97926090784102505085681668) (lf 9371756729744811786280) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 85221681266702) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 7969669061156398088212) (lf 3195139) (lf 3195139))) (node (node (lf 125905692565637) (lf 756691601501437968) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874296258696) (lf 963864885774172204) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443547813) (lf 127553751547960) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 972867685371543588) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 972868784883367974) (lf 1335431)) (node (lf 8486285992611741450374) (lf 900814488306286608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114897932) (lf 9371846805035894243374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 138001997496390) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3506557) (lf 1071986461069115472) (lf 1138699)) (node (lf 16040452267) (lf 6715389547731715719196) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 918844282663174216) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722695761) (lf 6125057697579801018376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801122323) (lf 1144021518340046878) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825655849) (lf 810734801861902366) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 882790748243132424) (lf 778333) (lf 778333)) (node (lf 7852597305) (lf 8560036924712169029644) (lf 7852597305) (lf 7852597305))) (node (node (lf 10478020865789331144716) (lf 1144026468625399884) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490512007) (lf 9371864816135868874792) (lf 13490512007) (lf 13490512007)) (node (lf 6510338129) (lf 1130537656821645332) (lf 6510338129) (lf 6510338129)) (node (lf 3408145) (lf 8560262109091584475156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 134148203872312) (lf 4630683653)) (node (lf 11342766245) (lf 954863182198259728) (lf 11342766245) (lf 11342766245)) (node (lf 14966907023) (lf 1135002771931398190) (lf 14966907023) (lf 14966907023)) (node (lf 109412288176133265261412394) (lf 1130531064315183192) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 42333143965709) (lf 116553870237712) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936883) (lf 810733702350274588) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151174) (lf 8265096220299510841420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 1044909887320424456) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957683957892) (lf 783720904101576748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466523) (lf 8265096195010743402526) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1107970729612066824) (lf 1827019) (lf 1827019)) (node (lf 8389566573) (lf 1062926485121794060) (lf 8389566573) (lf 8389566573))) (node (node (lf 14966579351) (lf 123158389456992) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 8264925065921484406828) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 747687708499165220) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 1062931982679736342) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 9002902928456405270596) (lf 2617319431)) (node (lf 15772016811) (lf 116555749425168) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 8265096207105371308084) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639725) (lf 1108015258624950299) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204103) (lf 774708756574732316) (lf 17043571204103) (lf 17043571204103)) (node (lf 99517816152213) (lf 9298077833243826683932) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 9298122900026426048596) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 9002902895471056437256) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171532423) (lf 1135002774548742190) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341855) (lf 7895981175048344272936) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1062934733606715404) (lf 6241820701) (lf 6241820701)) (node (lf 1040509) (lf 972855590743638030) (lf 1040509) (lf 1040509))) (node (node (lf 29140078370853) (lf 1144052856904466556) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 900814490990870572) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1130531060959739942) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 9002983967960930648086) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 1062958370958999622) (lf 13356032135)) (node (lf 15906218125) (lf 6715326497336932417564) (lf 15906218125) (lf 15906218125)) (node (lf 64327403610181) (lf 9371846809433940754486) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503584176538450182190) (lf 8707502788712033533960) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10035389073414974177288) (lf 1144000075715338268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855654) (lf 7527028273677414498334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729175) (lf 9372081019704308629600) (lf 729175) (lf 729175)) (node (lf 1144050110474928310) (lf 9076861008551869251592) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5973155861) (lf 954873085252239432) (lf 5973155861) (lf 5973155861)) (node (lf 125907840344261) (lf 8264961092519480180776) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338135) (lf 1130533258372415502) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 747678905762365460) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 900806791724777488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 9298167914032467279916) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 130852286480440) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 891802891542118436) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 8707908129171172032550) (lf 1597579)) (node (lf 31338833174565) (lf 1135001672419213328) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629957) (lf 9371864819434403758126) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584161833) (lf 1130534361642156102) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476770955) (lf 3506559) (lf 9003056061838852423768) (lf 11476770955)) (node (lf 131403384971407) (lf 774704905331245084) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 9298113886230101524552) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 8560027915313891016712) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 900827139132686376) (lf 46732801187861) (lf 46732801187861)) (node (lf 466997) (lf 819742001116659742) (lf 466997) (lf 466997)) (node (lf 778315) (lf 85221278613512) (lf 778315) (lf 778315)) (node (lf 729145) (lf 1044912086343680012) (lf 729145) (lf 729145))) (node (node (lf 85837127663780156267462668) (lf 116555749425219) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430036103) (lf 9371900844932887904296) (lf 14430036103) (lf 14430036103)) (node (lf 15101321433) (lf 137998776074262) (lf 15101321433) (lf 15101321433)) (node (lf 3522833) (lf 9003074038853966594068) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 1098997064119550008) (lf 11074084997)) (node (lf 15637749925) (lf 1144014369366392848) (lf 15637749925) (lf 15637749925)) (node (lf 122059348295822) (lf 819754095744565300) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040943819) (lf 1130537661385048152) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 123158389325840) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 8264961085922410414108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 8265105227498765598796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134706483601589) (lf 1107960283043135496) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3691175955) (lf 963864884029186092) (lf 3691175955) (lf 3691175955)) (node (lf 137450900242586) (lf 963857189192777758) (lf 137450900242586) (lf 137450900242586)) (node (lf 2056403) (lf 666609718919331852) (lf 2056403) (lf 2056403)) (node (lf 139105000128748) (lf 9002983962463372509196) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1843359) (lf 1135030264486920288) (lf 1843359) (lf 1843359)) (node (lf 44535120437257) (lf 7379508371979579588652) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 1044925283906158628) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 882787995705966614) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 1062957271447371844) (lf 2617434119)) (node (lf 59926403915789) (lf 117655261069328) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716465226405969936) (lf 963869283820683316) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 130307497500845) (lf 1130538762373087342) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961448981879698046982) (lf 900827138327379996) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 99517749035156) (lf 9298113862040845713436) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061571222) (lf 9371954912317672259668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 65428660084791) (lf 1062924286098538504) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 963857191810515078) (lf 1008905279020490804) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 680003) (lf 8264925063722461151272) (lf 680003) (lf 680003)) (node (lf 15101305045) (lf 1130537656284774412) (lf 15101305045) (lf 15101305045)) (node (lf 1040481) (lf 1062927584633421838) (lf 1040481) (lf 1040481))) (node (node (lf 88253503491431971867082756) (lf 810733698323546128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107668906181) (lf 8265060173910305767468) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 1107976778201088038) (lf 15906709733) (lf 15906709733)) (node (lf 3375405) (lf 9076861016248450646038) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4899086345) (lf 3482023) (lf 8707836089169320017990) (lf 4899086345)) (node (lf 25841409253391) (lf 9297870667660967264284) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632900) (lf 9371900852629469298742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 7969660047360073564168) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 900806791725080606) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 9371702681051725103134) (lf 135801968418983) (lf 135801968418983)) (node (lf 729173) (lf 1130480481410842632) (lf 729173) (lf 729173)) (node (lf 7986913369) (lf 7305577262904345001996) (lf 7986913369) (lf 7986913369))) (node (node (lf 1261056277933637652) (lf 109964249923656) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 125907840311429) (lf 7527172394363048755240) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376054815) (lf 1130493676355878932) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 1062930883168108564) (lf 3383707) (lf 3383707))) (node (node (lf 56628003282983) (lf 1134993975837704208) (lf 56628003282983) (lf 56628003282983)) (node (lf 1679437) (lf 9372080991117006307372) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 138005219033144) (lf 7986798663) (lf 7986798663)) (node (lf 3408183) (lf 1071946878650286116) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 1106053) (lf 3473723) (lf 9076861023945032040484) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 900812289282998288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 819750797209681966) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 1130522266879852612) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111941) (lf 3539321) (lf 1044953867785797712) (lf 110512261111941)) (node (lf 11142112669538808283150) (lf 7527028272577902870556) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311307530437) (lf 9298167919530025418806) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946281) (lf 675614714654539784) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 1008913529518686238) (lf 14161191059) (lf 14161191059)) (node (lf 135252212596886) (lf 9297933719155262193694) (lf 135252212596886) (lf 135252212596886)) (node (lf 119311441764553) (lf 698140414741495816) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986815065) (lf 9002677717688710758412) (lf 7986815065) (lf 7986815065))) (node (node (lf 253979) (lf 1008918473160097859) (lf 253979) (lf 253979)) (node (lf 8412670172895966150788) (lf 9298059825442386935848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827031) (lf 1044920335634071572) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 891794095449096212) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3408201) (lf 1062957271447273528) (lf 872488965)) (node (lf 57727112241161) (lf 1144009971319816208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062962225558880396) (lf 8265105211006091182126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 128108541542600) (lf 129752774836304) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 94562496643088) (lf 9003074085033454960744) (lf 1155085)) (node (lf 1433769) (lf 783712104586002460) (lf 1433769) (lf 1433769)) (node (lf 8117540287063797563540) (lf 9371909869724328706120) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16309182643) (lf 7969741112153366380552) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 1008898686447255592) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007677) (lf 8265042151815214858270) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 1130531058946473992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007731) (lf 7305793435686459179020) (lf 1007731) (lf 1007731))) (node (node (lf 1302559) (lf 1008923977362178134) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 1008898683024703528) (lf 48933166964805) (lf 48933166964805)) (node (lf 843843) (lf 1130531059885998102) (lf 843843) (lf 843843)) (node (lf 3473689) (lf 7969732112650693017622) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 1108013059601662008) (lf 11074183301)) (node (lf 3020251147) (lf 1135017065582231568) (lf 3020251147) (lf 3020251147)) (node (lf 53331750395977) (lf 8265042163909842763828) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792478797) (lf 1130537662458789992) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918820095354028164) (lf 138546787147792) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 8265042150715703230492) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881991) (lf 9298167931624653324364) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980628) (lf 8707745983091911983112) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838921751) (lf 1135001675037114412) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 9371954882630858309662) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 137998104985612) (lf 1810525) (lf 1810525)) (node (lf 8523800687) (lf 666610813934665742) (lf 8523800687) (lf 8523800687))) (node (node (lf 352291) (lf 138546787516483) (lf 352291) (lf 352291)) (node (lf 48933703852041) (lf 8264961094718503436332) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 91269867438118) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 7969885235038023893014) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 8707908145663846449220) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 1144037459110920208) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16309199059) (lf 9371954894725486215220) (lf 16309199059) (lf 16309199059)) (node (lf 1135037413930401964) (lf 630578719991365640) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745353871) (lf 1008913529384468508) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 1008892085954936860) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 9298167937122211463254) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 9002983960264349253640) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3825393685) (lf 1008906378532118582) (lf 3825393685) (lf 3825393685)) (node (lf 1613893) (lf 8264952085320225423400) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 85221681070094) (lf 16980353237) (lf 16980353237)) (node (lf 925793) (lf 9076861011850404134926) (lf 925793) (lf 925793))) (node (node (lf 125905424130181) (lf 85769423388688) (lf 125905424130181) (lf 125905424130181)) (node (lf 972888033719779464) (lf 954857686519414828) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676933) (lf 118757658394680) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 8707610890496253411364) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1062940778772758566) (lf 1597573)) (node (lf 127005338427527) (lf 1134999473395925008) (lf 127005338427527) (lf 127005338427527)) (node (lf 100344827885064449117683724) (lf 8265042160611307880494) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 3416479) (lf 1062977062656868432) (lf 900812293645844612)) (node (lf 11142328850567594819598) (lf 9297915703657241051164) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 117112149942421) (lf 9372080996614564446262) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913489) (lf 7969669054559328321544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 1134996726899245086) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 9371729702649489375262) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647496) (lf 1130494775062216712) (lf 119311374647496) (lf 119311374647496)) (node (lf 958553) (lf 9076473701182937939980) (lf 958553) (lf 958553))) (node (node (lf 1269907) (lf 1135019264605519939) (lf 1269907) (lf 1269907)) (node (lf 12027736550504384708614) (lf 8265060171711282511912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1826975) (lf 1071941933398343700) (lf 1826975) (lf 1826975)) (node (lf 3211535) (lf 1044916484390387732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 118753162035256) (lf 2483134469)) (node (lf 57728185999369) (lf 1135006070465789968) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040681671) (lf 1008901981559586862) (lf 16040681671) (lf 16040681671)) (node (lf 128108541313192) (lf 135250333057104) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 15944059559941) (lf 109964249595920) (lf 9076897092324469669996) (lf 15944059559941)) (node (lf 3691421747) (lf 7527082315773431414812) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1135017065582559304) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566549) (lf 891787497708126216) (lf 8389566549) (lf 8389566549))) (node (node (lf 954848892909928580) (lf 1134999476013858856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 417835) (lf 918821192918990878) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 8560181039900245147660) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 1144031966183538774) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 1144006672785473576) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 1130537656955863062) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 7969741119849947774998) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3539287) (lf 7969885260326791331908) (lf 1105927)) (node (lf 11611234443) (lf 1135019264605519888) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395921) (lf 7822338320538517733428) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792233005) (lf 1130534364192292972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 734173611149213724) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 7822338307344378200092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 9372081008709192351820) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041811574325428) (lf 7969885227341442498568) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118208171532435) (lf 1008901980485607470) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 6715389554328785485864) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 137998105182220) (lf 6510321693) (lf 6510321693)) (node (lf 140204511772894) (lf 8560027918612425900046) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1400995) (lf 139651063988336) (lf 1400995) (lf 1400995)) (node (lf 99135754527523827993837576) (lf 7527172396562072010796) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047258181) (lf 137999850012710) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 1062931982679932950) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 9076861041537218084932) (lf 13355835527)) (node (lf 130303739125901) (lf 6198817663272125448220) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309182611) (lf 8265042165009354391606) (lf 16309182611) (lf 16309182611)) (node (lf 62129856929839) (lf 6051171642093026263048) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 44531361898505) (lf 1134996726765027356) (lf 44531361898505) (lf 44531361898505)) (node (lf 30239992635415) (lf 1144000075715706908) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288983) (lf 9372081014206750490710) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365750) (lf 9076842994153359736840) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5973155863) (lf 918844280247222339) (lf 5973155863) (lf 5973155863)) (node (lf 97926681079912863791333380) (lf 7379517376979811090472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353181) (lf 1044920335231418382) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 8707538824106122330132) (lf 3219847) (lf 3219847))) (node (node (lf 8412526040113757855906) (lf 774706000279355408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044953874296242312) (lf 9298122878036193493036) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15369543845) (lf 138004279394360) (lf 15369543845) (lf 15369543845)) (node (lf 3506479) (lf 1044925280483213348) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1044926379995037734) (lf 1597575)) (node (lf 8486322021408760414342) (lf 918828887084204048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871749) (lf 8265060175009817395246) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 1130531063107223622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3539325) (lf 1099008059235991632) (lf 1006739467)) (node (lf 11745419407) (lf 7379472334386467536924) (lf 11745419407) (lf 11745419407)) (node (lf 134704738771141) (lf 9298077857433082495048) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194641) (lf 738665109437841416) (lf 7584194641) (lf 7584194641))) (node (node (lf 3557007381) (lf 810740302842593320) (lf 3557007381) (lf 3557007381)) (node (lf 466999) (lf 9297969747952281223198) (lf 466999) (lf 466999)) (node (lf 761939) (lf 1130511267736879112) (lf 761939) (lf 761939)) (node (lf 7852466233) (lf 882782497342423052) (lf 7852466233) (lf 7852466233))) (node (node (lf 10478164980977407000588) (lf 963886874261880899) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127008023060679) (lf 8265096200508301541416) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510321745) (lf 1130538756333289492) (lf 6510321745) (lf 6510321745)) (node (lf 3440913) (lf 9002983966861419020308) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 135247849717816) (lf 4630814725)) (node (lf 11342766217) (lf 1008906378532012048) (lf 11342766217) (lf 11342766217)) (node (lf 16040648847) (lf 1144009971320356910) (lf 16040648847) (lf 16040648847)) (node (lf 16040960235) (lf 1062968269717995608) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217707533) (lf 117653516083216) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 9297969746852769595420) (lf 12282388627) (lf 12282388627)) (node (lf 103366625961301253300994070) (lf 954875278705459276) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 1062924286098341896) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087519248516) (lf 810742501865848876) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056371) (lf 954849989938020382) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 1130538755527983112) (lf 2056415) (lf 2056415)) (node (lf 8389501021) (lf 1098955282677628940) (lf 8389501021) (lf 8389501021))) (node (node (lf 999886538786652302) (lf 1135030259721961507) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259986953) (lf 783720900679024684) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 90170355810340) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 1098960780235571222) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 9076689904751377694788) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 1135023662652096528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843385361) (lf 954862084565925940) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307900154029) (lf 1108015261108060268) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25839664226311) (lf 783712101566103580) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702322573477) (lf 9371864809538799108124) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 9371909876321398472788) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 9076689871766028861448) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782210711) (lf 1135002771931029550) (lf 118209782210711) (lf 118209782210711)) (node (lf 565315) (lf 8264916056523206393896) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 1130533258238197772) (lf 8389369933) (lf 8389369933)) (node (lf 8523849841) (lf 1044913185855307790) (lf 8523849841) (lf 8523849841))) (node (node (lf 55528894308389) (lf 711654505045000208) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668906183) (lf 9298059827641410191404) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564549) (lf 1062940781927301158) (lf 7852564549) (lf 7852564549)) (node (lf 3375401) (lf 9076770944255903072278) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122313) (lf 3309933) (lf 1098987168514834502) (lf 1122313)) (node (lf 130303739076749) (lf 7526983236581629083676) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 918834387058524214) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718443) (lf 5534689829625983565832) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023080250851340) (lf 774708756708950046) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855638) (lf 8264898036627138740254) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 1144052852273938544) (lf 6510288981) (lf 6510288981)) (node (lf 9372058511608756486326) (lf 639588116658765836) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5973155849) (lf 963880277192015939) (lf 5973155849) (lf 5973155849)) (node (lf 112713432342661) (lf 819747498674798632) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523620447) (lf 698140415546802196) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 81369229623316) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 918821190502694928) (lf 1368103) (lf 1368103)) (node (lf 1925323) (lf 9371954890327439704108) (lf 1925323) (lf 1925323)) (node (lf 7047274535) (lf 138004682096696) (lf 7047274535) (lf 7047274535)) (node (lf 3473717) (lf 972867685371740196) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 9076861025044543668262) (lf 1335443)) (node (lf 22542605918217) (lf 1144008871808172048) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 8265096203806836424750) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047028777) (lf 1130538759688732742) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624254603) (lf 89620666875920) (lf 9076843038133824847960) (lf 13624254603)) (node (lf 131403384938639) (lf 9297933718055750565916) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 9371900862525073948744) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 8707601867903835865096) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 918826688060915747) (lf 99516339626131) (lf 99516339626131)) (node (lf 466985) (lf 9297978755151535980574) (lf 466985) (lf 466985)) (node (lf 1007711) (lf 137997836746760) (lf 1007711) (lf 1007711)) (node (lf 7047159865) (lf 1062926485121597452) (lf 7047159865) (lf 7047159865))) (node (node (lf 10537312397) (lf 116561319690324) (lf 10537312397) (lf 10537312397)) (node (lf 15503777927) (lf 8265105207707556298792) (lf 15503777927) (lf 15503777927)) (node (lf 15101305049) (lf 1130511268676403222) (lf 15101305049) (lf 15101305049)) (node (lf 3358995) (lf 9076861015148939018260) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 1108004263508508728) (lf 13221568645)) (node (lf 15637749897) (lf 918844280247222288) (lf 15637749897) (lf 15637749897)) (node (lf 130855441318030) (lf 9297978767246163886132) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040943787) (lf 1130538760896692312) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 10939662352) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 819740901605031964) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 963882477960216652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461525) (lf 7305793433487435923464) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838659603) (lf 1008900885470511148) (lf 5838659603) (lf 5838659603)) (node (lf 4094074925) (lf 9298122870339612098590) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 1130484879725854732) (lf 1728667) (lf 1728667)) (node (lf 139105000128732) (lf 8707908114877520871436) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1843357) (lf 1144037459110920227) (lf 1843357) (lf 1843357)) (node (lf 57730333745221) (lf 8264952087519248678956) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 1062939682415673380) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 7969876227838769135638) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 1098986069003206724) (lf 4764917767)) (node (lf 11068316684945203691532) (lf 1135024762163740688) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 9298122882434240004148) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 1108019659154571380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 918820090991370268) (lf 10671480971) (lf 10671480971)) (node (lf 134152566751396) (lf 9371900838335818137628) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076770979996205891734) (lf 1135023662652325972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 1098953083654373384) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 1008913530995081268) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1614019) (lf 783718701655769128) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 1107970729880502284) (lf 15101305037) (lf 15101305037)) (node (lf 8523751521) (lf 8560262105793049591822) (lf 8523751521) (lf 8523751521))) (node (node (lf 88255274378863047984037892) (lf 819740897712504848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502109321) (lf 918828889500385324) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 138001863180344) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 747687701855387684) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 8707908146763358076998) (lf 40134926016521)) (node (lf 61026049810471) (lf 9371657643955939688476) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762089264516544363790356) (lf 963870383332311094) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773452463) (lf 8559955857719852957704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570224147) (lf 918821190502998046) (lf 5570224147) (lf 5570224147)) (node (lf 135801968418967) (lf 7379472335485979164702) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288969) (lf 698136016694919176) (lf 6510288969) (lf 6510288969)) (node (lf 7986913337) (lf 666609716033650700) (lf 7986913337) (lf 7986913337))) (node (node (lf 1261056277933637640) (lf 1135017065582231619) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8412670172896167502018) (lf 7822320299542938452008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523603999) (lf 85222083723284) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 1098959680723943444) (lf 3178761) (lf 3178761))) (node (node (lf 30239724199943) (lf 1144001175226662928) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535388921925) (lf 8264952088618760306734) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798631) (lf 1130512371275055172) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 1098968476817162276) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p31794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc8c352158c6e1992909c3d30c4d48461ab802d06e1483e2ee8626a41b47d490451f386be47ca8ead1d50cc144960b88fa51ee6133c89251ef9ff247bc905cfeb23e347c4904c1771fed481e3cd87baa40b095419e5203838a17fc1788206a3e3181c1b083d70742132c80087051fd547be7fa91f123de3fe2900c16b1f4947ce02491f2a3ff07143008206a3df47d48f790010bfa45c28fec47309320dc47f951efa3de3f848fbd1f723f73e940b58feaa3f3223c42e859aa3ef18240e683010472085a8f7c05723ea47bc04151f5804a00b40148f731fe612641af85e123e70f741c251f19fee1c747f551ef8f0e203441190a2a3db067c0209150a3d70a6489851e9800e005c2f584970709479e0cf80070026479624c812ea3c709ac19e51e1a1da20728efc6f10de6182c20a51dd90b21f4a264c5bd0d09131626484c50a89476e82591d9a2c621aa8ebcff702ee3faa8eac5bd0d8d138640688232095137e26f853309c1474e34e85eb0b8d474623b8370a39f144c1c8850ca39b17ac24b9168a1830d7c86051cb8082067c8c651c985e246b28e3c02b004e3c428e2c5fd09660e328e1c1b52341470642c8784a37f019404751bd8c2201a41d051bb807246428dcc5df0c59455e0e19156a35b07148d651b7807a01a404751b58fa21e464408790a36713341d051b18016001c0ad51af800e05728d6c5f700ba081a8d5c58707221362875c07521d5058e01c8089002203220afc1630026057a367c3f108791b2e081812c8cd71b3c2d786ca8ccf19ac2d68666a353157c216489391261f8e43e87e28147110c21d80a301d1206e40d90a2a34f091414651a58bde07d2247c48f0a89468e04d80c4a3371a7436451998d3a17ac3645197a32e466c8cc9086a343040c0ae519f8b5646762d68684a337465c81851998e2e42427afc71b1ebd3d0605b8ad090e320344384f3d8bce43720efc1df1e7a1c5479c41df8e3e1c5c7a0402f838600bc12e81dea32f465c8458715205d465e38f87132069465609482e0a327026c0745191813603228c7d0d5067a1a9415e46f58d3a1b32378c6f10b6e1bd210cc6130431202e198880f10151ffe44287fea31b026c063518b8322062c06346a988ce1aa28c4c1cf049e008a8b8c05722e1461e1768206a30b00542e350a38c02412e1ac838aa07f412c38a8713207d412e825871f2145460e1ac806107194606158833ca2ff1bfc37e9038a2fb0124097517b839a183c2e3517990ca1dfa8bbc583087945d68ba8a2f0d5e28a28bac6b10d6a295a3e3c0830f8e222c3c0517390ca21aa41bd163106d45c61ac838b0106206c444877ea2df0f241d78d1aa2db37ec1628d94907f221441f516b81d210f28b4c35f07be00fc1c251678b8e1cbc3518544a2cb180c3144883800a1f1444487688eef1ddc441436f86ae0dba8b1c8891035458629885430849457e0e181dea2b31cbc8ac515d86ae173c1dd836ea2b709b419e51598d3e15128abc2c50ba200cc0f05155849a028407451538d861cfa8a8c103025d1d462c887508197032c00480cca29f113c07b514d8aca0dcc212514b8e5a1624374874ea293061c1a681430359451e35f86b90b8d1d0639685850e9e182c2b087410c6e04da20ac5852221103e20785190829451625c914390961ef28a0c7610eaa33ca89fcb470eae2d0a89ec76115cd44ee2b58740826f1cac39f87410d3a17942e341318262002c09b40938126001c048476f80920e023b6c0050ede1db23d2c8850f4944e62f0837ea26f17440ef513589361432899c4cb07411236246849d0a8944c60e6860904720852897c565085144b61588304a24f06cc89380e8a25701240995129a25240bc8188707206d44a689490870e16424a894c71f0e124232893c01902b9449608181608ea71cb43a9512386be072c0258022a24311942a2511f85ae0cf288ec5650a89446e2f7804b0705205e42c8816a23306cc0ad801901d11f2e44587c68eeb1dd43e540a583220292148c2910679445e05a80b7153944562af911387e21092881c75f0eb22fe23dcd1030f7144463968750a21f1cb410c860f0c261d4a886c613042d442e3419104a213073410c51078206056a882c3f10881440e44d885aa203049c0908022a1ff16f436450fd8aca129a87dc72d0b1a1a0c3a850f9839a185410c478b91021e2a43ac88110e943de34e86c6a1eb33c432f8bf2a1e7157c21250f18ac243be3958740a1db222c40950eb8c2a085a874c87511022052873c85b108f226c42350e58f3621723efc88f0fbd212e3bb884aa1c71fd444287b08e9b1cb43a650e19026222c43650df863e01ec75950dd8c6e198a86dc7f5110a224286cc6050c4d18c62ef86c90b6e189a317c62f0b5618c286bd0b9112921ee30586ee8ef31de443d50d5839e074419e50d387ea15123d7c7790f3203da3cdc88f0f5d1dee3bd879a8fe7223c3f950d186c60d942a250cf855e0b42866c4e908c21202865c461097143263258264a18f0ac4126833ca18b06142ad81988efb1df442384b8a1870a3419782f6a18317ac1c250bf8f8a219644487cc8ed71dac43285a88fdb21f43f647e791361f9a85ec46509512236447888ca177226c3dc47c190c61f0244cc89b113142e63bd87b4a16f0614059819b216b03dc859c7af111e1e52858c3f70875) (ReplayFast.packedGroup 6 0x1e72406c86310851ea643187a88ee720343b94787901a1e1a3b8c8590ee1208642c8820906721f4419482b90fa20aa3edc87d0fb51e6643e87989053221441447f5910a1fd23ecc8850fb1201644788048ed3223c3b4482f911e20ba403c89b100d040644d81008ff7226c3fd4839910220e23c4c88b0f11001644480048c6b21cc31a45a990d216a2428c8670b51149e42b852690132154293480790a2149a402c8530a4d0cc640483308f3f201c1984769900a0cc2080c79f020100163b480048ee31dc400247738ee60012929c5bd0cc548a602d9228a4a301948eb51ff80c247fa8dec361237946960e591a48d531cbc354402f8baa00ba851c061214544ee395913aa2af08ac8ab476f86be1dba89cc35f2271095e0e782568e9f1cb43a74215839a0852109c1cd042506960c581a483eb072c0fa41f3839607ca0f7c1cb03dd07c60e581f084230734108438186be0e021c3c35f070d190639886408e7f1cac39f473d8e561cf21d0c36107410af60e882bc88e30d9423841b7831a06da3a1c72b0e850e0e1af838286ff0d7c1bf510d80e24432066c611019947e60e791f88ceb01b433a47518e5a1d4287cc07521f1446e1af911aa49f0734108815701d1493623284d8a497019c0e68237052e08528e8c03523a149260cf812d248f0064062524587b20d8426591bca48718dc330523f80ce48fa43cc5e710f11ed63da833110c62022920c2bf02651f5640687d4a38f08948e3523f846e022291ec3f1085145ce8b98620a16318dc85852358c1618dc2e3522f80ca022a886c1cd060244328edd1db0c4147668ec8620a42714ec271520d87e210ea41ec88f107947461ab85cf23a112c61ac84b0a41345642a2810b08e1480626486ec891f127c24751fd838a0a14102437186ae0dc28fdc68d0c41081e0e28206a38f07142fb91c6a3f318ec9064feb85320862048c0911fd547c60758082843301c40e68301043144962fa904a9fff038401144b189620e327fcd1f910793fde2fa91da81231c6c04848718f0e21c43104ff580e644927f9c48b0a893dce21a8544819b0d8403984d70741024606680909d3308fc31540919fd6024474c8f731d323fac7fc91f101210e1602483850706127c2214f7380e64802048c0911d32033606683a30f9a3fe2048c0911fea03341d58ff307460ed47fb91e91ffe1c447f5444387e2151221fc43f0a6a110a3c6c8890f1902467f580910e3a3fda048c0cd07463fe47b98e99047e02428fac03b011d3dce7fa8feb019a3fe41d58ff310063dca8f9c4970a1d200e2f08802a3db06cc0ae4fe18b1a43427b9c1711ee5200e24c91f28f0b226c4018330819b03347f08784a00316bc3134fe180d23a6403991fa9f4b181c9094785819a1e147fc4f4d8b6a18a2788c5830b41206e34e86ec902748bc91447858f0a3fac0328fa5246a0f8c3e6c23f01251e167f58ff51d3248247f5804f000e47ec038806b1fc23d348fa835902e23dcc3c280eb10363c4444491ed102247f23c2c601044607148fa835901061f343c087852002222c42c84cf10261f4c8fe91ff22a2143417381bb02bd489e2ee9214a3fb489c8fe523b8076022a875c1cd21d548e624d8512a46b05bc7fb40cd819a3a6491a8ff8a46f0d7c1c252359fd608fc04983e31fee05d47b9923380760222917c0db0f22207a90bc53b0a6a1362905c8131116018490b51d7807202221c5c039011503367fc838b241603322d2c5a50b46471e175820690f30d7c022922e819b3fd48eb8feb00f603340b581711f4a3dcc081922723da3c4407588791e9a3f840d991c702ba133c80052278932126c9138ff2a45b126c366522b85260cf28e3c05505da471c8ff521d8c6619428e3c7d5101a208c90e40cd80f60332892c60706c244928d9c59f092a144a066c0cd24163fd2892c3d7236521e60758f4d0ceb0a5c89840cd8cea21e4012802d0052471c7f98f730842067c13a80cc9ff716e42dd802290f3449480080571ff621e290ec05721453fee33a85dd0c12487233ac0791ff6449480080570cea21e67f091dd1f4a07142fe88791e2203ac7a690a3104221643e991ff040a0b9c13d9118a3bb0d6417891c523fe3ff68ee882090f3015c40d88891022475c1ac922d1fd519d689290010bfa015c89891eb04f648ac7fe88210c66216443c87470ce948be2108382a24b44949178ff4a463107c20c8544a45f3fac8999208a427178490951f78b0e1512892cfeb241247dc7f08feb02d605c47d28f73099e44948d08f11036603ac7a65125a3ea0d6402a922f23fe0b9c1759124a45f1f3c4458813245b05ac0b88fa51ee6040c020819f23fa04ba899c3610c0a0f5c899522ba3d63ff4914c5f92095138627087d4a41b0a4c13680a104ad1f3602a82ed040e1f34444877f241a020a913c5d71ffd488e350833ca43b08e431451ef85fa0cf21c5cff923de0e2c9118609243948968ad8664a447177410d8628a443177410d921f8c0a18a210bc1cd042d0e2e1c591d6a43b3f841118feaa437181c90cc3d30bc218b21c5c38b0c0e0d8410d83d7074246e4265921887173fec1c58feaa4333ffc37c9000a42f207485146738082067c04e826b01890e2e7fa805706b2086c1118fe1039a182410a91eb04f63ff431985f90716208442c88790d1219ca8c3c1c500aa)) (q (ReplayFast.packedGroup 6 0x3bd433a91311ece09ec028809701d6204c960d085011a3bd496a92c11fb94b560468ef51fea4124969c17721414b460b28fdca59f023477a92cd24c3498484252cd811a3bd490d906f25970ef484c52c9811a3bd495e90a925620db610d808d1dea396c72b92c31fba0db4963d01f258b088c824436d80e20db2961c08d1dea4b060b59048a57b023477a822f20914ad61e98382a567185410a52b1a00e08a482452618762426292acfdd02ce3e7a8e3c83f101146ee2f681f2a18f00f4047480f8bc607c23bac46523ed12c640c877503c10db630485e3042e08540f990c703e102562f781f2811b471c04a901f0962498c046843e822b17bc0f8408d812a407c11b8067022a3d1401c808d07b24aca08ac095203e498c856823723763e7c2588f67213203b404983d507b20f6c83790a12152203c202868f24c1025608a80952142471c8dd8f9f256242a495a806524aa41bc01a8477257a0f6c84c908521462074876837106da17242ed8405200e3d1401e92bf84e207c295acfdd23763e7c04a816921414ac604a92b0822b025495a90a0812b471c2588f6700b207148dd8f9f257a0f7c1ec83e320de421484c90a906ae00d42e790a3103a43b43e5915d23a60dc41fe8f4500724afc06480950eda04540b1821b0476078480352bf84b209c4803822110a5471e84c83a301260e8c11f90a9075e0eec842926920dd46ee8e3908500d246ec85083d92475471e01d923f203e471c95ec093047e4ae6824871b2151471e8dd90a107c642a42588f6700b617d41d1904b10461f5495c80651fba471c82452bb8e1a42ba95cd1bb21420f7c83783e3215212c47b3805b0bea0e8c825881d10461f543e585cf0076022410d823b209247fc8038311006e07828ddc03b23763f740328089256b08fc93f52b387b64ac4854527f8e3242a28ddc16f209112c682484b12376401c03184b10436492e01e8088a37708ac10e90a90cea407a258d24b047e42a493f906f09620eec84c44b1a4fe41bc925823f215246ec25892b3213149fe925823f215249fc1ef92b0a4ff00fc93ec0630115492e031924b24fa41bc01f83df011949f6925927d01260e8c1ec83e3210a42a484c85f52565492e03190a124963e7c95890a90cea407c92a906f006a11dc93e803d200e176c04983a307b60dc49059084a4fb018c04683a30961495601f83e10119492e0319232a37717c42fb924b203d12c60318089011608fc11b90a9203e12c47a292b107b2426493f9084896300e484c8699257212c411b823b203e401c2fb925520de0eec8dd525580c649541d1808aa4ab17442fb80630c4221ac93e908507aa022a258d2b921321a6404d803900c602341d192bb200e174495a906f06be0f7c1ea90a1210a17d4310886b22c649f4258901f1fba073414b925504214ad695d900700c600e404683a32572426434c92b52376407c2f8924aa577018c01c808d07464ae484c809b04e203240f885ab06ea492c83792b5203d4ae604d803900c6086c95c808d200e09c406481f1018a0dd42b6928ca57308ac82451bb806e1744310886d21da1f2c1b7915f07fa09648dd52b78d1a42b295ac5f701124ace01c8f450d323fca958d0a10e3e4122920c03706e207842399240a55f0e8c1e8906f21321a3c924442d8bee089c1024427884e14b421652ada2260fc4294843aa5570a7c3079108a24f0a7c8935255804605340744ff3a4aa474a24ac4951fe54aa623992a7857e04c2258c05f096109be13792998c764a62952c389087d4a8e3098214a54314cc29d8440a53f14e42a1843ca53b16d4330529b8c7e4a6604e8256a52f180c94ac5dd0c514a4e201915ca4c3498422e52918bbe487a947c55f0b414a361f88422a5171a5c22e52898b26070220fc41f070d4a1e0328088a50b15843a15283a16e3c42940c8070f594766825868f23b149fe90591d2a4fb458c851527b8b961a5431052798abe108a93bc0c90346110a8e9c03123a53ff61038ffd071949d60a3838ca4e7126491b527185520312937c58f036d49b62f08382a4d70ac416f462d8c0a18b2934c03f24cf01a4045520185d6480204fc09f018d4996302881aa3c347841c65263846e019c89b52619072205292fc5e72479497625190c0a4b716440db5259880a0dba92bc2b105b949568709248a49f49242e7803510da43b41b852498b9e1882904c60d0741480685191dd9ffa47fa8e9c40522b9454e8a990a2a3a3179c1c151c58a6614ec21e517f81b646d4102515390461f5410251378532449e3078214a16f14a485b51198b061b3a887c6150741432630383a0a16f14b421e4e998bca489244dd0d124110e161af8384911f01c4927488b868a42da444c0412491221603591269103182c900487d80d64462439c1cd221d21a61a390c890cf180c74c45a580ba1692431c35f23a5216603091dc90af0d648e248558df645fa429c1c3226d210e39591528e831d0420a4199830a06620d4c187035106be0c381ae8e731c8c39c41dd838607720f0c1c303c1066e0c2819a833b06140ce4195830a06520cbc185032d0db61ab836c8363061c0d841ad830e06b20d5c187035508260e2820884070714101438d86b20e32102c1c504091d263928748871f0d641c7480f877e47423e1c80f0f851ede40787b68f57203c3d5479d901e) (ReplayFast.packedGroup 6 0xa0404187810f9643b4938836d02d63f740819151248211cc803837105b6175c857436d8506023477a8f6700a2036c837802d0502020c3bf88650f0243b493884e1203e04c436584731fba16941b8428185023d9a141c0db050641ba06dd27109c2407c0468ef51ece014472a8e5906da127c82590a1100642a48989007005609f406d8281811a1e4477a427d8ba200ac2fb80510f021dfc3e5886510a607842168207055e0cfc13e828124e71e143ee8264a263138480f92710092412c8508803215212640468ef51ece17bc8569131246e0ff484283a32132428c077881f24bb20e434c845c893f138480f808d258a3bd21b6d27100920db4854849f24ba42bc9398713214149ce1b690a924e2012424f925d215e1734270901f011a3bd41138f6701d6025c0138051093248dc1c085ef07fa401c939878101b549ce0468ef5004e1e243e580bb03c2064c953449f89c2407c0468ef506da42a41138f67074646d43bf9163093e42841e89272893f49fc1b6cf67011a3bd4075802724e20124270901f1006428424f90850c020ed48b8821f06d9127e2f0927100924ad41f892710bc201241e99237093e4ad40538428a54b010c0f848898bde222206dc0db010549ce8519084a483176c9205255867a47ee35082bca3e3011c2f682db03e5470642484b4a2630f4493950ad8bde012c1c3436d86da401a7b9c257067921be31f825689c3000414c860f09c242a411c9165000216b4342880b8b1a1d3a270c71b209107762de85ad0d9900060ee90a9215a13844058f73200e17442f991fb25863f7440580011e8a42b40ee90a90be613840468ef510de470489851b5804e01448f84f73a15a0774854868d1ee642848da91c110de202c0008f45215a077485485f309c2023477a92490c4241bc2e485cd2132012c85792c7092e42149579236a36b4b0c7ee880b00023d1485681dd215217cc270808d1dea44c6898804f00aa015c80f908521321a3c7f9906f236a476682590a0a36b13341e8910ea09702348258ef4a263202c0468ef500023d1401384e1010603c484c4f7383ba49fa444c04b246d21c601385f301e21a3c438808290170774854808d01b63bd2263c4c709821512000c1dd2152023477a800101b70f2484c400183ba42a406d90070ba2000485685f309c2023477a90990d1e188443687cb10a6078412c82bf111210d696a8f9e81b70004270808d1dea10d47b3805101b6020c3c8c0ef2131036e21a80db1ecd10d60218791210a0d840e5806f0136008c21a8f9f011a3bd472d8e5704e246448d1856d070a042c96844359cb6395c13886731112107e16a833c81b7023477a80510086077485490ad0efe21947b9901f00070a1421640018f2242140ee90a9215a023477a8e5b1cae00040128003005600b4014900720de3e7c2f790991016107c7b38271226208d480f828501b646d4216441f8bde026c0379123020e10c421a8385091e107a405c08d1dea03bc4058f66a09705dc8244791811a3bd402b90ad03ba42a42f984e10f22011483785cf23b6077495b90a88f231e449524f7383ba42a4138823503e217b495d4b6f89321dba405c19f04e2468a3c8d099011a3bd402b90ad03ba42a427084d50b921744803827103e21f4482444d58be6476224ec04924b90e162188f7285d3067c8d14283811a4b2c77a427f858e4b4a0eed04903ba023477a827f210a42641de83c720de42844018ff524a909fe0468ef5076a0eac82541dd83ba426212dc5db06dd077685692cd0472407c2fd9049047a401c0468ef50f223d140138b6f09c2395472d8e571cb203c49648813258e020c0b58f67210a1e043bf8fdd00de43b43e5886521924b3c102820709aa1344218906f04fe0a0c17485450bc2151c1c28f9f058a07740f0825b0bb2202c8578897093a1ce489c856b148d4b560b89048a5a717640f052c98746023477a87911e8a009c5b784e1215a03c4041878121da4b3c964906ea59f176c92c52cda1324b34837808d1dea1e447a284e101e210142138a08a59b4b3c3c88f4509c242b40468ef5213203c450392c987a642142fcc5f9258f009c0789170a5830fcc32052bd8c0e18aa958c2b1060d49c68248f9f011a05c477a5229880a28225b7c08d1dea0154028901f0cea3d9a3c8c08d1dea426482492bd215a1e4411c901f011a3bd411e90070056412484c84e110263d9c3e8c09b011a3bd40b88f9f0082067c9384791a132023477a90490f22407c33a8f6701de4ac4969808d1dea19d47b3805109c242b43e8906f005a020c3bf916324524b023e8c08d1dea200c0b88f9e8f23412427090ad011a3bd402a85fb16de3d9c0778285040a1f443c880db0006204c95ec3bd078e412e0b8906f2142200c7cf4b6fa15a17ec0468ef52092138404d92b116de412c84283d725a5412e85685fb011a3bd402a84e1209648044118fdd0faa06cc035820504f603a25b7c09b011a3bd402a904916de06cc95e806b01d2421413d9152a57b023477a8ff525a52dbe0fb90491fba0c241758b6ea563023477a83b1259a42128dcc60707a646e2898c08d1dea009401581f1200d204e2fd805501de0a14041917904091386856808d1dea4b2495e90a9102613847a280432561204e10d92ce89c34af48548007011a3bd440992c6841313841044813811a))) (q (q (ReplayFast.packedGroup 6 0x8847f9427f831e06449814025804a34a406785430a62029c2148339031e14e40c8843d08820d8403481351c1610141ed827f0946008c01e827887b7150c29880a7085200946948539019e10f409a8e0b080a03b41d183db1c82474c92e88148947150c29880a7085200946948539019e10f409a8e0b080a01a41b0844101da063c0c583350a7e064413f8023007600f46c58dbf0946390443385df1ca20b8c25582cb08f6313a251c3bb13c109fe2d9896d10ce0eec720413580d200fc50a83d50b660e0a012c0cf0a8614e42208df1004a009c0c7818b01fa168c10d8235047246d46df8e410f02174487687cb03c24b3c13f9157057e382c7288d8b0092128c09a45a3a26e01c40b58da8804b375c0128285844637c2012c0fd236a45e401240fd87620f241de8e191c823e947054025812e03b40288dd7050a39342d18da9038a009c2a18531014e10a419a91b50f021dfc87687cb22c6428c70c860d1c6e081c8d685a71c821db407e8d8b1be20c0c0128dbf047a48645b884051c1500962a18531014e10a4967827f1c16009402492b49c6f0bac6f845a39bae009c028931d1c6e46d43c0877f21da458c8518e190b46219410382e722fd168e2d185f70bfe390472b80cd07a649647054e3787620f241e38e191c823fd471b517f8efe458c0c7818d21463864039815a850b0a142fd917ea63b375c06785430a72086c98e821f1b7e178c8b2844096a72d4c0598a86a63f15fc0d7531d9bae089c720531b8322063403180e8a63318441d053178b96089c31053158a8614e46b6843aa627150c29c809326230f6421d52b382961b7c6d84d6d80ea4aca6a6cd6d1a9a03ac0768d1c9a9b33ec0778d4c9adb33fc69c80f11ad947960c7818b23c94c3e034843ca61b150c29c84408bf30ec42fc530b9b5205ac6f85309a52e10ea200c401100d4c1e0c5818d038118ae2ee862a9a83050c0598d40a60b0d8421d4a15831e06441af803f0045278651f89e101722852500c9d9141202e45005303839600f401153018746189a97fc6090c5143fe87f8662a5fb177433285b50c4d4bee85f8204a577011c95d4a138172284a97cc5430a7210ea97bc63722f54bd631b9110a5e7063c0c684cd02b94bc60c7818b025d3fee0c781911ff54bbe3e98821071d2a5e50a8a97016a2f3a976c5df0c4d4bae20483c306dd3526975840708063522975cd4d08123802974c1450355210e2b38842a5cf02e40cd52e58e6218f42a252e38a9e3d0a970c14f02aa008a96fc4df09c6119428952dd88ca141c25352bb85b64aea96dc4890a194b6635d86c10b8d4b5e03d80faa5ab16dc2d586cca5a7153c96552d1872e0f92966c5eb093a48dc133c0bf0349098e133832504c5484e2c3921308894b2e1a280b303354b2682d8edb075641ca963c4c708794b162b790eea5873a7c80282271fcd4aee2f681f487ff14841ff847ea57301bc1d052b78c8643ba957d1ef04814aae0e982608427184c10952a980da0842953c0cd221e0c1293fc7f5059d49c62c49110a4c30cfc0ea831b05a549061fc80a4a42b029c12f51d98bd207c2140c73f21de17941408664899316dc26451718d4611c28a7c4c70a1d44c686d828ca24f163488841ef8bd207ba883c7250e4632ca86dc7c10fdd42be19782ce833b1f9485c819c901b17b42f487428a4b0b443f887f90f0a20342928480a153091413250a18c9e155c39c50858fbe1fcc842439f873e10fa84cc46109d212e2842c265065e0b42837c5e5242941b63b88850a09718dc2f28660a0930b9c0fc8315201a3f74821501f85620b82803c5e7246d3ff62b0873e83630d342be814b0db206c417b87ff0f793f7630782129f571edc4224f9f88ca136a7b3c39b0b8d0bd60fc82f490030a3c3f688008f3f0abc0fc879f0fda0a227a2c60b0dd93d0e08b81989deb436c1684ea38a3a1042745c64f15d93a1641f847c9cb712242a24e59855e1e12429c8530819395624f817890a720cc3d947d18bda07ba24fc79b0f4510d678f8f3b0e2e3d0a06dc5e303dd023605b80d9035e453c029c7990f7d00a6014805300c2017c742405380523a8c02e8e8a8053014c02a80571f5500962ef85e120d9000624f92b901b600040468ef51cb6395c21c8433086a0094015802d0052401c8378f9f0bc6123c91b44358002036c21b9085011a3bd484c83b10869127e95c849f07ba47623c8d1810d99127e1d1808d1dea41bc0168435a57210d482480db0cea407c24f8001011a3bd421b9099210a18048b880f10fa23d123c4c1050579175e437833c8b4b01b4955442d8ba200ac3c0877f0f96219442981e1085a0cfc12285f700aa10b410382af06960a343f6879e89c316143a7443581b600040468ef5086a10dc93044358002036c21a8437210910d60468ef5086a000427080db06da407c2d281030c02023477a8055093e036c0d991ed220e12b41738ffc8b4b000406d836d203e3f7424f92012091138606d806b25863f721b6c06d224d036e24f80da85071e143f882d0850316f436640dba0920db4141808d1dea3d9c02880db20de00b414080830f021e249388193033e3d1404b80bb080a42621b6c283011a3bd47b3805101b641bc016828101061e043e590ed24e20db402390070bb60dc495481e086db0a0c0468ef51ece014406d906f005a) (ReplayFast.packedGroup 6 0x3e26bdc57d028a06b2273c4e7219535ce2c8874e9adf156c0cd4d5588a203da698c143035134a62ac80b51a1b03dc3c98795217620bc75181ae883b1074220448f8092123c8034d0b8cbe44ea683c0b5033510768c9806f0875105e20b841d0a89340e2f292f685f717d401685cf09fa13d48f0837085f30bec19482f899f304148fd4c5b806e176c1b84b538aca28561f8877488f3063c0c884789403132c37849dd8bca47524b6c2cb03c1135603084d4923b0dcc1f7491b80e64bca40cd17304090ce619c8d250e3634423e5c70d1a610ce601285dd123a180c98080250bba344448e891b1a16180c31b88191a320ce46868477214620743e58d150c4e0f7438e8d20923b206497c43db80d603a219cc819004a150c29c823906720f6a251c0250082128a48dc23d252d206648d83d71a421c7468847cb806e43b43e5825b10320ff412c827e9237181c907802490e3063c0c8891d1236008a433c06308791c0e0308702903300dc2ed915e853f06440c6829f00da03a23c5c01723091e0629c91108e0718048a9462b823604644ee45a3822e065223cc1cb0086008a13bc04304ed11de012842d0b4611dc23c92210c561e043c587031bb91e2e10f87031b851e066e8821f1b7518ae10d85dd04e603f42578043252a16d48b0866488f3086c2ee92fe88ef086c23b82a3067211e4683807123d64c3223cc2a3085a34440b78d2088ef0a8c10d84770f8e011c07e4477854610b469085dd043614e429883350a7e340c23b84af1a16487c31582e31a6212a423c82cb18ae1d3c39f8c5b0eae3162315c21b0a8614e48dc9308895f012c07e44778546340c2168d210a6214fc2538d1508ee0a8c69085dd043614e429f921f1a6a18a494b86071a5a1d4c68c84d9095e1d1c66b45a3804a0a8c2d187810c561e2a3c0cd110f0234922d1c2a3085a086c07e80470b463444692871f1a41168e2d18e3302ee37b22d1c22f1afe05cc6f3442d8546086c2a185310b4617a407e82730086012c21288190f060ce421648199e9a09fa3c1c7831a4a34341128d10885b150c2d1821b01fa001c29c842c8f9b35bc1178d668b470a8c10d85430a721f1c19c87cd1a221e042d18d248f9b086c15187c70672150c29c87cd0b461e2a3e6c21b05461f1c19c85430a7218ac2d1c5a307ae10f23e3c7c71a16343410e8d108947062c0c884a28f0f01248f247838f061e1a3e3c7c70452088c6da47c79b8e087c6db478b9bda08b46db462b845e18aa3c3cded044e371a3c1c22f0446374a3c0c22b045e342a315cd25045236f22d1c6090c55128e13a80c484ef17a413b81f085470a8c032821b031e062c29c8531031a057404981c10a121682151c21b094600ec151818b0a7214c40c687cd03820f8c2d044a38946086c2d1877f831614e4298818d0b4207022d1c3e30c5d128e251803d0b46169c347cded1b7a08746e945a78b4e08ac1128db48b4f36dc1108dc68b47086c93185a30b4e366c6bf81692626379a2d3d263007a086c1158d7b262605d46dd45a39b4a361c0b38dec8947086c151c4a31bda0a8c6de821d247e374a251c21b0546128c1158221247e371a251cdb7044a48fc6da43dba52e1112151c03d01f909fe2ee866484fb177495e418380c64c3a07ec27323b100960128e26817700ec097408381761e2c3c140258a8614e4151843d07b600946aa804501060f549334083804a35541ed804506be0a8c6b9827f1b7e33e40c18d29005603bc02885a30946169c6eb80fd010609f47d28e408b4f063c0c881cd00ea008a2d1c2a3253d128e10d82a304fe36fc2a18539043e375c03a842c87b714c42a184231c160a8c6b9827f1b7e00946aa8539050a462c12c8007007234a407783bd00a20f6c10d821f1bae10b689b844087b7176c01b87c722bd0a8e13f8dbf004a35542a1853103220634142825907b601bc15180e91c16108c13d829b052e00dc2ed918b1c9a375c01c85fb1a52087c02a92fb22bd0f6e13f8dbf07a6018c694806d1bae087c70c83d300c634a41d8806b1b5248046f843d38a8614e40c8818d01d20a6c21d42a3804a3554022835f050a09fc6df818f0322063403780e900463fec14d8297054639346eb92191c820884347892c850b150c0c585310322032c0628045084509fe0128d550086062c0c88271018904d6067843c804b00946b9827f07b604d46eb8235067104d609a8d29050a09fc09a8d2901e200946b985430a62029c214818f03220f4c720842d224608f49148e0a885b01ac98543d3826a34a4078802700aa020c3bf916310ca1e04876827f004a35cc0c781910bee474c1038e0b224601bc0358e1924ea36a213fc1351a52009c078802519f2060c6df827f1c820f2411685d107a6375c02a8871085a020a1e9c0251ae606440c6806d052e03a219cc29700da44dc98a427f804a35cc13f86751bad09fe6df827f1c160f6c19c80a704f204d4694821f07a50f6e09a80fd81fa34a21e9c1351a52015401380f10a8614c405384290316020c3bf916313c20f4c8518e1884ff04d4694802701e200946b983bd259e206433a87871bae015410f8082826b00946b985430a62029c2148339031614e4031931b05360a5c7268dd708760d8409a8e0b080a09fc13c8dbf07b6390411f84a3043a37c2251cb5314010f6e2fd868f0776)) (q (ReplayFast.packedGroup 6 0x4684039937901b20d440d487bf0fda0a34336843e9ea312841ed933b26d64dcc18981f926f203647a8887d02863ea29bec06326e202229bdc62922ca18143a653798ec22d0a9b8c00901d14da63369126a6a735bc85980f2a4a34dc461750dfa6d2321275cd353174d128615483db031a4944158830302ae3ae40da932722820ac4995830507b61cb437386e321aa0cf413482dd05be44d425086c50ec2336427e90de89431b1c2e384a121a14dde7d590cca6eb1d5c4e1525187b649449b9c761185d4dc63ab8c329cab0d2472a90c4a4a30f6c9b5925105520f6c9b69326a6df1fec3d6536d80f62272928d33b05520f6c928936b8ec232129b4c757191149460fc818d062637248a090d50b224da475c8065250e494415a9233001e07a48578de70bca0b929b4c18d0e5a16446b9925b21aa018c04491d72466003c0f490af05ca179434e8de6a6770aa499d53538eae2eaa99dc3db264f1d845d34eb980ca02240f493529acf0844954807124dd22760fc83131d412006336911087b73ae45a2932705620a946188cf106a20f6c2bf9201100219c43e081f7113a26e618287498da21d221edceb9168a4c9c1528c3101b20d4467882b105522ea499d8cf52296339c8ab87bf0fda26e40fb83da93730a3c1438689048611dc19e43db975233c430e8b4518620d4415889bd13720c1418186e70dc60c7c9b4819107b6359a9b4d32b067a171c121826904da0a3416f86890bbe4102993ceb905522ea41528315a67233c45a28c87069a30c44008cf501b20c5419782870fde1f049a8480181b2480433893270f7d0c5606c834d062a06c467385890e9e4444368866d10020bd29b3c53906794d8e7ee82130e993ae61548ba9054a33c49b18eb8a6cb20f43d15363831a0ac499589bd13721d6c18f861d267633d419e8d73229609a4966916119ce0b742ef84f5226a40e275cccf10b521dce3ad8cf48cdf46947ee8eb88b532ea4643831326721d442d2866d18622ea430e9049252e402434b900e84930044063413d827204f40db80cf0cde0a342d482490ee54d868d89286a6bf050c17b51798ad245e29aec06324dd46161c89184a6b715fc8a4521380e2484a9acc00704214d5e8e284daa6ab01ec03e8b82a693043c9a4535380760b722d2c5910b494d466188b451a62321a9a7c2b305bd4ce699c8c86a69b19c4898534b9a0e4b2c5ee5349814e065216bc1e901fa0b5c39e50afa15e0b729a3c6430e794d163268cc6a5eb0b942f492f50cc90e7e34080231ffe0e7a65ec45119794d0e91a84da9a1b11442a88d0ca6831844222451f87220f9a177d0bb01b20bbc28f81aea67f0994321864d22763322990d32116b94cf6868813690e72fcc6e18cd88b4b21cc2d2917e8cdf092c337828ca6771cb43958cf4a6732ea40fc8c30964f303c06c8b26a66f2d7406c8af6a66b0e4421f43998732137a999c43f21d60a82998c1d305c94cbe0e8925ca65b1024811532b8e62094419e42ef830e42ec3f382ef0f0948062bf9200a42b1c8c3ef876921460ab490a8cc4a653192c1228260a64f1fb414752f3a5e630ba92cc0c324b1485616e856d03a648540d247af8f5e1efa992c77b0fc92fae8ab8beaa6472ed48618aa4a6274c4c5e352e981c64ba2990caf722ae2e7a98ec2ad0f094c6e1a881ae9fff03947ff4267824a099a8abc0d906a2455a98bc7e30f654c56067925aa627430c55e530f954a341c60b530da326001c8c8530b8d8e0b82874d0e90ca14c263f387aca60b047c0928022a6071b1c172518b8aca462a980c47b249d4bee86885c6a5e703645a152e981be008a439c21910e601b492d45a58b4a21cc03881b6a5cf051c0be52cf814e35ba966c33305bd4afe16f82e1008e07c295ec93f1282171a95ac9b1136a171a92fc64b17b919061fb8640a4bb0acc01142ef850e0bbc0d452598ada06928b0c6e722c148d629d843a87eb0fcc1fa8256a45314c42a1828508514886021880ea43f010c8d15219856a0cf2907c35f06c20f92900c0d9035d47b60a581a8996b2b646838cb4a3d716bc2d586f2a3cb0d8c98251e1971e341c5454161803205828eac6a30b8d46e6067813924dd46b6031925aa34b019c108518b86e6108a8c2c5071f3d45fe2c88752a2f304a40d251738cfe171a8b0c6e30b8d428e32790a2a2af15f40d74d3181b234c28a9c043257d45161b9928ca247052c887c57d0359432e29d8422a187156c96550af866609e216ac2d504f1428e05b8264a143161c220503f80f62eaa7fdc0b725ad3fce1c884de811b0d4404642fb87520bea26ac3af09a93e962fb931687ff14641ff4dd187763fca6dec5eb1ba125b61f88dbc89cf15d427345d98bb225b27a6c57d25d13d0e1a08f42831301ac8f6400380aa000a080c189020118d639486349caf0d146eb4e518b064412726c583251d35be1a48d6e9c83157c91e425b806e096a71bc065234138ce1a390a090af017c42b4e27a07e1bec3848707207936fe2c78dbe99f30b6467c41158096045270cc56f0e7d382e03a910e9be3012c8d24de7a22248d43a74ddda15e097a6ebc55925cd374e2a98119069206626e8c37f0ada4b326e1c5552595341e2ac8d069b7f039c0db4dbda4be10926ddc34d062e050c0d487bf0f7a1fb43ff90c29b6b055c9374da9a28a06b26c5c1af00a6) (ReplayFast.packedGroup 6 0x4354361825b2695118e3268f3484b71cac00e800f136a42bc868899b018a15ac39d81191312193478241c38e5643544a0934a80f34ef43eb88730d861aac03f82bf270a01e48a293b901660d1412287ad0f661ec43f387990fc620fc07b80f304ca097c015807b00fa17540f087c9102e096c0bd8cd9038633720bdc55502f5096e201825a83870d4c338828c82f7046427e848480f301fc06780d701a6451403f82bf24de04e49dc80b3068a09143d987b10fc61e9441f826504be175403c938f19b101e62aa81c3023213f40bd848100f601e41ae8463110545165fb875b17e51f5e3eb8cdba27a2ba23ebd323278607049e487d719e202cc9e691450fce09143a88cdb0cda0a34145834b03ee46b464353cd8b22033c66d81b6a797115c07d4cdb831a1cb486a89bd027201fc3a88d73055619dc33e869d0432171c2f686c50bbe336c12081191b8613f403b87b10f4a05ea3ebc1c126464f0c9e480b3068a091403f818d0e5a435486187ad0f661ec43a88d730fce1f8c3d282ab0cda1a74305886904be074c3eb9353051a0a2c03b834b03ee090464285df05624ad431f833c8faf26d4305869d0b22033c0db8139043219dc2e386c50bbe4e843eb824100ee05ea9e4c07f17ea4f1e3b08bf2a78b0c7c0bf53c3a2824f0667a875b19e1220e44181e091270d1c719889321454efe30886eea6471aac03f932297cb0d2c1a98c88929b239c9a5480186a242ec3f381af051a15cc400487397ca2534361807f275a4e249de80d9048a0d14059887319e633742aa8dc311161eb43d987e70fc60a34345826490e748043dd879b0eb621ca9decaeb0eb62b9a9dccdc310e64e3e3ad8cdc85df42ec1779201191132d61a28dc3196925364a68951270a4d2e9c7912697cb1b0435d86c300fe2a6c4a0893f16062ed45f280d906a215545f9875b17ee4ee40d787bb0f7e1e6c3f6858d2222379c336913b051a0c949a553bb8db21184274814b09714ee62b9938f222145161a287930f5a1f7407b8dc32596341c854845719b6151c6638643228a32aa9dbcaeb0eae2b9a9dacbf527672fdc3ab8bf2a7634c5c12f532398622a945da8c2f2646156c1a4864b1cdf1edc73753afa4a230c29d6c35106a62d1a754cbf501662ba2750caeb01662fda74acea11d2a08ac75453ab8bd6108a9d4c53d0a5e129a9d3c0b3274b1ecc3f182629ce303c473853a383024e8627e8cd8a73f1644868539d8a364e6e41e84808f9b180c3e653998db211846d4c57d1b514e3e33b938ea72f42cc07d449f893e06029aec55526b946368c98007231909268eb8039049143ae8758444841f3ffc107535d82320662107d2410d02008c10782a0a6831cac6b987510b22182c99e407f855201fa613ccd915ce0c5c27e85550302127c0cb4927a50e4d7404442f3983e2a9461382d78232433203fc2a500fe0bcc4218d0b271a0b5c4958927172e2e3c5d3855108a24d040e08a8b023202d49c184fd0f661ec43cc87a501ee033c92d8139272205f49cac31716e94d06685872b27290b5e03f82f3271a210c3959397031a06e46b990d505ae0ac4995939d22c242be0078021025d0b5e0dc938d26f61cac0c690d51086169418f807b26820ad416b939903721644739939b23ae0224857800f1bcd4d0619e939d04d24e6c9cc42f385e64cee5d591a58eb62e9a179d397031a01fc39581b905e60ac419e826904da0b7c87786bb0a5214b4158818d265646946b6933b272606cc22251a585620c148d681b302ae22049a086ec85e701fc421818d0e564e141798d6726da4e2a179c31f234a024c9cd939d055a4e2c1a581f91eea0bcc806861d0faf2b9c08c8cd885e701dc30c83e30462402c3eb81690ff60bca9cec33d04d20b729cdd2330076004c0975385a70a30ca9ccce971d6a0884750539780fe1cac68581c1272b062c2b78e19258a195413a8e9905b206929c9c60f0d094e2e9c58c88a7231634888874f0cee45829c7c67d25b14e36360865b0e794e2e3ad8c84a7132d1c3ad8b42a70f004410853858eb630ba694c4511a514e0e05a8196a7030d246834fa99f521ef2862c34921894dfe2308da8a6d743ec8a0534387523b3203fc2a500fd46b615883029d7b3af474382f11d413ea63d2817e9ce701948d64e6f912e1ce257bc52d08892216032815a8f9b18143a944a1855a1da21edc3910603161c21d42158b0e4d0a03fc3db055212840e68d6d110a0ac457b8fa906020c1c3098215002e01b4033914100fe33fc9bd407f80fe4d9c3e6407fa2961cb4158932b067a458413492cd0bd61b149b38e6f00fe39cc28683eaa6cf1d849794e738ec232a2737ce6f1ce208ac7394cff83d6177c16f47cd8f9a33fa180c3db055212844428071060244dc3a69140a66f1e643d34fa9855212847d49336a677063415883070c26085403681b70a6e162c19e826910364b3299bd14107b54c86309806d04292bde15881f716ba2e9c99d933715ee0d443ab8bab0e5a452c99087bf0fda0a3c143866d04864d9c888533b974e1d5c5d58fa99ae61d447a8d10d06da496a442c2a909420f6c7ee8213234a4aa47a88fa90e9a494489f80d911093ea63a68eb89ea312841548d66910b437c03d83131ce112861ed93731ea20ac425083db0382062c1818139060a450439686e9067a2214121826905ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1cee9b5802b054e175415a86c103820ccc395930721aa01fc07393a08ce748649b5807f22763c84065886f22ca21ec78e87011e491756015936b054e01fc2ea894d0e791756015936b260e1cac19e8253232a0a9c86a807f0e7615bc0dc92c50c863a643398267034a043c08f938b26d6486442193a30baa4dac01587d713860e7e1cf92d88faf46949ad81430f7a1e943eb53a3968633cc9c493a326524d6a39dc02b26d60a9c983872b067a0a4c14a919510860704790873b1d3211166df858f07e211142a284d111353c8690c936b108601fc89d80cb10de3c8478f938b0d12309e573938919b204646135131803a003c06250f5a1ea1d6c8984f238afe0d540d6427f8cca09fc3608f1d0e1a3c8a9d0d3a12666003c33d531f86aa4c7a9d0d1a3018a4ccc00e867a8ce71e3433984a3067943d63ad90f4a72b485401e82dc934f269c2c390d0a1d743ac150538f8c9e33129bfc451016e03ea9b9c0a726e54dae015937f26d600aa9c4c07b174d4dfe6788773a1f61dca9bcc5e30bbe0b929abc3910b0e4d5a9b9c10f03494d46079934d80a606a2998c5bd0b6a1bca994c7a50f794c8e1b990fca5eb179433152ab87ee1dd2952c5890ea5486618f9394a42b0b743bb81f0a40b17a433151958e62481233dc67b0d02171a89fc5b50cc5054e0a9814d004544c60598ae6a2431cbc90c41a183422fd27a0c565224121be7a08a9b016a2f72050c0a110dd41b603d8b749fc343547f04cd189fa33427f0c56f03164b149a086370ea13d9e2b5913b0ca64d027a0c0b31e8137e609c931484cf15b41334cdd95d6046466e487988ca12ac254850710f137a623685449a1b0e441f44cc7a1761f9c0d48287027232d60fb8302983f1b0c8ca4bb58f7a2c0e3d2817c95a319c472747ef816e35523e0c441087e0fdc7b3478d8eee4a9416e477785ba17b417044a1836a226a0d0c0b7198d00ae015818b03421cac2b78e19094243543958fe12695128601581b909424e222eac75b168d128603f9385034200ac70c86bb0d564b142f286430ade210c39581b90316451486a82ab09420ac43c892990c76095c0d28011003a171c10591ad060a1bac8d044a1a75a091406c878d27161eec3df87bd02860c5c3ef87990fda1e943ff8777051a0a1c0fb84a119e6337427e817d021e0694053869101ed128618b8143048a1d6c36b93a10e420bdc0bf8619064601dc9558240834300ac0dc8ad12792096c12281a1168a03641a8858d222219b414687ef0f82455c9a8914b19cd068601581b926f200ac2ea8ad12792096c58183470e4609140c3835109421eec3b482ad034112861a88bb5035e15cc25041a1a792096c122834700562b442ea8b0310021f74851872d03160b8460f81a1033e190c325923d1989307e16f833d03a6090c1304beb8afa13ac9bf4a7981b229e22eac02b03722b442ea8beb18622d1412280d906a21634888874f0cda1b441468dbb0fde321c3e0914b22ae339a5f5c02b03722b442ea937326f21aac3b0824501b2200441d8351030e0d1c5da87bb0f7e48543f6810f02520a3466c866d0aa64444866858919c92ed61a88d3122ae32148a58ce4960706e49b345d580fe2fd45da8bf3160603641a885d50b1a44443a7866d0da20a346dd87ef178e1f048a58bea8bab0d4439686ab031601fc1218325067a0ad41588bc71a621eec4468cb517ba307c2f285d4996b155c3248738983f15b42ea83f127552b4601581b915a244fc5a24ad180fe00ac0dc93b5275e09149d680d9228233d46788a79a69a4802198c7c10661253616f85e9257d252e3de87a502f1224e03d8ba887eb0fd419e478da40234c4644436b8cda44c20a4c245112501e602980f2805700ac552807f1536253403c88430e7a1cfc56c86430a5215ac56880b715ce0dac88892f5244e18dc155866503ca0b7c15882b3157a0d2c0a48a790b4a02ec120436ba77a00ae03f802b129a01e4421873d0e7e190c29485470ad632d45f98bdd08a202d43ad8bf722224bd431b9227021e0aac332938303ca1ecc16f8799056203dc07d80d900ee2c0c2d282408293036468640998c8619343a1856b182d00ae03f8bb5185e02cc1a2894f1296253403c82bf10861cf439f8c1f0c86151c2b58dc3182e1eb43d984510f321f8c419888b082203ec207826504c6148404c805100560dac19781d305ca0b7c08782b1180a0aac10d81e10f8a1e3400280dd0292040265ac3450166091465a8cdba62e09924cdc1f7060925364a68cda931317a486e44a186a2061c3918347048a200488887dd0cda4ca414681d30fd2128416f494d830a01e403f825b13362fd47548cf1068a09144c4894d055a0ad415890bb0fce321c3ad834b062e33d43c293511bf21d446b9870f0cda182c6f4828d0de6133c98a499b84b601e483680b3048a266c1588988a0db01fc9e341ff840207fc836531d80d6056a4a6c3450f5a1f740ca894d04bd26261a282df05c2074c0878988a57b0c7c03d8180933709140598345030a1c8c86187ad0f661f8c12f886903a6321416f834b263926269d88194929b043c998494180c60222441c045234521ce2c581b68faf0c4c03d81788bab163488886770cfa4af212dd3731861070e8c98007234501e63eb872b00f24c1c86a894d00f21f5c0e093070b2201fc0e180b30e56) (ReplayFast.packedGroup 6 0xb0c89d90ef04b7032c2b381311df104f609e81c083fb2c0c3d840a1853a028209ec1fb03fa0a0c6438ae91d522fd40158c6506820abc08b8311032a1ec43fa82cd03b20b4435686b30f5a1fec3f38cf1027a1dcc12d413d937626dc122834b0eb633d42c887511ae619b4368828d05120bdc06b820102790a0e5748ea919e20a9c6188bf5005631941a08117063a06543d987b10f321f8c3d290a90eb61a5c67a80f70b22452c06781b719ce04e427a817c83fb07ec0fe913d278e0a9c86187b10fea1e943d987e30f5a1f9c059834704b6091443487eb0d6245048a5875119ca19b418e811709ea0b440be832902724c54146424b865e0b0412f41fd83f607f4153802b04962ffc55982450166430c3d987e310d2318a125c2a705062af418e824a85070a9c187828283fb00ac5df8bc7062207f2147c7a90ff10a0e89e824b83fa0d1c05990c30f661ec43f187f504b6091408b886904ca321439a90ce8463179487f41fd80562a6c5e38bbf068219bc08b82af0b5107ee9938ba8827f091440040a9805602a41478c6515d2224c5fa8ea919e20d0418c811703aa06543d987990fb61f8c96b82330d2a098a054c2a5015102be3ec879681530a0c01581c1051e31944db89bb18622ba4678889306820c6408b93c1229635cc3a88ce70da219b430e84f503021e843d187a70f56211c3cd87990fb6221c7a18195046208cc39085190a2a145c05780a903fa07ec0eb86ad097204e409f925b0ee2033c42880f904961a5c31a428fa27a0a0c015914122961f442ad831f0ec24e2467281171e8613d424f428b851e0cac145467386a2331a337c55b1e8506661a08555023a066218ac34d22450a0e1418b7517522a2c2ad802b16ce0abc1a18315022e3d0c2d4c7b10fea1ac41684315850600ac5b3830f16e90a0e141802b054a0c546328ae9190e2fd475482af061a0d040ea81170ce6065218ac283054a16a418a90fb276607549db93b30fd202cc861873527490c5601583148b5300ac61d8abd190a2f1c989864b03aa4e9a18acc630eae43ec633409580960252141c28315d2321c0158c65061a30c41a0818506964ce46788315031a224c08b85a919ea1c94338879f048619bc6e48f7520220cf408284c9057919ce3d887f505990a0e141802b0d1230ec0e0867320da1ac461d8abd022e437c75d8f7f1ce648ca344c6890d621fae01587d18ec2318a344c2830d1200ac48381f920264d8c8a042838d560a0c3e88b5717522a2c059873b0c962e9a3e8c2830d561f445e38c87157a02cc39d864b19091f4601582830fa21fac355892b055e0c344b48bf51d5233c40ea833f059e1fdc3f182630d2e02424b4c6ab21f64edc3f4c92b06860c3415793b303aa1fa4861492b805631945598c63177e02cc325873a8fd70a0c15547e9a4fe1ec2344c02b0ce70c4c18c8c3a85070a94355802b038219cc121826d0d122d9c5ae8ba916ea2a2c1a182af061e0d2c3918185022e0a0a344c68926c61d4433687e90b5233c23f4c02b0fd230ec55e8c8520da0d0c2ad811706323d0c72a87b30f6e04e43cc889724b61ce4067892a8fd31c8c0158907069607e414487e90fd622343ec896906860c346e2879e92d32acc631855b06920c4c03d87390d2608c2483cbff154a0d0c18682af0ab6045c7a1878da1c60b42344c02b0d1231946188ae9190e33d4678834117ca061439289068d1300ac9288be521be359c39181f90f1a0d0c18682af1b8a403c3cf87850e6e1a243d68f4315cd19ce0c6802b134e19cc39687511ae6435419e860b0d3a47ec08480210016004c92d91bb0112033c21b867710c6171c2f285df04f20fa4053896917522a2c9aa935292d301ec74a933926a62a949b68abc8ce719cc015896918ca2ba46439339061a045c6e48f7519f20cf24b4c02b24a225a486f4895912a42e47a149a7831a4aa41088071036e004c29b925492d307e43c6830d1b920cf48fd936d129b002c009808892571a5c07c49078ce21e7a3c6cc670eae318a39dc55b069239bc6b746739d722ea231ccc3101b22d12222c01b001a031a1f5c04300820b721cfd35b19e50a4e78c8eb101d63d4a129c5e707d506d633c91728363039c2c790d10cf61114332807f8c721102015c02b21f601fa0a6c06307d1049678d87191e39047e003812e80ff00ac15381b105624dac03f802b029a15bc9838217034a049408f81b513861d6c4da41b5856246540da872b067a094c86a839e836b25343a1414da60e1cac158833d232a43540e082a705220a541498843235a0c146da81b5029a1cec33985b70b561844238878c8faf012416e478d95ee1cac877854507e2199239dd151242919ce00792d90bab0b8402382de84ff0c5c6424217833e1e320d8c02b26d601fc15385d5066606c439f8e190e7a14a4296856b0382032c43780e721d6486431b827e8363175415982b506660ab4015936b054e1cac98390d50d820b64339856f03724b140d2821704ce486498381b126660a6443d867b002e25a449591d702b601ec75e41b1819e3ffc48389690362269a10bc07f0cca058c2da86ef0e66085c0ad921927163af49c4875b207d1cce0088007019119ce015936b054e175436082b50e6601fc339873b1d4243d4437473b80564dac15385d505b2210c39d92191df24e2c66e875b184d)) (q (ReplayFast.packedGroup 6 0x83c9e18d0b198a341c3d887a50f661e643d690bb016a02641528c2f06a648045a18ba7022e4e2418c8179237203ca107c02b0fde0a843ad93c31c321aac04c91a517e60c6c19f81d5041e4e2c15782ce841f3864962877b17e6075419f89b51362179432186ab0ade1cac0c581b916860d543da826304c2029c05b8243034a331419e8653056e0ae495a8791024e083a3dacb4317e61f743f090bb0fea35ec9308ce502361ed466c477b81320aaa099d2330076004c099439f929606b2057c0af04c61f843f287d90ef608cc34c92d6815f1a4c34b8233015e4b5a167c2cf0fe242ec1cf48e7816e33121cfc1b9073e2d0a3f7c02b05424f0c3ad805115ce2fcc1a080b3063607543f78cc51bae1ecc3d887e30fea377413188878d564d1a3f7c05117e6075457380b30ad644ec39f86430d56098c3f087f5022e4982054c0a900a1026610d80988fd71e9c9a28bf48fd33bd405847698ad21dd2344c73307150cc6308916685df112c07d42cd82364332147d35b0dae03763de87ff01b907fe28181808223091419f876881bb0abc187935e81630d0c39c4099a7861fa402882a9054e0262055c28f05a1026604c92c50c863864355938b059a00ac1988bf718ce26fc4e08c33168e037419f8245055e061c06c8d3105de1eec3df87dd0fe21da43f690a904c20b443938729050e02c405581db022207fa198c75b0fd5026696286431c3215bc395818b00560a9c198809917ee319c6798c33168e0cfc12280d90d12332405b8d55264a0992344c02b18ce0c7419f818b16a61a2467487bb0f7a13d40a287df0f4a42a49b9817c81331cac3ad80988f6b1dd45a983f70cc90cc62f2818b0d9a16f415c87ee81331c942f2802b17e630bc9798c6316860cc419f8245275a4c7c0c382ad0f7e1ed419e87ed0d3a18ec12b80990d9a1994008801916a605723f7c7ef067921be18782d08fdf4a6412b81a50012006409947eb8056318c64282af06631c940158bf3185e4bcc6318b43067e09149d6931f030e0cc23f4c1b900a11f4686e8637048d1ed63dd87bf0ed21fb4156899b050d1e9e3d3864924bd1e9e9c78bf28f1f17a433045a38682168c0cc45a9a40e455a141c01b002a03a204cc32f055a32d41434051838202642d48051005607ec2a3856705522e5c5458b67033204741a087b10fea20fc3c78b75055e0c44141479f861e0bda3c7d14b173e1ad486641fb8e5a063486a90ef0caa4d0204cc09903f510662b28545083212aa3c6c34b1cb11de627a92e68ee7438c7a1476d86a2036485d87e722ae06a467381390dd20c243a981f70cda0a2a390c6a708da0af2359c2b906090aee39782bb06791ab600c80c684971a8412546898aca455c50a8ce88c6b046c56c45a981324cea2d1c11d0f190a7601c80c6848f16ac34241b183ee0a2a04cc2a900a3014404c82a716ad04f61f882990881044e3c8873c81bb0c446444051813201441538a8a80a3070404c802b00a2318c87d829c80a304f404c81b1054e069c059834504f624a44928ba7171e47842ac864d08a21eb43d9888b0f321f8c419937f04c60994208805103b20cbc123852101ba36fc3c781390eda040608981008363063439590d51ece06c41538baa836300ac0d882a18eb6318a0d8c0b3068a168c2b5873f2276196432986430e56063486a80b3068a00ac3d987e304ca090c19e86a1031a1cac2c78dbf01ce06c48688109228e19ec8fd820d054114661a88a78813302640e042838d6a0b4212dc6070b8d026612d8a9b00562efc09e8099031a1cac86a8f6717ba032c43787511ae6182c2c88bf308a219dc99e81170ace04c477f425b805604f404c818d0e5643547b3886f04b62acc6318bff050631441a282f3a1524c5c6eb425b827a0264155818d0e5643547b3886f0ea219b46b9802b067e0bcc5528c2f261e305c12d87b30c9a114460287990fc61de4131937f04ca1a6c0e980770486186495742f3827a02640c6872b21aa3d9c065886f0ea235cc305802b05e6239c33b81370ace2b64098811b063a3be2179c245031a1cac86a8f67019621bc015833f022e0c740ca82f31df1026604c914485e71ecc09887e30ace4adc132424b8ace1b3204cd3bd027a00ac1a280b301322d9c5ae8ba7048a045c0ca87b30fc60994321864d22762e3a04cc13d01324e1416680b30056092c631829d8eb6319a125c245068a092c392875b05390b365f28c05069e30ca14ec185190a045c15787b50329096e157830f022e06543d887f505a21aac39f856b04b5026609e80b30056026414e8c6706a62ffa14ec32b068a092c1a98c2f022e06543d987e304ca190c326913b182d092e1a2824b19e502660598345030a00ac04c8c6318ce2ffc3388725048a0a0c13292730fba1f9415688990fce42e414492cb03ee14544dc42838c86193489d8c50813302cc1a28099186633cc122824b822e06543d987e3267d02660598345030a063439590d500561c941418c2f022e06543d987b104961e643f187f5107e090c197833d05720a740678db501321aac160c31d05a1026639f80990a8e15ac2b38263019604c417982c71df10a764a880f701e61fbc22b8077182e303c89d86430ca6196413185c703a6188c105824085071c940598345030a00ac12285a304971eb43d987850fc6092c132825f0c86) (ReplayFast.packedGroup 6 0x406a31ac5eb0d8d18c61d085b708e11446035806d235910d62f383e8873f1abc39d434fa1aa497419e43238b6e16ac36342f58a5a10ea179d00b207208841138fed007a3aca0f3c2e10d3a1ddc98541a38aea12d20b0c01102c1042605c864d05e502660d1809921f6163488886770cfa04220efc3511af504263a7872d000a22e453181e7000a282c5318a2114561d3c36889e5021228dc18682af06960bd43fe879b117a22e40cc8a53051e077a17ec18d0f1606da084d14b000a282c5158a630c3a296c4f288bd1172045c27a876114ca042414781310a1a3e52162ce1920de4b12148c531256e11da147c567228e1cfa13fd1650c064672119c17d0f421e8c3fd879b05ee0c8c9ae423189ea05145da8d7a834702640028a630b1a444433b867d0345083e35a85a2834722e43a7872d034607040f3c12503bf1d8453241a3831a28ac18e88b9055206e450c89e5022e1d8453293411ece159c52580cb026202e477c41a1869e0a3a04cc00514ce1d6c531400580560012028c2fd0521001600290fb01321cb4028818b21aa16343a791110cee19f409286d10cda0e7c0d081a30ec218e20d1c761168a321c6dd8c30834330bc9798b431b76321204cc0050b1a1cb4028818b21aa1d3c88886770cfa049404c81a3034104960c5812483470c7c18e8b6683430e7c04c800521f6452c2c681a10ec22d144498c3119ce05143b684f50f4205fa0d0d389185e2e9c5a18ce5063e455c27a8141828a3ea2092c56f267903761a680dc8243177486e409981320014405800500a2062c2b792c51c32179439690d50d3a163439690d11bcd026604c880b0009026604c90fb000902a62f686c881330014396805103164354154812500560264119874b0c1602a4090914b0dc20504312919b0346132c3968677216e4bea0a0c1410a0e19ac0d0831d04fe1d8463241a19eae1c347ad41218152014400281210c4a466c0d1860b0e961cb433b818b21aa14341eb8569087a43440d040a9873e02a2090c051031600143a5872d028214342b490d10c16435433b8121015a06862e383f90d4a3dca090c051028214342b4818b000a1cb409087110e363d9411892db226a17b47b185451e923d3c1f882c50fd6318a090cf570e1a3d6c11892db1eb2151434983f10f4e33c204cc051000a00ac1548125073e1cb40f382330e96182c0d0809903be0e7c05481408133062c26185130ad2151497283f904ae0cf404c81210dea06920d0c6f3200206820f3c00500560e7c8a585110342077e31881a325e62c9c22b8503205e1c4484541a383461c4438e8f6083473d543878f5a834314441cf814125e62c9c30d850320724d9c18e8c64828305047ab87191ea9050638e8f5e824b00141cf858d00a2062c39682a9222219dc30580a1067a1a940a68141005618940924141873e00142c691110866182c1548051031600ac31a914b028204920a6c283041e171a0a0c02b019e0e7c02885110c4e18c42ee85e10282109c0a687eb086a1d840d0414d985e2d0c6728ca903ce0d440a2807d26a105060d1842326190496028800503160e7c15486350e5a163488880a123de452c19e86a5086610dc30586770506077c0a683ed0282483c03191990b8e464c8cb83750bce0494388871d0e364272092c12503ce1fac34c904083cf239c5f9414d831614342b484950a8a0694243814d2325077e1cf8433000a19dc14180510a221ed412089891be2077c2e3800f03e9077e2f681e7232e1f6c3ec81df0e221c740788ee68fb7068c21191908fb304940788ebb0e1a3ad23dac06326e2022a3c5c0af06791dee0eb931c8deb002c00c818b24ed18d639681d70b1a44443a780a1231d175e00c82b70bad0e7e0dc805085ff062c3968fe0815f0bfc05743538d6e047474142d3a37607cc2f4873c83af006400980e8815b43448ea854481534d9c31c4051815a00140eb827300a2086c01580a921de1cf429485670bda1bd43a741d783ae0702150c35101b234a2119d1270009083e3c5801d01d1075e028821b000a35cc3a88f51000a014410d802b015a02a40fd8567021204c418f8179041e2acc08c8c5482f33dd47bd82211ee1050621b83e48277063439690d51ecd04269bd85df0bba1cf2057c109013102b60288005043643ec15540998d4a0af2002c179054233cc04c8353015e4f0c6858cc9258a190c2b782a50056319c5d5831900f611445a389bf138230cc9d680d91b1603e428e85150f261e543cb90bb105e1e943ec81a9081610440a0813b0062029c0568005034a204408781810632187427e85030466075c1b840af86a605e46798099073e2eac5fb802b18ce0c6403d8e190d5615bc0ea833f015e029c0d2810f05a61fdc3fc87db0f5208cc38c8180873f05e4679876119e90d4e0e082a183720a840bc8cf301322eac0158c6715d60d049e18d0b1992114468380b50f661e6496b42a1837200ac0bc8c6701322eac5fb8cf31d4202be0ea807b063202ba0bcc02b02f20a8218dc0b5272e341a0bcc75b02f10b3e06c8d8a84c30d4c900420f822e18d20bcc1792786083c96286551c3217946858cc50ade1cac0c58099174e00ac152826d04ea30bc0dc81a506a64e245a192f3067a043c18c857f1b161a8467c839f08964ad409c814519520e4c672922d0dd6137a0bccae70682))) (q (q (ReplayFast.packedGroup 6 0x1cb437686ef095a0b9c37b481d8e321f4e308860b13711f3e1d88e248e330c8c11e80a90e0a392a37bd1dd1861096e398872f06c2096a349c04304e246422ffc7310a820cec29b852f1c2637fc1b083308b9b1c5471643238e3602a2102c709000102a6014823b04360cdc6898dc90bfe377c66e85cd1bc202a4303860d060a37bc6fb87d319ba18346fb86071bde17c402a820519ba181c6f78323079237922e6c5cd047a37ba2e6c5ff1bbe08ec6898dc900aa086c1db86931fee0c8e66e85f10e5618842e68dfb0646125c38c8dea8bff37242ff8de1047a37bc2e7823b1a260eac30080550436476c349c2eb0d2637ca2ffc7310e5e072c1b085ff1bde178c12d45ff9b9200a411d8d13015237f42ff8337060a0d8410d83c30dee18346fb87cf24921f4e34382eb1be51f3e02a820590d62194102800304f621f46b446f78e621cbc0e585c703ca1f4a054c72f0e5a135c30886ec805308ec10d872f0e5a0cdc181823d0052344c6e48def1b3a17dc3e78dfd103a02a46ef882110b23784308816d0dee132c6f548218e5e1cb492482eb10f620846f948598bee0154435886522c649d48ff40a999ba182c6fb853703960d7c29787310a820cec2f783311bc208ec689823d1bde086c397872b199237ec42c81e3015133262e684d51bc921666f8872b066e4aec0b68deb092e079a40ec3c3076e377c6f0861119b91f3e11d80291a26367411e8def0f9e1bec6fd92bb02ca36023e7c23d005237bc6e4821b1b3a4724432886b0bee08ec68982730f9e37cc1e4927a8fa71cbc39586fb015237ea3e7c23d005237bc6e4821b1b3a47243e790ed0476344c13982711be6351c3e98ddf103a0e8c1e588891bd6125c664481d8b9637246ce91c910ca21ac36885f710b2188440e88218d0e37da3e9c0270b964baa30bc40906dd00a611e80290fa6208430b4ce7892e1b1a410c70900510bae398872b05d520763068cdd1c051f4e11e823b0e12349a175c273240900a611e8337060608ec397872d00520bac9df8d3685d71f4c30882ea8fa70d84398872f0e5a072c2e385ed0c2e207437b84cb0fa5207638a8e608fa71cbc29b872d0a7a1bbc26e461782d6369a1c6c4cb0ded00a619b8303047600a4397872d071a1bbc69b438d82d61cbc39686ef1b6500a611d80291a1e05ac6cc4029847600a43058d3705d705ac6d94029847600a411e833706061cb430b87d305d634246d386f11b420edc2d585f10e5e14dc395853d095a136c1c6881d21da1c546d786c7092e11cc6cf85cf24211f4e2f8823d0476086c29b853d040e1f4c4108ce7095a136c67a823b071a0e8c67c83b71b4e32d40b388890932362267cc3a30476349c68483a902ce345c6828499111133d66d0816b1a3521666e48d9d1bc221646fe4cf38e361c046fe4cc7998e37aa678ce310e123792673c72d0de13376398872f03960d7c2f785c699b31c7c3838dfc99931bec6fd4cc78e1238fa65ace171c120eac6934ca98b9e17347084c898bd62efa1c7c38f14d2193c526438f8c9a192c527405f80be12cc1c748198bee2062643c11903fa4d72633c14322920c3c5da4c6587e2447262ac3350605314611e8c32987709c408a4c3384e24882618c6012305282622b8449141130be0b58fca984f024481a82cb1eed305e10e8ea4980b2f9c3278cb697ff16047cf4bf78a661682223cbf7148a111c5264bf788aa113c64a4bf597ea3a7c75b821d1d552fd65fa822904463f9a5facff1043e403a229c45308b228fa08fc013023d2fce5c2807d14192f963af8bb097bb065c872859a978f15242ba8ff921992efe2ae850521792eae862920703592ea67a192071af52e7e3b389e6972f19f42c6843a971f194c9604b758cb21afc3a14a7194e210fa50ad32114292d9e2be93ba85f715649c1405780ae0bea2ecc34d23d900ce01985d896bb0d0497142818ac20a025abc587258d2d1e19f9084968b09ec8244b4380e64a9a593d1cf07d2144a15dc18f05752a2e2668a8a96073b0c1dd8ee2893b0b7c24e82dc95ef00640974aeb868a066a4c4c5e1131115de2bb85790aea2d02574ca2b246d2b9e2f5838695b3125c170407180e2468255ec0d926352ace29b854108812a962c384da951701cc1d04a798022001c0624a778c2a171a538d0a1074125a64a88ec312d23b8a515c5ab07412856886926e9387041c09749bf8ade1d0a495c06d125526e629b8541087526de1f591a28d530ad435449b5878641624d8c18d2301269e2a7888a9337222413884269313011491b495192a2418c1d5907a92d30ea47674951876e0f0c827494b808a10a2495d2a925464ac2492d23509c51dbe88d837f0ede17ac17249078bbe178c16f48e78bc248da449cedd08123b023fed2d90e850bd629482f48ff704bc90a47f7a65e0b8416f81cb26091fc62b684228fdf02d453847eb807e0e0a3f2c6c505bd1f862a6854f0a962b52354c6bd0d511f6e004800701d1124e2498e5a8fb34cb481947a7a0e2421c1db8ed88f17179c1bf476d80760b8a3a5c7b903591c3e05b80b314ed1bd639691808d931b2438786f5044208b474a470f8d9208bc1128e948deb3a5c1138fde8d931b2437a821d04523a5237ad00d043e3ad2364cfef1fca088c74e46398c721b24110822d1d4d1b2674d82271fc518e68018ee3043e) (ReplayFast.packedGroup 6 0x1c546ef4371880e03b422e42ed85d600a46ef822f1a2e018c92542eb864608f401482eb1c060bb46c191f106e238242fa8ca90c8a352c13b8e0d0d2a1884435916300b6472c6b5405b80b64492322c2eb00520bb46c191f11c22011c70183230e5603f470684071b2d0dc617583230e621cac2f1837109ab198470642ed85d60c8c398872b05da1e3c70642ed85d6380c191823d00521cac1768b8716fa193c2038b5104e2352a176c2eb06e238242fa823d1c060e241f282ed0b5617b426a8e130c8a1bdc6e54645821e32d467c81671b3d135617583711c12172c2fa823d1c061a54310886b06460e2401485410a6e1cac39684d51a0a372c30bc36d08790bb61b8838907d20bac70485cb0bea08f470186950c4221ac19180290e561cb41768e131a0a13549318dca89ab458c4328359038a47fc61886dd0dbe1dac5d8864717290bb617583711c12172c70187310e5e072c17685c70c26182c6e584d51c1d0bb61758e03064600a417689208be3180c4dc437180520bac2f18e0306462e34176c40722a6352a175c32306b208f401487310e5e1cac39681cb05da00d417585d30cd2178c1b884031726248448f8b9506de171c40885f10c0618145c8868b0c8a3974369876a86e319a42f182eb0ba60bb401a810f064608f401486170d0e11cc9d48371102237948b181711a3e00f41f191bf0c5a368c42b8e308d0f1cbc39586c68c2f043c297872b0a7a12ac716847b0c2e2e6c3248b988cd30bac1768035021e0c8c11e80290a5e1cac29e86690bda12ac34385f50db638b423d8b9b1716192492746dba52643846c246879c4a391c201847b171519a617585d305da00d41918359047a00a4398872f0e561cb40e586691c4a100c5c98921123e2e541b78b910c8a171c408868b0be22194722876b22f6182c6ea8e4b0db647fa334c2eb064600a433484030d2a2e42334c5f505d6174c176803506460d6411e80290e621cbc395872d0396454c3348d4f0d0e10240188e2b1726248448f8b95102219142e3876b0c161b4c71846698ba617d4310886d21da4a4c0188d4e85d70c8c398872b05d61e3c71442eb85d634a4176810f05d64ea41918389047a00a43348d5d08f62dfc1f28d8d12471cc4395878e8cd3043c014852f014e10140d28b8b02322a1a175c3230cd2248c176802916c610145c5847b05d6394a5b1c2ed0cd2248c08780290e560cdc6ae847b17361ac41708b6492471cbc39585ed0d8d19a6176810f064608f4297853d09562d8c014823d0cd2141c2828b7d170611345c246698bda0e2401487310a821cbc29b872d066e19a43688d8912462e9436b8b7319920c126c4c6d10e621cbc39683370daa1b644998b7b060a45ec4dc46698bda1cc43958d8904e619a26c4c72d1c8649940004b6388e617d434c924e85db0c8c014872b0e5a364417684051be10bb66c8802916c60c8c395872d05da100c6f84d858bea1a5492442ed805247c46ae82ed1b1209dc6c28d469b1337cc38a8e429abb00a472982771ab90bb601491f1008e3624014872b08062e4c39a82ec9b2336445b14d978e6a2e4a30bcb930d5e2e2a0b1c27102c500c601886169b2300a48f88e2d0e2237926c6c5e30052454c6ab4d898052178c8a9802901fa355a6c2c7151aa534161c489b885db37ec01489210e621cbc19b81cb0bc6171c3048605060a376c73082ed16e12e363958b930e5a1d545ca4b6396c636146c68323047a00a4297853d09564ea42f68b8d1a0a36226c6c029080610146c682771a7d2e363968b7d172a141c5c692650daa365a682c7310e5617d46828d3f1ba21a543308d8c9a0b00a48a94b63864636145b1872f0e561b1c6c28389047a00a4398872f0e560cdc0e58d9505c2375c0f9800f007a010c2e38d0507d234fc2fc86031b212d8e014852f0e560cdc29e85e90bda1ddc6c68d950956100c5c58b930d6e2d8a6fed0e70b3537c65ca8755172534a62f68d289bbb1d843ad8bb09baf2e1c5bf86b716c137166ea86d1066e37bc182822305da2dda6d9c6fb1a5238f26d7cdf3045e34aa6d0c7010df2391a6cec223230d34a6014872f0e5647c49d486c6864700a42a0852f084a09dc211423d847a0e8c014862e847b36746948323047a349a6cec3231a5245bc68f83b71c2934a669480630a6e0c8c2a0843c9a530e8c01490c686470e8c1918d291acf00a48db4323864634241d18d671c12366688d8d698052150429784af187610a26b3c32307460f2c38c88890e0214dc1b081cb0a5e1cc42a0833b0bde0cc471f84970e1a398238cc72f0e5a381c38487191c251c263848dde8ca318cc34386509a53072c1918d170bde14dc1b0852f0e62150419d83311a6e34246938d1f074622241e28d23092e1bec699432386460eec1e183a3005246dc68f4323805234241918d27074646da684c1cb0bc6096a1c6c72f0e5a18441c64cf99bde377c6fd8d810d2a4c0267ac02d252529de398872f06c229da664d17b08752b6624c8ad8805308d40144cb5899e2166397872d1043184c376481d8e5e1cb438c47cf8e1a34ca38cc61109961bb2191c3bd1c4908f63e78e16815305946c44029847a0c8c05480290e621cbc39681cb103a1c641b085c70bda391c41084d70dd9208637f8e4a8e3308f4191881d19ba375411d821b1c2e32d438c86f78e5e)) (q (ReplayFast.packedGroup 6 0x2d442941638f6220fc23f4135917a00ac4af40758e5a1614868405b86c20d7c1e383b52099012e2d585b50cc900d65b28119150100b631b82470cc100a601a80291c4200b466e8de50e161c7c71886051c4900d601a80291c4a00a46f285cd005a17bc397872b19cd00d601683dd1b3100c65d78759175900a601680290096150429b803500620f7c0c1808e806300b466e87d3006233646638031806a00c4016802900ea0f8402d4075805a00d417580290096150429b8867011d016e2578e42806b016c018802d0bde0d7c01487310a820cec29b852f039612bc70d8df31a120cc401a405b806200b466e8029187612bc6958d571be6016c72785f91b5e088c72186091bb1016e6f986030c1600d61028e42806300b466e8135005a00c466e89b90c1633cc3348e4a806300b46cc80310bde0d7c3988541067614dc29781cb06620f441ea8d2319b2349a018c03500ee00b466e8d9900621a2c03a83ed0c1a016a03ac6031c7605dc6fb4031806a00b40148d99006233742f7835f039601d409acd090be101d603b87310a820cec29b852f07da29dc1988dc51c9500c601a8077005a337430c803107260fb201ac02d19ba00a401883dd006a183c61d8d69215a142c24b869700ea04d411384d4826b1a5c3958d531c8e101c39a8cca80eb1cac3968baf175a1d645d3405b8d2a1a2c7224035805a00c41e889b880633664016c029006a00b46b6807508e900b602d80351a1200c409a823d02c6382401685d308060dbc40a8839251600d46848031026a0c8c07780f11ae21a4c6a9416380b600c409a832300521cac0b18dcb044e081c2038d4b22a61a4c2f68d6b1c2203bc39a8a0e840f00d4684803100ee0c8c11e802916fa0fbc272871882c708f4018805b026a1a5467a90ed10da3e9401a8d0909a9016e01a8d0906c21cc439781cb0c8a390c02d8e4f0c1a058c2e3405b8c8a00d402d8dd9005235b4336837080b7191409a805b1c1a10146ab80351a12390c018802d064608f411388130d2635d202dc32300b6248c706405b806a342419184a5006200b403b80351a1204d402d83ef064600a4396915d102221941178b950c8a08bc01a803105da37642fb8055040e0b9c36b838d00010bb601a81cb14ee17b4176422f80620c8c11789231be50bb640e8e530df6000202dc0351a1200c4191823d005215045be89231c86089c6ec8d6d0c2a01d489b829714e100d6191805b006a248c70d403580b637fc01a8e17026a00c403b83e9064608f4014840316fa08bc6f040358062016c6ff802d026a0c8c11e81cb0bc6191470d85d308060dbc40a887505da09642e580351c39172e345921c85db016c6ff81350c8a386c2018031005a08f42e9836f102221942f180290e621cbc0e5880f001e171c30286091c3e37346ce8de0806304d4191805b039600c42f18d091bfe191470d8403137200d6398872f0c06171c395872d05d900c602d80290062346c01e80890a8214dc4334031864600c42e58035124634aa01ac035064634a42f987131246394a2f9c3610e62150419d85370a5e072c71c8e3d0bd21bec1988e3e806b01a401e80290069172e0188323094b248c7214031805200c401e8069011111d689b8371852e2aca175c069007a00a4044403587b2023a018c03106c21cc439781cb1a4e34bc30685c70bda34cc37d87131a6e20746914031826a08f4014868b0062349c68b85f3006a33f46e891d3102a20e41758d0106e2343c14b8d6c86e3089468942eb8d160dc201ac66d06461a4c55940319ace00d42f6803107b20bac71e87151bd500d6018803d005207c4138805b039600d438485fe806b00f401481f104b214dc1b081cb0a5e1cc42a0833b0662172c03481350806194443b881723a64a4c6b080350e0e36cc69f83d923e900c601e81350d1618cc11e80291c12174c201847503e2454c12c80311aa511d601485ed08ea0f648db44759c8e04d47048403064614bc395853d1c6a129423a87351971173e113805510310bae389871f1bf504d602d8e151a12389409a805b1c2a342471283610e62150419d85370a5e072c2f6833119e104d671686fb0e2638c440e8e2080b70c8c175805b026a17d471283890b9e38b438a8de4806343a401845cf8b9e08f401485410a6e17b449191531c52353c2048031102a21d431082590ca238ac30b8dcf044a3792310c5ed005207c401e8de5045e347a2fac38913720e2439886030a8214dc39685f4826b0e2439885410a6e1cb468286210269058e2f6870d1ca504d63238d0505d60c8c1c480290a8214dc30b8687026a058c3498d43044a351a0b1c0291aca34ec11381631a0104d61c485410a6e04d2343c3890a8214dc6a9804304e2464421e46479a0a016c1c4823d0052150429b86450c2e191c7218dd50ba6482c01846698e0a37ba323c5370a8200a41c48d050c2e016c8e9881122c608f4397872d09aa30c42568f4519e51916191892289ab375438d8dc885db26543aa899080b70c8c398872b00b638242f184d500b6382470183890e62150429b872d05da1a2c70786218c0617d6342845d853610f2176cd0500b638242f18e0306461cc439781cb0c06171c1768d4b080e2632176c02900b630cc704405b9c060c8c11e802905da35ac02d881f1072248c706869506e2352c8a985ed1c22) (q (ReplayFast.packedGroup 6 0x204c15188d912b60c6408b8d7e8547063415188f906260c360a18d9a854707340e587c70546007c006818b025a073c00a830d1b6e35fc0ea87f723ae09e2409c01f001a062c09688d3122e246408b830f1afd20460c587fd8e5643520ffc07d03fd1fde49b811711a91e7e157879e8fe302dc05a8aa0871f0e3c50b8a1b0c922872176c2ed1d1a3ec40b88f6a85db0bb473d816b1eed0bb60b381651d6108be0158a42840b0bb44b48205045e3afa063c011000e031a3e9c58707221b3a3e0c1fd21891ee627493988f1f1c8c2a988048ed709545c7474b8e562d4a3a0c5df21ed14a629481bf190914a629487098eba3232294ca3903722c742bc85010e821c2485d885b0a52166a3a0c741258a1cac4b5844f18ee194c2c691270cfa04943a745298a9214a463d4741991606fc3b18c848e6b1ad4240471f8dca1b841f047198af22af238ac0b319b64b4a294c54b18ee153464585470a9e2afc5ba896b0eba323470c92c50d72163429446dba19a1b6c6bd471387222a92384cabd21f6301a383cbb503591bde3a7868b222113562aa811d09a91b760a28bea8db720fc3de46d38cfa19dc1f0469b8c0a1a941f04695847e003400a80888d27001445c445b87a64a7a04bc3af08b620dc8924083812e03ac04191b48d17182c8778637026d1a1e31b860d07c119ee07990b3033519a62c0924c8ca315e43a5859a8c8f1bcc37a86ec8c8b17ac3a1400f801e1fda319c00f0ff91886007932e869f003c1a7428f801e0a3a30bc00f2609054e00781528c2b003c33d41b5801e06d22ffc00f0f8117e6007934a8b8f003c9c845bf801e3ffa2dcc00f25d116c6007916088f3003c23c458f801e4bda297c00f1a0514a60078de6894b003c9704493801e4b6222ec00f220110e600791888813003c8a343ff801e1d0209bc00f026d0f8600785c68047003c01143df893244aa174c04105d10e360e081b309c50d9601f838085934a8c1838210858f00a41638db91b820b246be42c7a2da0b1c1658d8086c71cbc39585eb19cd0d8601c926686bf16ac37641978232065a198c33305b90c8e33385e708490a660ea8262848f002c8d74135826a091c79884031e55091e203840920b104d68448f3b080a419202dc83f1061008624d8e18801f008409a800f224e016a103c34526b901d61aa8d7a80b71d9c14c4057875e0f2475f4021801e081a00ec46102320ffc403401789f20cc2007c017001e00742b5852f07190076123801c801f091c007805b0269007600e8134801f005c007858d00ea04d41f0801d8ec61d9c4e4400f802e0084252824711da04d400b88c30ec627243968057001e00742c6838d031a14bc1b2856b018e263405a899f11da42bc08c8efe848f005c010c057071a167c297401780420d8c1b08247087a160c09a801705331d744e74247864616fc2d8836306be10e41ef87f107c2198a010c5b90b7e1a142c78017121a273c191835f0bf223b401080cf263e091c3dd8d0b222a1e6c96789c8804317e41b08363087a160c12340178b7216fc342836106c6005c2c1845c802f04d43af81350b7216fc342858f0926116419185b10042005c007836306be245412387f10bf2198c1f0858702ba26bc0a28299054e03f47d68933012208747d844a58ece04d2249c75b11990c8e19185bf0b72124c29486850b7e16c487782a50cc9124e2dc85bf0d0a0d8c1b0845c86cb0d8c1af8365092a124c25245fd82320bea084c345021117e61b1835f0ada030c212458f86c20d8c2c780e70879015e1af805706c20f941f385b90b6208fc31445f78f5e06ba1efc5bf0b620d8c1af9131084a109c2b58662848f0d8c1af82470ad6342c898842480b70f7c461844f1319015e02b813500b61d9c4be45f582e23db21efc44d07bd174e2a785d288a7190c34d4447888e113422945f3876e3b022f8d35d0232127a297c18d0a5d174e2cd90e516b917363dc859a8b970d445d445c3828e321a2dac11702f90b3e1a882ce8a6f42ec55e452f8e5a4e7a26ac1991f56120209ac099057e04d2252c567095511d62b384a687c31cac0c5856f21a10f7e22c88b2871b0d8400b8363003a163487d916a866304645ee40f5827205940db80cf01e908f63428ad080af015c1b08017001e0d7c11e83e7047e0222191c32313921d6c4ea423d8b6208f402b40758316158c03a405786c20d7c1f285830b42016c0df88dd001e005c04588af06c20d7c00e855d0abe25d48578971018e046405a8efd1e023bec78180571cc50c8e3b08755139d023e2c084da80b70c8c02d836106620e9c1df83b920e608fc04743318646016c047823f06c20d7c1989051078a4132198c3b3075a416a191c05b06be023c198823f06450dc62b0836f8b021682198c36106be413c047805b20e20eec11f907a811f016c1d18017001e023a191c32320b20ea48434323875e0e94831405f8bfa017a176c951076a0f2c1e0905085d716242a2422f874e0ecc762405b80b608ba123c5bf0b7216c42e18247256a4dd44de4247848e1d7c3ac89c8848f273c3b289d4847b16e4313422f86c20d7c1178ec31d9e0e9476c422f86c20d7c11783b1077a413a117c36106be41641d59070840f160c8f2405b80b60d841af8206844f0f0c9a14207840a3afc1d68ec0840b0ee41d38ecc80b70f0402d4183a702) (ReplayFast.packedGroup 6 0x22a60c3835d06b615f427a8805114b212438f489f91422af446b86830829136e1c88f1121f6452c29584da90db061c1ae835b0a4e1f0c3db81af01da066a41bc55b0aae237a40cc79f1e211ebe36c834d029636a23cfc50b0a1213943cf883d0f5e206441b8863039a21a2435c11908fd21a61ab8ffd0d5605ec0df88f490c715f438f884f0f8601d241cc1bf11d520de40c85090a161e7c41e87af09ca15f438f884f0f8605140e68f2313452066284850b0f3e20f43d784e50afa204440c89a10ab6207e0df88e09033061c1ae835b0f1e15540df88f0902315f438f884f0f86061c347832d1af51ebe272835706ba265c3d789ab0fef1abc2a9847c8f5f1fdc3d7479f8a16142427288490f3e145438f89970fef15543fb479f8a1614243cf857f0afa26b40e689ab0ec226a23fbc1bf11c51e7e42484e5030e0d741ad871f132e1e7c4d587af1076201c39281cd13591ebe272835706ba11f423f86ab02323864471479f86ae0d741ad87230d5e3a14404471f86ba0d640a284b6890b01ec18c81808907120c28b84848def00ac53246d380f605fc99b80fa8d2b02d43d78abc8d273d0c9b7879e8d1f0d6c1ae88048d17194c0a6468780de4322338c0410d5a04ba02ec03700b918ce2ac888a8c2f15ac006422f845e311a2ffc5ff195a1d94659422384463acc10f8fec844708741118e9a8c2b3f8c114900a8bff1d7c3ab8caa8bf3160c906420980c208222e3c5c7022e046c56245c7955a046462245c58476492a006c00d0ded170600688d88b7f003447645bb801a1a1a2dcc00d0da516ce006871e8b630034345425b801a096a2d3c00d0c6502b600680ac851f003414744b1801a185a092c00d0249054e0068152894b003430a41b5801a06d2249c00d0bfd117600685f8888b00342e34409801a16fa1ffc00d0b710f8600685b085470034252425d801a124a11ec00d08b908b60068862839f003420441cd801a0ffa09bc00d026d053600683e080470034011405d98b6176c258401f80ba480a00dd2230e7d00569618015203a087c7754015845a0884755400f89fa3e5a006c00d21f6003a006c00f039e16ec2d9800d002a0a9c04486290479003e2dd85b3001a005400d800f0552022431488c312621d6c496400f829a007c00d81cf0b76171415481bf10da138422282a30de6003c0e5c5051c99053600d81cf039a072c154886d0d2609743e385a70d2a1a3a00fc01b039e073400681cb003e0aa440c814d0d264a1c43687c704bb24bc3b2892c829b007c0e7814d0d25007e00d81cf0b7616cc0068015003e0aa440c81bd250e0574314914b047b230c41c401b839e08f412e801b037e00140a6c81113a21d7c4e2401b839e09743fb823d0b8216ec006801b018a207c342814d21aa20dc4a389d1138a02cc3388d5a90231d94434414d839e16cc2e0800d0036031411e85bb0b8a06340a68837102121a63ac89ca906f09743b0875513951fde4aa875512b1097611e81cf0b8216ec2d9800d0b8a006c3fb886d116603140a6881104ba24d433189530c96009212ec86d0b8a16cc2e085bb11660534006801b0fee031411e81cf04ba23dc46a80d91a7222e43318e41106d097640885c10b66072c43488cf01b2358c69c825d0cc60092434c245218602cc3d98d390fc603644348908902325544a388ef121e02cc06c8d38801f16cc00680150b8a006c363800f117908f611e82aa8fef062c436423d917e073c46285c10b7616cc15382a91152198c452864b004a21b486a823d11910746232850509b9073e408800d003e07440e581cf10d61fda0e7c1cf1156248c39590d51022003400f889f025a35fa44fc1cf1022045c44f4923839e1cac86a85310e7e248c18e88aa924700343fb86c325e121ae43582de9243157478847438ad61d0a29ac1e90c4114ce29a8533229a4d24991411d8aaa0474240446788ce319226dd0b710fa136a48fc5df0bba1d0a48ccf7902ca3aca3dcc34d0f71065e2aa8196844f0eec11348538aba214a34dc1d10d35245e01d92868cd3141433449158a522afa092c72b0249175e0c785d68bff161c2ff490d84362d1247cc273133504f614b813c8ef30c5c3bc48f3868e428a476c5890e3e1d3a474c767141923763b3875d175d23662c486f691a7115422c8b84919b119428387128ffb02d446641cf839e1ff440881c0811b15e404648718682341a3fbc1d103960b720e7c811039d0a0e2848ff2839f073c39581d10fee0cf414885430a723ff487881bd0ac2168443888d3054e109414191cd1a9921c632185c10b66003400a801b01120ce46a6807d07a603a443882a507a2445433248d38b8216cc87882a90cc91ff60c687fc919b1c643d7c0d90f5d230e0e681cb0d9122f62d9800d003e17140e5812f260522e605980b5127516a62d490c29167063443647b982861ee21b7c50506dd22be0a1889589fa321a43bc0b3032921d63e9847090db1cb486a486b8d8604ba433c56f0349215e243923090a7142c7884839925e1d544984837928e24fc3b289428cc3156c44a8738888b17042d981cf039611143308278903f23bc474875711e520762ad8ba8903307340e88302902f1aac16845c389d6170a40ac07b1d050dbe2ae836e902713ec2f847f7801a006c0628d0b08890a8e00f8015031a056c006818b025a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8e25b871f91c223443ae88f50b2213cc3b188f089e7159c00644db8ece23aa25bc35906ba15d425b884f0f86061c0d6832d09b6151c2a5854d09e515ee2c6861689e706b41a88f23035613cc27dc767139913ce06784b512ae263c2c6910a896b1634006416380b6058a0c1c05b030612d447281b9120912fe27d8482896b1d740c184b511ea016c47285490aea060c468835d06b235cc36881a31096217c2cd84bf11e204ec46f844d11d512fe02d88e50eca23aa25ac4bf09e606e425a44f38372244217cc1f905f112fe25f84f30372244a27dc6ab1c3113ce2a4857506ae0d741ac8e19258a0bfc35585e508fa20ec42384b7028e111447d44bf80b6270417f89048827046c467418380b60d741ad81870afa051438f884f10961f0c0d6832d101215240b1c0051175016e0b1805b08260d741ac81bf030626b44c081bd1226232c2be814509e612dc426882b1156115c4e64183839a06f40c18911096b1d8448543cd86ba0d64456418389c21b440e6805b08260d740c189ab118a05146d4835121f6255a0c1c41500b6104c1e6897711c622dc2ad807d0d0626a44a4845701b21d5c0c1888b26a625944c2893d014e111432e8e40879b1384368857d0e46061c1ae835906b6051425f8849109e20143e1855b113d058e0b18413037a13d436a857b06ba0d6425a884d109e20ac3e1886311460f3447e845709f515ce0a28da8879b01d4485416380b61d6c4d4405b82c615cc2ac818500b60f3428284e506ae0d741ad88b5037a0464451847f107621143db8dd326ba231c193886b0f1d15ce0b1805b079a1414272835706ba22c445a8555023211fc42287b71ba6081c4638d0b114d058e02d81bf1141016e1e6850509ca1e7c2b9816300b6260c4558827107a204441a405b82c615cc1e6850509ca016c4558827105e207c1ab835b016a1564206405b8ae60f34272805b106e21040df88110fee23c241bc1630ae60f3427288bc82c715cc3cf83cd0a0a1394209896f12e6016c0b1897e80b715441e684e506ae0d741ad90f11ffa190c355805a8ae71e7c209883712de15cc4bd48378896115c4c5416382c606fc46d4835837e237a3cfc3cd0a0a1e7c4ce8835134207343ad89a2906b0f34282879f0ec226723cfc3cd09ca20d40b188351022210441583cd09ca104c3cf897f1156115c4e3479f908a1edc420882b106a0f3427284131a16081c49c879f115520462aa83cd09ca204241ac1bf079a139420988db106a22ac413883d0fee23c40e688390eb621a23fbc35706ba1fda41ac413037e236c22b88ea8f3f251422b89388f2f0d741ad85552502081a3abc34b0286036445c44fb8a0622aa1e6c8d70b02104c1ae835b0f2e06fc1e685a106de151c2b081bd09f606143ab88a3119622d4463857f0e4a4a046e94757889623f44bf8981220e15fc1aa834910d913ee45988da879b1e5c46b835706ba0d6c1e681bd1142228c46581850ab215fc3928807105a102c32190f1118e1d5c46043cd8f2e235c2c081bd07fa14cc41b83cd11ea060c4e943cd87fa20dc1ab835d06b61c941e68185016a10344168835100e1edc2bf8d6f12210f36392841306ae0d741ac835b0f3e236c0c3857f00fa201c41283cd124213ec470479791ae104c3a281cd037e23642b988d50ec223c44bf80b50a061e5a46cc41311b22304225897a91b307341fe8837138e2304475818386ae0d6c0c148d78b02235c29585a091af39340de88ff11ae050c4b181390b02137437489930eb6262a46bce4d037a23fc2c088d7132607344c787611315235e392857f06aa149c2a385a091ab1e3c3b088c6906f20dc4788559131d136e1ae835909b5233e35a84828f9b1f3431341d18b020742464cdbd1c3123164d584f312fd230e02290c0917f482436748bd905622aa45cd34d01f122ce22588a0915b1a3c8e048ab86ae0d6403e83cc91530d5c1ac90550e1a4142435c57f100d20a61c0837f000e28aa3cbc07d06ae0d6407d83cd10521e5a02dc40b00b611f22b9c44908a222b2299c5610b41135635a84d4882706f420944db8d1e212425b44138826136c4514413882614ca0b1c55b06ae0d7408c81631ba5104e26d879f0b0a136c1ab835b0ae6156c0de886b0b42157c47f80b527021ecc41984130c92242a435c4db06921394285890110d622967d5935c90d7156c408c35706ba21aa2b9c1cd09b615ca299c4db114a14cc2b9c1bd122114ce40881bd09b622a4480850b0aba16841a4855b030a1c8c1ae835b0ae6201c3d68533270223fa454c55b116522962b084db1ffa06f4355891309b60d5c1ae83591e22214c2728509037e240448188d10aaa11f436a857b096a2066423883a9023136c3cfc1bd037e23423c7c1cd1195136e26d85611031136e26d881110a60d5c1ae81bf0f1e265c471855311551e3e391878f11c2156c454478f8afa061c1ae835b09d61e3c45244db8f3e204439185810b4214ac2a38391154a04e426d83550afe149a26dc79f09b60dbc45c89a289b7160426d48b98f3e16042d085630a8e204445984db11e922ce1ab835d115704644558dd28a4f061c1ae835b0a4e1f0c0d648118f3e20444d585810b420dbc2af85631342263c47888c70232151c1ab835d05f622ae3d8883f09fa11fa408c79f1e2215f42a3855d134213ac38f88111091) (ReplayFast.packedGroup 6 0x19542054105803204147b946558ece1d74676440b99d21d6c67241b18362102c672401b8ade062c39590ef1c32179432a826d1d32006c16c86cc8f3b1404668479791064a323b8cf371e5211ec77f475780260e820edc27510cd07661fb81ce804307640ed80208e97046c0be47378d46042c23847238cb619540a644fb96e61b5c5d2419b8682066a27bc44f0ff913b62d7925283071cb42c88467030500862b9802088a709a419e435786ae2d021bcc765000906c622c8cbc827f06c409f8ceb21f61d6c677413f836204fc39b8cee827f06c40d184fb167e13b41ff841509c206fc57186d10cda30ac06c8ceb1b76320406c855f1c9a111409f896d194a143c05384f708ae186c1bc879d251a21fc229413f8abe214c2228cd512da0dd4053928d032e19743d6813f17dd13b60d88cc107fe068c27d8b3f0e4630ac2768ae30ab20a945f792cb0f661e641538ba31ff6114467547378eb633aa391c72319de1cdc1304723837e1c8c57147378f761efc3cd8799037e2b8c05a819705de33544298ca48e4702d406c87231aaa33aa391c0d90f261e54400879b064a341a35fc0930d9116561ba928c80430084428457380421dc22abc0b5096d06c627681b08a4f491c0ae44db890e31920d8c557036110b603e8d8a8363136c1ff81b10346149c0de8e4d0abe1cb420a84e10cfa19dc2b988530d7e10b4222896d06ea029c94686430e761d843578cd28ae70ffc20a81b10346149c0de8e4d0b06157c28786bf0ae611144b68379251a19742ca4573882a19dc33e84e10e5a10b61f885830abe47ac056842d014e35bc3d690bb0ec230a42b98c7e885b390486e842d05521d845d046bf8ec22cf2347ce41200e44522cac1c314f222fa2b9c34d1a6106c60d88557a1f6136a0d8c1a30a4e0d241ff84db082a19b42ab9381037a1eb43d890bb0fce1fd43b08b3d18520d4406c81a90272050c63f81b118ba045c358831d05a20cbc400411d89fa04720d8c1b12359155e3b08cbe8163154c35b80b089b3390426c91148a4f1d8457044fb837a0ffa177c07d05dd13de03e93ca89db06fc1ff44db8ec21d5467644d98fb6401a25fc5dd0f9912de06c80f70f261e5485d882f1d462af21e7c0c3079d11f68908646881711642278cbe87ff0f3400281a2879b1d8c3b38cea86bb050c328435981b20d4403d8d8a86af1b5c58d4071a56201c489641a383460d5c0e68a5f0ec229721abca610eb629720d1ca5b0ece297206ec0dd2291058e2d885bb09b1016e2f5837e80430d5c0b1876706b212dc02d8021027635cc36886770b7e26a44c588c10aea113c0d1402180421d5c0b1402186b2016c010835b8cee16fa010c1630ece26a4010832d8da2202a010c1630af213b4010854f030a0d741e6832d0ae5068e0b184ed03450d66893835786ae13ec0b143578eba058a02dc5ab0b5a016c14784b680b7058c02d84f70ece267202dc5ad096e16ac147805b0042058c2a7835706ba0d6c3b38359133a0ffc39e86430bba179c2058831107e11f4386905a87ff16b425b85ab051e058c3b3899d04ba0ffc4b044b7896e058a02dc16300b612de3b18767138d016e2d685ab051e058c2ca8021030a016c1ab875d0ece27341ac899d07fa449c1ff896104ba4e3439e8945244e179c3cb88a9239e38121acc16313161d8c4e3856b0cb243ba0d1c02102c6153c1ae83591bfa068a1ffc02106ba13521e7c3f122990c461578311041d060e1bc837b0b720ffc882412987220fc4180402180b6008445d805b0042001205fc58b054606da05ec0bd017e008a010c501004103ae23287c28043155c3ae855709b6060c02d89a500420c74075402180b606e44828021133212fc08d80eb92ba00ac45d402180b606e448288bb0056257401081a112cd008602d8021117606e448283550afe061c392835d06b603ac09488070d1e149c41287bb02720594130894f054e161c49483cf230a25e21e7c35706b2187c1e7412980b615a445d8465031604a496e84ab12f21fdc232805b096e261c4dd844b0e5622ac2c3877507ee20940e790bb0dd60e6c791813909c504a602d8569034a11940c58045025212a42f586bf096e0e0c4dd872b0eea0fdc8d586eb039d1afe02d874b084226ec5a987371c7104a602d84970f3e1c8a075c05b004215a445d81b9120a062c1ab8359100a03ac25b89bb0e561e7c35c86bf0eea0fdc0a686eb0736485c24b8f808043016c0dc89050316043c25f8999004222ec075c1870e4a15fc34787bb263e0d6c1ae88070f420604416805b06ae201407580ef081a261a010c05b021e06e4482857f097e2664094895d18ce259c2b4818b100a12dc4dd872b0b0e1dd41fc823d02b20e740108f9e900b016c3fbc74b0e471d544dd44bf8afe061c392805b06ae1c8c4dd84bf00b620ec42290bb0f56060445d826100f6253c15389288e470d741ad8553238e0d5c1ae855308fd155e26d818300b6155c39189bb134a1e3c4e047c38a0e46aa3cfc8670ade21e44df47238ece27343b38557138e1c8c26d878f8ade1702391c1830aae26b44d584db0e3f15bc25a45578ec6016c3b089b289b7016c26d88e4896f016c2a68557130d060e0c18163096e051438f81630e4612da1ffc3ff18c91c8e0a2878e896f058c0c184b70e461e3e0dc87578ece242a1ffc46907fd)) (q (ReplayFast.packedGroup 6 0x28546b6892481470aa403c81b90b0e21ac0eb818b005a449c0db82f51372028c180806b0a762a9446e86c904e609a413892c5067a06943fb82d507be22ac1f48446836f0aa403c81b90b0e21ac0c5802d224e164c2188391088e237441c802904e6446c3b492c5164e084a03cc02d055201e499a862e80f3164c0db81c1036e00b485083f90a5a449c154843f073a0e4411180a704ea43bc03c4223888e0aa42c981a5047a006c2898212836f00b42c381b7087e0e4426b84cd088e44a2099c763199d044e3b3876300fa32ba01ad11f0e7900b601682a906da044c8b292970c5e09fc2f185df22961cf443e88cd044601dc03183e3246621bc8eb8133006a11642278835103e17cc1294035812200d427c82ca84470aa4089929722ca177c39e862f04fe00b48a5887d119a164c98385870e9e1b4421984370cda21b426182eb0ae206e42944113805a0aa41b68433086e044c03b809300c60f4c044924b0fb600fc0dc83e50a0e088c27285870b26452c3a7835b09860bac2b8938d04a211642278835103e094e6298cb7063e0d042f84251907209aa089c02d05520db421b825102260fb41f48507215a22b2089c593005a10dc21982a906da09448cf93070992111c12988dd107200a41398269223605542ff88830225094e21b858710f621f496f4251805a0aa41b68433086e0d6c12883e90bde179c2f586c90e7a2282128d14b10fa164c98385870e9e1b8439682a9088e094441c826903d60cf43c482ec84a3164c98385011142220c2898862829f1d7461b40d58e9e16fc267825281a315342a5875d199d031e45587f6817f1d8c3b38c34814b03540688572805b0aa405f802d014a09c406391d7226e467c8b288ac814b00b405f84c904a2164c13c81c10052161c0c68db5036e029419e814f03d20af213cc2a9017e467c8b284c904a209e42c782fd8552088e46e877b107100b60dc82a9017e00b40538275258a01e645087f700f622ac03c8836805b161c0dc82a9005a4b1445087f7115611642278ccb02c71d54666402d8992467c0168e190ade219c00d849b08ca058a05fc58704a20aa42c9872d22961d3c40086770b6622a417e81eb271a02fc06391d7114622840db84cf044502fe33b85870e9e16cc2c982a904a21cb48a588a905fa4e340f58801248209e494b85e51146228405f800710de1b2217ec2fd038122a633b85870e9e1b4433e914b055219b40dc81250a51228e3fb87630ece2bb461a84f719951f8622388a285971d8c3b38cde84d71d9c3f0425184d2093c1288333055219b42c988a7059622a48cf84c922ca22c40e0826904da09ac1999179258a1b1c16f48b1817e0b7401d88ad8d922372454c5870b2622a40e08587115209442df938d0e9e1b448a582a90a5322843fb88ab08b220dc29480d91b7522ae2bc87670ec60d6461a48a984a216fc9c6826906660aa40db82dd19fe245c36488a0914f08448a59392859709b412882a90596467c3429165115209a415488a6915343bc39e856725a9229e3bd883900610b2e2c3826d0b26452c3a786d10596070496287f70af21d9c3b1852901ba31a2451c62f107104ce0498713119a14ac09942cb8552452c2c3874f04da093c0dc80bf036e04e426782cb09e61cf494887670fc20bce18f850105e51f865b48a8d16ee0c445cc42cb8b0e1d3c368914b0fc21d9c3b18aed186a322c1658c6891431d9c3b18bac85970d2c3494035a05e40547c6908b043a0b2c01a489f8d6a2ce2441c72b0ace1dd2175c72d05d521fe2a7801690f32a340cb8b9888eb119423a40a5a4de053c05f83f90149137e1cb860509bd04ce09981a490df48cc92582e490db0fb41f385e122c921ae6b6836d00da028a434cbad151a4e045c848639db230bc817483b9b6a4d6405f477b88b2113c3ae8ccc811711943ac86ad01151d6601f803b094d1ab603280691f3d16668d880c70b3118563bd87128bff164c2ff8caf0eb232c22ccc6ad02b5088e1118599043f024430a8eb1043e402230ac229182d088e41d82230c29214601f8ae6909f10e48c54839812220e4115821d202d20e6818822120110a8e13482a2806300c43b28be48427024c2c9821310723b62426c343156921262d5929c908306cc0e0421389f213fc64f87591939084687c92a91fba084410992128b9b15e42e687189077088c753483980f601f42ff8bf2906f11642278c18906b11642278b9090630abc08b886e905b0f2c1df8ec0905714ac865482782464c8a412c75d19c1207e22c844f15a5169e2b585a68cb714ac235873f0cb643ba408c03f23a120260c78de88c570fc421d896d0b7117ce227845909f232da20fc62b13c6045c51440c3a4b2062c2b680c307e2107a247c15902a2008a185c36d06150b5619982d486170ac418544398cba195c0a6441f884a123c21442a38052107a0aad2c9044e17cc82640a582aa0a8c21c80a4900f11ac26e48058076219a32dc65b0d9915262a4854b197520067ee821325491ff63b1876714d11fde3b1876716911e763b18b4c83f707ec536876514d507ee3ac875f14d106c620592890caa068c09f840b0fee07ec2b385931a1606c43ce82a90ece2e8465f8cd300f60c7c05a811901f64cdc0c047f78ece2b8203cc71901b201e225ac4b50ca91f0e10582aa881706fc09f856f096a) (ReplayFast.packedGroup 6 0x151c2a5854d011a17041ea408d80ba151c04690ef0e7e179406a802d01a2062c0db866481ab1d742a440d18a96153c3ae8ad6811b034402ec02d0266452c02e808d07be17042b780d5048a13e428392cb042a1ec432187f504fe1cf40ed86ab04f205e63b38c5281ab1d9c5ef408d8ece293202ec02d0266452c2c4911106f2023427985c10ade032c294805d016e09141a7850104fe1d9c53d8adb122a0d2c18b80d50e7a076c3558ab50262149206ac677089e16243219227034a05e456480f701f60e44067807701aa496a02ec0b7048a042472b8345042a1ecc32187e30e7a097c3558e570f3621743d887f50f6620cc3cc80b7089e14047fd82ef0b36044c28e8c7b081a09e402e4525867e0abc08d8d3d0a4914a62e0856f0b1213cc01684f78a0210d422387671539111e22780b5022510d63b38be68227046443f81970a3a146c3d987b1106620fc27b408d82660de48a5802d071a02343fb85a5022606e40168667016e113c0658f3503a719347454113816e091422781091cae0d1410a87b30c9e1e643f18ffb01f6097c13f8bad00ee044c0e9862504810de62c49111229600b43fe85c109e615bc2808379173e042472b8529147229543d88447062e0c4408c87a504fe0e440c08a2d03b601dc91384348a5302e40848e5714aa1ecc3d88017023220cc41f851d0a3613de208888709010de60168767143504ce3ae84b103f21d74099802d018e0bf41bc808d086606e403c4379848a13dc03c8109068a08544d38643019e14048778db510e6159c213813919c20c5c64342fd8ece2fea099c75d026600b43ae859303f614a43ce85350a760bf41bc81b915dd14ee1228109042a193c67b453597fa0de45fd4529811a2ff43b28bfa8a0f1d9c56944f98ece31da258c7671999119e0a183170e0d116657781b9169510ce3b38aee884f1d9c64644138ece31aa1efc76307ab1d9c66543d39cae02e466d438d8ec61d9c5fc435d868a17c21adc79b040d0be618982f8869f113c28085cc85fb06e457842f5816e1fba179c349109907ce324864d160d073e395828b07f2159c0c581b707360e740e781f285d713e467042d5863a16d2169c9e71cae286a063c44f018d0af615e80b5016e2a4a15eca1313b50a8e3f889eb0172287a08ec3f1109d020e35a811c804f009c04140af899202ba145c18b0ed109fe1ad912684f30d044184183831a060a135c4fd08250826300820884a71cbc23341b1805a06c2128c3d524d108f62778bc6842b0d1438a41af86aa06ba109c117175506be1c88587217622640d781ad019e04e499a91c50cda1d24271421184ba1cfa0fac34d0a020d720f9c23d0f3d005e2a580b9002d076e360873c8367187448641a589fe0bbc0bcc54b0f2a1e644178861082214742cd40478962219a021c1f5008e010c433415780722012057d19f0b7500b6152802c81471b5c4ef40359c4e4272016c02d0b264c1c15480350146220c05783f906da01b444781a501d1028e10885871ada006c0e08a150426055c49580a2815f35b49838213038215a40db88a7087d00d6154802d0422452c0f9402d8b264c1c15481b30e56342c01a82510fc200b423285670a0e233442191ab21de1cfc0db80af1d3100b601682a90366164c983803504a2342c3f0858704a605e40ed83e3049620e20edc2a9005a161c0d98d0b0b264c1c01a82510fc2094c00d81c1124e05e41c882f304fe0854420843e8037342c962801b03b505e601685870b264c1c01a874f2222170437286e106b615bc391938d02621cf420f85df063e05e2129c6c90ece1d74535874f22224a4494b873c84a30aa401688e884471ab4111424b8eba031a111c7590111084e6da9387107507e63b3875d14d507ce01681fa836f1cc495541b3805a1ff2063ca6b089a2942016c2a5005900c687d80c2805b00b4154803102521f4c1c885870b2606dc68580bf11421f4c06781290cda0e444368507059606cc06387f708b20d4438c87bb0f7e1e6c3f6828b051a07e4192935d122a452c06141b382520e4443685071a16228403d80bf0fa60db40c681b901c6037c0d9889d042611640f9827f229607b20f9c3e90d920dd41bb802904d20d3c0f9421385da087c151813083db1d8c64541b7a6fa25040dc80c106ee444c213852b0cae19741ad86850c160e32018c031005a342c061c7670eba1d8c67b40318062164c0e0914b0552200439680930c5e00b46858593031a2d4c28988f91142140431c4031855200b468581b9018617fc22a80c70061030e2c3872d018502561bb83e8806b1cac154827304d200d4877873d067a07b40f4824a80f31d9c5a5402d855201e404a809300c600b4044924b0fb60e4489382a90366069417e83e30429028e32d84e2806b1cac1398269006a0b4a04ac0790146025433a802d224e0aa42c981c111ba1dec06392c504e6087a051c09500f200b415480df01c6063433a91270366028c46e877b043d028e31783910b0e00a413982690bc6190419e86290d3614d426f81b709c502562c980a3038201e4051802d224e0aa404a88dc836f130c1848720812b1dec0d980df01c606340d280950d9106962c381a4812b00a41398269067a14d404a8d0d036e084c17a815521de17fa109c46508620e1444185ff02260bb427f91b31db106de09882ec834b))) (q (q (ReplayFast.packedGroup 6 0x5860f287e4814315043a886771ae606e42c882ab0142058402e86170ffa15041558d730ea219dc0dc80a102c201740c6872d16a614042c886170cda0e3416587630a3a0d1496987ad0fce1d9c645834b062e469c6fc8c868a3b1d9c28e40a18ea219dc396818d0562460422287770142095c0f2925b00120b7c362915082c3182c0c681608b371b6451e45418b3606e40a943f58a820fd22d2cd0b05f9166e0fe80c31a1644ec32181f90aef15bc17e42158c8608522b9c11918450bfe00682ff03f915c601c91a28adf091410a421f843e1a5c5fa455789da11c2115c3f10aca44bc79e9112844b15a42ab422184420894115821d2039089680282251fcd08868208ff10442403a2b4c569105a10ca2b4c3b9078a0f1c76245679db61e9c1d98ecc8aaf2c0c76c454d80e605722a4c1651f21040e081917c8a77182c0a644d58a6214e426a87808907120c3d84535823215549bb452986aa1b5436e43d3868a0f4a136c11702fa09b417545078562241c31492ff0c0a44b2136c26d0f4103768a480dd18ce1eec37e85068a3f004c00387fa8a0f1fcc13c41b58d8206d2268c54509a21b3a27cd0db234d06d635d84f9036a44b43b5820d04b913e62b585b10ed60f8227bc96d088913ce322928c89d3194c32c83e089cf19642d344d58b621d3a021c56f101a010a258cb6722861762241c83f090511fe8f580ac8393118427484d4838f071c0e4878488bb35643a38d5e88b3481c55e4299a62e0a620d7c57f035d111e2b0821080ff1cfc87785e50cca18dc03f44358a12147a0ecc72b03b21232086c10d08e110ce82d908707823b6a1eac5590aad003600b850700ba005c0fe83df251200346b987510c16063439691eb26621bcc34e86a5244a1cf2006c591001a151c27981db07fe05e47a187b1107e1d9c1ea8cb68827051417543ff8ece32fa1efc01707bd0d3e18782eb89ee3d0a07ac0f51e8509b628b877c83b71cb44d887511ae618fc37383e104ba076c2f492cc849b0934557811b159d093608b8119189d07f600b875d0961007600e87ac824b28cc0598bc481eb045c18e81fc802f031c0dc8767002d00764239098802f01740638125049a03d4065859109e6164c280850d002e2e7c22791171e61005e2c9850d0a0209b42ba8017089e0d3c1a28434802f15d42a58a5514360b4c05c80170f5a1ec46a8801c84db152c0d1844719a503d63b381b109de15d46b986d10b2213cc3a8854b01ea2e7c56d844f0b36216c42e8847107a139c1ea8139028e2ad492d891505520db48d640f5836213bc2ba859109e6152c136844f0b3602d442e886110be1e6c3cc87a5055221e417d80f507ed09b62c884f303621d446b9860b031a295423084d5145a11f422e826d0e79093602e847f049a152c32a82fd02a615d472b879b10ba166c22781f8849b0174092876708fe06c42ba854b03f2113c2cd885b10ba1e6c41e81531e860bac0f58843104907ae3ae841282a71d742194125818e06e43b3805d024a04fc2ba84ef0a960e3428e8e570f36217427c859a824b13e42c9805d07fe13bc2ba854b0b36217c3d2885d0f36164c02e80c707fe13bc06187511ae6182c0c681eb0ffa0aa423e88690666093409281ed142a111420681530606241c48b86c8818f031c944871f08b1149622f8da888b3031c94487f709f2017422c840a886b152c2cd885d0f3614949ae8e57108610d2292c54b0b3621743cd85d31cae2f0228ec76315d911660a284ef0a96116432844f9889e1ff222cc351049743ec05f40d1854a02fa063c45904961d74063805d081611fc2bb854b0b36216c85d805d0aee01e46bd914906a2109c04680d103f1092e22c805d08fe15dc2a5840b0496166c42d90bb00f235ec1a882a50119116602e847f08b2092e227824a89ef045c0fe447f89de195222cc5770caa01e42a581450b36194442e832106aa1e6c2198d0703f1007641f818500390b3635b82cc889b4cc43a6416188fa028412b816124b510360a992568803054c93543f780f64f12198c2b1183d0c2e0a3814513e509a6962818b0dea18ec0a741eb8f361d8c0f5424f84d20cc20f5cc6916ba2bb20a9c1e30e5a26c412782b1031a4cac0f581e907c2054c8bf830b24b50bae0c2846126ba065c08c82ea87ab1ad416643798c1611f2193c33305c104960a3812485d711fc1938400851f1b64590412580f60c4c0bf41138ece2cba02ec05d02261d743b390fb1999044e089844f00ba43ec125411380ba049487d802d034e06340fc80c305fa02dc147875d0ece044a147c8830ace0fdc877804b051d044e2a5845919c20bac089434f8a9613da0fac30f0e95049602e859303ea0d3c2c492710e9e1fdc33c867f024a07021a7c1f500f31d7403c41f580ba43ec0fa42558b26440c29a41f580ba07e401680d1089e152c3ae81f5084d034615382fd01861cac227928903164b1470c86430bca199412a91810eba104c0688767175d0bf63ae82fc85df2c143278b48857b48cc9ca41b793ae02e44f741a593be02dc54a414f8ade4b14025821081ab1d9c657405d80ba0354099c7671831035606a858900ba152c09985c109e615bc0168501057a053c0d281130ece30820d2c767154d053e226844f144504ce02e80be81ab017404640d1816e3fec9928298811b1d9c0a7405d80ba) (ReplayFast.packedGroup 6 0x1e603d8e9680cf064407440218516102a006c00d00ce01e4010823d017e07aa03cc02103d643ec03c4089a6520fda03cc07900ce008409980891a1606c40bc844f0a9613bc2e6408980f2008409987190f761e6c0f5806701124b4c38f8228811300843b38bc080f300843b38a2c80cf1244010c02101ae054c03c808d054e0afc01080c303fa342c06b81530086023413d82fd03f2237418c81d500f63a5c08081570112019c943806909fe03da080c07b1fda3a5c0ab80930112019c94383d9074603de7ef8fa31fd2050c10440d7811a008406181fd03f203dc15388dc811b008406181fd03f2023406b8153020201e60dc80788203008406181f903fa035c0a98d0b05fa091419f913b0c861c6406c83510f761efc3de87df0fe61fb43d28265050e029c0fb8867021e15e401080c303fa15ac39f86ab1a160bf419f831d0a020b44633817d055a08d409c830281ef008489d8d0b0c860bf4059829925a5035e010913b1a16190c2bb40d594f20e2a029c0f700a606aa069d0b503350346032815c8043034401080bf82760bfa010d0fb01a206e428e87fd0ea219b405f80d503da00841c68217036100861a582af0682061496980b3048a1eb43d9878d0fce1f8c29187270e52469c144825f019e034c06b81c50402496c01081390201035606881b90a3a1ff46b987510c16452c371813f07be13bc2ba85d308aa035409280e1023a190c2b7838c824b072428e40d181a21c7c94440d18ffa1fdc09281b107be03442cb845501aa163487d874f017e1b441a885cb0dba14741e782ca81a31ff42bc82a911420d6406841258fee0e3412587fd0e3203641a887bf0fda4da48d340118022049211ec767162908d6213875f0e1107260e482ca84531d9c55a421783da14742a784ef028e0d3a108c4510d2908162aa82d6836b13942b441a58052114a0cfc5530599053e2c6862a820b063c0824125834a2aea089d2a1015e471202ec2a314a100c636a828e805b150c1fa402785ea1c3c580401b890e105a008c0b50249003600682bf054a0042006c01b07be006c15f801103fa009c15884d5232a053c0064027803607f402e800d029e0b14226401b805a15ac39f86ab057e0044280913b0ca60844421872b07fa006c2c982a703824c1c13391d9022618bc2898093119200c42058027056206d410691ad24ae2d0c0fc86c9021e0814469823d16fd009e0c9815f046a3ecc7d38fd31f7e3a3c1e1802680630afc00882a70b26006c0e0913b04ce15ac39f86bb0ca6084410b80310d02124a089d13b057e004415385930036070413391d90a02194c2b582110e7e210c39583fd02261434205819f0a0e08348d6912d250e18441f6419f8746164c0e08193260e09ec0af82351f663e9c013923f011201a47d78fc7043a1c0a013c1931d1e05c41148f6d033e0b64915802682270afc089801081ab1d8c06a41ed8ece07b2134c34519b62baa12bc469104d09561a28c86842f16ac2d684e681c30fc48c5403181c2039401841fb8daa2dea089c7d3053604a2023d0ad008d039e1d8907a807b00f43b640a18232120a023c04905c5009e7478f4b004e3c2a00dc01b095a0afc008804701861cac42181fd0ad61cfc0508dbe808f06343a88d73052a011a063c6a9029902861f8818d0941011e33f847c8063011c31082168037006c02e840b0019006e00d813f0276195200dc01b005b0afc018801080370afc00880e70ad61cac2c5818d10e60fc426840178bea3a3a008c02d095a04cc050801706a2044c00880c307be051427784ad00361b4436e8da908be164c1658565260e085200dc2b10e9e4ac489680710a72091c0634011803607f42b5913b0ca6084439f8d0b10861cac158859303f60aac983820b23020fd48d6826f04ae226c43380112385006e421857b001a006c1344113805a04cc050811301860f7c256801704aa159439683df0b264c1c2c683f1224e19f433b847f0e9d09561a882cb065a1b72089c0a1005a12b40af8017028a13bc2c988430a1a044c3788fd70e0a3eca089c57b0e3e003200bc7f7002e15ec03c4017802e044a11ac1470ece245210ac72d0b1a110a063c2dd0052114c11a9214805b028401683fd018d00b601683cd07fe15ac25a41fb8b4a07e489d8245042a054a016c541026602841b5802d00ba0d442bc856d03f62af406c82550f7e09143f6828d0cda04a42ff8455085915b602e8593038215b41b583510af216940fc90ef1c322af406c865304ba1efc3f691a70cda0fc41cd830086d701742c48617005a0d442bc87fd071a49c455e80d9048a0daa2a0c0a10fee01742b585c100f1026e04d8022881b117c3d74133814210340638132881b02fc2bd808c85930b248d640a1814202342068017026510362c88617017d02860dc840d0b220284006861709231d8c3b38c68881b02840f544018d5e2ac20f2c7770889007600e935c814315040dc80a10b22003430b87fc814306e405085410b221cb40c6800d0ec6169c0f2840d0802043c24886ab0a9e185c0d885b3219a0b2a2d9c1b109de21143d592bd055222820f2c5a7037200342c88617036213bc2ba802d031a1d446b982a90cfa228437982530596118408c8767257a322c3d0884703c9169e0dc800d0b22185c28e4491892231920f2c1470db212e2095c12b24ad)) (q (ReplayFast.packedGroup 6 0x1aac72682f3037e13940e18aab222a0d9c24b8c250142370a17fc75b04c50bce1f8858305e50bf641e820485eb0b6413182a9054e2ee40e6875b17750bce88c80af08810bbe2af87971c810b663b0826282eb3c1478f81751e750b0653c920922310a162d5913e80cf06340334263854e0aa41318285186a10543aa8c368517157c946428594462edc20a8c37037a2c2c87886431ffa1aac0df8aa7050a02946104285837e2a9c05990f10c863ff43558853108630440e4850300fa0c7408b8b470f460602131c2a7055206fc1428c37039a30d45db8a23154e02cc145855f0aba098c1cf8c2085170a9c15481bf154e0a1461b81cd186a156c270860b0e5a2edc51180b30b0606f486187b7112e0a2c1f88e4d021a190c09090dd09da1cec13483230e221c343588243038637b40e48b570c8d04361f88e41084648a494d81c32462136c19e8b570d460432145cc35176e288c55380b30196306413186671e3e1c447194285854e2a9c3a2919f05522edc3aa8c351ffa43c42b081bd0c6e02bc58586652232393406781c322264c7c24b87bb06b63082131c263176e193c60c42638c9619245d941f3944a2aa40598bb883df0d4406c84f922ad05de7e6903102ce3e3a0b9c1731ede3ed40b88e9282e705cc7be81651d6d05ce0b581671d01005e0b9801702ee05d473b41739d0e3ecc0b98f6883c30a8c0598ad683a72a643258ad483a307cc580864b166105761778b2e822b2a740e98ad281cb05140a38b1c81b736b43868da4809b1f2c692401181ca0a5c15382a5009a0a6c06d8011031e0cd40c8818d004605742ea8303260e1a748ef401183de150c0c585390a620cd4896875303a211dc32181e1000e0af43e38115052210ac1c7807b1a2233ec189801083c325040f041d1831a063c98e81d103df062c19a89b683a306340e8845d03de098c05989ed140a4acc0d14263831606345378a8325662a220f7c18d15e62d3c9598b5483a3062c0c68afd16b628445488d4116f5036e02682a5054e0a6c14b8543031e062c29c83350a7e06440c680db225a1d4c98e84e309ba01bc01183db07d617541cd809325da1e0c983850503de1d6c5ad8a1115222dec5ce81d1171107be0c58baf16b22a3450680b308b9036e3bf84cb05364be2026c29b052e150c0c78335031a0134181830500d6057426b8300809b4c1c14d82a7052e0a9406d818d031e4c74026809303de36ac696816b1be907be0c6818f263a07bc0c580cf0812098c0988049008244541428a0925f21a341b786871c450a165428b61140e034c5be4263831a063c98e81ef01261a4417641ef831a07245bb8af9061e0c32026c3a3054a0a9c14d8415052e036c19d8543031e062c29c8531031a033c13d80e50812214c788815b08760f6c09884e507a20f5c50083d904c6190c0f78339009a032c14282c105161a340b58da485172ddc5d78b5905162832160c1711b1d0a166e38df51b6e37b42e8868d0b9d098e0c6802521e20a14914813f1a92098a06dc543031614e4298818d01b6024c0e093111e21098e5b88b8b09622bd20f0c7c7101e1e0a06dc7c701b61e0a0e3c33700520b7207fc30f055e1adc3f440d3816a156422880d2814b0d5439284fd030e0d142aa8119040e1eb43d987b12176071c3f187a50fea20fc98f8f23257a05ec24080ff01660d141348263065e176c01b80a50f920b040f0428b8dae0a2c56d8a7b0a522b82145c2e702be0c5c1a280b305162cf42e18b3685170c5c0a188af1e1e36c4669841b081a1512106c2b10dd60c1410687c283a30c5c03e834510250726145819b037a2c520cdca2d03922ad414581d118d61cb42c281cd09c21054634866d0c160bcc2ad90fb0cee300406c822f17820aa45b4807b033619ec62980a70abe0fc4720896d0c8611dc056422f81b20d449659309234d0036006822e812f003404b4099801a026216bc00d146d0b360068a628597003452542c5801a31ba14cc00d14a50a560068b34851f0034650428d801a27e2145c00d18c50a260068a1884cf003454d424b801a2b1a11ec00d13c908d60068a0a845300345c14225801a299210bc00d198908260068caa8403003453341fd801a32b20f6c00d148507660068c0e83a300340e48ab518c607b408c8c5710a6312428181ed03a21ef442587a50f761e6c0e48ab50232315c2bf81d918ba051436a84b907ee145c5b492cb05522f020ecc00d06de318a0e8c00d18c6072455a811918ae1574087858300ea3c8c9ad8c5d027205940b48c3d0a0a11940e88bbf119a129c375808b233234840ec41ed8afe072455a81fd0f5a1ec485d87a5157a07b46008c57054e13f495e8b6883fb431417d8c6918a6342c5e081f9868a21da0f6c00d18c601d41b78c5c83d7126c72641c9801a06fc63141c5863a09b20dac321003906c627e8466835715f40a284eb0dba1b6c37f87068337156405a867a830b1cbc398814c82f301a41d041578862131a0a9c15316261abc58b41538d62227a01ac153006a389c822870b2155054e35588551c4e427c38b9046826708940da813308660ef48314133879226d2092c12517361ac45b241258d5e1ad45b5411d8b061512080c00d0ded00ae006802a81ef3014325864917b5035e36a859a800b00340028a208187003400240bf8d3e11c2046c3f123ed) (q (ReplayFast.packedGroup 6 0x49c3958021039e161c1fc848f1f3e48e470c438d8f36395c17e4209837e0822144c0d906a2455c0d4813f02860a221c0cc430332324218ac1bf0b8d0bf60df824a83fb0e041258ca709ea07f417e8c4d022e0d0418e8315165a051411882d50f820ca43d18cb30fe6205c7fe4315837a07f217ec1fd05fa06f459642fd94920e041258ca709ea07f40a282fd1712024c18f807b07ee1e843d190bb0f36443c18a8f4d064208f40678d07056232647438b4322310bf60fe82a7182a455c3dd879b071a32cc7fe88430d560bf464f438da1860aa45ec4381837e07f20dbc52b17ed009e01381b713ed0b2e0a2814316e50b161c68a968497092c566875b1591092e1628acb039a092a164c88909390b163b08ac88513452c11ecc71047a31cc16281cd0eb631d211ec76118e108d61c18c890701076e06181ec838343042f5822d091a0fcc1c141b385620b220aac76102a904ee0e0809907fe089411e8263000a1d440ed813b0cda055416b82cb02120a249c682a922ca06cc11a43ff8ec209b21fac19921ae02c21e7c3cf03910c6e02c88650745084e3b9827882ab030c13640e782aa084c073831b1d9d0f7e3ad876116990f6e35a8adc87a71d84546435f8b5e0d7a1e7c6b10d6a337a08ec55f07e204720f0c11b09d6121202ec25903c201721c6c259071a27840598ac2879b3c6c784816d1cc90e8e2fd91fc873f13f464f42918392045c148438d867a27821b5c55d0ee90d6e3358131083e45d47bf434f84361afa19ec0b5016e099a19dc75b04d90cbe32c868a865b3bac34b8eda844f197411343238c7a10a218dc213075e3b8a113c3752351084e0aa80e7078a0eb476840e787920f1c07341558ace1e9c1e583b520e5015e1098155044e015a18cc39d072a143a0f4c4cb07a24c62095c1e9025507ee36c81fa85f3409c81984051e3d085e263863083ff22243eb81fe8427055410983bd074a3b42109cec5076241420ffd007070243043a1416395b61abc576408982c6085c0ff8089199a15840de8ffd21de210c59781bf0d56190c65b83550afe09b456984fd0232119c63b80a517be0a9415483131721058e0b18cca83ff085c0ff8139037a2cbc0a28143197e31dc0b18ccb0ac23ff487785e504261414366869d0d420c1a109c21703fe06f45978145197e058c1b88cca82c702240b141ff839202246668217037a06fc597826d15a60d542bf8f23022e0d0410987bb0f7a332c3cd87f30f4a15847fe90ef26ba06543558cb7016609e435c8bdf18ee1c8c18e81ff0462325465f83970dd619a2169c31d0461022610b81bd01110b3640c9098811309b41668b2f01b2085c27086d10b0a444433680891b7631da044c217037e2b4c0e68ccb0ab61614888866d045e2f7c1a8914b197e0aa46bd814509ea02245c842cda1f63062148c1c902362b6a136c20f063227ea107c26d034605142be8291059a083c53581bf09c2279c36881c589ea0712107c26d0346083c534829106aa0c6c40e89e684db0b3417c826d1472050c1a6820f14d20a44166855b022e1a4c5d586d10afe1384535426d841e29a48a58322841f0a4416681cd14d615fc10781a3028a0c7436a84f5037e09b44f3420f859a0be414882cd039a29ac0d08a39041e0dbc52a420f863a0d041668ffd0ac20afc239820f112a077496a82ad027204dc1834291859a07241698a6b0afe0d541488a39065a29a47fe86c3063629544f3811903610cb616983238eaa29aa18dc1bf05990a461698a6b03920b343aa81bf14d2279c39585611ffa43bc361864314aa14a40d1831b14360834223863b0ca64604526829107a6283412280a086370b3415282a9141a0c4e10d82b10e561584877829122b60aaa169c2d303910be60df89e685a70c644fd82cd037e279c0e68a6921f6288c1a882d31472452c15881a30afa05145d5810f03c90b4e18c89fb059a13843688585222206fc4f381cd14d2050c18987bb0f7a1e6c3ff8d6f1ba60be40538a55141a0aa4169822b14990c660de82cc86270c540d182cd039a06fc53489e70692050c18b889514aa09fc429855d08ca14143628a450952140c08787c0861b186c30e8b8085ff2f6403a8bd284cf099c54e82ff154207343b08a9e85ff1d6c54e41ad8afe0d547d481ac85eb0d4436e42d984de2fe43aa8bfa84df1d6c3b08bfc800b030c1378004833b0d140ce826484df43ec131c2010eb60b3210cc0fb216606520f9c45106350436153800501430a9c03f80a1037a073417f8b0e814301fc16c82a7037a2c3203fc2f505b2098c15482a700fe04340f981bf014107ce0df855f034e160c1f881f31c820bbc914928d14f2107488c8045233e132430680c5030a00642a2821907423d0491b421981c221d20f9cc3906aa28940f983f10b062aa42bf81a70fa20bcc20e80cf263e17dc3dd84570f36304c6e1914d1845043615382d900fe069c17a826305521cb420a84e1037e16143058aa90142157c33b8e4d021a48143318643024225b40e18a7904de446492284cb048204fc1d0910923de08640a28853094615cc6bb410d8abe0aa4153810d1c9902860f98a251836199c065845108c501fe0d382f505520a9c7fe81cd21e215842c182ff014201fc0e682a705fe289c13182a905ea069c7fe90f10142307422880cf037e18cc55540a1944e) (ReplayFast.packedGroup 6 0xe441f2410f8a2e4b2a06bc0d7034504067a18117093d039e07780ed1cc90206040800c816f0fb4073800c814b0be478b84031e31015e1f48057001900ae015808281330da400640838276026420582632296020a04cc13b03720a3404c80a50402055438f8100814b020c04c813b0a521d5414c83310201028625e851b0975020e04181550449020e131813b05ae02640dc88430f1e0a3414c87b9034501e6243882a801b076c0de80a5001a076c0e6833b149100360ed80a51ffa073487880790142061c05b86b9001a342c391810f0b0214141cd86691f3e1bac8d886cb046a11d2006c1870496020c05081db014a43c4321800d02560734088412b868a02cc96590a90a2a14dc3ee411197aa1d6c5ec40b783b6029403c8083030e092c18a82fb03f202dc1c0400d83b6029403c8083030e092c006831503f2044405bcd0b17a206645de400d83b602940e680790142061c12580b70222045c626800d18850446041818704960bec0fc8c0d054a2f3a087c187049607f41aa800d1886324c08b82d2816f02940ed81cd00f2028404181870496342c0e781fd06aa02dc08b875b189102de0c3824b03f22ef41698bd2814b020c0c3824b014a19bc08b80b703f22f5c0888083030e092c052866f1e86156464b8199193a0c7408b80a103b60d4411881cb194902de0418187049602943378a46814b01e46258761189101e603c80a10106076c0c3824b014a073405b8a49193e046410382fb17b2342c64c40b786aa15fc0ed8ffd0d7643c40418187049602dc08c8207032e14a40d8823d021e342c197820d17a5043e0ed8187058a0a9415483130eb62e1205bc75b1935029603c80a1030e092c04180a5218a043c0ed80b7047a0ac43aa81e709c2374c64f40b7814a1d541a681870496020c0528d6f014e431408781db1ba6050c18b8c9f148213849c086d1192202dc8a487bd0ffe0bdc15681e6816f157c2be813f12da09fa052c08303b6061c1258a47193a4d7408c8207032e0c8417d8bd7014e325c0528cb309c21054368860b0dba329437080b6814b020c0c3824b26ba0c941038bd7032e029c08c82fb192e029411e83210afe06c2052c2a51826076c2af8caf0a3213dc65940798256029442181db148e052c64b82b100f2495c0f582de80f30294421812b148e0ac40418187049601e408782db03f22f5c15481a5012618bc5c3807b009901e605282b10eee111442180788297020c0c3824b1cae0bec05a8bd7021e093c1549257038e46045c38271063e3512095c0a50562020c0c3824b218a35bc08780a724ae1ddc3aa814b058a446c0f1812b034a09cc0498191031e009401185111a92353451f414b83b611140e581fc814b061c1258083014a043c862823d03b6210c0a5819b148e1ef417d87a5192e072c3bc8ca48297061c1258083014a043c862884303b6052c2828a4705f6393464b414b830e092c04180a5021e4314421823d0142050c0af819519490296050823d014a073c0af8843027e052c0cac23d03fa1b7c37883171f7102960ed80a5177e1b1413f40a589c202948ef40a183b6020c0c3824b01422cac3378b11218a043c6e98b2503b22cb46b780a7069227d468380b316462bfc27084150c16029405bc4391c81029635e82b505c102860418187049602845888843164a04641038aff1a162c8c17d89f48143020c0c3824b06823d0c08b8559032a2c8c6858aff016627d2041c1db016e073404181bd0341020e0ed80b71ffa1aac0e687b1107e1e943d690bb030e092c0418843014a327c1cf81190aaa120428d8a4901420752052c0b701061eb485d8f230eb604e4052935b047902960ed8ffd0d76210c35590f10c86061c12591ad2562184c3918c9b17aa0294136408383b602dc0e68083189a07b63ad81c883ab061c1258c9f073e29245c48119257902de05b87ad217601e40cd876116521eb485d8079016e066c3b090fb18220a24136419b965643ec6098289148d01e603c819a816f06f40ed40838106076c3d887a503aa02dc0e681fd037a07643d690bb00ea1d6c65141d98eb62ca20eac08303b6061c125855b0ec2328c18e84f5082606f459440b783b6061c1258ca509ea0b540a280b68107076c0c3824b0f621fd4041823d062208f40c3824b04f21aac3588ffd06de3272041c1db229606f40d081db057e073c18a914b0f621e943d690bb01061d6c1368c9b063a098427e8c11030212141538bf28107076c15f83150f6220fc3d287ad2176061c1258c9f073e292404184850a362e24050cabd0141073e1b781da83432ca43ad8b2c816f06f45954079816e01e20cdc0b71961049e0be851b27361e8a05bc75b0ec232ca010c2ef247a0b04728400d801a15fc3a281db0aba02dc42181270eb6066c0108187049621c43d690bb1e22141417f4187837e076a010c2a518222af43dd879b0041049e3ad820e82230a9460940b78eb601e63aa8cae804321c417e400d8afe00343dd802103da2af4002404380ea04fa010c00d0f761d6c03a836f194500361fe879b1cae092c3aa820904b20e3400681ed057e02dc021831d0042219c3448733022208a40ea80788223069c006833f03da1f7c1aa8725030e0a9c0ec919301b20914088825f05863d1a010c3550f36395c125875504120e3400681a1047a0c740878231051e))))) (q (q (q (ReplayFast.packedGroup 6 0x3934095444b9c8204aa224d0f102550a06140812a888f477c09541cd839a04aa221d0f3025511062c0812a8877141409544338a1604aa216c509025510ae2c1812a884f1574095441f8b0a04aa0ddc1bb025506f60de812a8837168409544158b3e04aa209c561025510362af812a880f167409543238256183c2af858f06460532202c46f0b71006e00d9006880710142018ee104963bba201c28d049e424a10bc12b07e2160c2af82170806103472490931c9608f4203909e881b04ac1f885830abe07640ea8e2f211a38c4203c4c709b62ba2201c3671dc23bbc0e78402842f04ac1f8855f00160dec2038ee11dde34d469b81cf023a085c774440782560fc42af84071c92424c725811d047a085c84f440782560fc42af81d903aa38bc8468e31042e0472202d06b1d9607548304039825649f401c82512229100e09583f10b06157c69a8d371d963ba426d914e87f308341148ee087ef04ac2af86590b290fce09585830d9e0a6c2fc43ef8e5619ac3968125029639821f6c72b0cd61f3c69343e99e2204aa1f2cfbd1f8a07f47e643e189d63efc7ea847b1ed90656017819504f10f6e88a812a837f06fc095400d8c5e003431343cb90924a521e4d0c9000e49b21e3d36503010f161ef8b4b0eaa2d221e1c451059d030e0df80c2877b0d140f943bb80fa362a1dccd6f0f6e225c1a4855b0e221ce21dbcffd21de1c8c34e8806832b06541db43b58322063c0114333847a08240d08ebe85cf18bc00690d88107020c0de89fc84f3020c19d8a51039a0ffc5274259823e48ea101c083040609b40e68761143908e63e6800d0c5d080e136875b143d02e652789e901722872100c5091e2101560378056808f011c1c34037876a0eea017c25f04f20222006c3b90bc2177431285ab001a00bc095400da066417411f83bb1dba0e24006816b02c100be2ee85e10516160c2ef92850bc60ee404886250b92086c1de8de51bc640d48118201006e08fc11c83c31d6240247fa80551f6205947bb802f0f8a219400f90372266132c037835f23d6496c7a982e722220c0c101842f0666125414c80c9a2ea03640a9402f9bc63794017915f1e32096402080cb0e664644064856321920fe45ab43bd847e17842ef83b9077a1c4482f43bd877217842ef86250e22074c76f83bd1fea05ac7e843c3a04640bc0068eb08403408c814823f04023ac21e0c54902c10efe1df90591d82089482643bf877e00341009070877f3b340f58ed887770eec82e43bd9dbe003484543bba0ea080476e43b9825617742ef92850bc2189414583b9076e04ac145825f032a293a1dcc7610c4a17742f0812b05160ede044827904d90ed61da81db041e3b1a1dad053049e3b4a1d9c1d5074644e484d43b187660ec4127824b1d690ece8118eb1051a40c21d8cead03aa40921d7cfcd049e3f021d6cee5041e41f21d5c6ab0055074e0e990771dbe080482f43a9a11e093c77543a784960a3476e43a587b62ada19fc33f20650e8e127823d20c90cfe75b824f204d0be602590ee83a7074c82a820f1d91074e127833e829707ec27d40a585f2052c0524115822a099c32681d285330a643a743a18232046c539439f95ba045c118cc5902322ada0b0d08920ea2a2c7e740cda35a033489640c78562058406340f980fa097c07c417f846201f40bf4183a062408c0fe9028829f15541c040e38abe138427484f30889037e2c2872d0abe06341f885450ea235cc26184370c161a8c37985850abe06ec22280df01c6053c0c1850b06ea45c4946800b087203120c1c50f0716060c03c84bf00ad0e3626191ea87031164965437987b20f5c36443718a1239320f0c10b1109067e0f09365033d05a6204811d02d217e21b4cecb03b63b5a1a3d06120f20804770433f9daa076c76f40618c020182047c1b7011d0cc67e686971fb10c9618f862f0396020475a43159dda424410790808627020477143118abe0bbc94683d122310c361238a790a4d0bfe0e184d885fb13d41fb42f78a120e4494142eb868a0b6e06c80f30cf61e4c28a853685af14241b842d5966e0a5614a82d5167207343ad8b3a85ab1d8459b42c586920d1c13340c787c2031a161c69d0a7508b6305822c8583247c86c42ad861a072c5d042a380fe09b214cc37922210a4e10681fd20bd0a3e0e5807f15f100361e0800c851b0f0c0064289877e003213cc44b0019098e281800c84bf115c006424f877a0032125c3bb001908f61e3800c846313c40064229876e0032112c3b50019084e1d9800c841f0ec4006420d875e0032104c3ad001908061d5800c83fb0ea400641eb874e00320edc3a5001907661e5800c83ab0f2400641cf878a00320e5c61f001901fe30d800c80bb0a8c02e405980b20e8a002c07f000906e6269873680573ff401540ad830a02b20d8c1cd027d06861dc800c81bb045c1a681430342145406e41a1863a084c17586fd0d2505be877813e80fb01f4006415d83a205720b4c46f0949005e0b4816f002d017602e8be282af167c0ab419b82ae0e82073c29301ce39c477b406180c24bba0b6c4df25a105a600b891902d205b473c413382660fbc00640bf870a055c24480be832b11240064187a0621a44821411382261294950416f82ce05bc0b58e7c82ab0c740e4414b880e1f6209dc5e722d104ae06180828223) (ReplayFast.packedGroup 6 0x402149c42d00f90a260de815e817302e4144833d01662b52144c0b9067a2f82127c365011710ec04542418856151211ec33704530d8c17141fb882e0e1a0eac2410d920c240fd41d383a6239c18a81d50452083476f41d59daa075483b422580ae016c89c822484630094388819a844b01e438d87110629083e112820f03aa385a112cd27041a346a054c0a91b4d00e60bc80390095076e0b28f8f051a3e0a01cc069241200e422940e581ca31fc0a18b3c83070f940ed81831f7505860b581611f9207547e2421d8a8614c4473894b22710826098934f22f9076e12581db1f910766123922e839f08c415f811b073d060e14983e480f301e40c1902903aa40aa0c1c229041e40c207ac3f904390286000850e80b30164693824b1a2d01660ea824f1c110006219843b012600040de80a100ae016407e854d02be0adc5a14059800202842198093076203d421d81bd02d6059c02c8e7f1db6349c245811d032903f614483af051a07547de40f58866024c00080a100ae246c21d8e0b076231543c180f5224e202c33b91eb0586036c0b5804c81eb052c3788402806f1c0476d402f8562382c5a191ac8037102c5724001890e125c2198093080e00dc03e80a1003600040e7804d0f9e215a00dcd251db6349c08e802e800310cc049803700fa125c0e780010c86112a000c433006e10ec0498497080e01f40de849901ea073c0c1825f00020ce407e801b05ca0b1c0e441cf832a060e3868ede81eb0dec123819505d9027e24384270a8a215c04f40a1886618ba01bc4330c5e139424b84990876115409f81bd006e0284219809301ea0a8c74840f5806e10cc04980f51a4a347448d820d1a3103d601b8407090e10cc04982a304da3b6c693832d082e0652050c1bf08aa0c2c0a2901f13da27c44eb89fd063e02062ad8100806f06f421d849708aa04fc24c81bf0866139404089d9141e27b42ad857d028a03d4501901f02be28148a486d90eaa1ef4508884b1016028401b8161841e08a47e64091883e0a6203cceb11d5e083475a4025804a060a02cc2ad028a0a3a012c02503b6092c8154037a3d618b2012d025041a408200ac66b079e3a0a000c015000200dc012913911ce01142254025812201641078225211210ec0008037002a200c7c88e29004a101c03c81651f9e112c93681bd048d02460008037002a016483a823d075a200c7c58171205901e6022926d11ce01e491840599dba01640008037002a3b4c10483ad1a560094048804511ce01e420392308123112c02cc1951db9005600080151da63b741068eea802b00540ea820f20fd0056847822920e900060018001074e0ea2001c607001900060128001002a000c226803385160fc4215840d09b6131c24640038002000c00ace431c1a178412d40038006000400a905d20ce0e8c7fa8fc302d60cfa00ac42b00060004012801500660dac89c908f047a0ecc20a84c68067009441483c9084e423c2a2823d090e426a00ad11b00060004218842f0122382c41483c9211e005411e909b092e2dbc8028f63214a40748538f9900b242fc01940918a5a000c000839b07d22a2c21d8b6f22723e640b28fd8800700047638eeb0bc2000c1bf8383084e001c86484410876106a001c5e11a560094225811d008a48dc243844c8003000c76380011dca073c76e4001812210ec265800102c2016c37d8ef282c302442608d2b004a0472048cd2b0c3200942478e0b1d5634ac012911b16de20a474f80151d02109c24b848708560e1477985451cea00cc21787c506363bc2001c1d50912020424983c11c16124488d8b6f1052109c24b84871f2205940ea81d90712009471490190122425c0b08385006618347ae87c5212a21940014491804a12421e0c1d503b20e24012843b09820f04714811c87832dbc1bf85ab0781124e0ea81d921111246714848f891a121c08e448d8896047402292370b5e16ac3ab84708913075482e43f987f208341258f8087f33e240ed8f8486d30da41fc8ed703aa41e21b4d08306d23bbc107909286d3420c131909f2126076c83591cd21561c448234347868e0da4127820f20ad120e23289c2877f1d845984137882604da1dbc60300190cce29f853d0912226a0cdc19b0666092c0ed9080866741541069068843b08747c74293841a3f02144ce8d1d12092c748419ba1220a4c83b406f80de066a10ecf8703fa3e0a045c441084e022a0d0c1a1076d084e1df8333077e084c76181db1d9d084e1df820f049e413a0f5cf15043a3c720d0c1a1039e084a0d0c1eb0412068482841eba0b607ac8394213876e084c144904c832310340c890d288d311a44ee447f8bca43da1dbc3b720b2413c1069062876f0edc83881fd210d0ede0ed824b20f504ae1db812a85170a2c0954201840204aa23ecbff0255023e047812a85af0b5c09542f785ee04aa17fc2ff025505a60b4812a86230c44095437186e204aa071c0e30255037e06f812a82af055c0954021804204aa23bd279025511d6941812a836306c409541b7836e04aa11ac235025511be8bb812a86d70dac095411d823a04aa177c2ef0255089e113812a85e70bcc09544698a6604aa21ac4350255119e347812a88bb17e40954459a23204aa141c28302550dbe1b7812a88af214c09544559ffa04aa229ce510255113e947812a889b)) (q (ReplayFast.packedGroup 6 0x4fc6768ba115c22cf4421857f05520434669814f17d9031e0de80c7021e210c1e2814915de2ebc67b82a9021a16a416c4149828a1d541aa8075175a2bb46d487bb0552145c3cd92cb05b1043e6708adb166e2e641aa8075028a0aa43dd8da917ce1e6c08740c7818e14a42be814503422bba063ca7b15f201cc1548345160900be01781cd224e04fc18f83170cda031c3b08a3b16f20aa41538bcb181206f40f78b1e818f449c336826d16ee0aa41538bc9180e06f40f78b1c80e72294102402f837a073418e80a905620c7c09f81bf083e1c7438887050e3601cc017826d16922be453d82a9021a156c58292cb016605243d883b9011220fc321840d07e2081420d842315b22cda017c71b0e0a1c4438e831f039a0c740548073037e1d8453e8afb13fa0aa4086802f160e059c0b58345016607e410c87b30d2e1f8c8544073839a04fc0df841f2222202c37381450afa01cc136876113d2283c0d08a570cee031a039c1cd027e15f40a281bf083e4444336802f00e6070c54681a106362e620e1c57d028a06fc20f91110cda202c37382a9021a0b1455e835103de1eec36e8da904ce1e6c4468be708be145c9c08739084e031c97280890c8648a2039cbad15da0aa4086822f17f100be40586e7005e07540f281c303b601cc8d041e58562241c22241db837e070c12391511c6e10cc05b41d5856207920e1c41f2222202c37191ad1fb614bc198402f85620034017825f01ea421c56c82c8815307243b08b17015228ba0d0c2cd040905be34e844681eb06f40d0850f00ae07640c1802502ce03d424d823082cb05940b74101811204040e4416f9e5a3cbc1258f2682cb3ccc0fe8f2882af115409f406180c247fa09ec5e70b7504a60358458824b1034035923c817f0494206821b017e09dc2f784af22a648f205fc3f308ba116405f840d043606f4035937d247a4a5c36441258436113405f812504ee0de405f844d04360494145827704fa0d3a092c21b0002486c1e88889069d04861ed83d108cd02fe10d80bf1ada0386215813c817f11641b6845c80f302dc21680788153317c0a281a7039201bc0f6842718da107c20d8433055a01fc12f807d1f9a076476d406f837e072409881cf0cd628bc0378d951b263e4c22886970d221a643ad80ed1f3a3e847cd8c6d023a19f409084390d46202a037c1c9039e2adc62c855500de06f458b80c906a21d6c0d58c6d18be449c405914b0cda1b446dd8c3e80df300c3ad90fb18d901ae0df81bd065206f40df806b00de02a4031857123261a040f540a980de10dc0358421037a06fc02b8603252a0aa414d81c2813f0f9c109406f80d610841f8840d037a06fc215845d083a004413a91a30ae2002c04f80a90bba096c1c2806f036d02a6206806b084211740df81bd08560fc420e801104ea15c48d1800b013e0ba490f9127026601bc29e83370e561cc497a84ab05c602a409484cd00b203f40ed83ec81531cac0de81bf061a04fc1f680a9017e368c6bc8699052102fe3958145078901be0ab838500de02fc22b84550aad027e14286070e56115405f813280d70fc40de81bf08560bbc152841d037a06fc17782a5232601b40358063086e038404f828b089a479c09283dd076d0496226828b081a10ac092880b0cee08b402680db02ca364c3868d86824b0114264919f024a22041b78201246d049629f844909c605bc19a82a922a600043c182dd03aa04943638e5e81c30a2c215853d066e1cb4398802905521a14181844d0c16180c8f3800109c61b240e383ee813f06fc177828b054a10ac08e809f01c21a9c8f1409f808a06fc0db809f0a1e130c91b880b233d038608e81bd037e0bbc15281d7081a0384100847083d706f4060915508720aec20440ed83d603b413c80c301120cb418a837b224e0ab433683e3043e032c1b280b3049a01ec19f810d045e06f41b5424d849a1a5c735421f865a03b40448315055a10b409f83e31016449c0f5827905520a948b2833f06fe06f42f1807b06d6087c0a280d90cea3fac736432d81da09e404481bd062a0dac89382ad065a0aa41529165067e17841bf83830d2e0d642be813f229610d41c89361011d0e0e0de836b01120c5420f841b065a0aa419f842703d61d8465c831f09fa40ea1bfc0890ec2306a196c089062a449c336837b04f20dfc1b2424d9dba399c059811483d703b433382a9079503b6044838305520cfc30e8383055209e419f807b011203b41968093062a449c93181bd06d607ac925806500d20cc40a2813f044310b404741eb84421a5c41c40ed83d609e41c182a9067e01ec1528089062a449c82592430bd2179c0768edb0266015c0ca8d6d06f103b6931809308ae253413c80c3017606f49be883905ca03b41268f4883d709e41c182a9067e01ec0448315224e030c1c4839b248617a413a8f131cd2498c0f5439b865a092479986971e7d0e2630e8088870709e41bd8089062a449c3368365037a0dac1bfc22f021a1a0c155422f81660d1416d81ef045e01f409f854704010dee13c80c301121d8456a436b877e02221b2c0890ec22f8219fc0890ec22e4a194c0cb054a463218dc4270002106a18ac75b0ec2333a13bc28b04ee0f6a163c451016a4e5c17d42ad85ce0edc3a642a38ec21d6c5364299874a1ac420040ab82fa0ca405541018ab2) (ReplayFast.packedGroup 6 0x103c20883670a42139408c84810d5600ac098877080270cf41fe80cb08a2193479a92fd000a01fc78e400b80a6002c1fe801308b60ce468c8d25009e1a5c04b401387e210ac21e8013006e42c40924013837e0fc4215843d00a602dc009845d0d0216dc02b840d037a075c238917d0a8a0fb419b8029045100de009803700a6017c02b8375012a11741f8842b087a06140b4868480bf015c1f8842b087a04941f8842b08ba19dc1ba8b97081a190c19c80ad1015014e0098037089a0f7409483da806f143c22640138016004c1b8803706723464321820d05160874692403786e2117408e83b7041d004e009844d000e130c2168467003e26248f483690df2074a00fc42d006e1172009c46b08da1174009842d003e00de02b860300c1007e236846b002610b420683f108ba10ac21e809b12da119c25281bd0fb5004e22e83f1085610f420680b7013e180c2f0809b0025002e005844c8027053485884288017347c68e811d001606e477083f1081a10ac26283331dbe004c7fa86fb1db5004e08583f10856062421e400b87e210ac005843d00d6014a005c01f00163b84226850f07ae00da005c44d1a3e347408e801f00be18448b881071cf6004c00580190d463a341f881e902421bcc37684771d8206c4071843908fe031476f81bb08f6051416a405fa2e21a8c1f8842b087a11742268f4521f6037c0eb401f9a3e347408e801f0986113200fcd1f1a3a0fc4206801f098e113200fc2831dc2347c68e811d08d610ac1f8840d10123a3405f8301087a3b3402f88230faa007c752806d0c1e018404d896d06450186006805680a7113468f8d1d023a0fc405f840d12da06dc25684c7098611ac1808ecd06463a940298060836f3a34226840d12da0fc42128d1f1a3a0474215850f07a20ddc21e8ecd02d206dc0de81d6836f34748b884711dc245642598156835711641f8840d08561f4c1ce807d04be02341c58d1d1a3e2d5c20d408d88a6116430683f1081a10a4212896d0c8616ec1288185067211ac04640e5835606dc0e1814301ca320a0e1c0e5168106de0d58147028a2c84072c75b01c906ae0af86f1000a3ee20d0d0370e0240c20cec94d01a105de1ec80928147080c0518255146a1b5c52c40a3814627aa0b8c42708ca088a0b3c42d26ad026e022809a82c3021c0428022803b15f40a284f5023215540d5832100e6321c37f801c829f10cc48e4149881a101410a4141800a3ac207ccd151a3a092c692405b892e016a079c433036e43f2031c04115ee031202ac06300a9030e0a08f4c80a73b8474682f11d490016029836f00a600148a5871d0e360c7c18b81cd018609ec0df880b0e5a1104079842d0996133c26182ad02c206f407c811d0d9e1ed469240f9832a089412c817681e7452c0de81b7089a03cc30a82f681e70ab40ca9086819b0ffc51d40c381861d845bb82a7180d030e0618b78818f2c7c3b08b1c81870a9c6044005800a030c063875504da0c7c18b831d16ee245464581c9037a210c1538b1d18f6301c2bf81190aaa09841c087bb02e22f22063c3171919030e002875b0ec202ce18f8317063a2dec6478a3d188206f422480c310860a9c5908643158231f460581190aaa02cc5e68d0b054231e2059c24501660672002c0cd0eb606f418f831d037e00141ef8afd14fe2c644ff84490552210c3218b09021a052414a4005837e03343ad831d063e014c0de800514220a8c4f58a310552112442182a7143e04340848a5106e2053a002c053019a1d6c0df831d063e1d840028ab915222bc415882a90826043413380d9048a19cc3c9820101f1001602980cd0eb60c7418f87610e3600146ee8c6d05520ac406382d8800b06f40df80f306e2097c03e844902ce00145b6850701263b6a0b3c27b01b2342c03e825f059e14544458bc31086053e17f82f281e706fc16b807d01e62e54154810d00ba0bac5f140f384be01f4224864307aa0b1c002811916da210c5ce40cd837a09b40df831f063a072406683c514f62be42248843055204343218b3702922c12066c31d03920ac402981bf04da0c7c0a7875506aa15fc0b38a8d15da0aa408684131086099c13080d9048a1efc3cc87ed0402469c143807d077607fc33681f701e6065406680a72559059e18e81c9056206fc136831f029e1d5438d8167175a141c39584491086190c5cc81190aaa06845af82a516b2147c0598207057a06743d6824321764604791816b1a490686136827b04c20aac3dd81719a161e6c17d808882cf014c0a7857f06aa0c740e482b104da0aa4086826101b21eec3cd816705b2104c421820117ce0eec0ff8197032a029c1ed416781660d140fc817105b5053e0de826d063e0c745a581bf175e072457782a905622fec063c10d048a02cc1a280d905b619cc0b887ad03f1014e017871d0e221c1418f831d037e031c0de87610eb6053c0298ab9152229fc5788843021a0bd456f40538eb6014c6ee8b6d15fa210c2be814503422e72029c75b0552014c1378bc31612210c2be814503422fa2029c75b068a01cc0b382a307be02cc2be8145021a014c0f74167821a070c4218a3102ce2c620e1ca59052a059e05981ef0afa0514029c0d90d22014a0a7c13f034631845d2801b0892210c154810d0c86335c5f881498aaa09140598268818f072413681bd018e))) (q (q (ReplayFast.packedGroup 6 0x1ac3da87db03ae112c733812f046a224c076411d87b604748f98454823b112c154822b050a117495c845282270b641a2812081630fec120401587ee1cac08e8113065e0e4c23880b103ad003e0078014805700ac00a41718bfa0052009c013002905b60d5801482d310ac0b84159885607ea087c10f002905262158190828710ac234413382fe0052095c2fd002904a612f801480fb01f400a4127867a0052092c42b038104860f98014823707bc00a4117859e0052073c0e70029044621588088217084400a41098856094a056c42b0159041e215841881ff355400a40fba7020052079c2fb002903c6130801481df23cc00a40e39a9a005206ec42b22b1036606c8014816b02d400a40cd88a2005205cc0fb002901ee03d8014816703bc00a408381e20052016c2a1002b0cec04183ff14da06f44ff81bf13d600540d1802d06de2962016c42b005a09e404181bf13d615640598a311e861ec441f8341063a0ffc53681bd13fe00540d184550d56104c239889502f60a0496a8139013210b409540b381060ffc53681bd13fe06fc4f58015034600b413c8559016609b44218a5909fa02e418f8a110552043408482028173115435d86ab08921cac05c813925621bac12e87230c76032c02e8d45230102e608c8c8702fa0c843d1939d0e0d02ce04183ff14da06f44ff84550d5600b413c826d147a02cc1a68143037e27ac2ac80dd1462210c52c84fd0232049c38340839016033437481a309ea06fc0e6826d01720aa41ff89e9141e18740718a57003a020a071c45700020ab40498312817306fc0e6826d0ec200b40658667071e02e40028f1e819b06fc0e6802d04f209b4066820321f60ffc4f481091449033606680df8552035e215831a819b43ec0e681bf019a202c36881bd07fe0c5c4f48a57144a27f427e834b01bd028e21c83750515012e3ed839523260482017c42d02b20e62016c04b04da028c0e680bf005a1d84507402d8856028c8a581bf2222202c0e6872d0552113406b8433005e0ac415381e70bae00b48be80630885035e215826d034613d40de880b0da20734396840d00fe08e43b08005021a27f46f683f106a205142928544805f00bc1ad40a384da1d6c0518371081a06fc4f583ff14da342c22a82030d560d141b78a59040e1ec441f817b06ce035c160800d0c1244b496a40d794b206fc4f58263000a17c403b83b0814709b40d181bd037e27fc4f582a3002b007452c845510861aac51881170029012e19d81bd01c628f418b80d713fe0d340a1837104c606fc4f5836f14b2321c02583490146342c53640e3885609b40e681bd01c60dc4227843303461d844fe8a3b0f72295a071c42b04da06f440591110c16103403f82ad07e2113433b80e3034647ac0af830b1b4a02b2071c4e504da06f440586d1037e073421d8761000a27f451d8a5713d20d3406fc1430095007e21581bf07e21034404840900220474263846b08ba12944b6837d0182035400f40d781ae0392069c0570266034c7128e23098d034e06984c71a3a0a3470040d39a3e0a3470140c988260be205bc21b064902c60b484588157063c0a4409f86e603ca04dc42d02d9025e2168110812b10cc12b4073881a0852036c42d0e25018620985b080bf10b48d5405388162b82027c43b08f9012e08c8232802b0c7416984f5028a0c84055400f857e04c4335800f039e005456a829900962bb200ac015057e003c0e7866b02621ad40cc87b1107e0d04039813f009e014c044404f81da012e2288f92802b0afc00781cf0cd604c466f831d1efe0afc0e78cb915ba00545cd80d3021a06f4064401580f60b1a007c2bf0cd604c40078015022e012c07b86b101da02d43248f0705522e64124881480970d0c3588660802b003c3b08ada801f003c35b811b057e19ac09880151f3a02c4333889105521e941e984fd0909005607686b702360afc3358131001e045432482a907a613f403d819f1f2e005409f842d0125003e02586b702360d0c15f866b02620fd403980ed027e02d4327914b1e0e0b64154824906a601f4216800e80971adc08d8343057e19ac09881bd009e012c6e980730f6203b409f883f00a713f41358f97085a0262027c5530d6e046c1a180ff061e0abc07685a305a219243fc8a7b0f52050c27e81f480971d8448a4037a37a03d2015caef07862aaa009c667006e1d6c009802b039a032c02e8cbb086601f4025402b802600dc3ad80050cce13940e681bd17c62b5c5998345003a17c41498cc2802700dc3ad80050cce190c065833d08a2004c23985510056013c216833d09ca07340de801b14fe12dc0a28aab0da60a9c5484013806e1d6c33380130866014c03d81cd15be2fa45ce8109054e3092029c1cd15be0ef45f44013867a00dc3ad8667019601f4009804b039a2fa201bc0cb01120cf401b819500fa013c0258be715b64e5c72b404ba5fa0654025843b1cce20440bc80f4809f11cc04c878b1e5100de04486670c86032c2168433006e2b6c570804f039a2bba027c529037a29ea01bc433085a0cf4002803719a62f9c1a28e570f5a1ecc85d87e32152308487d8ce100ea06f459b40378ab210cc21684e50232065c3d687b121761e9441f8181005603bc01b8461036233b40de931f167900de39a848107560722015c1970f6220fc3d988330ab2) (ReplayFast.packedGroup 6 0xc600581bd01160b540df80930552035415387b5047e098c0e6800f00fe05b433381d1004e3cfa015c01d101647ac012c037237a11643f5401d81ca002c0188356801f002c0de807714f62d241a4800e803704a476d401581663dda004c00913860522009c535032d003e00285f0801b13d408c83c70409002e00581bf00ba004c006813f001e115c00a80bf00aa069c154810d054e099c08d866d08ba012c2294015802606fc005800501da006c02a801500d60aa43338115024e3c7a00dc1bf0016004c02e800d01da04fc0a284e5000a01ec09580c30f421e8c06c90bb0fbe35ec195832100360a9455387611551006e1338115024e099200ac1bf000a005403b80e70552032a00ac01300ba003409f84e5000a030c06c810c801f004c02e800d027e05140df800b09ca0014050807d0266030c3d087a3019e036485d87df1af60cac15482a704ce001c55180ef1551003602e842d087600342068057003648f4145806b11861164022831904a2132c051400d80ba10ec21681bf0026003c01c800d085a065421d80050ede06842658024801b01f40ca862f001a05e415388490241004e00e875b082601740df800b039a112422a8015040210ec0948adf0036004c02d8ad700ea00ca00dc43b00b1005600e875b00ba073422484e5037e0014005801b0afa005403e81290186045c0678aab054a001c00940158afa00743ad805d039a11240df800b034e00540098ad7054a00ac03d82a915210076209805d09ca06fc002800b039a1124577801d00a6051429481ad15b6115c03e401d837e002c02e820100fa00741548003002501760df800b0086115c1f4841300ba13f456d876115b901760df804308ae0fa4209844d001e00e4002800b00ba3acc22683e9082603b42988457000a40bc066816315da40f43aa89dd10a22bbc09a80210122027414e405d800a40bc05980831eaa01ac78d405587a62a3a021c263089a0654002902e807301bc3b081c88067026403e8ec0805b012421a4015839a02fc00a8a90804343ec047401d951a024c31780bf0396065476d400b805a00740054007881a008422c84532412001c53c806907b6119c07181090279002e02e8193034e002c396880b089a00cc03384cb08b100ce1569127039a10340d381b1004201840a28f3d030600e407e400b80ba10340c9844d0006008428780a101a601ac0214003889a0dbc03e80890016000c1ce84cb00aa112c914828b0066230c051cda1042d022620680d5247a04ec1ed40678876007c17f4061889a143c18680d280bb018403e8263032a064c02e808901e2019c22484551086004c0a14067816a01f416c8e570f661e6405c405d80fa064c03f875b0ec2017403384490226333a033c26301964bf40098f3880c306540c980cb039a03b405a80051e3100760c9802d003a0184209844900260fa2008c01100cd01860d3801d039a02fc224845505ae005403080a3065e0e4c1f982aa81471a7415580e10d6501860a580e4802b112416b81cd002a010e15382f2802b115c2268455089201ac1ed837707ba0f4422e8061002a0cd414f830501ca00143808dec802b0fc420980dd002900760518043017e113422b837109ca04fc00e80db19c21d8467140a3808610340c981a721f6202c893808f089a115c3688677027e0c4433192f50afa05144b691eb038a018c80f80a88087064c33380cb01da02d402190fb1016023c22b86d1027e02f407d80f707723c7a021c0ed016a064c065866705b2115c72b87ad0f6e42ec44b80a300861d5471986af19c1010e67b80f90085028e0668462805b028c01680c101da00b40c981a7016a03cc15280fb027e10b41c8808f01f211d4066875b231a3cc427e845719c503ee2be801d08ae337c0858c2281f333dc0d787ad02e2115c66f40f3805a03ec3b087ad054a42ec079813f003a077c22b8c2081e742ec21681af072211d4067808f186e0d440d481390441023e216839108ea452c43e808e8183028c06040f182aa0402016c02d018301d403e8195028101d61548092805b104c0e683e909ca10cc2168449054a190c03a80c101e230b4661802d19d903c608c875b011230a4079920701e1030666b875b19a501d600e814500ea1efc3de87990f4a04ac06080d901b632ec67080b501fd036e00e8193034e1d6c36a810e818330943ad8c2080eb01d40ef8c24815b03041bb83da814703e4226880b224e182c15480d7015a452c37184450146143a056c6771016182c05f872d015a04748b280da823b10348f5896d0cba01ac02240db8cee202c13f82c305120b2c06d40ad87e21034039838d015903e607c80bf1a160aa46ee8bae8223078c16e40f98eaa1d6c68580bf05522eb2069c0d3089a0dbc08e80d681a710cc22640bd828a15f40da86dc80b3015402bc003076e117202ac3f1081a10b402b83db00b209d402a405980d611bc1b0805901a5015e216813b200e10840248009000e03e402b80bc81f3222411e807d07d902f609d83f1081a10b405e40e987e21034216872b0cbe015409d9007084200240038057017b131c03e800a80af10b40c680e3003e03a202ac3f1081a10b41ed805501aa015c263807d01f101561ed83f1081a04440c580bd00aa2d5a0bcc003076e10fa022c3f1051648f422c8b57008a0c641da4121837a)) (q (ReplayFast.packedGroup 6 0x34004828906de0b5400284fd1d6640bc0418f1a8013000c00680168003002c0de801105aa109c1f4800b037a004416a81bf0012032c15480008023002c0de8003037e002403580cb000e16640068275002a0bb40b981190d2e29ea004c0110012103405383e9003210b40058007037a0074405816f036207340af82d5037e031c0a3801b1fb63f44009869914f5006e0058007037a007440584470d4a05bc0e6800305c2054a00cc00b081a0fa40de80110012143c0028019078a03a42244019881a0fa4006880b099601e2008c009037a001c001800d029e01f41b7801d0e5a202c0b78447009a1a8c08340098012000c04f80568013002c0de82d500d6001c00181bf001a314400a801102320b74172937914ea0ad436380bf039a1124329832f14de29fc210869b0c46181c36b8346800f001c06f8008800f002421381bf037a0fa41b784330032034c03580068033002c03e81bf001a032c0ca80271ccd00260de8003037e0034004801924ae144400d800501cd006e1388a78802b000c0068015000a39e200ac003000a00547a3401980160b54001800d000a004400c4009800a002400582d50022000c00680199cf23ddc04180b31df201ac7a34011801606fc1d040098016001400182b10012079c01040098006407c92b85ed038e0ac40df800d08921aec13980090022460407383eb013a0312008c00d08f2039a004d1f900221e42001c1bd000606fc09884570011003e00581b1167a1d6c5a040098016000c0df8131084e003403e800507d2126c22a8ebb078a1c341568eb4800706fc001800f037a006422b811f2342006c004806300820a944e192f1036601cc00e40098006003c00d81bd0032115c08f91a1001a002401191ad00e206cc42c8051052e038a011c01d1016111c8f5816f0d4a4afa004c11f23420a9411381b3003a1cb48938009015602b4011401b837a000c007801908ae047c8d0867100360a940d9801d039a202c893844723d605bc92186a5000a03b402380a48037000c00784570ce206f408f91a10036073401484548033000c0078457003206f4001811f23420aa4031802500360734014c0c9003a206c03840258032047c1548063037a000c8d082a7089a00940e684490d760cbc00e820b235900961ed863522fa0d8c2de8104803306f4001800f08aa0aa422b811f00c6468400c801b081a48f403183db009208243c38375138600a40ac401b80160034013815d0cce3c34735816b1e3d0066005800d089a009c00283cc801f010c2878499037a006417382ad00e20072001c00b001a003c03e80b7037a000c3178af9051e006a001c00b037a003c021843b00fa00341548063000a399400180268033003400283b0801f115c006800f020610d2007c00d005a120c036400d837e003c0158025001a10b4017800f010a006401885c505c9003600581bd005e0b54012800f010a021c1da801908aa055c0df8033001a407c1938091003900ce00781bf005700bc0128085003204c405d82b30b8a0b7a007c0d70016006422a81bd001e008640583c4801f002c0de82d5003211540df802102ae00ac006c153001613f400c8455001e06f403b80050ec2003453e402b805600840de819d006605dc00c901f088e47ac352803d05c625040f8929f034900ce005801902ae06f416a84550062407c22391eb0d4a113401e8387018e051c1f04031801606fc0de82d509fa006422a80308043002c01581bf037a0b5427e801908aa009421680210063054c1d08f9680430094010894d037a00ac00c901f110a0094018803f007a0ad404d86ee806306f44a68885004a25040b3402b929a00ec0df812e803300cc012842d003205a401592910d3a00dc01c4019801600c40128033085a00ac34e81bd006e011436281bf0096006409182b3012a0a7408886670069012e2328427010a021c1da8161009605340c280b080970e5c375815b009d01160158037004a00cc3a0869d007318d404b4037804a0b5c0194031806600ac018842704020092019c02508ae00ca01ac02702ba05d2019c02b02de1a740188033235a20849319126806700ac018816f037a019471b85c524ad00c696a8032805706f4405802b003a00c40688247056e48fc1824031805e06f4405802b003a4ac40ee866b25aa11242f2814d05720c1a017c457004900ae01280eb0056009414181bd004a078402f402b804a00bc015866b256205440df85c50176495a015c2d7004b06f404982a9046e08fc0158025225a0c2435981d9011600dc018866b25aa112419782808063002c22a803502a613340cd4025801600c40158093047606fc0de802501161bac12c9257006611541e240338cd6077409b4025806206f404982a70f6a08fc1af80248063002c0158093047e08dc11d82a9054e06fc13181bd00ee1cb40e6880b224e452c37391bd03b203d48d68c55007e04942eb80a9025a00140188a7b01022d22018c129184d00ae0de8093054e1ed411f802b006200cc00581bd078900ce0058093037a0a9c3da823f0056022c01982d5089202bc002803900fe061a01cc00b01260aa40df8263037a01dc53d835d160900ce0df81bd01260a9c11f87b500560aa406a8077006e02340194037837e06f404982a901aa0a9c3da8077011a093a019c00b055206fc0ca802702c9) (q (ReplayFast.packedGroup 2 0x1f400881951a26007c3ed4007801600540018013000a06f4003801d001e073440580c702de111c0a38fb70d4a079c0a94015801a000c00982ed000200240de800706de035c219801d055206540e6822b224d004e0048001037a001c0068289236210ec216807d0282004623381948013002c00081bd000e) (ReplayFast.packedGroup 0 0x6f4001800d0002002400982ed000a039c00a8007085a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31794 : (runProg 6 (evenMask 217) (s31794,get4 s31794 0) p31794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h96 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u92 := (R u96 (R u88 (R u80 Z1649 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R Z7544 u104 104),(R u1 Z3 1)⟩,⟨Z954,(R Z4784 u72 72),Z954,Z954⟩,⟨Z1931,(R Z5517 u120 120),Z1931,Z1931⟩,⟨(R u49 Z2591 49),(R Z6538 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3854,Z7784,(R u12 Z161 12)⟩,⟨Z1165,Z5075,Z1165,Z1165⟩,⟨Z2159,Z5696,Z2159,Z2159⟩,⟨(R u103 Z2832 103),Z6759,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z429,Z4227,Z429,Z429⟩,⟨Z1406,Z5213,Z1406,Z1406⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5960,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6910,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4587,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1760,Z5376,Z1760,Z1760⟩,⟨(R u109 Z2409 109),(R Z6192 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z7248,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R Z7688 u92 92),(R u65 Z32 65)⟩,⟨Z993,(R Z4821 u72 72),Z993,Z993⟩,⟨Z1969,(R Z5568 u120 120),Z1969,Z1969⟩,⟨Z2651,(R Z6604 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),(R Z3979 u72 72),Z7825,(R u65 Z232 65)⟩,⟨(R Z1200 u95 95),Z5101,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2181,Z5774,Z2181,Z2181⟩,⟨(R u113 Z2928 113),(R Z6807 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z492,Z4280,Z492,Z492⟩,⟨(R u29 Z1468 29),Z5257,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6002,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3076 60),(R Z6988 u92 92),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u80 Z710 80),Z4667,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1815,(R Z5404 u120 120),Z1815,Z1815⟩,⟨(R (R Z2482 u104 104) u128 128),Z6260,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3432,Z7287,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R Z7718 u92 92),(R u65 Z66 65)⟩,⟨(R Z1039 u92 92),(R Z4861 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5597,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2731,Z6654,Z2731,Z2731⟩⟩,⟨⟨Z292,(R (R Z4035 u72 72) u120 120),Z292,Z292⟩,⟨Z1309,Z5137,Z1309,Z1309⟩,⟨Z2217,Z5805,Z2217,Z2217⟩,⟨Z2990,(R Z6840 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z517 12),Z4352,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1506 29),Z5302,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6038,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7024,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4707,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1833,(R Z5439 u120 120),Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z6392,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,Z7356,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7746 u104 104),(R u1 Z104 1)⟩,⟨(R Z1117 u24 24),(R Z4893 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2084 45),Z5642,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2781 u120 120),Z6704,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4163,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5179 u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2240,(R Z5849 u120 120),Z2240,Z2240⟩,⟨Z3037,(R Z6861 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z562 u76 76),(R Z4455 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5342,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2358 109),Z6096,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7155,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z907,(R Z4758 u72 72),Z907,Z907⟩,⟨Z1860,Z5479,Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z6500 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3530,(R Z7493 u104 104),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R (R Z7580 u92 92) u104 104),(R u65 Z20 65)⟩,⟨Z962,(R Z4790 u72 72),Z962,Z962⟩,⟨Z1943,Z5530,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6548,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3866,(R Z7798 u104 104),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1170 u24 24),Z5082,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2165,Z5701,Z2165,Z2165⟩,⟨(R u64 Z2842 64),Z6769,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4238 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1411 u92 92) u95 95),Z5221,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨Z2273,Z5968,Z2273,Z2273⟩,⟨(R u60 Z3061 60),(R Z6921 u92 92),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4604,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1765,Z5381,Z1765,Z1765⟩,⟨(R u109 Z2420 109),Z6212,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3373,Z7259,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R (R Z7697 u92 92) u104 104),(R u1 Z37 1)⟩,⟨Z1003,(R Z4831 u72 72),Z1003,Z1003⟩,⟨(R Z1974 u104 104),(R Z5573 u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6612 u104 104),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z249,(R Z3994 u72 72),Z7835,Z249⟩,⟨(R u96 (R u88 Z1238 88) 96),Z5113,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨Z2185,(R Z5779 u120 120),Z2185,Z2185⟩,⟨Z2942,Z6812,Z2942,Z2942⟩⟩,⟨⟨Z504,Z4295,Z504,Z504⟩,⟨(R u29 Z1473 29),(R Z5273 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6010,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6993 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4679 u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1821,Z5410,Z1821,Z1821⟩,⟨(R u49 Z2505 49),Z6274,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3437,(R Z7321 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z7725 u92 92),(R u65 Z70 65)⟩,⟨(R u29 Z1056 29),(R Z4867 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2042,(R Z5613 u120 120),Z2042,Z2042⟩,⟨Z2748,Z6666,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u72 72),(R Z4046 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1323,(R Z5153 u120 120),Z1323,Z1323⟩,⟨Z2222,Z5810,Z2222,Z2222⟩,⟨(R Z2994 u124 124),Z6845,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z524,Z4399,Z524,Z524⟩,⟨(R u29 Z1510 29),(R Z5308 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z6062,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z7047,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4716 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z5450 u120 120),Z1837,Z1837⟩,⟨Z2522,(R Z6408 u92 92),Z2522,Z2522⟩,⟨Z3495,Z7364,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,Z7756,(R u65 Z118 65)⟩,⟨(R u88 Z1122 88),(R (R Z4899 u72 72) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2116 109),(R Z5648 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,Z6725,Z2785,Z2785⟩⟩,⟨⟨(R Z347 u72 72),(R Z4174 u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1362,Z5185,Z1362,Z1362⟩,⟨(R u60 Z2245 60),Z5856,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3044,Z6867,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z569 12),Z4496,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1723,(R Z5348 u120 120),Z1723,Z1723⟩,⟨(R u109 Z2362 109),(R Z6128 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3317,(R Z7177 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z926,(R Z4766 u72 72),Z926,Z926⟩,⟨(R Z1867 u104 104),Z5493,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2555 113),(R Z6507 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3538,(R Z7513 u92 92),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7584 u92 92),(R u65 Z24 65)⟩,⟨Z983,(R Z4798 u72 72),Z983,Z983⟩,⟨Z1948,(R Z5547 u120 120),Z1948,Z1948⟩,⟨(R u113 Z2615 113),Z6560,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3876,(R Z7805 u104 104),(R (R Z192 u72 72) u76 76)⟩,⟨(R u88 Z1175 88),Z5087,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2172,Z5754,Z2172,Z2172⟩,⟨(R u64 Z2848 64),Z6773,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z462 12),Z4247,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u60 Z1417 60),Z5237,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5986 u92 92),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6951 u104 104),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 Z1796 103),(R Z5386 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2424 109),Z6220,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3385,(R Z7267 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,(R (R Z7706 u92 92) u104 104),(R u1 Z42 1)⟩,⟨(R Z1014 u24 24),(R Z4837 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z2016 103),Z5579,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6624 u104 104),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z259,(R Z4015 u72 72),Z259,Z259⟩,⟨(R u93 Z1281 93),Z5120,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R Z5785 u120 120),Z2198,Z2198⟩,⟨(R u60 Z2959 60),(R (R Z6831 u92 92) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z508 u76 76),Z4310,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1483 29),Z5283,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6018,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7009 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z750,(R Z4694 u120 120),Z750,Z750⟩,⟨Z1825,Z5417,Z1825,Z1825⟩,⟨(R u113 Z2509 113),Z6286,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,(R (R Z7345 u92 92) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7735,(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R Z4875 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2046,Z5620,Z2046,Z2046⟩,⟨Z2757,Z6678,Z2757,Z2757⟩⟩,⟨⟨Z302,Z4123,Z302,Z302⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨Z2230,Z5838,Z2230,Z2230⟩,⟨Z2999,Z6850,Z2999,Z2999⟩⟩,⟨⟨Z554,Z4404,Z554,Z554⟩,⟨(R u29 Z1567 29),Z5317,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z6075,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7096 u92 92),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4730,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1846,Z5466,Z1846,Z1846⟩,⟨(R u49 Z2526 49),Z6422,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,(R Z7374 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R Z7769 u104 104),(R u65 Z128 65)⟩,⟨(R u88 Z1133 88),Z5058,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2133,(R Z5668 u120 120),Z2133,Z2133⟩,⟨Z2796,(R Z6737 u92 92),Z2796,Z2796⟩⟩,⟨⟨Z366,Z4183,Z366,Z366⟩,⟨Z1380,Z5192,Z1380,Z1380⟩,⟨(R u60 Z2250 60),(R Z5864 u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3048 u124 124),Z6874,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4556,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1736,Z5354,Z1736,Z1736⟩,⟨Z2381,Z6148,Z2381,Z2381⟩,⟨Z3325,(R Z7204 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z932,(R Z4771 u72 72),Z932,Z932⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5498,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2575,(R Z6514 u92 92),Z2575,Z2575⟩,⟨Z3563,(R Z7517 u92 92),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7607 u104 104),(R u65 Z28 65)⟩,⟨Z988,(R Z4808 u72 72),Z988,Z988⟩,⟨Z1957,(R Z5555 u120 120),Z1957,Z1957⟩,⟨Z2628,Z6582,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z207 1),Z3880,(R Z7810 u104 104),(R u1 Z207 1)⟩,⟨(R u88 Z1181 88),Z5093,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2177,Z5760,Z2177,Z2177⟩,⟨(R u64 Z2857 64),(R Z6798 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z472 12),Z4266,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1427 12),Z5246,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2299 45),Z5994,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z6984 u92 92) u104 104),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4655,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1800,(R Z5399 u120 120),Z1800,Z1800⟩,⟨(R u64 Z2452 64),Z6244,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3395,Z7278,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R Z7712 u92 92),(R u65 Z62 65)⟩,⟨(R u88 Z1022 88),(R (R Z4845 u72 72) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z2023 103),Z5586,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2713 113),Z6636,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,(R Z4030 u72 72),Z267,Z267⟩,⟨(R u93 Z1293 93),Z5126,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨Z2978,(R Z6835 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z512,Z4331,Z512,Z512⟩,⟨(R u93 Z1496 93),Z5296,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6030,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,Z7016,Z3183,Z3183⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4702,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1829,Z5429,Z1829,Z1829⟩,⟨(R u113 Z2513 113),(R Z6360 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7351 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R Z7741 u104 104),(R u1 Z100 1)⟩,⟨Z1095,(R Z4888 u72 72),Z1095,Z1095⟩,⟨Z2050,Z5636,Z2050,Z2050⟩,⟨Z2777,Z6683,Z2777,Z2777⟩⟩,⟨⟨Z308,Z4142,Z308,Z308⟩,⟨Z1343,Z5173,Z1343,Z1343⟩,⟨Z2236,(R Z5843 u120 120),Z2236,Z2236⟩,⟨(R u60 Z3009 60),(R Z6856 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z558,Z4418,Z558,Z558⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5323 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2338 45),Z6086,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3267 64),(R Z7123 u92 92),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z900,(R Z4752 u72 72),Z900,Z900⟩,⟨Z1853,Z5472,Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6432,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3510,Z7383,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3824,(R Z7774 u104 104),(R u12 Z152 12)⟩,⟨(R Z1146 u94 94),Z5068,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2152,Z5679,Z2152,Z2152⟩,⟨Z2828,(R Z6753 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4202,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1384,(R Z5204 u120 120),Z1384,Z1384⟩,⟨(R u12 Z2255 12),Z5935,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6906 u92 92),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4571,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1755,Z5361,Z1755,Z1755⟩,⟨(R u45 Z2386 45),Z6172,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,(R Z7241 u92 92),Z3335,Z3335⟩⟩,⟨⟨Z941,(R Z4779 u72 72),Z941,Z941⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5504 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2587 49),(R Z6523 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3569,(R Z7540 u104 104),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7546,(R u1 Z4 1)⟩,⟨Z957,(R Z4786 u72 72),Z957,Z957⟩,⟨Z1936,Z5519,Z1936,Z1936⟩,⟨(R u113 Z2602 113),(R Z6540 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z164,Z3860,Z7785,Z164⟩,⟨Z1166,Z5076,Z1166,Z1166⟩,⟨Z2160,Z5697,Z2160,Z2160⟩,⟨(R u103 Z2833 103),Z6761,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4231,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1407 u92 92) u95 95),Z5217,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5962,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6911,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z618,Z4595,Z618,Z618⟩,⟨Z1761,Z5377,Z1761,Z1761⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6196,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3353,(R Z7249 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R (R Z7689 u92 92) u104 104),(R u65 Z34 65)⟩,⟨Z997,(R (R Z4822 u72 72) u120 120),Z997,Z997⟩,⟨(R Z1971 u104 104),Z5570,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2664,(R Z6606 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),(R Z3983 u72 72),Z7830,(R u65 Z233 65)⟩,⟨(R u88 Z1228 88),Z5106,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2182,(R Z5775 u120 120),Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z6809,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4292,Z495,Z495⟩,⟨(R u29 Z1469 29),Z5268,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2307 45),Z6004,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6989 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z712 80),Z4671,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1818,Z5406,Z1818,Z1818⟩,⟨(R u49 Z2490 49),(R Z6264 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R Z7309 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R Z7719 u92 92),(R u65 Z67 65)⟩,⟨Z1042,(R Z4863 u72 72),Z1042,Z1042⟩,⟨(R (R u103 Z2028 103) u104 104),Z5608,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2734,Z6656,Z2734,Z2734⟩⟩,⟨⟨Z293,(R (R Z4036 u72 72) u120 120),Z293,Z293⟩,⟨Z1315,Z5148,Z1315,Z1315⟩,⟨Z2218,Z5806,Z2218,Z2218⟩,⟨Z2991,Z6841,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z518 12),(R Z4354 u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1507 29),(R Z5303 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6052,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3209 u94 94),Z7028,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1834,Z5442,Z1834,Z1834⟩,⟨(R u113 Z2518 113),Z6394,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3467,Z7357,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,Z7748,(R u65 Z115 65)⟩,⟨(R Z1118 u24 24),(R (R Z4894 u72 72) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2090 45),(R Z5643 u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2782 u120 120),Z6714,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4167,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1358 u94 94),Z5181,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2241,Z5852,Z2241,Z2241⟩,⟨Z3038,Z6863,Z3038,Z3038⟩⟩,⟨⟨(R Z563 u76 76),Z4479,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5343,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2359 109),Z6114,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7158,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z920,(R Z4761 u72 72),Z920,Z920⟩,⟨Z1864,Z5480,Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R (R Z6502 u92 92) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,Z7494,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7581 u92 92),(R u65 Z21 65)⟩,⟨Z971,(R Z4794 u72 72),Z971,Z971⟩,⟨Z1945,Z5531,Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3868,(R Z7800 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1171 u24 24),Z5083,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2166,(R Z5703 u120 120),Z2166,Z2166⟩,⟨Z2843,Z6770,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),(R Z4239 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1412 u95 95),(R Z5231 u120 120),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2279,Z5974,Z2279,Z2279⟩,⟨(R u60 Z3062 60),Z6925,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4607 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1788 u39 39),Z5383,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 Z2421 109),Z6214,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,Z7260,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R Z7699 u92 92),(R u1 Z38 1)⟩,⟨Z1004,(R Z4833 u72 72),Z1004,Z1004⟩,⟨Z1975,Z5575,Z1975,Z1975⟩,⟨(R Z2677 u120 120),(R Z6616 u104 104),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z250,(R Z3998 u72 72),Z7840,Z250⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5114,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,⟨Z2946,Z6813,Z2946,Z2946⟩⟩,⟨⟨Z505,Z4296,Z505,Z505⟩,⟨(R u29 Z1474 29),Z5275,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z6012,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6994,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4687,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1822,Z5411,Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z6278,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,Z7323,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R Z7730 u92 92),(R u65 Z71 65)⟩,⟨(R u29 Z1057 29),(R Z4871 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2043,Z5615,Z2043,Z2043⟩,⟨Z2749,Z6668,Z2749,Z2749⟩⟩,⟨⟨(R Z297 u72 72),(R Z4047 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1327,Z5155,Z1327,Z1327⟩,⟨Z2223,(R Z5812 u120 120),Z2223,Z2223⟩,⟨(R Z2995 u124 124),Z6846,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z531,Z4401,Z531,Z531⟩,⟨(R u29 Z1564 29),(R Z5309 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6064,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3254,Z7061,Z3254,Z3254⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4718 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,Z5452,Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z6412,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3496,(R Z7370 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,Z7757,(R u65 Z125 65)⟩,⟨(R u88 Z1124 88),(R (R Z4900 u72 72) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z2121 109),(R Z5649 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2786 u120 120),Z6726,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z354,(R Z4175 u120 120),Z354,Z354⟩,⟨Z1368,Z5186,Z1368,Z1368⟩,⟨(R u12 Z2246 12),(R Z5858 u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3045,Z6869,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z573 12),(R Z4498 u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1729,Z5350,Z1729,Z1729⟩,⟨(R u109 Z2363 109),Z6132,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R Z7180 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z927,(R Z4767 u72 72),Z927,Z927⟩,⟨Z1868,Z5494,Z1868,Z1868⟩,⟨(R u113 Z2556 113),(R Z6508 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3539,(R (R Z7514 u92 92) u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7585 u92 92),(R u65 Z25 65)⟩,⟨Z984,(R Z4799 u72 72),Z984,Z984⟩,⟨Z1949,Z5549,Z1949,Z1949⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3877,(R Z7806 u104 104),(R (R Z193 u72 72) u76 76)⟩,⟨(R u88 Z1177 88),Z5088,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2174,Z5755,Z2174,Z2174⟩,⟨(R u64 Z2851 64),Z6774,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z465,Z4251,Z465,Z465⟩,⟨(R u12 Z1421 12),Z5240,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5988 u92 92),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3066 60),Z6953,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z671,Z4619,Z671,Z671⟩,⟨(R u103 Z1797 103),Z5388,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2435,Z6222,Z2435,Z2435⟩,⟨Z3392,(R Z7269 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R (R Z7707 u92 92) u104 104),(R u1 Z43 1)⟩,⟨(R Z1015 u24 24),(R Z4840 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z2019 103),Z5580,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2682 49),Z6630,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z261,(R Z4016 u72 72),Z261,Z261⟩,⟨(R u93 Z1286 93),Z5122,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z5788,Z2209,Z2209⟩,⟨(R u60 Z2961 60),(R Z6832 u92 92),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4312,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1493 93),Z5284,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6020,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,(R Z7010 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z755 80),(R Z4695 u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1826,Z5422,Z1826,Z1826⟩,⟨(R u113 Z2510 113),Z6288,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,(R Z7346 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7736,(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R Z4884 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2047,(R Z5621 u120 120),Z2047,Z2047⟩,⟨Z2768,Z6680,Z2768,Z2768⟩⟩,⟨⟨Z303,Z4126,Z303,Z303⟩,⟨Z1333,(R Z5161 u120 120),Z1333,Z1333⟩,⟨Z2231,(R Z5839 u120 120),Z2231,Z2231⟩,⟨(R u60 Z3000 60),Z6851,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z555,(R Z4406 u120 120),Z555,Z555⟩,⟨(R u29 Z1568 29),Z5318,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2335 45),Z6080,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3263 u95 95),(R (R Z7120 u92 92) u104 104),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z883,Z4731,Z883,Z883⟩,⟨Z1847,Z5467,Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z6426,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3809,(R Z7770 u104 104),(R u65 Z129 65)⟩,⟨(R u88 Z1134 88),Z5060,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2136,Z5670,Z2136,Z2136⟩,⟨(R Z2810 u39 39),Z6742,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4186,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1381,Z5193,Z1381,Z1381⟩,⟨(R u12 Z2251 12),(R Z5865 u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3049 u124 124),Z6875,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4563,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1749,Z5357,Z1749,Z1749⟩,⟨Z2382,Z6150,Z2382,Z2382⟩,⟨Z3327,(R Z7207 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z933,(R Z4772 u72 72),Z933,Z933⟩,⟨(R u109 Z1905 109),(R Z5499 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R Z6516 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3564,(R Z7523 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,Z7612,(R u65 Z29 65)⟩,⟨Z989,(R (R Z4809 u72 72) u120 120),Z989,Z989⟩,⟨Z1960,Z5557,Z1960,Z1960⟩,⟨(R u60 Z2645 60),Z6584,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,Z7818,(R u65 Z221 65)⟩,⟨(R u88 Z1184 88),Z5097,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2178,(R Z5770 u120 120),Z2178,Z2178⟩,⟨(R Z2863 u24 24),Z6799,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u12 Z475 12),Z4274,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u60 Z1428 60),Z5252,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2302 45),Z5996,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6985 u92 92),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4656,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u103 Z1808 103),Z5401,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2457 u16 16),(R Z6250 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3397,Z7280,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R Z7713 u92 92),(R u65 Z63 65)⟩,⟨(R u88 Z1027 88),(R Z4847 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5593,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2714 113),Z6640,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z269,(R Z4031 u72 72),Z269,Z269⟩,⟨(R u93 Z1299 93),Z5129,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2213,Z5801,Z2213,Z2213⟩,⟨Z2979,(R Z6836 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z513 12),Z4334,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),Z5297,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6032,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3201,Z7017,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z807 80),Z4703,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1830,Z5430,Z1830,Z1830⟩,⟨(R u113 Z2514 113),Z6374,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z7353,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7742 u104 104),(R u1 Z101 1)⟩,⟨Z1112,(R Z4889 u72 72),Z1112,Z1112⟩,⟨(R Z2051 u39 39),Z5637,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2778,Z6684,Z2778,Z2778⟩⟩,⟨⟨(R Z323 u39 39),Z4151,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1353,(R Z5174 u120 120),Z1353,Z1353⟩,⟨Z2237,Z5845,Z2237,Z2237⟩,⟨Z3012,(R Z6857 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R Z559 u76 76),Z4422,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5326,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2339 45),Z6088,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7125 u92 92),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z901,(R Z4754 u72 72),Z901,Z901⟩,⟨Z1854,Z5474,Z1854,Z1854⟩,⟨(R u49 Z2532 49),Z6440,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3512,Z7385,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3829,Z7776,(R u12 Z158 12)⟩,⟨Z1148,(R Z5069 u120 120),Z1148,Z1148⟩,⟨Z2156,(R Z5689 u120 120),Z2156,Z2156⟩,⟨(R u103 Z2829 103),(R Z6756 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4207,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1385,Z5206,Z1385,Z1385⟩,⟨(R u12 Z2257 12),Z5954,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 Z3054 60),Z6907,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4575 u120 120),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1756,Z5362,Z1756,Z1756⟩,⟨(R u45 Z2394 45),Z6178,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,(R Z7242 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z942,(R (R Z4780 u72 72) u120 120),Z942,Z942⟩,⟨(R u109 Z1917 109),(R Z5505 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),(R Z6524 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3572,(R Z7541 u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7552,(R u1 Z18 1)⟩,⟨Z959,(R Z4787 u72 72),Z959,Z959⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R u113 Z2603 113),Z6543,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z177,Z3861,Z7789,Z177⟩,⟨Z1167,Z5078,Z1167,Z1167⟩,⟨Z2162,(R Z5698 u120 120),Z2162,Z2162⟩,⟨(R Z2835 u120 120),Z6766,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4235,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5218 u120 120),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨Z2269,Z5964,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6912,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4599,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1762,(R Z5378 u120 120),Z1762,Z1762⟩,⟨(R u109 Z2411 109),(R Z6204 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3357,Z7251,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3652,(R Z7691 u92 92),Z35⟩,⟨Z998,(R Z4824 u72 72),Z998,Z998⟩,⟨(R Z1972 u104 104),Z5571,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2670,(R Z6608 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z244,(R Z3990 u72 72),Z7833,Z244⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5110,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z2183,Z5777,Z2183,Z2183⟩,⟨(R u113 Z2934 113),(R Z6810 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,Z4293,Z502,Z502⟩,⟨(R u29 Z1470 29),Z5270,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2308 45),Z6006,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6990 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z722 u94 94),Z4675,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1819,Z5407,Z1819,Z1819⟩,⟨(R u49 Z2494 49),Z6270,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3434,(R Z7312 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R Z7720 u92 92),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R (R Z4864 u72 72) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2029 103),Z5610,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2736,Z6660,Z2736,Z2736⟩⟩,⟨⟨(R Z294 u72 72),(R Z4042 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1321,Z5150,Z1321,Z1321⟩,⟨Z2219,(R Z5807 u120 120),Z2219,Z2219⟩,⟨Z2992,Z6842,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z519 12),(R Z4355 u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1508 29),Z5305,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),(R Z6058 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z7029,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4714 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1835,Z5445,Z1835,Z1835⟩,⟨(R u113 Z2519 113),(R Z6405 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,(R Z7362 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7749,(R u65 Z116 65)⟩,⟨(R Z1119 u24 24),(R Z4896 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2110 109),Z5645,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2783 u120 120),(R Z6720 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4171,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5182,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2242,(R Z5853 u120 120),Z2242,Z2242⟩,⟨Z3042,Z6864,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z567 12),Z4491,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5345,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2360 109),Z6120,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3278 64),Z7160,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z924,(R Z4763 u72 72),Z924,Z924⟩,⟨(R Z1865 u104 104),Z5489,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2553 113),(R (R Z6504 u92 92) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3533,Z7495,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7582 u92 92),(R u65 Z22 65)⟩,⟨Z980,(R (R Z4795 u72 72) u120 120),Z980,Z980⟩,⟨Z1946,Z5542,Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3874,(R Z7801 u104 104),(R Z190 u72 72)⟩,⟨(R Z1172 u24 24),(R Z5084 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2170,(R Z5704 u120 120),Z2170,Z2170⟩,⟨(R u64 Z2845 64),(R Z6771 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4240 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1415,Z5233,Z1415,Z1415⟩,⟨(R (R Z2291 u76 76) u124 124),Z5978,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6927,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4608 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1789,Z5384,Z1789,Z1789⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6216,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3382,(R Z7265 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R Z7700 u92 92),(R u1 Z39 1)⟩,⟨Z1005,(R (R Z4834 u72 72) u120 120),Z1005,Z1005⟩,⟨(R Z1976 u104 104),Z5576,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2678 u124 124),(R Z6620 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z251,(R Z4011 u72 72),Z7844,Z251⟩,⟨Z1254,Z5117,Z1254,Z1254⟩,⟨Z2189,Z5782,Z2189,Z2189⟩,⟨(R u60 Z2950 60),(R Z6829 u92 92),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4298 u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1476 29),Z5276,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z6014,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7001 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4691,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1823,(R Z5413 u120 120),Z1823,Z1823⟩,⟨(R u113 Z2507 113),Z6282,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,(R Z7324 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3721,(R Z7733 u104 104),Z87⟩,⟨(R u93 Z1070 93),(R (R Z4872 u72 72) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2044,Z5616,Z2044,Z2044⟩,⟨Z2750,Z6674,Z2750,Z2750⟩⟩,⟨⟨(R Z299 u72 72),(R Z4048 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1328,Z5156,Z1328,Z1328⟩,⟨Z2224,(R Z5813 u120 120),Z2224,Z2224⟩,⟨(R Z2996 u124 124),(R Z6848 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z550,Z4402,Z550,Z550⟩,⟨(R u29 Z1565 29),Z5312,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),(R Z6070 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7087 u104 104),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4719 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,Z5453,Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7371 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7760,(R u65 Z126 65)⟩,⟨(R u88 Z1125 88),(R Z4903 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z2122 109),Z5652,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6732,Z2787,Z2787⟩⟩,⟨⟨Z357,(R Z4176 u120 120),Z357,Z357⟩,⟨Z1369,(R Z5188 u120 120),Z1369,Z1369⟩,⟨(R u60 Z2248 60),(R Z5859 u120 120),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3046 u124 124),Z6871,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4554,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1734,Z5351,Z1734,Z1734⟩,⟨(R u109 Z2364 109),(R Z6138 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3319,Z7181,Z3319,Z3319⟩⟩,⟨⟨Z928,(R Z4768 u72 72),Z928,Z928⟩,⟨(R Z1869 u104 104),(R Z5495 u120 120),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2557 113),(R Z6510 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,(R Z7515 u92 92),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7605 u104 104),(R u65 Z26 65)⟩,⟨Z985,(R Z4803 u72 72),Z985,Z985⟩,⟨Z1950,Z5550,Z1950,Z1950⟩,⟨(R u113 Z2617 113),(R Z6572 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3878,(R Z7808 u104 104),Z194⟩,⟨(R u88 Z1178 88),Z5090,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2175,(R Z5757 u120 120),Z2175,Z2175⟩,⟨Z2852,Z6793,Z2852,Z2852⟩⟩,⟨⟨Z469,Z4252,Z469,Z469⟩,⟨(R u60 Z1422 60),(R Z5243 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2297 45),Z5990,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3067 60),Z6965,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4620,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u103 Z1798 103),Z5389,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u64 Z2443 64),Z6224,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3393,Z7272,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R (R Z7709 u92 92) u104 104),(R u1 Z44 1)⟩,⟨(R u88 Z1016 88),(R Z4842 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u103 Z2021 103),(R Z5582 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2705,Z6632,Z2705,Z2705⟩⟩,⟨⟨Z262,(R Z4023 u72 72),Z262,Z262⟩,⟨(R u93 Z1287 93),(R Z5123 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2210,Z5797,Z2210,Z2210⟩,⟨(R u60 Z2962 60),(R Z6833 u92 92),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z510,Z4314,Z510,Z510⟩,⟨(R u93 Z1494 93),Z5293,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6022,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3169 64),(R Z7011 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4696 u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1827,Z5426,Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z7348 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,Z7738,(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R (R Z4885 u72 72) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,Z5633,Z2048,Z2048⟩,⟨Z2769,Z6681,Z2769,Z2769⟩⟩,⟨⟨Z305,Z4130,Z305,Z305⟩,⟨Z1341,Z5163,Z1341,Z1341⟩,⟨Z2233,Z5841,Z2233,Z2233⟩,⟨(R u60 Z3005 60),Z6853,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z556,Z4414,Z556,Z556⟩,⟨(R u29 Z1569 29),Z5321,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2336 45),Z6082,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7121 u92 92),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z894,Z4732,Z894,Z894⟩,⟨Z1848,(R Z5469 u120 120),Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z6428,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3506,Z7380,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R Z7771 u104 104),(R u65 Z130 65)⟩,⟨(R u88 Z1137 88),Z5061,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2150,Z5671,Z2150,Z2150⟩,⟨(R Z2813 u39 39),Z6743,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z375 u16 16),Z4187,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1382,Z5199,Z1382,Z1382⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5868,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3050 u124 124),Z6876,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z581 12),Z4564,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1750,Z5358,Z1750,Z1750⟩,⟨(R u45 Z2383 45),Z6152,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,(R Z7216 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z934,(R Z4774 u72 72),Z934,Z934⟩,⟨(R u109 Z1906 109),Z5501,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),(R Z6518 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,(R Z7531 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,Z7618,(R u65 Z30 65)⟩,⟨Z991,(R Z4811 u72 72),Z991,Z991⟩,⟨Z1967,Z5558,Z1967,Z1967⟩,⟨(R u60 Z2646 60),Z6588,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,Z7820,(R u65 Z226 65)⟩,⟨Z1190,(R Z5098 u120 120),Z1190,Z1190⟩,⟨Z2179,Z5772,Z2179,Z2179⟩,⟨(R u113 Z2921 113),Z6800,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4276,Z478,Z478⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5254 u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2303 45),(R Z5998 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6986 u92 92),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z696,(R Z4659 u120 120),Z696,Z696⟩,⟨(R u103 Z1809 103),Z5402,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u80 Z2468 80),(R Z6252 u92 92),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3399,Z7284,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R Z7715 u92 92),(R u65 Z64 65)⟩,⟨(R u88 Z1028 88),(R Z4848 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5594 u120 120),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2719 113),Z6644,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z282,(R Z4032 u72 72),Z282,Z282⟩,⟨Z1304,Z5133,Z1304,Z1304⟩,⟨Z2214,Z5802,Z2214,Z2214⟩,⟨Z2982,(R Z6837 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z515 12),Z4347,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R Z5299 u120 120),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨(R u109 Z2323 109),Z6035,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7019,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4704,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1831,Z5433,Z1831,Z1831⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,(R Z7354 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7743 u104 104),(R u1 Z102 1)⟩,⟨Z1114,(R (R Z4890 u72 72) u120 120),Z1114,Z1114⟩,⟨(R Z2053 u39 39),(R Z5639 u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2779,Z6696,Z2779,Z2779⟩⟩,⟨⟨(R Z326 u39 39),Z4152,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5176,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2238,Z5846,Z2238,Z2238⟩,⟨Z3015,(R Z6858 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R Z560 u76 76),Z4451,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5335,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2356 109),Z6092,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7147 u104 104),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z904,(R Z4755 u72 72),Z904,Z904⟩,⟨Z1858,Z5476,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6442,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3527,Z7390,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3830,Z7777,(R u12 Z159 12)⟩,⟨Z1160,Z5071,Z1160,Z1160⟩,⟨Z2157,Z5692,Z2157,Z2157⟩,⟨(R u103 Z2830 103),Z6757,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4215,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,Z5207,Z1401,Z1401⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5956,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3055 60),Z6908,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4576 u120 120),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1757,Z5373,Z1757,Z1757⟩,⟨(R u45 Z2395 45),Z6180,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3341,(R Z7243 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z943,(R Z4782 u72 72),Z943,Z943⟩,⟨Z1924,Z5508,Z1924,Z1924⟩,⟨(R u49 Z2589 49),(R Z6528 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3574,(R Z7542 u104 104),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3594,Z7559,(R u65 Z19 65)⟩,⟨Z960,(R Z4789 u72 72),Z960,Z960⟩,⟨Z1940,(R Z5528 u120 120),Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z6544,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z183,Z3864,(R Z7797 u104 104),Z183⟩,⟨(R Z1169 u24 24),Z5079,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2164,Z5700,Z2164,Z2164⟩,⟨Z2841,(R Z6768 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),Z4236,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5220,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2270,Z5966,Z2270,Z2270⟩,⟨(R u60 Z3060 60),Z6914,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4603,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1763,Z5380,Z1763,Z1763⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6210,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3359,(R Z7257 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,(R Z7692 u92 92),(R u1 Z36 1)⟩,⟨Z999,(R Z4825 u72 72),Z999,Z999⟩,⟨(R Z1973 u104 104),Z5572,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6610 u104 104),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z247,(R Z3991 u72 72),Z7834,Z247⟩,⟨(R u96 (R u88 Z1232 88) 96),(R Z5111 u120 120),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨Z2184,Z5778,Z2184,Z2184⟩,⟨(R u113 Z2939 113),Z6811,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z503,Z4294,Z503,Z503⟩,⟨(R u29 Z1472 29),Z5272,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z6008,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6992,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨Z1820,(R Z5408 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2497 49),Z6272,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3436,Z7313,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R Z7721 u92 92),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),(R Z4866 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2041,Z5612,Z2041,Z2041⟩,⟨Z2742,Z6664,Z2742,Z2742⟩⟩,⟨⟨(R Z295 u72 72),(R Z4043 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1322,Z5152,Z1322,Z1322⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨(R Z2993 u124 124),Z6843,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4362,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),Z5306,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,(R Z6060 u92 92),Z2329,Z2329⟩,⟨(R u64 Z3216 64),(R Z7042 u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4715 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1836,Z5449,Z1836,Z1836⟩,⟨(R u113 Z2521 113),(R Z6406 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,Z7363,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7754,(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),(R Z4897 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2115 109),Z5646,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2784 u120 120),(R Z6723 u104 104),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4172,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,(R Z5183 u120 120),Z1360,Z1360⟩,⟨Z2243,Z5855,Z2243,Z2243⟩,⟨Z3043,Z6866,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z568 12),Z4495,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1712,Z5347,Z1712,Z1712⟩,⟨(R u109 Z2361 109),(R Z6126 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7165,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z925,(R (R Z4764 u72 72) u120 120),Z925,Z925⟩,⟨(R Z1866 u104 104),(R Z5490 u120 120),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2554 113),(R Z6506 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3536,Z7496,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7583 u92 92),(R u65 Z23 65)⟩,⟨Z981,(R Z4797 u72 72),Z981,Z981⟩,⟨Z1947,Z5546,Z1947,Z1947⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3875,(R Z7803 u104 104),(R Z191 u76 76)⟩,⟨(R Z1173 u24 24),Z5086,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2171,Z5707,Z2171,Z2171⟩,⟨Z2846,Z6772,Z2846,Z2846⟩⟩,⟨⟨Z459,Z4246,Z459,Z459⟩,⟨(R u12 Z1416 12),Z5234,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5980,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6930,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4615,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1791 u39 39),Z5385,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6218,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3384,(R Z7266 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R (R Z7705 u92 92) u104 104),(R u1 Z41 1)⟩,⟨Z1009,(R Z4836 u72 72),Z1009,Z1009⟩,⟨(R u103 Z2015 103),(R Z5577 u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6622 u104 104),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z258,(R Z4012 u72 72),Z7846,Z258⟩,⟨(R u29 Z1255 29),Z5118,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R Z5784 u120 120),Z2197,Z2197⟩,⟨(R u60 Z2958 60),(R Z6830 u92 92),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z507 u76 76),Z4306,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5281 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7003,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4692,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1824,(R Z5414 u120 120),Z1824,Z1824⟩,⟨(R u113 Z2508 113),Z6284,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z7325,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z7734,Z88⟩,⟨(R u93 Z1076 93),(R Z4874 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2045,Z5618,Z2045,Z2045⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨Z1329,Z5158,Z1329,Z1329⟩,⟨Z2225,Z5816,Z2225,Z2225⟩,⟨(R Z2998 u124 124),Z6849,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z551,Z4403,Z551,Z551⟩,⟨(R u29 Z1566 29),Z5315,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),(R Z6072 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7089,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4720 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1842,Z5464,Z1842,Z1842⟩,⟨(R u49 Z2525 49),(R Z6420 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,(R Z7372 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,Z7761,(R u65 Z127 65)⟩,⟨Z1131,Z5057,Z1131,Z1131⟩,⟨(R u109 Z2128 109),Z5667,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2791,Z6734,Z2791,Z2791⟩⟩,⟨⟨Z360,Z4182,Z360,Z360⟩,⟨Z1374,(R Z5189 u120 120),Z1374,Z1374⟩,⟨(R u12 Z2249 12),Z5862,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3047 u124 124),Z6872,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4555,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1735,Z5353,Z1735,Z1735⟩,⟨(R u109 Z2365 109),Z6146,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3320,Z7183,Z3320,Z3320⟩⟩,⟨⟨Z931,(R Z4769 u72 72),Z931,Z931⟩,⟨(R Z1870 u104 104),Z5497,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2558 113),(R Z6512 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3542,(R Z7516 u92 92),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7606 u104 104),(R u65 Z27 65)⟩,⟨Z986,(R Z4804 u72 72),Z986,Z986⟩,⟨Z1956,Z5554,Z1956,Z1956⟩,⟨Z2626,Z6580,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3879,(R Z7809 u104 104),(R u1 Z195 1)⟩,⟨(R u88 Z1180 88),Z5092,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2176,Z5759,Z2176,Z2176⟩,⟨(R u64 Z2854 64),(R Z6795 u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z471 12),Z4262,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5245,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2298 45),Z5992,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3068 60),(R Z6982 u92 92),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4651,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1799,Z5398,Z1799,Z1799⟩,⟨(R u64 Z2449 64),Z6228,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3394,Z7275,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R (R Z7710 u92 92) u104 104),(R u1 Z45 1)⟩,⟨(R u88 Z1021 88),(R Z4844 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u103 Z2022 103),(R Z5583 u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2708 113),Z6634,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z263,(R Z4027 u72 72),Z263,Z263⟩,⟨(R u93 Z1292 93),Z5125,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2211,(R Z5798 u120 120),Z2211,Z2211⟩,⟨Z2965,(R Z6834 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z511 u76 76),Z4318,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5294 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6024,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3172 64),(R Z7013 u104 104),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R Z776 u95 95),Z4701,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1828,(R Z5427 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2512 113),(R Z6358 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,(R Z7350 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7739,(R u1 Z92 1)⟩,⟨Z1091,(R Z4887 u72 72),Z1091,Z1091⟩,⟨Z2049,(R Z5634 u120 120),Z2049,Z2049⟩,⟨Z2770,Z6682,Z2770,Z2770⟩⟩,⟨⟨Z306,Z4135,Z306,Z306⟩,⟨Z1342,Z5164,Z1342,Z1342⟩,⟨Z2235,Z5842,Z2235,Z2235⟩,⟨(R u60 Z3006 60),Z6854,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z557,Z4415,Z557,Z557⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5322,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2337 45),Z6084,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3266 64),(R Z7122 u92 92),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z898,(R Z4751 u72 72),Z898,Z898⟩,⟨Z1852,Z5471,Z1852,Z1852⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3508,Z7381,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R Z7773 u104 104),Z141⟩,⟨Z1140,Z5064,Z1140,Z1140⟩,⟨Z2151,(R Z5676 u120 120),Z2151,Z2151⟩,⟨(R u103 Z2827 103),Z6748,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4194,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1383,Z5203,Z1383,Z1383⟩,⟨(R u60 Z2254 60),(R Z5871 u120 120),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3051,(R Z6890 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z585 12),Z4567,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1751,(R Z5359 u120 120),Z1751,Z1751⟩,⟨(R u45 Z2385 45),Z6170,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,(R (R Z7240 u92 92) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z936,(R Z4775 u72 72),Z936,Z936⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5502,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2579 49),(R Z6520 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3568,(R Z7539 u104 104),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,Z7625,(R u65 Z31 65)⟩,⟨Z992,(R Z4812 u72 72),Z992,Z992⟩,⟨Z1968,Z5567,Z1968,Z1968⟩,⟨(R u60 Z2648 60),Z6596,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3978 u72 72),Z7821,(R u65 Z227 65)⟩,⟨Z1193,Z5100,Z1193,Z1193⟩,⟨Z2180,Z5773,Z2180,Z2180⟩,⟨(R u113 Z2927 113),Z6801,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4277,Z491,Z491⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5256,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2304 45),(R Z6000 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3072 60),(R Z6987 u92 92),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4660 u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u103 Z1810 103),Z5403,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u80 Z2474 80),Z6256,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3401,Z7285,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R Z7716 u92 92),(R u65 Z65 65)⟩,⟨(R u88 Z1034 88),(R Z4859 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5596,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2720 113),Z6648,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z291,(R (R Z4034 u72 72) u120 120),Z291,Z291⟩,⟨Z1307,(R Z5134 u120 120),Z1307,Z1307⟩,⟨Z2215,(R Z5803 u120 120),Z2215,Z2215⟩,⟨Z2989,Z6839,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z516 12),Z4350,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1505 29),Z5301,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6036,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7022,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4705,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1832,Z5438,Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,Z7355,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R Z7745 u104 104),(R u1 Z103 1)⟩,⟨(R Z1116 u24 24),(R Z4892 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2083,Z5641,Z2083,Z2083⟩,⟨Z2780,Z6702,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z341 103),Z4155,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5177,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2239,(R Z5848 u120 120),Z2239,Z2239⟩,⟨Z3018,(R Z6860 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z561 u76 76),Z4452,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5336 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),Z6094,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3272 64),Z7152,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z906,(R Z4756 u72 72),Z906,Z906⟩,⟨Z1859,(R Z5477 u120 120),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z6496 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,(R Z7490 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3832,Z7782,Z160⟩,⟨Z1161,Z5072,Z1161,Z1161⟩,⟨Z2158,(R Z5694 u120 120),Z2158,Z2158⟩,⟨Z2831,Z6758,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z421 1),Z4219,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1402,Z5212,Z1402,Z1402⟩,⟨(R u12 Z2260 12),Z5958,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3056 60),(R Z6909 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4583,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1759,Z5375,Z1759,Z1759⟩,⟨(R u45 Z2398 45),(R Z6190 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,(R Z7245 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z953,(R Z4783 u72 72),Z953,Z953⟩,⟨Z1925,Z5516,Z1925,Z1925⟩,⟨(R u49 Z2590 49),Z6536,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3575,(R Z7543 u104 104),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31794 ok31794)
