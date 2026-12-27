import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1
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
private def s33863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105569) (lf 8560172032700990390284) (lf 57349)) (node (lf 88859811084653856798556166) (lf 783715955963707422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 7822284264148849655836) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1130517865075179532) (lf 1892581) (lf 1892581))) (node (node (lf 7305658333200028598407) (lf 3457327) (lf 8560226080294565445652) (lf 7305658333200028598407)) (node (lf 12684992653) (lf 1008906378532118582) (lf 12684992653) (lf 12684992653)) (node (lf 13758980235) (lf 7822284265248361283614) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 1130537657895387172) (lf 15638257865) (lf 15638257865))) (node (node (lf 1225023080049508360) (lf 3359067) (lf 9076861023945032040484) (lf 1225023080049508360)) (node (lf 9002857885867424759972) (lf 783713199668314136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 9298167911833444024360) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395719213236274) (lf 1108015261108060268) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302683) (lf 92369915805720) (lf 9076870070726705397868) (lf 1302683)) (node (lf 352283) (lf 918844280247222296) (lf 352283) (lf 352283)) (node (lf 1810635) (lf 8265042170506912530496) (lf 1810635) (lf 1810635)) (node (lf 2007225) (lf 7305658325498614562824) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1204363) (lf 3211529) (lf 6789077437138304417806) (lf 1204363)) (node (lf 31338833174565) (lf 1008913529518686238) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 9371900838335818137628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1130531059349127182) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3359035) (lf 7305739397988488773654) (lf 1138699)) (node (lf 11745419407) (lf 918844288233209928) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 8265096195010743402526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 1130512370469748792) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 9445777892120896274470) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 900812289282998296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509764628) (lf 9298167914032467279916) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13724936101521842143284) (lf 7305541231908302716936) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 122606218043535) (lf 112161125400600) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227824150015983770) (lf 1144031961552699416) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 9298077857433082495048) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 8781532959386884407304) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 8560117990604973473806) (lf 9463472261)) (node (lf 101716168335497) (lf 1008898686447255592) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 6420241643651337650206) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1130531059751780372) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 3162439) (lf 8707908120375079010326) (lf 112710479093893)) (node (lf 1466419) (lf 1144026463994478659) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 6715425583125804515368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 1130537660042870852) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832446984211) (lf 3309941) (lf 7674737355146901635140) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 810743593928343576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 9298167915131978907694) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975260759) (lf 9076437670186895654920) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 237593) (lf 734173611149213724) (lf 237593) (lf 237593)) (node (lf 16980091061) (lf 9371657643955939688476) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1130480481410842632) (lf 6510338135) (lf 6510338135)) (node (lf 115457138711704186634616894) (lf 8707908112678497615880) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 7674584206371291693076) (lf 1543626759)) (node (lf 11745452171) (lf 954858784151855150) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 9371729702649489375262) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 1130537656955863062) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3457359) (lf 7674728330355460833316) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 711654505045000216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 9298023796645367906344) (lf 5436448841) (lf 5436448841)) (node (lf 16040927441) (lf 1130533262801600592) (lf 16040927441) (lf 16040927441))) (node (node (lf 1677910037) (lf 3506557) (lf 8560226107782356140102) (lf 1677910037)) (node (lf 106115288719541) (lf 1135006070465789976) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843415) (lf 7379562420672666271798) (lf 1843415) (lf 1843415)) (node (lf 140204310421719) (lf 8559964864919107715080) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1466531) (lf 954852741669879836) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 9297933718055750565916) (lf 17114341567) (lf 17114341567)) (node (lf 8657838161) (lf 1062934733338279944) (lf 8657838161) (lf 8657838161)) (node (lf 17249067261) (lf 8559955859918876213260) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 8781541968785162420236) (lf 548871)) (node (lf 100616656707719) (lf 864780749256523806) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 9371810766343270563868) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1130534357749841932) (lf 1876131) (lf 1876131))) (node (node (lf 4899151881) (lf 3391797) (lf 9076843000750429503508) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 900827140743299136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 9371810767442782191646) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241449) (lf 1130504672680280102) (lf 15638241449) (lf 15638241449))) (node (node (lf 82814444134824463330082835) (lf 3490139) (lf 7305793449980110340134) (lf 82814444134824463330082835)) (node (lf 9002857885867424645268) (lf 900806791724777496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 7527082324569524437036) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 1130537662861443182) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329101) (lf 95668450738200) (lf 1946329101) (lf 1946329101)) (node (lf 1548459) (lf 1135017065582231576) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 8265060184905422045248) (lf 1827019) (lf 1827019)) (node (lf 1153056760913526968) (lf 9002758780282980319240) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1597587) (lf 3408145) (lf 6789140487533087719438) (lf 1597587)) (node (lf 57728185999399) (lf 1144021518340046878) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839069255) (lf 9371954881531346681884) (lf 5839069255) (lf 5839069255)) (node (lf 7852630117) (lf 1130534357884059662) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3506491) (lf 7674728322658879438870) (lf 13624254603)) (node (lf 131403384971407) (lf 1008916280780783688) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 9298122870339612098590) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788191944845590572) (lf 1130534360702631992) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108525670533) (lf 3342697) (lf 8560172056890246201400) (lf 117108525670533)) (node (lf 105015777091751) (lf 1134999473395925016) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803989) (lf 7084369475098456277038) (lf 14832803989) (lf 14832803989)) (node (lf 139104664576213) (lf 8781280757807751200776) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999903581552459918) (lf 116553870237720) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 6198817663272125448220) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 9298167937122211463254) (lf 8389369885) (lf 8389369885)) (node (lf 114852565098911132447113276) (lf 7674737322161552801800) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 8707908115977032499214) (lf 10000375941)) (node (lf 11342749833) (lf 1135014319756378152) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 7822194193255813709854) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1130537656821645332) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3408201) (lf 7305658340891777351716) (lf 918828891447050372)) (node (lf 16308936883) (lf 1008922877850550356) (lf 16308936883) (lf 16308936883)) (node (lf 5436399631) (lf 7822230227550390878248) (lf 5436399631) (lf 5436399631)) (node (lf 8523735147) (lf 1153059506470518852) (lf 8523735147) (lf 8523735147))) (node (node (lf 84023517546408279848181778) (lf 3252619) (lf 9076689904751377694788) (lf 84023517546408279848181778)) (node (lf 35737953558581) (lf 918829986595848216) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 7896026217641687826484) (lf 14430134423) (lf 14430134423)) (node (lf 69826975031351) (lf 7231790284410349322248) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 794653) (lf 774708756574732316) (lf 794653) (lf 794653)) (node (lf 4362592311) (lf 7379454319987958022172) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1130484879457419272) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 9445777875628221857800) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 7231952420594004721684) (lf 4764917767)) (node (lf 59926403964965) (lf 1008913530592428078) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 7527082316872943042590) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 1130494776941264932) (lf 16577781959) (lf 16577781959))) (node (node (lf 95668115988618) (lf 3375445) (lf 8560181053094384680996) (lf 95668115988618)) (node (lf 101716973740197) (lf 810733698323546136) (lf 101716973740197) (lf 101716973740197)) (node (lf 663625) (lf 7896107275837910876200) (lf 663625) (lf 663625)) (node (lf 1958097) (lf 1153059507275825232) (lf 1958097) (lf 1958097))) (node (node (lf 3825410071) (lf 3408255) (lf 9076734941847163109446) (lf 3825410071)) (node (lf 12416639145) (lf 918834384642424856) (lf 12416639145) (lf 12416639145)) (node (lf 1843401) (lf 9371810780636921724982) (lf 1843401) (lf 1843401)) (node (lf 140204310323383) (lf 6789140484234552836104) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414891845003001860) (lf 963877533110681628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 8264925057125391384604) (lf 12819226783) (lf 12819226783)) (node (lf 17248821457) (lf 1130538755527983112) (lf 17248821457) (lf 17248821457)) (node (lf 2105599) (lf 6125057699778824273932) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 8781587004781436207116) (lf 1138821)) (node (lf 127005875364007) (lf 900806791725080606) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042086981) (lf 9298059818845317169180) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 1130485979371716622) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3359031) (lf 6789140491931134230550) (lf 110512261111943)) (node (lf 11142112669538808283150) (lf 1008911880586788928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 8265042151815214858270) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1130531060959739942) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 3408225) (lf 7674737338654227218470) (lf 12013723795)) (node (lf 65424767508519) (lf 1008893184392282136) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 7896071249239915102252) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 1153059509691744372) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 990878240020267148) (lf 98960543219736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 1008918473160097816) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 8265096213702441074752) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 7674674271766769500168) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 8560027918612425900046) (lf 1409359877)) (node (lf 57727112224777) (lf 900812295390167080) (lf 57727112224777) (lf 57727112224777)) (node (lf 963880284776317062) (lf 6715371534432717832222) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 698140415546802196) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3522881) (lf 7674737329858134196246) (lf 1155085)) (node (lf 12953444521) (lf 1144024264971190339) (lf 12953444521) (lf 12953444521)) (node (lf 130306155323589) (lf 9372080983420424912926) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484331) (lf 891820483057057819) (lf 16980484331) (lf 16980484331))) (node (node (lf 954862087519248530) (lf 3162479) (lf 9076689898154307928120) (lf 954862087519248530)) (node (lf 100617327796375) (lf 864785690750451736) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 7379562416274619760686) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 5534662808028219293704) (lf 16980549813) (lf 16980549813))) (node (node (lf 4362330141) (lf 123151745310744) (lf 4362330141) (lf 4362330141)) (node (lf 8389107757) (lf 6715326497336932417564) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 137998641618964) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 9076689871766028861448) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 7305586274501646270484) (lf 13221666949)) (node (lf 12416524425) (lf 918841537910636588) (lf 12416524425) (lf 12416524425)) (node (lf 12101532526851584983048) (lf 9371720695450234617886) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927751) (lf 1130504671606538262) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3391821) (lf 8781397866791225835556) (lf 1171471)) (node (lf 8929043885775664726162) (lf 1008923977362178134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 7527091329569755938856) (lf 7449665551) (lf 7449665551)) (node (lf 17114718443) (lf 1130533262130511942) (lf 17114718443) (lf 17114718443))) (node (node (lf 118208171532435) (lf 3449251) (lf 8781587035567761784900) (lf 118208171532435)) (node (lf 35737953558553) (lf 1135002771930857496) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430036119) (lf 7896071253637961613364) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 9002677715489687502856) (lf 16577880279) (lf 16577880279))) (node (node (lf 794689) (lf 864780749122306076) (lf 794689) (lf 794689)) (node (lf 4228309023) (lf 9297915703657241051164) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 1130494775062216712) (lf 8523603999) (lf 8523603999)) (node (lf 9408965512754617893054) (lf 6051171644292049518604) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 7305793440084505690132) (lf 11208302727)) (node (lf 11068532865973856059404) (lf 954862087988478004) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638077641) (lf 7379517371482252951582) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1130512369127571492) (lf 1908841) (lf 1908841))) (node (node (lf 5435940877) (lf 3490133) (lf 8707800041680603316260) (lf 5435940877)) (node (lf 103916265447589) (lf 918820090991050776) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 7822338313941447966760) (lf 14027432137) (lf 14027432137)) (node (lf 17248919761) (lf 1130537662458789992) (lf 17248919761) (lf 17248919761))) (node (node (lf 31337759285257) (lf 3539327) (lf 9445777909713082318918) (lf 31337759285257)) (node (lf 12953526441) (lf 1144014369366392856) (lf 12953526441) (lf 12953526441)) (node (lf 761931) (lf 8265060179407863906358) (lf 761931) (lf 761931)) (node (lf 16577896681) (lf 8560027915313891016712) (lf 16577896681) (lf 16577896681))) (node (node (lf 125905424130181) (lf 1134996726765027356) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 8264952078723155656732) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1130484879725854732) (lf 942181) (lf 942181)) (node (lf 17249067201) (lf 8707601870102859120652) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 9076861010750892507148) (lf 1138823)) (node (lf 8486285992611741450374) (lf 954849988058832926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 9298077833243826683932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1130504671069667342) (lf 1990851) (lf 1990851))) (node (node (lf 900812293645844612) (lf 3522871) (lf 8560027923010472411158) (lf 900812293645844612)) (node (lf 11142328850567594819598) (lf 1135012667535679552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 8265060166213724373022) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1130537658029604902) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 3162467) (lf 8560226090190170095654) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 783718697226534936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879364) (lf 8265060173910305767468) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936101522781798484) (lf 6051162634893771505672) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1302559) (lf 105557613084696) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 1135023662652096536) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 9298122889031309770816) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 7305793433487435923464) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 9445471634152094990350) (lf 4630618117)) (node (lf 92919941079177) (lf 918841537642201128) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 7895963155152276619294) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1130504671472320532) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3227973) (lf 8707800033984021921814) (lf 42334217805837)) (node (lf 1417385) (lf 963882476215304259) (lf 1417385) (lf 1417385)) (node (lf 130305886822541) (lf 7527046293573482151976) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 1130531062973005892) (lf 15906676941) (lf 15906676941))) (node (node (lf 30238650343447) (lf 3178869) (lf 9445669815625443835960) (lf 30238650343447)) (node (lf 135801968320663) (lf 963864884028997656) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 8265042160611307880494) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104664461493) (lf 7305550239107557474312) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6509813785) (lf 138551552344088) (lf 6509813785) (lf 6509813785)) (node (lf 12953559197) (lf 7822131141761518780444) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 138005084799003) (lf 16980353229) (lf 16980353229)) (node (lf 70927023726655) (lf 8781587002582412951560) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 9076473705580984451092) (lf 1006706695)) (node (lf 1400875) (lf 1135001672419401772) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 7822203200455068467230) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1130531059885998102) (lf 6912794663) (lf 6912794663))) (node (node (lf 385039) (lf 3539277) (lf 7674674287159932289060) (lf 385039)) (node (lf 31339638464533) (lf 1135030264486920288) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054862) (lf 7379562412976084877352) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718383) (lf 1130538759688732742) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 3391869) (lf 8707908145663846449220) (lf 963857191810515078)) (node (lf 31339638497305) (lf 900818886352863256) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 9371846808334429126708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 6789077433839769534472) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 900805692213452828) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 7527046286976412385308) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 891787497707888648) (lf 17114587351) (lf 17114587351)) (node (lf 70927023611969) (lf 6051198665889813790732) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 7674737328758622568468) (lf 13355835527)) (node (lf 15906218155) (lf 1008905279020490804) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 9297978755151535980574) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 1130517866685792292) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 106505) (lf 3424599) (lf 9445669804630327558180) (lf 106505)) (node (lf 134702591025301) (lf 1134992876326060056) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 9371864816135868874792) (lf 1728595) (lf 1728595)) (node (lf 1908945) (lf 1130534364192292972) (lf 1908945) (lf 1908945))) (node (node (lf 253979) (lf 107212852920344) (lf 9445777915210640457808) (lf 253979)) (node (lf 516139) (lf 963875879145439256) (lf 516139) (lf 516139)) (node (lf 679963) (lf 9371954895824997842998) (lf 679963) (lf 679963)) (node (lf 2023657) (lf 9076536749378697986056) (lf 2023657) (lf 2023657))) (node (node (lf 8412526037914533249156) (lf 1144000075715338268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 7822239228152575868956) (lf 12953559225) (lf 12953559225)) (node (lf 942187) (lf 882782497342185484) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 7674593209172499939340) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 155653) (lf 2105537) (lf 8707745985290935238668) (lf 155653)) (node (lf 88859811120682653817520134) (lf 810734798842003486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 7896071240443822080028) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1130531059214909452) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 3506479) (lf 8707800032884510294036) (lf 1122313)) (node (lf 15906218125) (lf 1008913531129298998) (lf 15906218125) (lf 15906218125)) (node (lf 15772246155) (lf 7896071241543333707806) (lf 15772246155) (lf 15772246155)) (node (lf 15638257865) (lf 1130538757407031332) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 3391835) (lf 7674674288259443916838) (lf 1204243)) (node (lf 9002857885867424759956) (lf 810734797835190296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 9371954888128416448552) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1108015258960576620) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 94568939094040) (lf 9076897092324469669996) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 954873077803057176) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 9298059838636526469184) (lf 2056413) (lf 2056413)) (node (lf 2105577) (lf 7674593206973476683784) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1335435) (lf 3293449) (lf 7674521152677973508110) (lf 1335435)) (node (lf 22542605918217) (lf 1134993975838007326) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 8265105201110486532124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1062934733740933134) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3391803) (lf 7674674279463350894614) (lf 1006739467)) (node (lf 16040452263) (lf 954873083104755784) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939107644646129676) (lf 9298113863140357341214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478765) (lf 1130517868027969592) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516339626131) (lf 3228009) (lf 9076861025044543668262) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 918826688060915736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916741) (lf 9371954890327439704108) (lf 14295916741) (lf 14295916741)) (node (lf 16980549875) (lf 7674476113383164837896) (lf 16980549875) (lf 16980549875))) (node (node (lf 855771350710796430) (lf 112155286855704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 1135030259721961496) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 9371864833728054919240) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419772) (lf 9002893888271801679880) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 9076626824669780443150) (lf 10000343173)) (node (lf 128105521160359) (lf 1008898681950724136) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 6715389548831227346974) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1062934734143586324) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552966797) (lf 3260743) (lf 9076843001849941131286) (lf 112711552966797)) (node (lf 3691421747) (lf 963886879429279828) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 7084360464600666636328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1107993268392067099) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 3342709) (lf 8560181070686570725444) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 819750793317302296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248573974) (lf 9371954891426951331886) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69826975260727) (lf 5534689829625983565832) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 4362313753) (lf 711654507528044572) (lf 4362313753) (lf 4362313753)) (node (lf 12684992669) (lf 6420223628153316507676) (lf 12684992669) (lf 12684992669)) (node (lf 794719) (lf 698136016694919176) (lf 794719) (lf 794719)) (node (lf 115457138711704186097745982) (lf 8781695088973470040072) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 9002749779680795328532) (lf 2617368583)) (node (lf 15771984011) (lf 963865983540813870) (lf 15771984011) (lf 15771984011)) (node (lf 13490512009) (lf 6715425577628246376478) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 1130538756467507222) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3490127) (lf 8707745998485074772004) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 756690501989793816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 9371810772940340330536) (lf 6510223437) (lf 6510223437)) (node (lf 1958121) (lf 1130534362313244752) (lf 1958121) (lf 1958121))) (node (node (lf 13745439023113) (lf 3539325) (lf 8707800060372300988486) (lf 13745439023113)) (node (lf 101717107974313) (lf 1144013269854748696) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761481) (lf 7527136373262611120182) (lf 1761481) (lf 1761481)) (node (lf 140204310421687) (lf 8781325793804024987656) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351717) (lf 954848888547205148) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 9371720694350722990108) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976450695248) (lf 1130533257969762312) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249067261) (lf 8707529812508821061644) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 9445624755439914237964) (lf 548883)) (node (lf 127005875314855) (lf 864777994370547742) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 7527172387765978988572) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130537656284774412) (lf 1925351) (lf 1925351))) (node (node (lf 4899282953) (lf 3424565) (lf 9076861015148939018260) (lf 4899282953)) (node (lf 1433647) (lf 954868685058244672) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 7527172388865490616350) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908937) (lf 1130511269750145062) (lf 1908937) (lf 1908937))) (node (node (lf 10134659219) (lf 3539291) (lf 7674728331454972461094) (lf 10134659219)) (node (lf 1499191) (lf 918821190502694936) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 8264952087519248678956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 1130538762373087342) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 95662008287256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 1144024264971190296) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 9298077853035035983936) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 9445480638052814864392) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3490065) (lf 7231862345302922264590) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 774711497837576227) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 6346436652957855711262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 1130537656418992142) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3350935) (lf 8560172038198548529174) (lf 11476787339)) (node (lf 131403384938639) (lf 1135017068199903304) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 9371909846634584522782) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429720636300764741676) (lf 1130537659237564472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136348821) (lf 3195245) (lf 9076680890955053170744) (lf 117110136348821)) (node (lf 101717107859607) (lf 1144006672784883736) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416773) (lf 7896026214343152943150) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576181) (lf 9002641686692668473352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140077751713934) (lf 117653516083224) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 6346391615862070296604) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 9371954913417183887446) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131228) (lf 8560181037701221892104) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 9076861011850404134926) (lf 11074117765)) (node (lf 15637749925) (lf 1144006672784883747) (lf 15637749925) (lf 15637749925)) (node (lf 57729259970569) (lf 7895981169550786134046) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 1130538756333289492) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828892453707914) (lf 3424585) (lf 7674593222366639472676) (lf 918828892453707914)) (node (lf 12282388627) (lf 1135023662652096579) (lf 12282388627) (lf 12282388627)) (node (lf 7449747471) (lf 9371756729744811786280) (lf 7449747471) (lf 7449747471)) (node (lf 7449960495) (lf 1130517868967493702) (lf 7449960495) (lf 7449960495))) (node (node (lf 84023517546404981246148614) (lf 3277175) (lf 9445624786226239815748) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 954858784151683096) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038151) (lf 8264961099116549947444) (lf 14967038151) (lf 14967038151)) (node (lf 13798732086116386390102) (lf 7305577260705321746440) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 532505) (lf 774704902311346204) (lf 532505) (lf 532505)) (node (lf 4362592303) (lf 7527028272577902870556) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 698140414741495816) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099734106302) (lf 8781713103371979554824) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4765048839) (lf 3375401) (lf 7305739396888977145876) (lf 4765048839)) (node (lf 59926403915789) (lf 1135002771931029550) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 8264952079822667284510) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1130504672546062372) (lf 16577781927) (lf 16577781927))) (node (node (lf 95668115988614) (lf 3391829) (lf 8781541981979301953572) (lf 95668115988614)) (node (lf 101716973740181) (lf 819740897712504856) (lf 101716973740181) (lf 101716973740181)) (node (lf 794705) (lf 8265042157312772997160) (lf 794705) (lf 794705)) (node (lf 17248919785) (lf 1062977065811017832) (lf 17248919785) (lf 17248919785))) (node (node (lf 31337759301641) (lf 3441023) (lf 9445669823322025230406) (lf 31337759301641)) (node (lf 106115288703145) (lf 963870381587218456) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159665344712) (lf 7896107283534492270646) (lf 123159665344712) (lf 123159665344712)) (node (lf 135805189939383) (lf 7231862342004387381256) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517413531813) (lf 1008895937198424092) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 7084360458003596869660) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 1153059502443986952) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249067233) (lf 6789140486433576091660) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 9076734909961325903884) (lf 1204357)) (node (lf 127005875298439) (lf 900827138461597726) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412128261) (lf 7822338307344378200092) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 738668406630473742) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111941) (lf 3408183) (lf 7231862349700968775702) (lf 110512261111941)) (node (lf 11142328850567594852390) (lf 1008911876090257472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 9298059819944828796958) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1062940781927301158) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3440993) (lf 8560181054193896308774) (lf 14161207443)) (node (lf 65424767508503) (lf 1134993975837704216) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327672045637) (lf 8265006130714777223212) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415221) (lf 1153059509825962102) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 990895282651873428) (lf 100066497314840) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 1135019264605519896) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 9298113881832055013440) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 8560117987306438590472) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3326229) (lf 8781388847497343172622) (lf 2483101701)) (node (lf 57728185999369) (lf 900812289283219496) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035937878814244998) (lf 7379454321087469649950) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 1130485979774369812) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020136461) (lf 3547567) (lf 8560181045397803286550) (lf 3020136461)) (node (lf 1433769) (lf 1144024269602144328) (lf 1433769) (lf 1433769)) (node (lf 114912724033677) (lf 6715389554328785485864) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 1130512371275055172) (lf 15906726093) (lf 15906726093))) (node (node (lf 954862087049461892) (lf 3285391) (lf 8560226100085774745656) (lf 954862087049461892)) (node (lf 135801968418983) (lf 900814488306286616) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 7896071250339426730030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 6051171642093026263048) (lf 16443547861) (lf 16443547861))) (node (node (lf 6509813789) (lf 123158389325848) (lf 6509813789) (lf 6509813789)) (node (lf 8389107741) (lf 7084261378811794538524) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 137998775836694) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 9445624753240890982408) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 7674521155976508391444) (lf 13221798021)) (node (lf 15637881001) (lf 1008900885470511148) (lf 15637881001) (lf 15637881001)) (node (lf 12101532530700077006856) (lf 6715398556030482104350) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449927719) (lf 1130511268676403222) (lf 7449927719) (lf 7449927719))) (node (node (lf 2080497675) (lf 3440973) (lf 9445480653445977653284) (lf 2080497675)) (node (lf 1482805) (lf 1135024762163740739) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407054918) (lf 7896026211044618059816) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040943791) (lf 1130534361642156102) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488007) (lf 3187075) (lf 9002947964452679057476) (lf 100615985488007)) (node (lf 31339772715033) (lf 1144009971319816216) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577650839) (lf 8265006135112823734324) (lf 16577650839) (lf 16577650839)) (node (lf 16577880247) (lf 9076464691784659927048) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 864776894858919964) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 6641602571436743295004) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1130504670667014152) (lf 15101321431) (lf 15101321431)) (node (lf 2105473) (lf 6789041407241773760524) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 7674728321559367811092) (lf 13355786375)) (node (lf 11068532865973856010252) (lf 954862082686738484) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027399305) (lf 7527091324072197799966) (lf 14027399305) (lf 14027399305)) (node (lf 1621353597059760200) (lf 936838887815544859) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 122889) (lf 3539285) (lf 8781587017975575740452) (lf 122889)) (node (lf 103916265447573) (lf 954848888546885656) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206733) (lf 7896125290236420390952) (lf 15101206733) (lf 15101206733)) (node (lf 2105581) (lf 1130538761970434152) (lf 2105581) (lf 2105581))) (node (node (lf 3825410057) (lf 3244417) (lf 9076861042636729712710) (lf 3825410057)) (node (lf 864792845495992488) (lf 900825483422728216) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761883) (lf 8265105215404137693238) (lf 761883) (lf 761883)) (node (lf 2023669) (lf 8707601867903835865096) (lf 2023669) (lf 2023669))) (node (node (lf 6641602578041397330052) (lf 1134992876326379548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8657575993) (lf 7084369465202851627036) (lf 8657575993) (lf 8657575993)) (node (lf 827459) (lf 1130485979237498892) (lf 827459) (lf 827459)) (node (lf 141304358772929) (lf 8781388846397831544844) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 6051198666989325418510) (lf 1204359)) (node (lf 8486322021408760414342) (lf 963857187447791646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840344261) (lf 9371864809538799108124) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 1130511268139532302) (lf 1990819) (lf 1990819))) (node (node (lf 900812293645844612) (lf 3178809) (lf 9076536757075279380502) (lf 900812293645844612)) (node (lf 11745452199) (lf 1135014321366990912) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947140) (lf 9298077834343338311710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1130538757541249062) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 3195235) (lf 8707800042780114944038) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 810740295393411096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200348022960848916) (lf 9371864818334892130348) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724936101522781798452) (lf 6124949611188743929864) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2080563215) (lf 107215269134360) (lf 2080563215) (lf 2080563215)) (node (lf 2056371) (lf 1144030862041055256) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 9371909865326282195008) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 7674728314962298044424) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3326231) (lf 6789149494732342476814) (lf 2483200005)) (node (lf 12416524455) (lf 954855490918711336) (lf 12416524455) (lf 12416524455)) (node (lf 44535120453701) (lf 8264898036627138740254) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1130511268542185492) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 3260741) (lf 8781587010278994346006) (lf 95118293049483)) (node (lf 1581229) (lf 1008918473160097859) (lf 1581229) (lf 1581229)) (node (lf 8707854109071898132676) (lf 9371720700947792756776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 1062957274601717828) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830836387863) (lf 3195253) (lf 8707908139066776682552) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 1008900880973791256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 8265060175009817395246) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 7674485120582419595272) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 532511) (lf 139648916504600) (lf 532511) (lf 532511)) (node (lf 16980123837) (lf 7895918118056491204636) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 138005219033115) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227999) (lf 9002947931467330224136) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 9445408587055846572052) (lf 1543577607)) (node (lf 3154485291) (lf 819750794189783086) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 7895990176750040891422) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1062934734277804054) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154239499) (lf 3359055) (lf 8560118002699601379364) (lf 3154239499)) (node (lf 64325255864357) (lf 1144037461594194016) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407022094) (lf 7527136365566029725736) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1144045712696983726) (lf 1153059506604736582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851410) (lf 3416479) (lf 9076843027138708570180) (lf 963870386419851410)) (node (lf 35737953443865) (lf 918833285130780696) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101255893) (lf 7822338320538517733428) (lf 15101255893) (lf 15101255893)) (node (lf 16577781975) (lf 7231799291609604079624) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351843) (lf 900827138327379996) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 7822194192156302082076) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 1130512367248523272) (lf 14967038111) (lf 14967038111)) (node (lf 70926889394241) (lf 6789068428839538032652) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208417415) (lf 3522861) (lf 8560181044298291658772) (lf 11208417415)) (node (lf 130303739125901) (lf 1008913530995081268) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 9371765731446508404766) (lf 1663051) (lf 1663051)) (node (lf 1621353597059530792) (lf 1130531060825522212) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 5435924489) (lf 3473751) (lf 8707908128071660404772) (lf 5435924489)) (node (lf 103915996881045) (lf 1144000075715018776) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 9298113868637915480104) (lf 5839167571) (lf 5839167571)) (node (lf 2105553) (lf 1099008061853302892) (lf 2105553) (lf 2105553))) (node (node (lf 221203) (lf 89620801110040) (lf 9076861048134287851600) (lf 221203)) (node (lf 516123) (lf 1008911876090232856) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 7527172407557188288576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023609) (lf 9445471630853560107016) (lf 2023609) (lf 2023609))) (node (node (lf 8412526040113556504708) (lf 1144021518205829148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 8264961085922410414108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876611) (lf 1130511268005314572) (lf 876611) (lf 876611)) (node (lf 17249050849) (lf 8707610877302113878028) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 286725) (lf 17248821441) (lf 7674737324360576057356) (lf 286725)) (node (lf 88859811120685952352403462) (lf 819744752982736926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 8265006121918684200988) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1062934733606715404) (lf 1990885) (lf 1990885))) (node (node (lf 40134925950981) (lf 3522863) (lf 9076734914359372414996) (lf 40134925950981)) (node (lf 103915460010125) (lf 900825489529700416) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 8265006123018195828766) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257833) (lf 1153011673150554139) (lf 15638257833) (lf 15638257833))) (node (node (lf 1543675923) (lf 3440987) (lf 8560118003799113007142) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 819741997224149016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 9372080988917983051816) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1130538762238869612) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 94562496643096) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 963880277192015896) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 9371846814931498893376) (lf 1810587) (lf 1810587)) (node (lf 2105529) (lf 8560036922513145774088) (lf 2105529) (lf 2105529)))) (node (node (node (lf 1597579) (lf 3326217) (lf 9076473702282449567758) (lf 1597579)) (node (lf 57727112241189) (lf 1135014319085289502) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 9298122869240100470812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1130533258372415502) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3440955) (lf 8560117995003019984918) (lf 9597722763)) (node (lf 12819226767) (lf 963880277192015939) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 9371900839435329765406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1130531062167699512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670547) (lf 3260777) (lf 7305793459875714990136) (lf 117108525670547)) (node (lf 101717107957927) (lf 963862685005709336) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916693) (lf 7379508373079091216430) (lf 14295916693) (lf 14295916693)) (node (lf 16443662549) (lf 8559919828922833928200) (lf 16443662549) (lf 16443662549))) (node (node (lf 999886538786652302) (lf 112163272884248) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 1144037459110920216) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 9372081006510169096264) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 9076680864566774104072) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074084997) (lf 3440925) (lf 7305793436785970806798) (lf 11074084997)) (node (lf 128104447402121) (lf 1008913530189774888) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 7379472335485979164702) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1130533258775068692) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907278172292) (lf 3293511) (lf 9076861016248450646038) (lf 774704907278172292)) (node (lf 12282405043) (lf 963886874261880899) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 7379508369780556333096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 1130538759554515012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84022336846697872777953286) (lf 3162487) (lf 8707755023276515573828) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 864786790262095896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134471) (lf 7084369478396991160372) (lf 14430134471) (lf 14430134471)) (node (lf 65428660084791) (lf 6051198663690790535176) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6509797401) (lf 878288799225069596) (lf 6509797401) (lf 6509797401)) (node (lf 16980091053) (lf 6641584557038233780252) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 1130481580922486792) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 9003056017858387312648) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 7305658332095684329492) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 1008901984982138926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 7084360459103108497438) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 1153059503383511062) (lf 16040911047) (lf 16040911047))) (node (node (lf 86871016292486) (lf 3539279) (lf 9002893903664964468772) (lf 86871016292486)) (node (lf 93091568025198314593337364) (lf 774704900767711256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 663629) (lf 7527172394363048755240) (lf 663629) (lf 663629)) (node (lf 17248936145) (lf 1130537660848177232) (lf 17248936145) (lf 17248936145))) (node (node (lf 31337759301653) (lf 3359103) (lf 8781587036667273412678) (lf 31337759301653)) (node (lf 12416639157) (lf 864791188308672536) (lf 12416639157) (lf 12416639157)) (node (lf 1843413) (lf 7822284278442500816950) (lf 1843413) (lf 1843413)) (node (lf 135805995245751) (lf 9076473698983914684424) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078370853) (lf 954870333855924252) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 7527055294175667142684) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 1130534357481406472) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002337) (lf 9076464693983683182604) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 8560226075896518934540) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 878307491057238046) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 7822320292945868685340) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1130538755796418572) (lf 1990887) (lf 1990887))) (node (node (lf 40134926082057) (lf 3506485) (lf 9445831925420820168724) (lf 40134926082057)) (node (lf 61026049810471) (lf 954868679756505152) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 7822320294045380313118) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908905) (lf 1130512369261789222) (lf 1908905) (lf 1908905))) (node (node (lf 12013707411) (lf 3318163) (lf 8707745999584586399782) (lf 12013707411)) (node (lf 31339772796967) (lf 954849988058529816) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 8264961094718503436332) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1153059509289091182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386137229) (lf 107214061027352) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056381) (lf 954875276826345496) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 9371864829330008408128) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 7231952413996934955016) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3522833) (lf 7305649321597894688782) (lf 1089541)) (node (lf 31338833158153) (lf 878296496611885096) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 6420223629252828135454) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 1130538755930636302) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3375425) (lf 8707745990788493377558) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1135017065582231619) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 9298167906335885885470) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845393964) (lf 1130538758749208632) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 810733704834072708) (lf 3244397) (lf 7674737348549831868472) (lf 810733704834072708)) (node (lf 135802102669479) (lf 783720896249823256) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295802005) (lf 8264961095818015064110) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 9076428662987640897544) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080612377) (lf 117660831105048) (lf 2080612377) (lf 2080612377)) (node (lf 8389107765) (lf 6420178592157042720796) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 9372081019704308629600) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 8707754990291166740488) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 6789077440436839301140) (lf 13221601413)) (node (lf 101716168319113) (lf 1144021519011135528) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 8264916051025648255006) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 1153059503249293332) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 3457353) (lf 8560036937906308562980) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 1144030862041055299) (lf 16308953267) (lf 16308953267)) (node (lf 7449698375) (lf 7084369471799921393704) (lf 7449698375) (lf 7449698375)) (node (lf 8523735087) (lf 1130531063107223622) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546408279848181766) (lf 3309943) (lf 8560226106682844512324) (lf 84023517546408279848181766)) (node (lf 31339772813337) (lf 963865983540641816) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038103) (lf 7379562419573154644020) (lf 14967038103) (lf 14967038103)) (node (lf 13798732086116386390070) (lf 7674512142180183867400) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 794649) (lf 783715955829489692) (lf 794649) (lf 794649)) (node (lf 8523358271) (lf 7822176177757792567324) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 1130485978969063432) (lf 1040479) (lf 1040479)) (node (lf 9445881521099733975230) (lf 9076861008551869251592) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3408169) (lf 7674674278363839266836) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 864790088998453300) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638012101) (lf 9371756724247253647390) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 1130511269615927332) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739465) (lf 3424597) (lf 9445624768634053771300) (lf 1006739465)) (node (lf 99517816152213) (lf 864776894657298456) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 9298059825442386935848) (lf 5436448841) (lf 5436448841)) (node (lf 15906709713) (lf 1130533264412213352) (lf 15906709713) (lf 15906709713))) (node (node (lf 1677893641) (lf 3473791) (lf 8707908146763358076998) (lf 1677893641)) (node (lf 12953526453) (lf 1008906378532012056) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 8265042165009354391606) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 7305649318299359805448) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517145063557) (lf 1008892084880957468) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 7379508363183486566428) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 698136016963354636) (lf 843877) (lf 843877)) (node (lf 17249067201) (lf 7231862344203410636812) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 9445669791436188024844) (lf 1335429)) (node (lf 6715398561535624495238) (lf 918821190502998046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943860034904130) (lf 7896125283639350624284) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 738668412469018638) (lf 1925315) (lf 1925315))) (node (node (lf 92368171745412) (lf 3424567) (lf 7305649325995941199894) (lf 92368171745412)) (node (lf 11142328842320922066958) (lf 1008913531800387648) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 9371846796239801221150) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1130533259983028262) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 9076689888258703278118) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 1144001175226662936) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995510293) (lf 7527172396562072010796) (lf 51132995510293) (lf 51132995510293)) (node (lf 64329148440629) (lf 5239505895649074839560) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 990895282651873420) (lf 100060054863896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 1144026463994478616) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 9371900858127027437632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 8707691939896383438856) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 9002749776382260445198) (lf 4630585349)) (node (lf 10920724715757726105608) (lf 900827139132686376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8486466154191170060422) (lf 7527028273677414498334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1130493676355878932) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167620109) (lf 3178821) (lf 9076689879462610255894) (lf 5167620109)) (node (lf 1581231) (lf 954875276826345539) (lf 1581231) (lf 1581231)) (node (lf 130306960629957) (lf 7084324435803647606824) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726061) (lf 936856480001851419) (lf 15906726061) (lf 15906726061))) (node (node (lf 954862087519248516) (lf 3482023) (lf 8781587028970692018232) (lf 954862087519248516)) (node (lf 135801968418967) (lf 918828887084204056) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 8265006131814288850990) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 6124958618387998687240) (lf 16443416757) (lf 16443416757))) (node (node (lf 253977) (lf 138549404860440) (lf 253977) (lf 253977)) (node (lf 12953559221) (lf 7379409283991684235292) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 137999849668635) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 8560226073697495678984) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 8559964871516177481748) (lf 7231862348606289805445)) (node (lf 15637749897) (lf 1008900880973979692) (lf 15637749897) (lf 15637749897)) (node (lf 114912455614661) (lf 7379481342685233922078) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 1130512368188047382) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154370575) (lf 3457357) (lf 7231952429390097743908) (lf 3154370575)) (node (lf 31339638579237) (lf 1144031961552699459) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322848423588385046542) (lf 8264961092519480180776) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114718439) (lf 1130537660177088582) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532423) (lf 3219847) (lf 9076734940747651481668) (lf 118208171532423)) (node (lf 35737953542185) (lf 819754091852234776) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 9298023803242437673012) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783975) (lf 6051207670890045292552) (lf 17114783975) (lf 17114783975))) (node (node (lf 319523) (lf 878307490923020316) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 7084324429206577840156) (lf 4228243487) (lf 4228243487)) (node (lf 17114603743) (lf 882780298318929928) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841377) (lf 7674485122781442850828) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10134610055) (lf 3440941) (lf 8560172037099036901396) (lf 10134610055)) (node (lf 11611234469) (lf 963869282075697204) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035209) (lf 7822239229252087496734) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059760168) (lf 936838892849070116) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 5435940873) (lf 3359063) (lf 9002947946860493013028) (lf 5435940873)) (node (lf 101716973625493) (lf 963856087935844376) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 8265060171711282511912) (lf 15101206729) (lf 15101206729)) (node (lf 1941713) (lf 1153059508886437992) (lf 1941713) (lf 1941713))) (node (node (lf 10330428896601853558792) (lf 89620666875928) (lf 8707908152260916215888) (lf 10330428896601853558792)) (node (lf 499739) (lf 918839882200645656) (lf 499739) (lf 499739)) (node (lf 778315) (lf 9298122883533751631926) (lf 778315) (lf 778315)) (node (lf 16577896633) (lf 8781388844198808289288) (lf 16577896633) (lf 16577896633))) (node (node (lf 8412526040113757855906) (lf 1135014318951071772) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705601592) (lf 7379517370382741323804) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 1130494775330652172) (lf 942183) (lf 942183)) (node (lf 2105597) (lf 9445471633052583362572) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 6051207674188580175886) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1008895937332641822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 7896161312436369653788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1130512367651176462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109962438189190) (lf 3211577) (lf 7305658333195195957270) (lf 109962438189190)) (node (lf 11745452175) (lf 1144019866924638272) (lf 11745452175) (lf 11745452175)) (node (lf 100344237589254090412032012) (lf 9371864810638310735902) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1153059504457252902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 3342691) (lf 9445669805729839185958) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 819747494782369816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 8265096202707324796972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936101522781667380) (lf 6789032397843495747592) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 86441664369572064459407374) (lf 109962102112280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 1008923970718318616) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 9298167925027583557696) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558125) (lf 8560172030501967134728) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 8560036925811680657422) (lf 4630683653)) (node (lf 11342766217) (lf 954870334661230632) (lf 11342766217) (lf 11342766217)) (node (lf 57729259987013) (lf 9297915704756752678942) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1130512368053829652) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093899) (lf 3293509) (lf 9076734915458884042774) (lf 112710479093899)) (node (lf 1581225) (lf 1008918479804039244) (lf 1581225) (lf 1581225)) (node (lf 8117504253868195217548) (lf 7084333443002902364200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 1130533261996294212) (lf 16980484301) (lf 16980484301))) (node (node (lf 47832447000599) (lf 3228021) (lf 9076843020541638803512) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 1135001672419213336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 8265096203806836424750) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298262528114529304756) (lf 8559928836122088685576) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 794655) (lf 139646432993304) (lf 794655) (lf 794655)) (node (lf 12685058221) (lf 8264852999531353325596) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 140754333728795) (lf 16980353181) (lf 16980353181)) (node (lf 69826975227967) (lf 9076734907762302648328) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 6789140490831622602772) (lf 2617319431)) (node (lf 11745468587) (lf 864786790463569966) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 8264925058224903012382) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 1130533258909286422) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154370575) (lf 3408207) (lf 9076626836764408348708) (lf 3154370575)) (node (lf 64325255864341) (lf 1144037459110920259) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879004368910) (lf 7822284270745919422504) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040960233) (lf 1130531063778312272) (lf 16040960233) (lf 16040960233))) (node (node (lf 963870385950048390) (lf 3441021) (lf 9445777908613570691140) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 963869282075574296) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430150857) (lf 8265096207105371308084) (lf 14430150857) (lf 14430150857)) (node (lf 16577781943) (lf 7305586267904576503816) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 918820090991370268) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 7895981168451274506268) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 1130517864806744072) (lf 17114587295) (lf 17114587295)) (node (lf 1729453183866765376) (lf 7231790286609372577804) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 8707754996888236507156) (lf 13355901063)) (node (lf 11611185293) (lf 864791188510081078) (lf 11611185293) (lf 11611185293)) (node (lf 630859) (lf 7379562407478526738462) (lf 630859) (lf 630859)) (node (lf 1621353596925313064) (lf 1062939682415673380) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 663565) (lf 3490135) (lf 8781695104366632828964) (lf 663565)) (node (lf 134702322458773) (lf 756691601501437976) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718232147) (lf 8265105207707556298792) (lf 7718232147) (lf 7718232147)) (node (lf 1153052362330144976) (lf 1130537662727225452) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 221195) (lf 86865915133976) (lf 8781713156148537688168) (lf 221195)) (node (lf 417835) (lf 1135012667535654936) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 7822320312737077985344) (lf 1827037) (lf 1827037)) (node (lf 2105589) (lf 6789149491433807593480) (lf 2105589) (lf 2105589))) (node (node (lf 30239724216359) (lf 756694358199435294) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 7379562406379015110684) (lf 565315) (lf 565315)) (node (lf 942147) (lf 1130512367516958732) (lf 942147) (lf 942147)) (node (lf 17249050817) (lf 9445480640251838119948) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 155655) (lf 17248821441) (lf 8707754992490189996044) (lf 155655)) (node (lf 100617059377319) (lf 819741998096760862) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 9298023790048298139676) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1130533258238197772) (lf 1876163) (lf 1876163))) (node (node (lf 2751668233) (lf 3375413) (lf 8707908119275567382548) (lf 2751668233)) (node (lf 130303739076749) (lf 900825483422752832) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 9298023791147809767454) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 1153059504323035172) (lf 1908965) (lf 1908965))) (node (node (lf 5570224147) (lf 3473755) (lf 8707691956389057855526) (lf 5570224147)) (node (lf 9002857884217955877012) (lf 864777994168942616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 8264925065921484406828) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 1153059509154873452) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 107213926793240) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 1008916274136809496) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 7896125303430559924288) (lf 1827027) (lf 1827027)) (node (lf 1908921) (lf 8707610875103090622472) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1335443) (lf 3375377) (lf 6125057700878335901710) (lf 1335443)) (node (lf 31338833174537) (lf 1144001175226966046) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 9298167905236374257692) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1071941932995690510) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3473723) (lf 7305793441184017317910) (lf 11476770955)) (node (lf 16040452239) (lf 1008916274136809539) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082885) (lf 8265105202209998159902) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590604) (lf 1130533261190987832) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 99516339626117) (lf 3309929) (lf 7674728341350577111096) (lf 99516339626117)) (node (lf 101717107957911) (lf 1008898681950502936) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 8264952088618760306734) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662517) (lf 8707493781512778776584) (lf 16443662517) (lf 16443662517))) (node (node (lf 999903581552459926) (lf 116559171977240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389140541) (lf 1144052852273938456) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 9371954907919625748556) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672121417788) (lf 9445615746041636225032) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 8560226076996030562318) (lf 13221568645)) (node (lf 12416524453) (lf 1134999473395925027) (lf 12416524453) (lf 12416524453)) (node (lf 57729796874309) (lf 7527046288075924013086) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455))) (node (node (lf 918820095354028164) (lf 3342663) (lf 6789149506826970382372) (lf 918820095354028164)) (node (lf 12148170899) (lf 1008922871206674499) (lf 12148170899) (lf 12148170899)) (node (lf 7449747527) (lf 7527082322370501181480) (lf 7449747527) (lf 7449747527)) (node (lf 1957999) (lf 1153029265336860699) (lf 1957999) (lf 1957999))) (node (node (lf 84023517438318590189256710) (lf 3211639) (lf 9002902928456405270596) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 900815587817930776) (lf 1515577) (lf 1515577)) (node (lf 16577650899) (lf 7527091336166825705524) (lf 16577650899) (lf 16577650899)) (node (lf 69826975162423) (lf 6789068426640514777096) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 532509) (lf 878294296783290396) (lf 532509) (lf 532509)) (node (lf 16980091037) (lf 7084306414808068325404) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 698139315229851656) (lf 778327) (lf 778327)) (node (lf 140204310388959) (lf 9076842994153359736840) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 9002758786880050085908) (lf 2617434119)) (node (lf 1417261) (lf 1008901980485607470) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 7379508364282998194206) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 747687700647411739) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667109314694) (lf 3162451) (lf 7674737337554715590692) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 783712100156669976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 7822320299542938452008) (lf 6510223433) (lf 6510223433)) (node (lf 2105583) (lf 1130538760359821392) (lf 2105583) (lf 2105583))) (node (node (lf 1677910025) (lf 3383707) (lf 9002947965552190685254) (lf 1677910025)) (node (lf 12953526455) (lf 900819985864507416) (lf 12953526455) (lf 12953526455)) (node (lf 1745097) (lf 8265006136212335362102) (lf 1745097) (lf 1745097)) (node (lf 140204310323415) (lf 6125057697579801018376) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274378863047984037892) (lf 963856087936163868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 7895990175650529263644) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 1130537656016338952) (lf 15101305041) (lf 15101305041)) (node (lf 141304359002305) (lf 9445399575458545303564) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8707800028486463782924) (lf 1106053)) (node (lf 100617059360903) (lf 900809546275553310) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 8265042150715703230492) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1153059502712422412) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 3522869) (lf 6125057705276382412822) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 963875879145463872) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140421) (lf 7896107270340352737310) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638012073) (lf 1130517866820010022) (lf 15638012073) (lf 15638012073))) (node (node (lf 14161191059) (lf 3375457) (lf 9002893904764476096550) (lf 14161191059)) (node (lf 31339772698647) (lf 963857187447488536) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 7379562415175108132908) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 1130538762775740532) (lf 2007157) (lf 2007157))) (node (node (lf 846763051944411276) (lf 98966985670680) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 963882476215304216) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 7896161332227578953792) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 7305739390291907379208) (lf 1040507) (lf 1040507)))) (node (node (node (lf 872488965) (lf 3522835) (lf 7674584203072756809742) (lf 872488965)) (node (lf 57728185999397) (lf 864783491727163427) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789314) (lf 6641584558137745408030) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 1153059502846640142) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 9076680872263355498518) (lf 7453250302387237781643)) (node (lf 1433773) (lf 1135017070347386952) (lf 1433773) (lf 1433773)) (node (lf 130305886871693) (lf 9371954882630858309662) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944442740780) (lf 1153059505665212472) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 954848892909928580) (lf 3260781) (lf 8560181064089500958776) (lf 954848892909928580)) (node (lf 135802102669463) (lf 819749693805658136) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416725) (lf 9371765740242601426990) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 9445363544462503018504) (lf 16980549845) (lf 16980549845))) (node (node (lf 253981) (lf 123156241842200) (lf 253981) (lf 253981)) (node (lf 4094009373) (lf 6641539521041959993372) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 137997836312584) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 9002902895471056437256) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 7231799298206673846292) (lf 11074183301)) (node (lf 128104447385737) (lf 900827139401121836) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101424440460528091144) (lf 9297933719155262193694) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047274535) (lf 1130494776001740822) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707908) (lf 3375437) (lf 8707610890496253411364) (lf 918828892453707908)) (node (lf 16308920467) (lf 1008923970718318659) (lf 16308920467) (lf 16308920467)) (node (lf 7449862215) (lf 7379517376979811090472) (lf 7449862215) (lf 7449862215)) (node (lf 13503584176538450182190) (lf 1062958374113345606) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 100615985488019) (lf 3342711) (lf 8707800059272789360708) (lf 100615985488019)) (node (lf 35737953558569) (lf 1008901980485435416) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577650887) (lf 7822284277342989189172) (lf 16577650887) (lf 16577650887)) (node (lf 13798700558169410289718) (lf 8559955857719852957704) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6510092313) (lf 810737553593761820) (lf 6510092313) (lf 6510092313)) (node (lf 4228309039) (lf 8264898035527627112476) (lf 4228309039) (lf 4228309039)) (node (lf 778271) (lf 1130493675550572552) (lf 778271) (lf 778271)) (node (lf 9445881521099197104318) (lf 5534662810227242549260) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3424553) (lf 8560117993903508357140) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 900818886352986164) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490495625) (lf 7084369466302363254814) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266164902) (lf 891802896575283236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 122893) (lf 3473749) (lf 8560226089090658467876) (lf 122893)) (node (lf 134702322573461) (lf 900805692213133336) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 9371846801737359360040) (lf 6510223437) (lf 6510223437)) (node (lf 1941737) (lf 1130534363923857512) (lf 1941737) (lf 1941737))) (node (node (lf 3825410069) (lf 3506559) (lf 9076843028238220197958) (lf 3825410069)) (node (lf 12416622761) (lf 1135007169977434136) (lf 12416622761) (lf 12416622761)) (node (lf 761939) (lf 7896125297933001785398) (lf 761939) (lf 761939)) (node (lf 17249001717) (lf 7674584199774221926408) (lf 17249001717) (lf 17249001717))) (node (node (lf 125906229469349) (lf 1008913529384468508) (lf 125906229469349) (lf 125906229469349)) (node (lf 9371810785588483047582) (lf 7527082315773431414812) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 1130481581190922252) (lf 876645) (lf 876645)) (node (lf 17249067233) (lf 7674584201973245181964) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8707908114877520871436) (lf 1597573)) (node (lf 8486322024707362447522) (lf 954852741804097566) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 8265060165114212745244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1130494775464869902) (lf 1925283) (lf 1925283))) (node (node (lf 109960357789828) (lf 3506487) (lf 7674584207470803320854) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 1135012670153392192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468997) (lf 7896125284738862252062) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 1130534359494672422) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3514795) (lf 9445624769733565399078) (lf 1220629)) (node (lf 65424633159703) (lf 774711497837576216) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 7822338316140471222316) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 5460866824533992112136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117414155484147122316) (lf 105564055535640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 1008922871206674456) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 8265105220901695832128) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 9002839845076273135624) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3211543) (lf 9076536752677232869390) (lf 2483134469)) (node (lf 11342766245) (lf 918826688060915747) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 7822176178857304195102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1130494775867523092) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167751181) (lf 3195205) (lf 8560226081394077073430) (lf 5167751181)) (node (lf 12953428137) (lf 954875284275494988) (lf 12953428137) (lf 12953428137)) (node (lf 121509793800333) (lf 7379472340983537303592) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 1130517868833275972) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 3424627) (lf 9076734934150581715000) (lf 1237015)) (node (lf 105015642742935) (lf 954857684640038936) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 9371810776238875213870) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 6789041405042750504968) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4362330137) (lf 138546787147800) (lf 4362330137) (lf 4362330137)) (node (lf 12953559213) (lf 7526983236581629083676) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 138002668584987) (lf 14832803997) (lf 14832803997)) (node (lf 70927023792239) (lf 8707800026287440527368) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1105927) (lf 3178789) (lf 8781325800401094754324) (lf 1105927)) (node (lf 8560118005452542083208) (lf 1008913530458210348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512069) (lf 7527055295275178770462) (lf 13490512069) (lf 13490512069)) (node (lf 7986798631) (lf 1130517865746268182) (lf 7986798631) (lf 7986798631))) (node (node (lf 253967) (lf 3490125) (lf 7305739405685070168100) (lf 253967)) (node (lf 31339638579221) (lf 1135030259721961539) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920481182422974478) (lf 9371765736944066543656) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16040911023) (lf 1107994367903711259) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 3375485) (lf 9445669822222513602628) (lf 118209782210711)) (node (lf 35737953542169) (lf 864790088797028376) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 7822320306140008218676) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 6124994647185017716744) (lf 17114783959) (lf 17114783959))) (node (node (lf 352291) (lf 900809546141335580) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 7379472334386467536924) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 1130511267736879112) (lf 15101321375) (lf 15101321375)) (node (lf 70927023841345) (lf 5534689831825006821388) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 9076680871163843870740) (lf 11208351879)) (node (lf 11611234445) (lf 1008905283517022260) (lf 11611234445) (lf 11611234445)) (node (lf 15638012041) (lf 8264961087021922041886) (lf 15638012041) (lf 15638012041)) (node (lf 13282128667113555558440) (lf 936838890701586468) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 663567) (lf 3408215) (lf 9076734923155465437220) (lf 663567)) (node (lf 134702591025317) (lf 1008892084880637976) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 9298077839840896450600) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105577) (lf 1071986464089030764) (lf 2105577) (lf 2105577))) (node (node (lf 237595) (lf 85766403489816) (lf 9076843033735778336848) (lf 237595)) (node (lf 516147) (lf 954868679756480536) (lf 516147) (lf 516147)) (node (lf 680011) (lf 9371909859828724056118) (lf 680011) (lf 680011)) (node (lf 2105591) (lf 9002749773083725561864) (lf 2105591) (lf 2105591))) (node (node (lf 8412490009117514285188) (lf 1144003926019784732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575609) (lf 7527091322972686172188) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 1130504670935449612) (lf 843843) (lf 843843)) (node (lf 17249050849) (lf 7231871351402665394188) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 6124994650483552600078) (lf 1597575)) (node (lf 1384489) (lf 1008893184392585246) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 8265096193911231774748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130517865209397262) (lf 1876069) (lf 1876069))) (node (node (lf 109962438189188) (lf 3277113) (lf 7231952421693516349462) (lf 109962438189188)) (node (lf 12819226791) (lf 1144021520621748288) (lf 12819226791) (lf 12819226791)) (node (lf 100344827885064449117683724) (lf 7896161313535881281566) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 1130511270958104632) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3178857) (lf 8707908129171172032550) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 864783491727163416) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308434414017740820) (lf 8265105209906579554348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13724904574675183108148) (lf 7231754255613330292744) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 105014031999119) (lf 109964249595928) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056347) (lf 1135024762163740696) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 9371954901322555981888) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366109) (lf 8707745983091911983112) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 9076545759876487626766) (lf 4630814725)) (node (lf 15637749927) (lf 1008898681950502947) (lf 15637749927) (lf 15637749927)) (node (lf 40136939708425) (lf 9371702681051725103134) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1130517865612050452) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3342661) (lf 9445669796933746163734) (lf 95118293049477)) (node (lf 105564794618024) (lf 1135019264605519939) (lf 105564794618024) (lf 105564794618024)) (node (lf 8707800064226900869260) (lf 8264925063722461151272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 1130534361507938372) (lf 16980484269) (lf 16980484269))) (node (node (lf 47830836371475) (lf 3277173) (lf 9076861034940148318264) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 1144008871808172056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 8265105211006091182126) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 8781289765007005958152) (lf 2023543) (lf 2023543))) (node (node (lf 6510092319) (lf 139651063988248) (lf 6510092319) (lf 6510092319)) (node (lf 12685058205) (lf 9297870667660967264284) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 698134917183275016) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 9445669789237164769288) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 7305649324896429572116) (lf 4764803079)) (node (lf 11611234443) (lf 918829986596020270) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 9297942726354516951070) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1130534358420930582) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3440975) (lf 7305793448880598712356) (lf 96217938911371)) (node (lf 64324987297813) (lf 1144052852273938499) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 8265006128515753967656) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 1062963871671484496) (lf 1958125) (lf 1958125))) (node (node (lf 963870386419851398) (lf 3473789) (lf 9076861041537218084932) (lf 963870386419851398)) (node (lf 11511056563710617518104) (lf 1008905279020367896) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1761493) (lf 8265105214304626065460) (lf 1761493) (lf 1761493)) (node (lf 16577650871) (lf 7674521149379438624776) (lf 16577650871) (lf 16577650871))) (node (node (lf 1400995) (lf 918841536836894748) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 8264916049926136627228) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1130531058946473992) (lf 1843297) (lf 1843297)) (node (lf 1729453183732547648) (lf 7305577262904345001996) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 9076689878363098628116) (lf 13356032135)) (node (lf 15906218149) (lf 954863182198366262) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 7527136360068471586846) (lf 15772262603) (lf 15772262603)) (node (lf 1908967) (lf 1130534359360454692) (lf 1908967) (lf 1908967))) (node (node (lf 663561) (lf 3539287) (lf 9445777891021384646692) (lf 663561)) (node (lf 6936804533563976614036) (lf 774706000279355416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102158438002440724053245970) (lf 9298122875837170237480) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913395) (lf 1108015258624950299) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 107212987154456) (lf 9076861061328427384936) (lf 1286299)) (node (lf 417819) (lf 1144019866924613656) (lf 417819) (lf 417819)) (node (lf 1810643) (lf 7896107289032050409536) (lf 1810643) (lf 1810643)) (node (lf 2007273) (lf 7231871349203642138632) (lf 2007273) (lf 2007273))) (node (node (lf 88859811120685952419553314) (lf 774708756708950046) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 7527136358968959959068) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 936825696562053132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224555201) (lf 7674674273965792755724) (lf 141304224555201) (lf 141304224555201)))))))
set_option maxRecDepth 524288 in
private def p33863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48aa4b8c40512e14b5602d814b0006023a969c31725754b4645589290ce94b3e21c84570cf2189487052cd806600bc7f752cba556230a964c6550a7610aa963d28d00be4b1649392c3811e4b064868822a57f01bc04d43438cd201cc21a434186820e3c1a152bd808249ba90ec1d324394aee0ea92b0a5730754188822904064ade91b867aa56b154421a52b3801e0562958c64f00ce080a957c407085d4ab60ea810502ca0c3c101814b10ca4aae4998838861301e4219430586120e1c18251cb80fe472a954c54f085d4a9e2ff874b123625544a352a5a54a1f6c3ec8d04a54b34043eb8d0282bf010404a80190191056e0af801b02b54a8e32586230dfe19cc48f8953128a1d32950c1db009607ca94fc35906960d545b2529d821604b294dc021017a465a94cc5af09ea4a5e3fd85eaa52b0e341c287e50f9d4a4e3c685a5016e486c35282712523257c43bc93510ed4a3e0c8810b232d21ee459887aa51b193433c528b84b60a5a944c64503f54a1e05280c483530e2c1c285d703514a1605b900ea5070f941f4821c941328244cb81bb12f528260da81cb14114a061f1833aa4ff042c0ac527d923e254c93dc86101b2080293cc8d112b623728cac2970f1e465293bc8ab12514446326864f2221079e0e9803704d6079a93ac10b026549ce05280e6a4e30294071526f814a03228d4c1812352165292ec1810afa4972936c1dd24d719ac10e49af935e07440e68996935f2a440e589aea4c748549315269863a499e4b5889592a22252932c4050c8210942db85310325498e9308af7035e2c42930c1b503822ef292fc5b703253216642925f03a206f4583525f990a2c440dd8b7a990b06d40e681cb1909497607381a8832b05fc0ca4c05980a496e0e881cd24b307245765257a4ae072c0dd81c715c1495e92b8aed035e2c1a92bc1b503822eca92ac0a5018d494e0c2817f018d4946490924f92aa24ea072c0a501c949360ef825f0055492e1888202a493007430e524787fe01ac215493f926624fa922c2c50741490e07b8f3ca4830144097523f83ba199c30e5113a2263eac0358f84a227017402f9112a47b03ac40f523b82261524285523992aa208291bc0eb123d48d600d802101c948ce22684411bb548c675582d91c9148be28c922d92ba23b64a888eca45710142378047084548a630e87970e121652913c3cb07e948961fe8416a447254c46052218622333a826c1d303cd1e8e3c687a29c6301bc04b4dcb82da059c0b9904c9b8f38c46e581611b8d38c60b681671c611c163cb8704a43f0ff43128447082d1c163828594a43b0b64313803b03d11cee1ae886112a6226a39bc73b0f5d033e2ee83ed0f9d032e0658011019d1ca639b87290c39486e1d886a50f4d069e0c081a68f631e541f085d50fe61f3433183bb0b5e1ec43498134894b175490d449f893e15c4252521b8f2a1fcc90cc3e10f9d485e40b884ea42b07340e481bd15c130166028af7038e2dea602c1c103963012381c5b90f6104d63c987af0f621c0c31d861c826304c40098134849b076c022864305ee09340fc5213962e2b8c1e1818e813f027c007809ca42301bc04e480f80a2107a406c00d101e2032907c6990909483605484ab0191482e03e84070aae19a421b52098c6e1072121c1dd0656090c10d52078c4e079a902c1dd240920ce2038832a40b08ec195821aa4070f9c8df520183ba198411f8218a3ff192433d51fd8e9e17c433c51fb859a0e828fcc2c5067947de0288132913b216444e51f592a6247a8f9c10b02b947c63ca87d0913f24cc44f51e9880e47a225ac63d096a10724a0d1ef0cf124c64a989309027204c4a04e279c52389c2ca51ef90b224828f6c64500a6108242cc95510b147ae1a48b1aa3d3154422e8430a3cf197c8f048338aa2117421a4815902a20ca057c185015d479614f829b0741478e2038430a3c3101c21951df880e477a8c9c4d510322142470d19311c1477e3368432a3bb19ac10d51db83ba08728c3c5b1230d049609481250055476633491d7880e10da8eac40723a719b421b51c382fe470a8e8c1dd0cda08728e0c5010a6525260bf91c091b7259c46d4831926620c2496c9491259223e2d684bc903b20744474973929225ca8e7c7930f6147364aa88b6a39719b410d51c9925a252445c48f592ce23d240cc81911c121ce4ad8872a38f256448848fd922e23f240bc81711f1471647e8917112d46d60bf91b4a38716ec8e0c3b90329030e2dd80c2a36b16f48da51bf8f2a1f2a8dec0090002189420b91bb8cf246e645b8955124146de0c0818501c946d61e38194a367222c4a8895ca3630d141cb82aca35f03040ca51ad83be07841d0484392b6210a415d19b07e9206e40d882aa35703840d451a98226069a8d3c8af1113256c44451a58812102c2ca51a389f614728d0c4fb0a81467e03e8432a33b0b1412e83bd0741466e4ac88aea333072c0e38aeea32f06540c883bf026525c632084229233215c075c95310c103a6074801901d522c64b883f5103a22c2442c81d1109202e40589190bfd46568c787c2a32724d44b65191852e463e4b68881926a220243ec96710f94636085802aa31706040d4495992b625628c4c96f10a7245c429496592ce2592061c17f0186461e1e181949093206c424419382fe064a8c2c47f0975) (ReplayFast.packedGroup 6 0x17c3358835263e087497fc2a105464bfa98fc09d25d34ba414048358616081c973891f12a620d40a2819901ae03a481752e7880a0274326928d25ce187c98f90f0a6b73dbc84b809d00be0ffc41288ab118e24a496490f7251a188c9acc77321e947f6494894f23f94d5e412883b25a94d5695c90ca854b0a9404744378cd2101c21b51d380ae01748e990caa6a701f42185351813a01fc97590cb25ea43d2993c05d264e0774865443780fe10da99fc57b11f323e44a88904a64f017402d90cb212e0cac8e55315904a22ac985c9290cf54c1e311928ca5f319ac98352ada0c200c40b6808ea4ef192c9675239904a49dc33b50ef813a11141ff850d0a5a4c548708035083248e4047409d813a1e1c877519f90d217fc455891c88c301f423045258a4a16524a2d19f212d226e203807d0aae10d2219c06725590a7e2038432813b0a7c877865f013a10e4203889b086701cc219489b928a432c86c829f21de3dbc97c807d212e0c3c0b5932721ee089c02e924b10c2254c44d835f0f064c2a993c77921dd4c06113805d0cae4cfa97cc29f013a10e48f390ee928b43bc14f865f080e027421c8944a5bb101c4a2c07f08650a7e14f92dd1ede439c036902f128a43ba96ec29f00ae003c00f90e7013a10e4877843f21c21e1c3bc877f0c6e4ac421190d921ee43d483083050abe05c416e911116ba432c29d807b212d44460b882dd0e7524ae4aa892a853f43bc3c3829e928b1b8c96e429fa1b2439c04e843921de1de43c1877f053e3dbc12a934f20c24444870877f21ea0b74873877921ee195498090cb06221de487b877f21ea1bfc3e5893912a6251497c9326a223011c04d47cb8c5e145c38f429fa1ea43dc86c809d21de017c21f90e125624184182817105ba1cec14f90ca8e77089c188873b24950a7e87c90f7013a43bc73c9111240208fc879829f0f6e1f2c0458ccaa69f010c04d52b18c6e4ac29a6c8690e3e22ac4a1531980d64c629a5c7ef25cb17542f552b18a5a4ac2450c96711420e0a04ec09d25ca01cc7b780790c25253618b894ca6934c5491590e0a5cb43bc04e878725c94cf60cc80e8a5cb4b9403780712196436484b830f08ee1de499e52e5a1ce3dbc97290d907fe015c84b87790efe43dc87a86550a760c4c96486ff129948f60b5923ca59714ec18992caa47b089c047923d26894d1e03b8612a68b0c3c97e44598086025a04ec4591ede43bc12a847701394d0e203865f08ca10ca9a0c1dd23954cfe92586ff0e9e4c4c434533d86824cee0b48b66a673418486c90f5060a0b745ac5337880a108a99ac16f20c14c6697e924b06164c6487b53338b6e0642998c9531069116622c90eea65f0c3c101531f8972109298dc405009a4c6a2f9c5f30be217b429d92c906262536462894d0e9d4c56296852f262a438214ec29d07410bce17982eb074111663c3845921b2089c98f52f98f061de43bf90f921ee43d43db86ff0e99116697c84590f0e4362993c6e321e54be602e8059264e432a22cd2f921ce1164997808f10462434433877921ee492c98fd31f2195492e0ea924aa5f3017c3bc90f7263e432c18892fd10c2254c40f92f8a65f05ac2309096a65b1a44355532b820a052a994c0f91fdd118632f840708c1116632f8407006a1162230c46125694c9e817932585424802991c60f0c2200aa990c28b01cd4bbe1ff831725924bf497788c4a63f480498ec2a10c254c6e25c8420896f12dc2568594a633154c0ae52f9a5f24c5e0b9808e84f30a7413c80ab04c94c5631790f4a62722ac4a7491b92aa246c2ff494d921a2532988c1dd0435204e40988bca61f254c4a2493b92761c6a986c16d20c14c2e1f990f8a613075402e924b8cae492a983c32d04354c161fe803508314c06873930124014ac620292b088b3438422c8432a47348e445b530383aa195c18b8202a603444415092ffa1e6134481752b180a24ac297ec1d50cb2080a121c66104854be6016803500624184870852d080a18dc958c46d08454446151920085030a04888843925623dbc03890cb25f6436411492d721ea01c4865806f212e003c00d830f02d24bd495d906110c214b44a9813311360b4c1ae52b181e61114817807921cd4446140805725623dbc039807100da432c888902f25f2087c237809ea5f34be493d52fb84a2027a958c0f3205e01dc03c80752196444411592b125f3254c48f8676a563075484b886125624b4c18790f70ef6436297bc3ed0bba069a93dc1d524f54b469688868a5eb0c3c16e873b25754bae007801f0c8249f629584228503015c870927d1ede00d422580f3205e01dc03c807521964444873909704564bac0b392c484ef0a0413b83a0a5e7003c00d92f18a5e0be409952ef921a219a93ec05721c201cc8738071222201bc84b90cb00da40bc93e822921b210f41fe877b21ee4b2446292e1a5c219ca976c589097549f60ea927d25d710f433c52e9801e006431090f10c4a0a0c87084b901914b9e3108678a5cb01d4309c0f3205d1536331876d0c261b6a2a4c54d0a921652971d2df0cf14b864868926a5bf488c48f52dd89a243ca152c03120c2042c01a90e1080a4b340168e791cea03cc81780a5005607840ef92db0742067c1529270a5b70a040c69286a5b3039481751df80fe477a965d2c92596052a96bc6410a56)) (q (ReplayFast.packedGroup 6 0x2748738f6f000608ac86581dd0466436410f842325b2425a211cf6f02ce10bc7b7809d0006439c32683ff088a108c29a842b118624cc41c822b2196087c309853503ba0a8410a830b267a0532211c09d1ede439c001822b2196077411990d9043e4b6404e8f6f000608ac8659347212e3dbc0b384228437077410d8219064a4792211cf6f013a000c11990d90846418487383ff088a087c11590cb050243dc96488c3126620e429d81dd0ce239d44d68b8508f214b402888eb04320854300830b084a052c081802b025e24a62dd929a91d7439c04e8f6f000608ac97f90ca8847108c217c09d1ede000c11593472195108e7b78163020a0274873844507fe000c11590cb03ba08cc86c821f050243dc964853b118624cc41c814b061648f2140c1dd25f1000e7b7809d000610e4225844521c2439c202828100ae017402d90cb212e19b495a42819ede0274001844b21c2101422290e7087223ac140852d00a2108c30f86010c8243d421785350a9e154487b90970c9624a4877c6ff0e9e252c49989250ce90a067b7809d0006112c870844521ce10e41408551080a4d4a140cf6f20c223ac04e8003088a439c21c9097020a058c14085350a9e43dc494814b107224cc43292bb23be432a140c09d1ede000c22590e1087243bc97590f50c460a02877c09d1ede000c22290e70872112c87084050861251633492a891d73dbc04e800308964384202844521ce10e4475852d00a2108c30089451ede0274001844b21c21014475852d08720144211864121ea180422290e721b243bc29a854f21ee0c4c98092dd219543be7b7809d0006112c870840511d614b421c80510846180430f844521ce0a0421a48eb800610e47b7809d0896438422290e7080a23ac2a8935291d743647b7906102e2000c04e844521ce425c08288eb0a6a153c87b864b0626052c41c883b126622ac492894f0e9e17c433a48eb800610e404e8f6f088a439c86c906102e2112c870909726a2101433884350cd219b487b834104ae0c4c58e482392b623aa382c64f257117ce38285950226142a152c64f256e10da13cc2a124e5000e7b7809d000609e429a854f0aa243dc84b85f321b224a415288ab104a20ec411492986160c5c865823b2681208e0b392d48be70c4c0b582a511564d5a152c64b23f909e60018f6f04f20a9402e93270476432a152c27900063dbc04e91d3212e17cc15290f70c964ab403e809d23e60c2c19590cb03aa49ac10142a58be6000c8e9909700fa09e47b78669065e0a9487745f38006474c84b807d080e027441288230be622ac48690cb1252219c0ea864f04060c2c0ae80130cf24b3c30f86230c4a43d493e90e0a4ef0ff420c51d384f2027493b90cb0c9e474c87b92d324d721a445589290cf2188c98651d39ede474c001866924d549de7b791d3000619b4935c16721dd474e13c809d1046243443385f321964b4c8e5c77b21ed17ce41288ab125209e40018407013a077403f866d047610d48e5832d0be509e600184071ede474c04e90d924d643dc325800304f219b49aa526b9ede49ac02e805b00b2432c84b902f054220d2935c0030cd209e613c8f6f02e643be00184071ede02740478035259a438422b92e9086909e600184071ede027441282791156015c02e805b00b224a48659097205e19b41508435106a17ca13cc003080e0274412882311562434494886704f201f487790f70c96492c96790cb0cda10d2877c09d0cd2226c96786490c9e43cc87790ca964b07541014279904624344338825115624a40018407013a425c21b90cb00fe19b413c84350be749dc87b443783aa193c9974279886e000e7b7809d21ce0ffc326805f000614d421588c5121a249c94686230c4a43d4870852b25ce4ca210ec69704f1000e87380031ede017c04e8b25212e4c2c8659315043a0c2c97e878110d243d44558929260d087610e8f6f00be027432685f3205e49ac98f891f12a649ea98fc09d260e4a3487a862521c214ac973c04d25cd4c568738003013a20944558929260e4c363c090f4a617439c0018b25212e077411d92d9865601ec91ed2ff04292c9691e90f721ce000c7b7805f25de14ec865823b02ce2c9291ed0e70ef6000a877c2a3106917ce03a82a5a3e64c3210ec1d51ede017c04e864d011e00b401a8031259a4384830852d25ce247c4a9886124f64c7c100902f051649ca001c5f321b23dbc0b990d9043a432c00190971ede017c152808f263e4b322f9c09d0c9a4c52001cf6f00be05ac91e830f268a000c9668865126620e498f81450332035c96c421da1b23dbc02f809d0c9a0ffc877853508562314460890d12a6249c40f821d21ee4a342f9930a843b027432683ff1ede017c87785350856230c49988391182254c40f81dd043a43642a9866b212e05ac96a808f06164b3498f821aa1df43647b790ef26b6425a877c21d21b23dbc0b590ef21ee14ec59250ef83ba08747b7805f0cd643bc4558825011e4b3498f935da5fe0862985d09700f64c2a10ec09d0ce2095c86c8f6f043a4d6e03d90ef11562094985c173054949ae0768fee854b017c15250ef813a1934985483580f6077419c926a843b0274338825721b23dbc02f83ff212e05ac9ad808f005a000c01a8031259a438483090ef043a43dc96492df25cd08767b7816b03ba) (ReplayFast.packedGroup 6 0x13fe47384fe870722a41c148a3914a0e0a417c8a7070520264518382821320bc084400d90120032408c8110019461e0bf9332a1f3199495750f780d64bf21a1c40706850c262038308a1e70774941462d83b64a220f3c62d03cd439e205923aa1c3175494a50d98812483a381c7930e05432e117921c901f101440750618f2a4862817c07d23d112d620284b49fdf10149044f6f80f64812419c07d106539e60bf9186822b060c08a470d8f2e1c32132c1df04c91f263ca87c88f9b1e543e647cf8f2a1f3a10cc1dd0431085e0ee8216890b1024242418f82fe063a0c8c17f0321065e0bf819683f7076c0fd41f983b607e20fac1db03e907de0ed81f6842b077410a441f880a107a212c40508491a763cc869c8f5f1e4c3d747ad8f261eb23d5c7930f5510d6203843485a30784168450b8816142a0f9c1db03e506960c081a4835706040d541a38302068a3d9c7930f6510862028420883b101420e4e7580f63dba44dc6691135090e03d8242843b077c10e48c180ee4c92067c795019d1f4603f91d0886310148f6406580ca01ac81342418966108204ec39707220cf2001c2410006230404e821f0ac64842120c43121ce090403590cb00062304037809d043e3dbc87b8065205e39d473c9211012a00440098043008205740ac90611fde0cac19b81a121b205bc0c490970542199c879925d0fa2064457d85690f6e301440190f8885f00ac3078218813b46f421c8003118201bc2178095008e43842b1809ca37b10bc0019211118110be001843121ce0904035842e813b10c4873824100d6432c04e864d000623040378e75012a004c021804102ba41847f7832b031243640b791bd016e484a218d2b7080e000c460806f0aa210c295bc4630005080e32781d511d6080a84bc07103ba08f4150821891834ae400188c100e2425c03492b721cd4ae600188c100e2090495bc66d24fb118c8f048c1a12e432c93e88c0a553094404a50f18af60e0c8788908a537101c29a8430a4fb019c001824108c64bea460d09721964364187809d0452193c460926ba5a24aea096c12d004203128fac073233b19948f050f58c9623ac969486188c6101c2a783428847193443091f5251909060018423048210e497d494d8c7a4c6a120c423013a439c001894d20c2090484b8251255a43843c092a921e92536211800300860944120909700de042c95c4241884609044a690e692ab0f8c8ce4423884643649358439266a000c86c92cf12a949ae12090d90846439c95b9334848302748738003219601c41208439087a438400191cb808e025a878c91711510906865824100064a6c8304e7780e249aa4aac169212d0906865809d21ce19344aa8241118a2434493809d118219ca120c003050243dc1208071013a439c32683ff08564b2429a9097065639da4aac42302de4362460c003013a188c31290f525ae4382140c07104820a02434c8ab10d110de114843690c307541ff88611182080c215893b861620ee29a815c8847108c873800324fa10e404e843d21c214b4915863d259e425c87892d721ea472c32692cd21964b6486c87850ef643e487b879d0a760c5c37f883b0e9e040c4a391f712aa0b4c49d52d9813a193493e843900064b3486592cf212e472c11492d1086d4b3e0218e30a59b000c965c0430c254ad624084c0a4fb000c02192b521964adc86c894d212e01bc085927d25734afc2b1856723e60d9409952b7a396000c04e864d045219e448f895310c210dc84b806f02164c6295ac003253701c4021926b847a025220bc039016e105a8e5c003013a187c31293488847000c04e90e7253610f487092d721ea108c93590cb20c2193495a92ad212e04148e5883b8dfe14ec18b883aa56b49f4211529b884649ac86590e72536425c4a6c09d0c9a0ffc3bd878121ee43d437f853b129a4b2294dd0e720c2108c93e929b21ea000c95690e125520272956c04708de4afa954c6230c9a10661ff803d0a2e106445ed2e111794a6e3c08422a4fb0944001527b82ba0084073526b8006108c120807121ce02749358439087a026c02390e0a4d7108c8738003048201c414090f7013a19341ff927b212e49ac964527b80060904038809d0c9a0ffc1958e770a6a10ac935c8c5121a249c3c090f50c4619ca73bc00302ba004c04a4839815a039a211c839084539ce11492f49077052c3a79313107520e683090d900060274873843d21c24b5c87a8047087220e4865822925ea38c484b4839813a000c873843d21c2011c21c861380e208f404d4423a1b2418404e90e70c9a39dc73984230c2643843128839219608a491e88f9a51a22de01e83ff1242247c4aa8953116e230420b84190856145428885c708fa15ec47c8540a47b08a492588eba46e19e241cc0030846425c03790e7107248f4475902ea47b000c03791fd8542477604a91d38022039a7b7c1dd06724772475c1dd25fe134410c866721e520e611e80028c27000c96b846f2671108e86c906121ce000c08288eb21ee108c86580710c2620e2211c09d0452108a41cd0e70cd620e2475c3ff259520e60ee935c8c27439c001906121b2087c211842f847a432a211c09d25de4bd49ac90f6800702747b78003043e08cc86c842300be4c9c87344239ede0274001821f0456432c21181dd00fe19b498e82188847))) (q (q (ReplayFast.packedGroup 6 0x425a20dc06d0082026421c921323b245ec052827d019207dc300841b212e457c84d9122a42701040369212a3b3010403691d92427087c04a51d980da01048ec8096a41300fc31386771242473442c9225209a121c13392bca3b30294036843908be11ac8b9915f21fa40cc13c9122a1fb189490c50f584924404875c6270cf1426e32790d72136029404c921b123e40cc2319172a1bb0a9c93950d78082426e8169018898b193c1158200897f12fc2c084c4828303ac81990f70042426a006c65900d607541ff80eb244640cc87b842b0142050400650338cb201ac075932104010aae15591aea05b48f433e501d87ca0cfa294c921239a139490f45258a5214920a2c10502ca051270ac6251c29026e2b3813280c3026c941902d00c2000c84990328d2f0e8413dc27b0d2e407286ac877105d434608591f6a19319ac10c5091822a00aa815c69b203b029c132409b8006018411e8071237a4a0c87540658922487a030c06108ee026a030c0610136000c9419209204e40c481692c900ca11bc81584390c4a22f433e8fd10ce6247c075922308561a3c037901d086e14ec9099028a06b16bc3d5501b8c4219ca70ac8bd0cf90c9e193815c9c27019c21b48f9924219ca347c04101290a961ee83fa81b7189487a406181361a3c030409186d2056a030c09b0006018481884c921d240c404890fc80c3036c128821f013610e403090272052019c18782030c46189481a92d72055018606d809b00060184864809121a1018647c806104a243543128091043e10e487a90dd0992476486b406180c2087c21c82a491f3094410f843908b6487403082a481b7094404d8091043e10e406d8e151c26407481390312052193c231902d00ca11bc81586251296080c185815d021623e480d508fa39a24842f640db8136000c06d909104a2024421c845b23b2423a06dc09b012210e40019283258e4a3c00190c92592018c10f800301b6057418592dd1649036e031821f0006040c08592dd01b6080286fc3ed20bf17748c540db80c6075400184c9043e437c82f83fd0c4a00f433c892101b6203296ec0eb123e132490d90dea58f11bc04d528388c6026a935c30b040549862d684baa1a3132c8eb866521a1486648f928ca1fb132c8eb866521f9483e3128202a1370c2c0ae409b813e08f404d50378c4619e233ec039241d026e904867d013533a6317927696bb2d7464781391ad52d7609e813b18e1026e90490272062193c930901d00ce2d74001809b205a426c6748229205248640b0901b269e4bcc81a86230ef619cc81b891f2446245290ccb850a76484e3bd9036a1374074813809b205a094481481690c9e019c1289029086e087c075891f258e406c021921b0cee40ac30f83438a5a4cda04dc06700e60d0c81b87052052094449a934f01363f4480d8047205605840c4849315de42545c04ce9a426426c5908ce9027630ca909cb2119d204f46674b5d800648245ae902700e244449419219008e09125aed2612412407400192130f0e48240019261203a484c94992832562406c96b9035205a40a4182816505ba10a45ae5213a43240c490980730686193c02392d7206e026c81a8317043e188c93552d9870a0d12864c4c921914b362c485eaa593193c32c90e8a58f19640348229086e39cc0759035123e4b5c90d902aa5770ee40c952b987be068a904c0f70005426e1f281a2a1330b1c08a50958b760642849c23d00e246f2848c4c92129423e84c90912126426c847862500c6252a33ed293205a482400145ed8cfa17b433d52b78bae0692954c91f0ce543ae26584c921d514c62988970a52b01cc8f1529380e6259a122c24501314a3e26490e8a51312040574e6f9cde39c42ca51b187c646c2941d02d087640aa930c0031c6201048e8523da372486a91dd21b0c4a00f449091cd24ed487626490d6a437189433b5219a06211048165213a062111c815520f8926487a344c6890ef21dfc386861ca4131b8c819520787ca48162eb918aa3db0c2c3b651e98b6206428e8c0f701fa3f42819c4c9098e40ca8dec2a3235f199c10c51ab8c4a4a328cbc6210ce94446336843492cf197c21a45f3a34a17ca10dc23b0435256e22292c692a705fc947495182fe465a20bc3fd082d252e327923c8e77017439d493787624a4a120c405048124d602092a8926701b4954491d86224c0248bc05d222124561ff92c8921b01ac9a2490b83a6481a484c1cd24c1241e3c6921a8e6f1e4c39b47b18f621292482c5bb235d1ea63c687a883d3074c0f4418b82ee062a20ac3fd082906760bc819c840b0754102442b87fe10aa100c1d5040107fe0ea81fe91670fa48d547c58f1e1f123e0c78f0f811efe3c787be8f4b1e343d247a78f1a1e9a3e1c78f0f8504264598108913322cc44c485591662152425c8b3109520fe459883e905b22cc41648a7922e229a478c9171229238e48b88f091af245c47148ab922e235a412c8ab104920464868810918b243446248d5926a2352466c93511991c064a8870091972544465488b92a2222a437c95110dd22964ad88a49013256c40448d192b62342454c967115122464b38890920724cc4a544ff92a613fa006c95300191c0649b87008bff24742ff457b921615ea480c9050af5239e483857a915324042bd48a7921215ea452c9030af5) (ReplayFast.packedGroup 6 0x22dc14e904a843701e40068fcd01ce475c145866d04350a76025840703b601e4052802b021a3c1478080e501ce0fa496d829c916f00340798fcc90430a3c262467b828a45cc0068fcd006a457c01991010c8a14c48bd8001241245fc8c084cb2096029403c80e7051619ec48f80eb098a0a84891467ba30248248bf864901da19ea298c455048105160068fcd00be4604904917f0c9203b477f8f03028a00b4026804922be422c3128677124e4b0445b84cf82c6023a10dc4c5224505168c0821b001a3f340a2917b25de46040068fcd00be48248bf8649118e133c266842b028a45ec05880ed1dfe3c0c298908b02da023c41091cd10b24b848af84b324aa49bc13383c31216064c88085b70c8a1092298d181241245fc324800d1f9a017c463842b099e13340a2917b016203b477f8f0325e214c48af862523764b82298c4670a614b8631292e0a5e346040068fcd00be48248bf8649118e133c266842b028a48248bf91830c4645ec0588eff1e064bc449091cd25c2457c259846725e714b440752f1a41245fc8c18623230219240768678918f05148bd800d1f9a017c8c0920922fe192407688c7118a209449392f3011e05cc0b3816d227e4314845810b25e240dc8c152f3801a3f34977c033006a44048af92e98c8a119c12044698c6e11a412052e780a214c2120c04d04814b8693b92250b3e13ec96ec4a12593235447352c785ea07e2947c2db251d4af603e91e6a51f18c40f4528385b2331291ec47f0d394876162833ea4131be4904489d913a0d72418c8310241486603a9272a41f0c3c6675209a2f60ca600680ff1f990516263918081db46040068fcd028a03b48bf82752032012c88082232412448a13ac00d01f23f32076c00f002200347e6822b0462448c880804b203203b48b984d120960a8407340ed801a3f3419480ec828b46040a29019001a3f3413a9173241e03b6076904aa41f00347e6832922fe1be407d917a865301e410f800d1f9a08ac89182a1064b19b410c4275843e00347e68f051e02131c8bd84d120961be48bf822b046608c4891913f220201dc150821504320c94194860103f207dc1788275074105160068fcd028a440411191230462483c8bf5213899645ea907c00d1f9a482646080f32095051610f800d1f9a483c89f8145224608ac904520f843e00347e68233241345fc13e846a828b087c7828f010289086e268904a828b051413e81f72542180430182e90436479400c821704ca0ca41d0414585e205128fed1bb2449472e01e82d903d143d6033830f164939de2a89294928323b4480485d8c8607e2142c03f087a0a140f448378c02478223ac60103ed11ae31c81f6850b2164490928c828b0a140f940378c8a07e2006c0372246424c8c0800d2096051442e4437808e11ac04c44178c8a07da0a2c037224608f40a2845f013d0516006904b22f600dc20b409384fa07da01bc00d209600dc231847308ea45ca01bc09f25f644fc04980372116087c12a824922fe440432790cb0c4e2502049c00d2096018c01b908b0872024c8bd92fb227e39dc8af803d028a4404319822105b207a442b80eb013e09548bf864f086e10f410090c522e60a3c41986652301051601b908b1cee457c01e83fd08724bec89f800d2096018c0ea80450492026495f8073218a45cc082830f033610f40a2917f106e18e440681f7014609f480c4e778872024c8bd800d209639dc8808431096603bc80c4e77806e422c21c92fb227e4b5c8c182dd001a412c031803b0c6208840f4885701d639dc8bf909784aa027a73bd1cb086e01bc862485d89a245ca01bc03722e601cc2318458806f010c73b912310ba116404f92fb00de087c12a8249227e0d04862917f22022434313886310b2425c220843d22f6457c298852d2306107c16d84b303d200dc80c5097861e4cea42ec47322f60034264904a88eb13248bd441b80e64d0a20bd1232126132c8c04093801a03dc825400d801a087c0368095082e448c049800d00da00440229101044a45fc232847522e645ec26380e7054e460220bc00d043e01b48fe4093801a087c04f400d80da217412a823d04a245fc891913f212e43d48af800d0126111c21e917b22e6116484591e3205e14d421990c4812743d48af885d0492440412a917f0836406411e8416801b43d48af885d0872024c00650f590ba0924880825522fe189c84b8251227e08f4891806d241210e422d917321ea01ac101891f061e40cc86280210845482602390d780da025a42ec06d10ba457c023846f01312176904809f0872118c23b847322e645fc8bd864d21ad20c6418885ca41301b404c84390019476612a90fd88ee026284bc6470c9e425c891400d80da025404b8255047a45fc891841b001a193c80c802121ea248448f91cd206619f48b9845f22f5003620d9019047a448c327800d22f619f48e6892121e9003620d9019047a092488080370c4e448c036809708be45cc03590fd001a108c862509b861e483a20bc0370c4e448c327921b1242473442c84172099106e02080a523b245ec909841b047a092489191010c9e426c8af84472411426e036909b0872025a84dc6270c9e01b433b891f206645cc22d8096883701040368099083611bc8af441b883644040368041013210e490991d922f6426c90491230c8e)) (q (ReplayFast.packedGroup 6 0x1f023f2c5af0baa1f942f55367878e064a9b2c0dd26bb1b3414b4c938b5e324a8c8c6cd23221f129adc6ef256212ea9acc87110fa0a4210bc66b042d24de12d8936a6771fe41fd53218fe60eec2d793210f5d4ce643e8870a61b0eec8e74c8b8ba20f643a48c8aa50301dc10a495da5022572972c88b05c5497e1f087e707f5462631f81f6992b0a5c44284d892c70ebc94987171096258c9b14c938ffe473a648c10f0e12142a646c3b507f5322e0a187c52312067263ec7f325c909be450887104dd31c61b683fa98cf01ec10a427387520b0c1a581e505c24d741394c458c7e07d2619c7590f992e1639b8b85077206d40d78aee970b1cdc0de880326260ad439b9339036a2ccc5a38b67170e0f5406a825b0ac22e142e78143033a0af44288b211102284e0fe82908e6f4c5463e8737161207346488807057a30cc0e08353176a31c41dc931292d3200c989473796124c5463e8737056a0af404f8c551866021c07480d91e6d1cde99c8c450e6e324c1d8931518fa0d9c1b6837118e2319c6198969058607941708887111622444ae8a13039a3242509cc710586284c6458a0f0ac232546478b5d07a64cea509c3b126c61c5c2b28c8c941f13cc2d6934a92d3045c08c811d176a32341dc925e91c70ee41fd484990f221240c54737a672311439b83af176a0ea463385bd262a31f4446c3bb0ffa4bd239bd31518fa1fe439b931518fa0eec3d8c6bd0e051cde98a8c7d0776284c5078c8b0e6e25a49ac8c910f621ffc64a93130ac231c464785c90e920ad462a930d0d9a1f122bcc2e5110e223445088e30af214729acc1cd1611210e2da83bb0ffa4bc239bd31518fa1ff498a8c7d07761cdc34f8843239d1cde98a8c7d07761cdc3d788438b5e16f46488bb5038a2c2239bcb090e6e16bc2de8c91038a2ed239bd339188a4d6498a8c7d07761cdc4218c90a6b302c405c91b51769210e3878873262a31f499c8c4526b60d1c58481c5176a064c08b82f926b2319a39bc84307761ffc9b28bb50172169c0c58b090232046c633873719194d6e1fd83dd26b609c29b2c3bb0326045c38788230e5e15846468c8f0b3e468a9b1c6a50b4a1ea29b0c3c7239d241e2d28906a6bf09c4172935d911621d29acc87311124d62250c47d09414d6e12d8c54a6b309c41be82e4a6af1fdc97a5339a62a4ce2940c8ed0a391aee10792808d6b1aec35a861ca6ab0f343e05339a6720aec63e5353875a1c5c3d24541a42615029a8c3b70ff24c7a98dc3c526354d261628302a68f162426053458c7a4cda9a1c20906754cf61d3882b0f494ce60dd9338a6771d2418e533985764cd60da8b72a66716bc3d75331875a46cc3d2532f912a213a98dc5af26354ca63338216a64f16c40c941158a060452992c84b11e54c6e3fd931aa6430f842ea83fb0eea1f3298fd1b50b7a0a0c8e7531d83fa0c6a98dc6bf239d4c664b088f10bc54c560dd81cb161120be16181fd105e2204149531387b60d9c1fd530d87ae0f6462a530b8cd24aba42ac0dd0b9e1e3c36684d911ba239440c88a510aa25b40ce85370f894c062e6847d25f94bfe36687c2a327173c0a18429232606728d9d1b305c94bf63e188e109b14be60958192a5eb1cc43d75239817248e2978c72f0f5d4bbe2148542a5c31734214874909f614f296dc5b125754a763a487c0a473103c9499239093d4a4e1d4859f0172495608f818a910b2214472523991aa211a909c8fd12dd48264558960a3ab190c0fa51bb890a16528c6c95f11aa12828c1c04f03e5460631c81f4a2ff16c44a4517b8b6206528b9c07d23c5427684e917300d601a47ab5173a13a3e040338f5ca13b016c02e805f2139457e31c804503ed11962329292913b4a3c16d889ca27f01d48c651238cb20802878c4fb21e1440608682d0a18b11d41d0508b901221fc14b4329a582249c946400d86520032825c079233933a628b8ce8a03300d44ad48e79032239a155c07705553f3632786789e0b14d4957419b861e066c6184f03914221c4138400da2f61ba400641458c8a0512780c5db23153bfe1d087078e0e0b424aac21912aa4c42485c07b06564c4217dc04f05f607cc1e1929c918f013c32182fd03f122de47b853c9063013420f434388ae0d0a40fc62300621a6e0b8895a8cf7191402984248a9702a486c45318c0609941d044758d36099214ec035011d09d608582f50265086e12382f703f105160299336801b003413a901881db152c2a28594801b48248bf80ed001a3f340a28439089a1114225917b22e6457c02684b30a6210c420f861f0c021904880850d0a5a20cc8c180332116431416f8163020a051e41881e8828b00347e6814500b2412c02e912300ae09e20a2c145241245fc0a391010c4e19ec8c0864901da00347e69239011d05160068fcd028a03fc8bd4145828a45cc0068fcd02ce40bc86241478cf605148b980ed001a3f34025829d2116051c82580590436023c0b1817101ea431489f917b048e20cc13e84748437051c825814522e64604904917f0c9203b49608927243619dc8af861f0a62484a0a3c29d2116012c0ed867b028a45cc203920922fe03b40068fcd014a01e4015810301ca066445b88c7011e207c0759331043614d40a881472189231e0068fcd00b60174862912302a2475245bc00d02da3f3214ec14522e6) (q (ReplayFast.packedGroup 6 0x13421253db8bba0fb493dd1cb034e462c3ab807524f54f66010815c85d30ba41d053d78bba0fb48f847638ec618729d0c5b727414f5605b84a189ca12829e0c6a527814f4e1f283a08127012c04953cf877e25129e6c58d09754f2e30e93c304220cf29e3c39705114f1617682888e231c4448d53c38ea61d7430e53c1816e09c280ec2c520394eb61df81928da71b4c36b861ca6b71be49ad519387a2464a9d5c64f27854e5e0bf9396a6db10249b642858c660a12494c01112514e3e324901a9d77188c9d546318c623aea916c3ad24594e1e271938ea63f17349c34821878a4c7a3c8c05d10410c9e0888326821305ec08444ff880613fa380c7910e0139ce0b28e72a53b0f4c94e51c78782471a13cc07704f1448e0359122a6c701f49d646b98c861ae29a9c5a126a5497e1dd925e99d300f467452f987624d8a4a2c5b725f10d0e0288342922b101c4a2406980d22452482c3df240922ce0bf890485df0604459410d85de043220bc053082d324e1dd8c92a6ff16f49bf515f849e457a888c07f222118b6029862ca75f06549ca80c8a743064c0ca80a502494e2e0948196a53b172494e53238ea61d7435952c38baa0f9c3e6526d8fe24182929c6d90fd2033a924c5d7100e17aa8e5c5dd07da1f322bdc47d0b3e15ea8e3c7310f5943ce8c58736a09b01dc93646c38d861c0a1f5c3eb0db246fa77dc0450492051a1bbc07f08ae153c88843218c764eba18fc32106ee0c7a367c6910d9d3bae87981a69dbf171c27d938b0a7d1c1e019862712b504360868706898b01742624ecf80de47ca75dc2df03d13a4e123830291d723ac1004e7d861e080a3e8c33f0fa1389e2648e269cb7007c924485f9c8605c4961885e9c8718cc8e54e238c4a489222ac4551c451e9e8e387a69c4712c42184e0586ca056a143c04b050d37b602781469bc3014c0a34dbf927e1c7a50ec0ef1b7d204e3c087850f5d1f2e40987ca923303cc07c8dec850f18fc14381f688e305fc0c0846988d228340e389c488d306bc0dd89d4873327ac0d78a1c865306040bf9262828f09fc8c440f181e23b7c0a389191bc23b3c02f83991d7611a473e803f028e10e40788edf02fe06042388eeb04620ca404789090ad2051a194c4691cfa051c0788edf08e23bac1188de11d9e0e6475d863308720ca26f0c14701e2117476f446988d201146f0804b01f23812234c14701e23b7c234891988e6378210dc643043511a607c93cd1c090e660788edf08ce051e0788edf1232003c8268ebb27424c8c74992531c4601e403680751d9e378472d84451dd611a431b92b125d6381499b8e431df60e64017850d020a058c73e82230c620b7c0a34399a56218dc1c5839904964f2a9d9c7870605494e8268ebb01e23b7c92980ef1c094c8e9d0891901e23b7c03f80711d9e37842229322a09b060439b93b31bc2112c8268eeaa76724640788edf00e63b3c21e93238df23baa48cc9191c0a46dc0778e229def19049d94919a09a3bac0788edf0302494c75d89190082378422587369233413477580f11dbe4f04767919d1dee192420392531d7618940c1817f030a4c8c06293d300560c241338e9303b6388c73e8063051e00fc1128918a7834134775818127821cda929c04d24a54f060788edf088a10f46f08ebb0082494e2599252a09b03c437c8ede88b7010404c40f1a09a388c9e393cf01e2381402693c108b601cc9e253c1a09a4f0471153d3830606140ee807f00554f3e26f85850b2612ec8268e2301e238149298041278303d46f0504da79e4f0248cc91920994f060c093c127a30a9c07453c1a7823b3a9e7c0f11c0a137c9e78185030201e415780e2a79f164c0bf8585030a032c062804d09754f360bf818504fa03129e5c787060607e29e0c4c71ded03c607880fb1bc103c607893c11c454f2603d832b04294f1e2648ecea78b4c8c8f053c38c4208ac33b53c180da46da192c07f06494efe450890ea77b10f48d5475f8ebe0cfa916c11d245940b6326844120594eee4d989ef035a28829dcc56919e94ede391870ca76b05c416c8b58a767119c9d94919923208029c9c04f27254ece295841ca763017c21553af8d2648fa9d6c183030215440ac53ab8c9619e29d4c63d08ce12c421053a7888e40b2991c183030a4c8a6d1c7b71b454e9630586c4a7472f5c05a8d14a743060439b539f8932112c912532b80b6058c995539d8cc208629cdc54f067d1ae617b81f48d671acc35c861ca7331fd41e385bd26fe473c3918738a72f16dc05680a50b2a0e340ca5395a36a01249b3415582a20554015539385fa4de29c8c405081212ea9c7c59b09411ce635b86b10c391cae39587390c394e1e12d80d9270d4e361f285db02ae069a932d1b50b7a0f1c0c98049084a499435b87b2a71713549c4c81911f54e1e1eb86cd23294e161f2815303454e0e0608196a66b07244e85315a29a3ed421f9160970b10ec2248f8e8e6f4c545c293350e6d48b62d087170f5248b48d153818d2a12129bfc3c70f5d151e2a38594a31b16948c69362a6c316f49b053678b7a4d9a9bec5bd078e1fd43d750cf9ee643ec11590cea6f716f41e387f5239d4de632181faa6ef0fac9bac7570bb21f326bec7171af94dce12d8270a6e313ec454536f8fde4dae36c936aa6db00ac30b8484a6d70fac3e7536992d6) (ReplayFast.packedGroup 6 0x433411982291ef9431e7b4822b218d433686690db044208b47be50dba20a088c7c950cda1b643341138f7082430ef402680510241528e306850aa84f01d403b9426a63b0f3c98e54a18bbe3212a4fc5c10a794f6600c93d8a31b1a941d8918c908307344cd47338b96050c0ce47258e4a1cca2dac5b51081527620b8c45254212fa394c5b50e521eba8f2d2a12306063a199c33323c9217e01a885ea90b16dc0ca5041a90a410430e549b8c3a005c0fd53f180ea0562862c63f03f51aee35d93f0866b008416590c4826b0fb40bf8795078e46b409a431b87da0c6c9ba815c82230cd4088548ba3960ee4a1683ed0bba069c197942521be033c0bf879502220e841548277031e4dd48f94a9193d6071c548544f8022513aa38d46d237d499e0228094a4ab008400d80e2a083396c01280e29e6f3cdc11994708e1740a482082311e6d0446088870b05a1489e2e680d9291505261e987490292499c98e518f8756463a8cdc1e519bd463e2d192549e070ea478148b191624a72646c3a706924d4c8cd9226852b463c14a436b86d6323216bc6cd24d10b560bb82d505ae062a9c5c5b7078602fc9c55499844a3ed2a4bc3d3029151fe08c947e8b1b460c2c65495a3aa31143d6549387460b928d9c04d24dd1ea68d987a8a9235194a0652298cd248a2a47c11d2345511612d9444a91b11cc22c548b8d9a51ea3d4c3ad0f51522600880210265521e9b3939502651b0e1b883fa878b0f1436154858046007407154838042006c0735481869a0c722d9c7ed262512b62d98595095a14caa2ac2cd06790b8e16182e28a131424386526987a605243a4813d24d14cc647a92e0829b1c5c2d0811d266105262e49454800f05340038148a8ff047460f547da8621aaa978c5b525e151ee23e84e509b10a6e09e829aa8f30b2c19f54778d7a1eaaa3ac3c9079a35e2972d2e511451b062dc86c10e5a1eaaa39c65f0c3943561c3833e90831cbc3d5415787ca055a16bc2d905ae435413642d587520b5223ac88b11450de63f4831a825b012409642a9855211d216ac841108e228443b837d05aa09b214dc3d30e9249a494e42998fe21b6204ec29b01390a5614c8379052951c61169030a87b0794a1e546f8dc6033a01bc053006d51b6009801b01291cce399861c90bb012c42e546b8046005406352f587824bd2390c3c106da4cea38ec7210be21c72749ce93060d502ea32940b019151a631381e8a8cf003c09754658032003c06454638082184a2c6c5b3098616342995461a8ae011417f5407a80e359c5bd835319bd517e03d82aca8bb379c3ce8de28f47098405e928884d309a43d1545b8fae348a35dc13d0272329a0a9c1530d7551669fe8d88a65f4cbc18c545785fe51240fb54558e921f12a29c153029e00aaa28c04900960c12a27c00f01cd11d60558474a89b00449ef544b95ee021c5e741358b7a05fc9b081350d26033a9c1c5bb077e4e0aa01c3bf024e500a9f3d3cf077e05fc2dd88b312524f9c9d64c3387ce30caa24c2ff0c860c0aa23c07d02b951161eb80d90d9a1734272847d19294a461d8827125221ea2954c3e525514f4e16293d2a887045c9b3544186a640821c1c85307054fae180863f27d546462e69190890312041d0543f84b64be2a1ec0b32877096c136543984b64d761eb80d926b950de1ef918aa5f30ec497c92912781055e2ed8157035550d61e783d71af150ce31d86350df93df67be8f67045e3e1297ec5cd25f950c64968922826b1e4c8e580cf0bba198c09a542f802e00a4097542d87be0fea80fc01904291d4681d8313203d1c9e28287510e4e0b227b2c749027a3d92a15c583275950a621e8fa8a84f0b1419d5425834e01d48c55423877a049c05f818ea84302543478043031d507e93981a2a83b176c9fd540d8082025a7c5d40d1f153cde7998f37045e3cf2a0dceaf1dea08bc74354199d5e3bd41198deaa82f01b404a801101c550560369272a827206c44151dd80da4772a08c3d70d9a17343a3918f0f8946fe037815c842f4ca410b91bea817004c0ae534380e24c42954c15326850c6e3ac91ca852721f444882930f6e0c6a3a3c6cd28151d0e3a1874710164aa2a07c00f042950367bd82251f91502e06c8298a81304f43a4831ea80f501c1ad835119a9501e5b6834f164d0b1e163810b05fd1abe398937c8d5b0f043fa87b08bdf1abc2f786aca80b1fd435f91c6826b469409a540383da0bfaa00c39105114bfe2e692fea7ff13b4207849ea7d311f42148ede83c307849f446d98db2033a9a3c57d268d4fbe0368098a0bf0fb4068905e864713a421484d485230a441be8322a27303849f750bfa23a42fc1879138a7fb241c90493d4a707049c9c153fba31602949ef53f980f608629fbc0ab27bd47268e486aaa7eb048c093802aa7e7208c2d091a2a7ab169435293d4a477145c91d53dba3961d649ed53f1973a050c58853ef81be00aa9f6c1a723520572164c2c90e191f2e3e58ce8a7d70c04181804f03ed4fa6163802a8ed34f3c6c844a184b60ec42d286a5016e4f0443c88ab09411d8e3b48762928b16ec1df89451166064c177892927cf048c015448188fe120413253e183264f840ca53e5809611aa9f1c04b250d4f8602480c8a78f06540c9804924dd04869e383068017002c09053df834e462c03a80e6a7bb))))) (q (q (q (ReplayFast.packedGroup 6 0x2472219c00f009e390494d84328e27092c748816b057218b4169873a8be300b4389864b1a92087c15c90190bda19d421c844d089611142f88621213a0c44984886512061d343db91ff1d6e1bec76451ff828a18b4169873b02d6548a84ece8f1d163a3422a8e94a033247c492892701d6227c96093091c9e016c189816b06ba0a74169862d1d151c4e016864b1a921cfc125839b072a0cec10f82b90e26393c74b805b02d61ba437386df1d1e3a5422686210cee1e244939393258238dc018808e8e27192c02e93090e0a03ac21c844d0896111448f86750c3e1c4c169873b02d6397c3748e568e271e643cb81db0e2618b4a4d86651d7d395602e894a8e271cfc2c5858f0ab23acc0a2850d0a5a14ac3894d49849609246ef8dd11b9a087c96980eb123e019c32782490e0a19d421c86250c46375c6f3852b028900b6125839b072a0cec124821f0f2e1e540168d491c2237a26a4c7970f2a352474d8e118cd239526a4c05d1cfa191c3348ef31cc6384c0b5886701d64b0448f829d1d8a384421c81450a5a14ac6a4429d88960a7273ec05d080e1e643cb879503b6543430e861f2032427472a8e7d1cc542763cb8795213940663cb87952032427672a8ef2a0331e5c3ca844b1d8a39562a7876c805b092c1cd83950676092410f87970f2a00b4a868e552a324d34a84876d2a1614d480c909b888a112c7595019849247fc6ed4e55a13a395480c8ddf1ba2426c6eb50199caa4b5480c4e558f2e1e5472c8e631caa394ca85876d0a6a10ac96f93bca5ab0c3c0b592d5121a384c76652d58f2e1e54432886725564b0496a808f0a6a00d43b68ec4a0333a447278e8d1d1605ac3129018805b092484e824b043e191c0168e911ba2393c7468e9b088a198c74b951d2582249c81b87731d3154760b5844501f2023c6fa80351d16131c9748e8e805b191c124909d0496087c01686631de637a47318ed9088a384c0b5886701d64b0448f8e1181f2023c81b8e0d00623c3c13e93931c9500b6124909d0496087c3c5866f005a0c3c6e68db31cb2395472f844509a23844a8e8921123e473491192470b8e131c2668e572a42394c02980f91be6029413e84b30191548e0b8852d1c6554862228625006a49dc91284fb2a3f46842cf933ea3ff10e4124821f1bbe373421e84331bae37242968144805b087c3238b2501d6247c432889f10c624ac125802d0c02092410f8ecd1caa376c769816b06ba0b4c8ff8ddb087248cc2258ecb1d66014c31693a908421ddc3b982671da2121c76d8ed50f3a17ba016c21f0c8e2c94075891f10ce4b04432889f0c02092c124951d057200b4a8f8ddf277a110433a8dd71bba188402993a91bc5547e124821f02d611141ae950905a618b2016c249043e17b46ef816b06ba023c169802d03f554766e68e591cbe11148ff435f82d60d7aa8dcec9087e37aaa8ccde91db210fc762551786220c5c728534d9ba23a3421f8e8a9aeb0c3c7314d499c9639cc7874713aa161c4c7278e8d1c6e3a64189853b05ba3522389c3110e2639847198e550c460b7437f934d21ed1c4e709886512061c4c29d8ed51ce638f2389c3110f2610cc6ba8d490e9e1c4c72455158c8a0d0aa89c55122e55446a888441088e3acaa88cecb087a3adaa87c6690aae1db273bc4631ced54363cc879703b61014322861caa1719343278e8caa133b3475c843f1bbd541e31286231d8153961dd94e4847301c40228239013154163ec9354aa07200c1b682a4aa030ee40c754ff85ba1f2aa7ec2f5254123ae32788eaa9f7069c39b5357878216bc9ab54f98bae0f7c0d354f7806a18ac93b53f9809609f411b81f70c024fe242ec2f710b953d6037934ea11b0b6416d908ca9e709f420b53e584fa4f92923c659248d53c644d91110675342624c826b1a1153be7c182211f213dde7bd879d1eed52161dc9484a9db0fec98983e10ed9519e00d9466a9d70ed4a6383faa9d30eec3d654e78fee4dfaa72c7ff0f5d538e2d8819685370b0c14d54e187761ff43d8542d86920fd297fc1e50005197e32f92ae92bb4d4c38b895c9e6f0f640ce470b9e6e1c2a383c2310e0d24a60bf89288e670f443994631877250b2284c3d725fd00ee01d8630859f0b3c284542b8066000a211c06b084520be1e7882e828301d40a0485587b22152344c6850d1107160bf82f528560ba20d9c1b3138a07144bf41b3836606e44bc54df8aa2534aa6ec30125ce0bfaa6dc385067d10be0ee842ea9b314ac18154d780f649faa6ac3ef0741534e03e8434a9a3006400780c4a99f19b430e50cd89724332a66c23104464462131c2630d39532e7c6843d1f1d5326894843f225d0486090841ea98f0e3c1c28300a98b02dc8c654c38042004c06454c1821e04ba420c1d1108152fe2de87b2a7a706049e954bda7ea064aa5dc04d266d52e631f86c4a8a3514493754b7886210744078641060952d62de91b5014a4ebaa59c6350c720c02a58c1cd03922b8aa57c637266d52b660480b51b1904860298120a95707340de8afca95316e425d41e1877e0784181830103b64fd2a53c5bb09753bae33588351dd5529621080150c394e9630093a481c7004400780e2a7bb4f5c1f6889b034d441631e841ca19b18f49ee50c789323452178c073008a0262174c2f105d13df686690db218e08941188f7ca1b7) (ReplayFast.packedGroup 6 0x26c1ca8793021207ac3bb8ef506d605cc1f9879d16f907ae34f8ef1081a16442c1858f03f6013c0258e410a66380c26182dd0a2e12646ad4109806a017410f827d1c06126491288bf104a4c5a04dc05d0492087c3cb87950c0218fc32181f10c8a07bc7768ef11d72026c76695090cb20424592830b0aa61db204dceb91de2017410f87970f2a226c2ab84390eda0c2c0848b250bea53fc720810b0135042643191cd19d253dc720850d24e9028600082490d1a377a031c7990f2e101ca394001849600b4124821f097207ac6e88dd70c9e18940508ddb021200040318dc50cea193c49091cd04920c348178ddc861b092410f93a7243e370417ec4870403012c13e926e821309240508ddb0c9e087c3cb87950212247c075924b164a37a4185950e82131894327821f0ce90286124821f277a189421e806b129637a41fe864f03aa36bc09b878b0f2a248448f8927239a03ac9118201164a10ac145830b061a14d42e3854d1bca134426686cb1b8a246c03a9273206613f46e080a10072204493b92250b3e15ec480810919d21c020f5c4b9049600b410f81eb040600d4312817d82e6256a0bdc17b02fa36d40ea88108407111402f8e8b0e0a3b142f6844500be19343ca891f01d6488c1008b2508560a2c18585350a9a3afc2688e1b00ea49cc07c8dfa83d712e4125802d043e076c0f58e8b1d6601741018705089a40bc75b42039d661e5c3ca8ec50d0a155c334889b0c3e1db421c926a83d7092c016821f0c4a112c0f582fd0406473449086791f9a542c9058e9a8407087c016824b03d60bf42258625260a143410192c1124e19e47e685f51d3224eca7f8e368407087c016824b03d60bf42258e930e9a080c74c8ce91c6d080e22586250f2e1e5402e8203053a0c2c0b8950f1c793a4e312844b260a143410f802d049607ac17e893b00ba35260b9829c9277042c02787990b220e7c2c5858303b63a3474d8407245207bc09942fd889618941ca839b0e7e192c19e86791242247c8e680eb26123a3474c807d19d238dc2a891f283d7112c3128035043e1e643cb87930c8624ec32586791242247c49391cd01d64b04982922526121434243873d03da07ac17e86c51c6e3a540b885f1011e37d402c926f1c2d24ee321844b0c4a1e642c88797073e162c2c1879303b624ec203861d2452191c33c8921124e473496093050e9a143417e873c92771dcc76c474d9d36392c02e869b82e20a72342c7990b220e7c2c585831d8a3acc2039228897312e4342844500be1914125802d043e1e5c3c9874d0d36352474c852b0e7a0bf449d8e369a9354343318e9b0c8e191402985910b06188c81b86ff1242493c6a48425028a119c74784c91c2e0a9c03a92730dbe13026a4c50d0a5a1c7c16e8e368d37109ca8686710cde3a5c3b98e990c46131c747846725d205146fa852d005e1a6c71b474d8d0a12e4a86802d0e9a198c2a98773043e0e341cd8d49099d207e784881f1c8d3526222950d0c8e042c296814508ce35247718ee509a2188c70f8075084535262228d49123e40dc2638f089a9303ac87b84c90616131c0ae80751c511d3625c8685088a017c213950d0c8e19c4125802d043e19bc3a68d491e1e40dc48f9223085614d43748ee7099205047164d498c8a1e5c3c9852b0e7a0bf4725893b806205c496285ec8e9b111402f87048d0b12e4124824b1ba201ac342852b028a10e43b987051bd11a16a868249071a0e6c6f386230d0a051429684ce8d0b01ac21c8467129637746f484c70cc6379225cc2490972376c1c6839b2a2a115c0a2852b099f3a4c15c862c897354343c98685099e3b4413f93a50dea12e476580fb1bf9133e342824b0b1619140ed84050b061e642c8839f24520e341cd951508ae05142958e930c5a09fc74a84cf00191a1601686850c42087c125950d0c8e3a343898ed90e9a2484495950d0cc63b4c34887730eee3b5476d879d0d4e121c218891d8ace19ea3a6d50d0c8e465a389d2d12611133e72289171df9092e016824b1d3e133c750868580fa154422b91e2899f092c74f950d099e1a1475244cf84963a7ca8686470492374c744805d005a087c22284cf1d4617b448f80eb040213241458e1900ea49cc07d8df6899f111426793ab0dea3a9a267c05d123e03ac100828b0dd23aa42688e1900ea49cc07c8df684973a241248dd3005a087c2678ea10cb210fc3468ea504963aa42688e19243601d421f865900ba247c0759223206643dc21580211275092e31282491ba610fc32c8035043e19dc49091cd1c46139412544cf805a09246e980ff205e3a8a125c6e91d4500b6124821f0f2e0e543ca839b0676092c0168dd31d123a94728864f099e3ab4389874d1d3e486c48e8e111d412476327805d123e249c0759223258243dc215813d05391d361248dd30f3216441cf858b0b06076c20286452a1a48a43318ea11d52131c07c8ea325d237da389c44b088a3a7c75086692a19133e124802d1ba63a2402e8e5104963a9410f838d07364b4c43380eb2582247c15c84cf0872112c2228e9f1d42545431694d90289133e75d8eab272638e401884ce8be300bc310939e88671264912402d8496092410f802d1a9217c47488e5900ba195c984816b10ce4b043898eb9006a023c21c95090e760b4c21982b926f207ec77886011e0a)) (q (ReplayFast.packedGroup 6 0x8a46eb8e8b149711cc11c4a478f2a33bc2398dd702e22caa3cfc6910dfe246c0eb81d9149628fc52387bd0f3d252e035894a928f011423992be92873c4476481ed1c9924f602792c6906f3a9c1198de282fb08cc01a817c8f3f1e7c3d093bf0bc51cd611393088d07021c5c546298d06187221cc7b71bc9002e31484390e6a10c40058837127724ec221843f1d6d24ee6ee843b1bad20de37c8836801718a421c87350862002c41b8ddb1d66112437c8eca8e6b20dc49d8001006e10e40a292b10e6924ee41b84bd000216442c186f527ca130a25ec0010b22160c25e828709751cd61c6839b0e6a4eca41bc8370c52002ca848ddf1d9a110c76e92e901f2380a41bc00b0c5224bc21c8431028a159441b492fa136376c21e8dd6906f20dc15d800b0c52205400085910b160e542c18417125e1bd426193e32316498a497c6290016000441b8815071a0e542c1819323ca0bd437d83fa906f00041c6858b072a160c0ed8c050326030c0ca88b3017a47940fb81230c0e00aca128c84902b48cc6ee84451d951d3622a84308e773b2c70e84cb1da51aae2638e288c5310e4000809e8bf71be4766442d9d9a3ae421d8edc801710e4000800b05e217ea005c42d0e0a10e400086ab1d7210c40a28de108aa3bb400586290a563bc222ac0010b22160c6f094f30981002e3558705085a3ae432284390482380c017950d0cca3bbc22a8eed0d2200040ed836b1d2207542c584070b061e642c8839f24523bcc0a2850d0c8e00dc16995150a56390477886ff0e3e24e44a1880b102a022400546ab885a10e422686ab0d0a08cc115821b23be3a2a10dc407084e00043cc8591073e162c2c181db00a6105c32280372a1a10c40a2826706d648a41698665090e143484e8e891d363a5c10d932d1d3224bc37f8dbe8d0b101c21380010f3216441cf858b0b06076c34284170c8a00dca868431028a099c1b5922905a6191c33284870a1a1cec3a68ee31e1614ac78486ff0e3e24e407592d3205e397a3a6d50d0c8e19d421884870002105c1338921123e24ac075932d00021d346f08ee08e9b162c20381db0b061e642c8839f0c8a48a422a800d25a640bc72e473ba13a3a5c348947d232d1a160008eb70d0a3b0439d8e8b268201fc888830b233a14d42a78ebf1d8a1924877473b8c9e017433a891f01d62c94185902f0d96394c18b8ec48d0b101c21387990f2e076c321878106d618743428e9f1d16191c38946ab885a109c21c86210d563adc380c6f51d791aae0008037028a1cd401645fb885a1c1421c80011bbe375c01b81450bf6188c39a8de68bf710b46eb8439028a14342188487000200dc169841704ce1cec2fd85fd0a56379c38f893d125a1aac380473b83b610b46eb864506d63744a8686651bca162c20385830f3216441cf92291bd2075421c81450a1a54343238001006e0b4c2958de70dfe1c7c49c880b0d221c066f08de2885b101c3cc839d0b221e5c1cf858b072a160c3ca839b03b60ff4380862508961cec1b592290c3a191c332874d00ae01f403c8073085a37341a282ad1b8a37446f48de5062e0a3c0ea8d2b1a5e08143648741233d1d36380844b03b61cec1b58439088e1d346e881d50f2e1e64203861d0cca37942c585830b220e7c9148de91bba191c31283fd00020e541cd902f23c637341a28535062e20dc1148dd30f02379c37f874f128e246c34889178dea378a41bc79519ae1edc37d8dea8e9b0004178473b8e02111c225843900021c441788ddc8e23190c31f86010c4a0ff41ca839b061220dc02b807d00fe01cc6e68dd11bc6379c6e2864f0dd23794348828f0e2237a43bd833b0d951c460ea86ff062e17fc43482048e03000438287011bbe10e4178470583b618e4031470188920ff421c80011dba1c043c0877b1de23bcc31786ff205e396402d870526823a440ea83170cae1ba4777871100f2478c29a87811de218bc1fe86ff0df61bd477a8eed0f6e1a4495347119c423a440ea839d072a1e5477782ad051e081469788630d92246a382c77b072a0e6c8ef83448e0310e48178ea500020e541cd8e5902d6155c748833b061e089c0008b1c8d971e5c3ca8e108aaf4d049cd911089fb016c0b5829c899f46e467444b99d4a3a7c755923b1c7110ae01a806486d71e643cb8407299d0c3649587110d4d091e2a98246846f1a84002891a800308dc0004275828a14b4a6c424ba77a09268dc80a0848f1e5c3ca866b06721db20f8c7731d890006123800083df013c13a41ed887a33a2050c62508964c1204dc44b1d6d00b631086231dfa3b9422a8ed480030e541cd802d04960004050868d1d22026c19e81ef1d9a026c15c807d1de61e5c3c9830d1c82245c1248ef1002607b40f8873d0abe0572186c10b0aa2511a124c171122e1cec77882d326f107be10f824b00021a3474880a1005a092404d8ef32612219c960805d084e07bc75c9509006a4c5a0f7c68d00020284016824b1d22026c213950d0cde3bcc15c86e70c5a1e2416993930e7604260b88e408137042475c950d0cc63bbc2c5809b03b6160c3cc8591073e10149148ecd0eb64f0c1c6839b0ee6133c2688e2100ea47ca0f5c6fb1db904263b98249081a07ac04d87990b22160c3c981091dda09fc36282b30dea3b7425e80f5243238820f5c43911365422084cef10c5e) (ReplayFast.packedGroup 6 0xc431281f12a0d00c60f780a1001600043c5858b072a1a6c490891f124e473491192c100623aac6dc8ec10872144c7088de68a27193401a930509fa4ec491284fb0b8e11f4a8f403183de0284005800103b6190c46385130caa3b1474f8e3b0d7611cc6eb805f006205c404746bb81d61e643cb8795146a33bc30e866b0cc63a2c75f86cd2245195600088c70016162c1ca87731d5a392c32a8e111bd11a6e32687408cab017c34d451383de028428987731d59144e00580010b160e5411982290a2638446e8451394961dcc6f44439846608a46f38a4b1d3107be050878103de1dec78741ef8f02028437c800b0ef63bcc762864d2a0e3a4c6f48673124247340f693051c9614340f78e931bd2162c1ca8e630872069c0b385130f261bd4006879d0ad22e8c28ac1bd1625144e3c28f128a2333b46738717198908de02282f5021351b409940a1846e042432a86f907fe002c000878108e6144c2888ddf1bce18943398921123e473491181ed00d237246e6893d03de14340504511821208dc28984f50caa1be400580010a2a24f417a91830c3e18fc28887411242247c8e69223260a01a428681ef1cba17c413e8df28a23000417a91830f02195439f84270016162c1ca858f1de21bfc28885591cb201a429d88c312061d3c0d382bb29421aea28ac109046e144c3c084f50df2002c28a8ef11c8218bc37f8ce90a2e22ec49f87850e323bd43ce85398dea3bb228ac05f0f0219540058001071a160c31287411242247c49391cd24464b040348515053a07340e08193289514560058001045614e46748e611d32242c195807b0cce1bd430082151e12145477e4539845600047198e3712160cac03d86670dea180410a8e471c8a145604982a109a217c46f7451388e61e0432a86f90016000475c8ec11bae541c33986ff1242247c9279223126201a472985150a1a07bc71d87851d92144c1158e8b12160cac03d86670dea085475f8ebd05161edc367451380621be475c895b023a144c38d451580161e0437c8eb92a0e19543398921249e3b0437f87190f0a3b24289c79d0e0114462b381ee846f042432a86f9001600042c1858f0f0208dc75c8ec12a0e19cc37f8921123e493c91180691ca6251c6eb93b10a2214342998719127a18fc75e879d0f0a3b22288c001128e375c005838d0b061e540f78e3b032605b48cc8b8b16e61d241b38b66846f1e0432a800b000210e44a386e50c4a08dc28681ef0a26379c72480350a2a14443a08921123e473491185391c451d0600586728a7336e432a84df0f16162c1ca8795276214d429c847d0ad622942f488dd1e2243cc0b680d10e822e2a289c50d0c4a195426f838d0f16162c1ca85830a26143c28b86731242247c49191cd244625cc6e48db1006a4ec471185350a7211f42b588a50bbe17a446e8943032643cc8cc80d10fba1d063db84d8846f1b9431284390002251c3c0865507fe002c2c1858f014224f42998a3f1bce372445e8ce88143189400580010c0218fc48580a11bce3bf474c930523724eaa050c6250dfe19cc49091cd249e028493b84150e3208dc6f146e58df210e400089470f0219541ff800b0b06163c7788ddf0c5e1bfc3a088b5117624fc3cf8a3f0a6624f4300863f12163bb474881d510161a4477786e51dea1e7438c4a3f99ce021c5c1479f8a1a145c0f78e408e8318bc0058ce9260a390428681ee8873002c152c58b072a53ea084c6f9054a10e408446f19a5e338a266c4cd11510426752873f001600043ca86fb0dd23bd477787b719de1e242398b2b118e04246ef44398df21bec3748eef0df23bd475280010f6e1bc44a38ddf044e10e474846f19d4a1cfc213858b072a1e541cd858f1cb2156419f853b062635da21cc6f90dea3bd47528591071a0e542c1879509a2388413c8e030986065437842a5948e195400580010c4a0a9421c87410ce6248448f91cd244624c40348e51128e374c01a822b0dea1ba47118e891d4e3aa424c86cf1bee0a2c9fc47418caa002c2c8838d072a160c3ca894b046619cc48f9223126201a47498dcd1ba2245c37a86fb0dd237ac6f286cf05164fe426181951b821bc61fd83f3295910e637882331d261bec37484391bd51bc637d8eaf0f6e1ba475442a58c4a19541ff800b00021e5490d8921123e249c8e680eb24464b04034879f1ca2251c6e9805f27620a740e68dbf0e821d2487b82a51d5e1bc437285e91d4e3aa451f869112350a963db82a49b7f33bc27a8d028f3f002c00087950f3e33bc27a8a2f9a060734595479f8016195490d891f244601a4312894b1d2624848e68dbf0f6e1e7c0be8dea8f3f1954005921b1242473448f922300d218944a58dbf0f761edc74984df07fe000437885e9145e1e7a749c00b0002162c1ca8e1188e636be4a394fa8f3f002c90d89210c4a00043c587930f2a36bc6f1879f0efa379a517c6552436247c91189210c4a0ffc9d887410d92246c4018a3f03a228ba6dfc62500020a946da86e51cbe251c0be8de49b6b1ba478642a5801600041c683950f261f4c1528ced0fae0fec66c42a58fa600041c687930f2a13d423992a51a5e0a9437a86e91df2397c74b8de527f217c47044d2f99be1f546704a478e7e1be437d8ec9148e1edc66bc6e91d7d291e75c8e9f19ae002c0008a470f12231c71d4cd78466))) (q (q (ReplayFast.packedGroup 6 0x188433b8925113e045c1408247268612e4729830b05ba05941ae4237807a028475c86210c9a002c0188eb70cee247c25e80010f261e5412482371d160aac2648e1a83df0284018842708f200f475c86210c9a002c33b891f097a00043c9879503de3b1411b824921263a2a124d22301d60ffc0ea90f7248e1d143a4880b1a0a1a8467c423782f63ada0f7c03d00623adc3cc879703b607bc30e866302f507be018803d1d6e12f40008a39092a024c6fd417b898e3afa050c639001600040ed81ee807b00c425e800b00021e643cb81db02f600f431c80a10922104c67240a1807a18e40bd80a10062002c00081db0efe045c3cc87970b06163c2998ee506be145c51e8628807b05ec050803d022e00c425e800b0002160c2c782370c8614cc124864d049648ec772424b80ca46e48d542499dba3bc4248851719e108de0bd80a1007a00c400580010492024c11b4249849205ec31580a1007a00c425e84270016000476e8ef50922339491284791172011449681f704ce4cb43738eee849305ec050803d006212f400580010f261e5404982371dba12446728cf719f21f549dc42378c56193433b8921239a019401c8e0082f700c425e87990f2605ec77081ed8c7e07b20f7c7990f2e19fc3458a350c3905ee0508031097a002c000817b046e092412584390a2e339c51e827903de3bb213cc0010f321e5c0ed82870c7e18a4701424b822e00041c685830162124c0cb8cf11796046c5914249814200c425e8237001640b49de84cf087108de00086430efe08dc81682490126381a124c7990f2607b211bc7990f263bb40f6c27f0d8905ee01884bd0016000413c80010016138c2b3856519d5028601884bd001600040bd81ed0142124c13c40a183da0004050817b006212f400584110002231c21c84330a1a09242b38236849309246f1824b1dd909260058001050e37041248e028873000477e82871c1510ce0f7800b00021046248827883db0004050803102f612f400581ed1dc21044700829d83f20a72208c49904f3159c672424984924c1a0bdc0010142013c01884bd084e002c0bd827908223804219847919ca12640a38ee0886700044638ee5009e002c3cc879703b618e42198ee10932104c1af44338002051a209ca390c5110460008031050e0a74770435f8f2633b43ce87831dd10a7601884bd084e002c0008793012609f431c847919da33943528cb684f305ec01884bd000209e40fc8e0084f305ec01884bd014207b47708001118e3b94317800b093200e467291cd124211dc9de8edc807300e421941ed800237b20bdc0a102f6124424981ed03df000431c80931c0e1b742638e0883db124c2488001001607b40f78ce70822104c11b82791c0614a49de427980020a1c7538eed02fa378a11bc0010016162c1ca94f529f507be01884bd084e07bc23c4203899238920f7c4930002013c04a806d03de07e613e815e83df13246f741ed8002231c018842700161e4c49e82f50c7e3bf4288823708f105ee01884bd0002002c672856909d633d2050c031097a000471f81ed02f6028467880010f2633dc0058ce50f2a1e047248717198e1e142b4836d040639320bdc0311c7e160c2c785330c861dfc0bd8e4083db000424884931c8a0a1c6f8417b8c9a05ec9d38df082f7000404940a1806212f471f80a1000205ec3bf8e41205a024c6f8417b806238fc213800b00021e643cb838d0f260e6c0ed8e49060614440fc8017008a187423c84c70cb6391a050c001071a160c3c9839b0b1e18fc32194491c8a3924299849119e233dc38b8cc680631a6c32a8473006210e4311864d03de1be400580010142506437a88370f3a19cc490892b239a493c0bd8dd31bae08a40f68dd11b92013c13c86a70bde17e4133871b05a607ca13cc001090e12646e0827d04f251946e291bd09a237920bdc0310872188c0f7800b000208cc1158e9f1d1200d42f892251bee121c13e827928ca38648de84d11d51028632a85690ac61be434d81ef00621c3c3c484390c461934050800b00021e4c33c892725820d7c02f817b1d3e3abc14e86f51d4e1e740e68d0086bf19542b4869b08e607bc000838d072a1e4c3ca8deb07f6080e95286f082f719340058679124a227c48f922301d624848e6892700021e4c3ca817b1d924a941af8e8b1c26080c729435f8f2e1e5433582470eda394c185835e82f7017c96083ff0f1613f428980351b66091c0bd469b8caa11cc01884390c4607bc050800b0f161ddc6dd8ec51d5a1aec6f493bd1242247c49391cd24464b042894655887207bc05084df001600043c987950caa17a434d87770d773ab411982291bd2292c74d469b8fa633b46778ceb0b3a17142f1890f12ca54144018cd88cab0e541c681ef07f610e4018870f0df2002c000858b0f261e2437a809f0caa3abc6e98ea729f61e741238ced04563a2232ac00b00021e4c34d865528ba0fcc6c1469b846605cc5904655801600042c583951b5e37aa21cc03103de028437c8ea51de63a4c6ef8439048e3a441138e931bbe3bcc3bb8ef51d4a00043c986f51dda1e740b98b2888733a4c6ef87771dea3a9400580010f2e0e343c987951cb205ac15285630ad21bd4776879d16522e9c5d182270fb23a445be866b29d907c646d92268063028437c80311de21dcc77940318142) (ReplayFast.packedGroup 6 0x188400588f91bae075c310800b0002473401c8dc10406024a126c059047219240eb86210016000413c8921123e47340758781049a09fc6eb8de7007233a46e082fd1b9109fe3c091cd03ae1884005800104fe1e447458e99007233a46fa8e3705fb09f4a7e427f83ae1b1c8e682fd0f0218840058001073e10440ea822b04fe1312208ce8b1c2e00e403c92731be90bf6310800b073a0e5414582ad098a3a2c01c80351bea0bf4711439f8c423a641cf828b09890e7e7608e2b007201e49398e0a84ff0a2c32486910ef64734310827f0dfe246c22e8a3284ff3b14716803900f249cc706427983ae18843a04059847219240eb86210062002c7598ddb00b222f40058001007237f413e885d25423b5417a8ce91c79016601a86490c42002c75082332436248449391cd258200e47118dfd090e080470e80591a9108e6018817b08e60114363800b00020e742c5839504724fbc04c8e8d1c3a0ab4037828f0356035c62a417b800205ea126c66d00fe11748f0420388ba1c420ecc45d09ed075e01881d70dea3b420ebc7050a721ba40058001072a0e6c37a8ef903ae11740ec800d0ef6153ca7886ca83b31e5467787b70df63c1a0ebc6f5000205ec6f1800b106e08ac74a845d0cda3dbc152417b88be0bc2077c4fd1cb900f625e803d03da3b8201ec03d1d6e00c476587051dba1894005817b1dc603bc9c7417b807a00c476587051dba05ec75184111d6e189400580ef0bd905ee0188ecb0e0a3b740bd8ee5007a099c75b8db7001600043c582031d1e4d0403f830b065a3b9c0eb91bd1dc5075e32586ff0c4a0ff4348938f2546248448f87bd0f7624ac8e6891b261e4cb435481d7000a07643a7848d092e1e848789276840700c4765803d1d6e1c1476e86250016080c077c921239a00e407742038c9e19ca0bdc0311d961c1476e84071d6e002c00087990b221e5c1cf858b0b06076c321836b2452187432387811dce3a3c312839507363a8c19e822906221c4c13c8cce807b3adc0188ecb0e0a3b7431284bd001600041c6839b03b600f4700824d1dc200e48e6892102f63b9432188c70d7247541b594611d1e4eac6ee417b9d6e189401c91cd124212641fe82031d464e3c771827f02f6104611982291bba424c747427f8f2633dc6d0823304f3118c6ee424d8f321e4ca5c42039d6e189401c91cd12421dec77381c58c9619ca01ec0311d961c1476e8eb70016000402592a103ee0b4c3218ee5038a0bd401e8e3e838b00c476587051dba000402581f70c863b941438ee11d6e18941fe8db7097a002c3c587930f2a3a8c13f817b19da341467b84630ad2159c24684970ac637746808b2919f633fc2e2816b0a1e4cfc29f417b8f3a3ba40bd87771dcd05ee75d86ff0c96247c050c0a1197228ac350880a81431a8c3528a37101500f63128ce90f9647342fa88f88063002c0008031097a00f40bd81c504f23b743268625049a3b940f680a104063804950827f05ea106471f427f80023a8c11981f91bb9080e01884bd02f6071413c8edd03da3b84326800b0c4a22f401c40a184ce05ec01881c504f23b74312800b1dc20284771869104fa080a050c1c500620284077c27d1c0102860e2803104f23b7401e87990f2a0d74747822b0452377475180a101de387a126c625001600043cc87950c8607b40498ee11c02126401c88b9125a09fc133932d1dc60d74747822b0452093213fc643000207dc35c80451d4608cc6ee424d9bba09347514279806212f40f68639038a05ec018800b00021e643cb81db1dc21b8c77186510d2209e430e865d0cc23b9c747827f27ca38021afc4d11c3d09fe0ea862b07fe00e445a880b0dfe1dfc7724279838a00c477086e31dc61a440bd862b0c72002c000801708d6099c04982039c0212640f7d1c9007107160f786e302f607142488493006212f40f68e070402080a0e2c27903de00f401884bd0f321e541ae827f099207141008df5045608a46e080a11bed0716000839d072a385c6f7822904fa386495081c5019509fe701804b04fa49bc2648e2084f307bc0bd803d006212f4213800b00021e643c98795099209fc373835d04f23bb477a8e211d2218ac01c82a7116a488c92385350db6198c77980691cb20d7c3c080a11de211e43ce8da086bf3a441ca839b1d4a0cf411394711bbd09e60bd800b04f10d76151829d8cce1b6a13fc031049712f40f641ef82f600c425e800b00021e643c981db098e07bc77c82870c7e1b14704849304963bbc13cc64d1c29092e3cb82370cfe1ad211bc68b154107be263817b001618ac24881ef1bca00d491291cd124208dc31c8001012603ec70442379dde193480d41ef898e16442c585830b1e389c000806d24cd05ee0188eb702f607bc3718eb883db1e643c981ec83df00c475b803d0002131c2648ebf1c360aac745822904563a7c6eb80a1808a24ca027c6db1d7d00f601e8001009e37ec1438ebd006212f414e404f807a00040508e3b118e3b0402780311d6e12f43c981471d7a125467b879d1d921b9c0bd40a1806200f425e87990f2602840f68ebc814300c401e8eb7097a002c0008793014233b467286a5092a32dc13e8dfa814300f40508eb90c42193400580310cee247c075842700021e5c3ca847903de180432182371d8a092c74590f70ac647b2125cec11d72)) (q (ReplayFast.packedGroup 6 0x1e0c7c94065876a540a02cc3e9034d014e425857a809f1e542ea91a4808b396c0734039800650ac9474037823a04645e6403199922f1408d8b1a805b016c019816b045a023a005c03f24ed00162d794e4800300040028037071a0e6c005802d08ce09d2016c031007200b47724039800a14ac01c402d801600140008037071a0e6c38783030a5a00e2005c031000a54343238001006e002c17b8045009e3b943118673009e00c40008005006e0bdc77280452a1a00b43358ee70c461bfc1698921249e1c7c2868038809f0114002950d005a1e6420287970c8a48fc000803705ee191c169805300164ea42338785028a14340278ef91e1a3c24310879d0ce6494438e404f800a119c218848700a64ea4022950d005a19ac0008647082e099c005804f001a1884126404f80160004002803705ee1e6420287970c8a00b491f950d0cd6014c9d484670f0a292c0278431090e011420b82670f2a01647888f070c4609fa02cc7b70d0633ba027c7930f2a37ac6f48de528ba1edc6d24045800a54340168661008900b63bd8001000a00dc17b8787008a013c23387850862121c016809f000a54343238001082e099c0058deb122e379c3ce86210ce650c42f7402d8002001401b82f70ef61e1c022804f08ce0d1c018950d081a01643378427005a1a14115821a80b30004002803705ee1dec3c380450dd2013e00080051bc200c4a868647006e0b4c00587930f2a3b94747874d08aa3b8477386230dfe11bc22b867b1bba3b2c286822b0e3e092449c404580020014a7980311dba380c74980f91bbd00f626486aa8073115433d4031800a00c426f8455123900d676684c71ddd00c626f874d000b00c4002866d00fe477c2b191d6800b00d40188705000a00f426f84bd01ea03ec71082011c0500d601a8005007a137c25e800b00021e643ca862100723a2c327822b00ba4eac11c891f051603ac5928045092a37ec04982010c02386c3c8804e808b0c2c018803d09be12f400580010f2a339467c86cb1d8a1d242b18cf2807300f401a8005001610ac8e68921275600e41198e892036192c3bd8e9a8073002c0028035007a423c2154035814200f401a8ebd0926381c00284df097a03d41008e24806b00f426f84bd00ca00c4382803d09be12f40228005006a00f490f88bf239a209449080a10c4a00e400580591f9a3a5202cc625007200c4002800b03b60dac3218efd1d7600343bd824701de3a9a01cc005007a137c25e800b046607b4753877b038a0032018c03d09be12f4018803903da3b4201cc0311d6600e4766803d09be00140418479097a002c00087990f2a12442158ce5239a08ac4908e8d06ba4e3c7694039800a00c47598035007a137c25e800b03b618e401c8ed10c56124491288b9125a05ec133932d00b23b4a0bdc0311d6600f401c8ed10922001401a800b0c56489445a80eb0c720ff400087990f2e076c8c0846b002e187432e866103ae3b647468ed50e6a0bdc75040598f321e5c32d82370c3900e601887051d6618e401e84df097a002c00087990f2e1e540ed82870dba37f43758ed309263b6c11b861d0cba1a046d18ed8800b001401887051bb6457c1338eb30c7200f426f84bd001600040f680931da237f43158491007222e4496932d0dc63b4a002c03d006200146ed805901fa37f202cc03d09be12f400081f8800b00f426f84bd000a01640f68de2814300f426f824a80cb07b475e404583da3bb2002c045000a019401e84df097a03dc07e8e2904023822032c00b0b160e54231904b21e50166000846305e100160228407007a137c25e800b00021e643cb81db1bbe37946eb86210cca0ff4248861d0c86379c0bd8dc100b2406c490891f239a493c987806519d210540028dc9061a17e40f78dd104fa4a8416982f50e36374c11480a083df19949a0807f0616475c29a854f0e9e37a202cc0591bbd05ee310867d239a248433980598c9e374403f91bc808b00f400580451bbe375c32480591b8205ec33e4059807a137c25e820109963712022c059008905ee8e681ee808b05ec022800103ee09f4022800103ee099c310803d001609e46fd849504ff4e3ca18932c84f3011400081f704ce1924310803d00161244126d32d125607be490901a82f7011401e86910016000475c862b092201640fb809304ce07bc701405980e6180493e403d80b200f4018817b0bf5075e323865b0cba19847698ed91d1a1a4437f81d5101505ee01e800b0b160e5422e902f29f5016601e805919ae016401e81d702f5080e037809482f700c4101817b0dd237920ebc059007a075c01882038dd23b4a0ebc059007a075c005800104061e043748f09006a0ff431087930f2a093474b81d50c9e08ac02e93ab1242247c8e680eb08ba1dec7118b2519da33bc78586a10e8509369a0830b065a3c2c32586ff0ce6247c987845d0e9e14d4888423984560174475420380b200f40eb86210dd21174338800b00020e541cd8ea90466080c41985570676397c74b8ccf062639f2101c66d0cd23a5c72a8f0a80b300f41268059047219240eb8621001600043c98795040609e48e6845d04fe08cc6768cef0df61a1401a80391c461a9465b827d0576383c3eb8cd884ff075c310800b0b160e5474f80350072388c6fb8487040243ca13cc6490c42002c47c420383ae) (q (ReplayFast.packedGroup 6 0x17be34f86f70bde1dfca7445ef802e181c15e81f70006007c0148025056a10bc3128099012a023c0bd863f0be217bc045878729dd17c615a86f7240208667df8223223901161eb86cd01b24bf201ec045007906ce5508a4f0d4a2aba01ec03d0b160e542c18095011e005c01280c91292462c0d9403d880e00f400087930f2a0254047860f003e005c30c8e7109e21bec15e82b50df23b6c2f8821901323b3411282311ba1186601e8095011e18642028e1b0f261e5400f801709e21bec71785ef087e10f46e291d91c41186601e84050172134475f84f106be10f437c8eee86bf162c1ca90f2807b02e4203803d1dc63b2c022835e8af71e9c2f140458c2a181c3078619004a011201ec6150c0e183c30c8025007a011615a8044807b02e401e8650812b201404a857b07be007c01282b524b915ee04a865d0493179c2d885ad0cce277a0fcc441089a3e6204ac6690bca0254012801709e6031c27a801f03f219cc4ed857b04924692339c65d038206044cf857b234919a692480950cba25e40da89c48cbb07040d7897e8ca302e4203873a8bdb24ec7658ddb08923aca2bdc407080a0e541c685130f0e0fea077c029002e15940974095857605fc2bd91a50bca45fc00b8025019203bc30a82b504ca007c1dc81930052102415e814726b610bc2f683f7003e005c2b480951efa28d427484bc8bdb005c0bf802911c60bcc2b281328af745fc00b80250b160aec2f584f3019102e630a860f0bda023c05c82390af617b404780b90b6205fc32891a5071a0e5400f865d240a43740ca465d84f209d232ac8010bd519462f6808f0bae09d42f6808f0bae09e2249c5a109f604744ae40cd87ca069a05cc0b90bda023c27986df01dd02e62f6808f0c5e1ba405c89df05760af452880b3019a16ac33940cd9472009400b80c713be007c4d2836b285e02540438f16817318bc15d85ed011e19a433985ab0cba18bc303801f002e101401280cd0dc60af48de81f7016a02e432884910caa18fa05cc0170c0e07dc30a86c5004a0334202900f092602e2339c5ed011e18bc30a860f269615ea334c6e90bda023c333c407080a15a42b0856513b627a44f2840f085213848a0465d8bda023c31786df192518be317865b8a52275232ad0011fee08947f644938caa196c11290e309263fc232dd1590926405a32ad10d09263fea05cc017004a033430381f7080e101451c89c7147a292451689630172405c8018ff1050a401a328c0170c0e07dc00184050c7e190c1358a510932442c112914c8c873fe4112900c8c7f28e452486a5145918e62b4808e8c5f072c0e389788bdb17b4420462b839225e2314c6af290d17ee27185fa8c4b101c00f8017080a1a2c23c82bd012917ee2738aa08bf33f5c249904e8beb44cc893843d225917b60bd85ec8be329343ea8a488bdf2abc3ea8ab28bdb1854307857b856a1b6a29cc9b90faa26fa299c407080a0224297cfa71f6610f47e4452ba6fe14bc9b345298382266a289c92f2a1114463fc931289fb0b14a2b44bd880e101425e9315087a133e2228f9a897b101c202914101424582246c3ed26e905ee0bd842b837a07344bf41fb8d7a4d820bdc0250855024e24691b4811f007c30784bd152a023c4f783b902f64c4c15a91db14d22a0c0498a7b1366181c00b82bb057a295c0fd8a45012a021c0fe81e51ecd05ee25e817a812712f454a808f13de26cc1dc81b501262882263c7310ff24dfa25ec1cb136510ae2ee842a89731afc9bd44978d7a4dea235c5bd078e4d843d8846a88eb4dec235c6bf275d115621894c91f2510e63fe83ab8d7e4c320e2c47505c1023e21c8ad9056a29a40e28a7b0756023c15e82bb29c2291452b8abd287a02cc2d3884888730aec52b80b3056a29a412d85a9038a29ec1d5808f0316211c43b826d03ca0af452241c5830e0714205c3b50127200c208408f8816045c4d9846b1592047453d93ad0b76160c1df818f02fe023c338860f0c0e007c00b80250192072c54a836d092e291404a895501263df2047c43913de007c0478017012a26cc08b84550b76125c0e58a94892f005c01283b9031e0adc064408f811e102e21c89ee811f023c52289b3080a102c564811d14f60dbc0b6816f08ba3e3428b8f96881726cc08b8407080a102c2db85670abe14cc5548ad10efe02242148faa891b005c01294e10ffa2084064408f936610e44f7808f023a2b24235c5b708a911763bf87811f2511564d981170396064c1dc8a94811f10e44f789b3010e29ec1df816f039606d454a8a2106da023c2084439838226ca219c3c7032d10561da84148863532c222844b224910ae929842787da4f7a20cc3ad10564d4a20ac2c506c20c0a209c2c506c20f6c19d441187be31c21cfc9db154202e4527436b956e046c4d2435d880e3b6c202801f002e025ca8d432d84620a12186c6e9019d0bf62e2950485ef039c86f42f1935a070c4f4427f838e27ea0ebc5af0f26102420581d684f306d40e58a0c84eb25fc0dd899a849b11f42728854849727d40e38a9a849346dc48c8a1d1b8508e60bf85b1009d08de3eb8aae83af06040eb421b953e10242058471037616542eb8a28840311f4a6241f9803e005c04b41ef87be3c020f6c2b90191075e2eb8594838b06cc9dd417b90062a52077c5ad272102862259428811f) (ReplayFast.packedGroup 6 0x43d473280750aa638bc3b6828f0cc63c32003ce9d00ae3abc0008e87009e37ac11680332496218c42c928f1e22001c03a807d1c5e3b6c06984d1099208dc7868ee90dc2095a003ceaf00023a1c0278deb045a00cc74e80572496218c42c928f1e22219c960886525560c44732802d02d6034c76d80791c5e026429a80d7000d034e975951a8133399474e805700023a1c01981d3073a162c1ca80791c5e06ac07a8ee90dd23c34156828f14b6314c695813f01a62042047c0011d0e0b6c3b98f10809f013c04c82551dea075c74e808f1d5e000474383950736116472690cb10ae03ac7098e651c62004c0238ec9087a3b6c4308551067a0572027c09904aa3bd40eb8e9d009e023c75780011d0e0e341cd801b001e01cc0378edb1cca10f44868ec910c64bac42c83012196393405cc52d026502660eb8e9d009e3abc2c5839507360264036806f1c5e399419d81ab033502660278eaf00023a1c1c685830736116c05c809883af013c75780011d0e0e342c1839b28c608f430980b99c1e010c72682ff032e0b640c48bc4809f013c75780011d0e0e742c8838d0b060e6c10f80b92836088472682ff1d3a0b64a3180710dde383c21b8f070512130c6848ec8811f013c75780011d0e075c10f941b04423a74a3180710dde10dc04741d79d5e0004743838d0736075c74e823d0c26010c72682ff2505075e02781d70df23bd20ebceaf00023a1c313864f0cf2248448f885901d6432c7098e4d259e3992027ceaf00023a1c0eb821b28363bd4313804f1e26192c33c8921123e216407590cb1c9a4b2c74e894b25a63b6c73b8e64809f005c77487990f2e090c74e81dd28c6424c335861d1c1e013c786863d0c924e9c764424380023a1c313864f0cf2248448f885901d6432c7098e4d1cca042c037889b08463b6a10dc1d71d5e0004743825504363a741108e9d1d5e08dc11cc7791e2508de1ca839b0e7e0cf4910421ba8c61bbc02741d79dd23abc0008e870b220e542c1839b03ae3a74110821b04aa08dc764843b1db6118443086ef1cca0cfc7898f0709760c4c2488cd0846f3ba40eb821b04aa3abc0008e871d3a088475780011d0e0e341ca839b25624b5c956877905fe4234732833f1e260c4c660421b9dea11042238edb1d92218496b878883af3ba41ca839b212608f40eb8ef50882111c76d8ec9255a155a0ebcf0d1dd223042658e2e8173000474380b91d5e506c11682211bd63a74077c0710086091205cc017043e000474387990f2e027c6f5823104463bd474e81dd0486198430e86370df23b242c583951dd21124a7d408f9d923c1c0008e87073a16441c685831c1e0a24261826b218d013e7838ee900023a1c1ce8591071a160c2608e0f051212541358d14807b043c8d48037870a064a018cdcb1e8e05847ac4029806e00c2012c0132565007e2e4878f09f616642f1890f12ca23d43e087bf0a7a0dec2664017802e15ec0474017803e1f4c01e84070052005c202847103ae00942f385e5073e013c8d2839b071a00042b48565046e144c3bf8787060204cc0c980b904fe1f5c12540b9807a11c401285e70bca46941c680170052075c00f87d3009e1594203839f080a15a411b85130efe0e6c0008787060204cc0c9865a804b00f401280b9133606d450640b9807a009423485b1003e1f4c20482390436075c3eb8532804b007c3e9840903ae00f423880b9002e00942eb80cf234a16ac2d685b10ad2158412480ef018e08dc294836b05e1075e01e801f0fa600a400b81d708d24d9c2959357026508de01e8ab3046e2a2200fc57b011e17b42d8817f007a09d44cd82790bae46942b4857b011e00f400f8017012e0d7454442758af6023c2f685b102fe00f400f8017039609d42eb91a50bde025c4cf835d885617a41ae45ef8af618e22f6c03d0c5d15ee01e88408a731a7c9bd404f8172013c1c987ce85e3101c0e182f1134a138483c436b86d60bc621482f086d70dac203818909c24012299ca25036e26e2217c5d50f9110ae20384050bd910262c1858b0bd507de2ee809481270f6c04941b386c247e201ec2bb007902563f39060807b00f404a808f039a18aa0bdc7d5120d051e3fc91c681270d8490e403d812600f404a808f02f606ca01ec42b002e007c0a384f1012e16ec4018095011e05ec01e83b90c0e00a40128539056a0af4204842f03ee14cc7be836d0266064a299c533146914e637c81468857200c04a808f007a005c01280c908560ee40148017082204cca80403d900600f225ecf8b044608c4890403d8b6e25240bf803d234a02540478615003e009415a826508560ee40bf83df0bb618c4a0f8473864e0e82204c987137e4c7c4c6439f803e005c2398096828f051c1cf8986828f051c04a808f08121014a70817b0b8606cc1cf84eb137216741d8862b294e1a7c2bd439f812a073404741b3839a14e20a3c095011e18942fd8625080e007c00b840503660e7c8b1914f028e026425e4147828e095420281b3073e453c20391630c4a12f67db843f0bdd0e7e37781478c4a18543038029003e005c01285f10d8a0af415a8093028e032404c842f000612f451a839f0c8517c60d98625080e10148b1914f22ea10f42f7caa1149e005c01280c9250906ce05c869f0bde06cc3fe86fc836717bc312801f002e06cc15e80990979)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe742c8839b0b1e0a8401c8071047a518c9a780af027e1bec034835e827f005c9568047212100e6151800701a600b48ef82a105661ddc0a0877d0ce2000440086fb007204fc04784d10e1500e604c8001102a19e4675892109d621647518ddd00723b920cdc047083d050632586491e1504fe0008ea1045e39c2083d0c9067e085207dd1ef219501ae00080fb00d639aa07dc001045e08a473440db9dca3a8c72b8e731c7d01ae11782251d1100b600386f70059017e76a82db1d41015e74f82db1d8100d600080351cd63a0416e8e34806b48c416d82df1c7100ce64d83b1188d00b60008e7b01a63a94003802d1bbe08b4019805f1d22017401a805701b63bcc925806b10c5036e74880011cf600cc752822d113639640b5830f0ede22747784035800e034c016805f1d22000412b8ea51cf6377c1168395073608dc77980351136396419d920e806b001c37d86e70069017e2c5839500be53ec6ef805f00ae036c75c844903d5036e1ca839b01b63b7407a8e2106ee0a843e8405f80be1544888405f80f6077402f406b90b24a3c3be8ef080bf3a9402b8ddf00d6017a02bc6fb00ad01ae000838d073603ec03592e7060202e602880b880d7000473d8ea5071a0e6c17f806a81f7000473d8ea5071a0b1c085806ba76a390202fc0171bbe3b3402f80011cf608b42c583951d72144c42f8e41021603e4701804900560294879402d81a600b4035823d013d01ae0008e7b1d4a3a441108e310026010c0238e411d72390c42b80eb01f646fc2a98ef3249601ac73b8ecc81f73a940008e7b1d2208841ca839b06160cf487b889b1d9900b600380d30df63b740008e7b1d4a16441c6858b072a160c1cd81a70de61b9c776802d01f6010c023804105fe39040c98eb90976380c16c818909222fba07dcedd00da4fbc159927101fa380a06dc0f301f2388470183090c02090204dc09b089a111c6eb409b81363772069c785000d026600086270c463a02047c0011cfe08c46f24069aa2210b202bc8151dba377c2218ecc809f387c2208e1c807f3a4474684411d1d00d601a8edc805b3bbc76e84cb1c41002e01f885903d2473400581d307fa1e4c3ca802d0e2a3694364880a800f001c0478ef4805b00fc8e6885900161c5c0f44007800e1dec027802d1db619340008e871e2604fc6f5844500ae399403488c5124e43aa02bc02d1db604fc6f5844500023a1c789804f0c4e015c74e928d088a193448f80eb244613149d8853501b20504717405780023a1c313802d1db6001c3ca832b047611143268cef199e1d2497193b0809f001c0008e8704620262016c0011d0e013c0478ef5044a00b2027c007009e1e1c77a404f800e015c72680fb10b224840278f130c96000474386270ce9015e0008e870c4e034c2c88583068614b431e880f1e0e121c02b8e0f098209ac0f3885b125a4cb46da405781a614b440783430c02036c2598ee9089a015a06dc58b072a036ca7d40fb80023a1c01d87811e21036e069804f1e26001c0008e8729be18043c083431e22393475d91ef0075034e06980db01f640bc73240fb8b160e5409b94fa81b73ba409f8deb01a63b240278f131b7a1e643c587930f2a03ec70780db19da33bc0cd8ce5091e12442448f0705064e9436286ef196e537c31d86df1dea241c7328f111e1a258437f8ebb0f76229c48f81070a1e14dc27f419b81a600047438ec90c6600fc0278f130b22160c24384bb0dde3bd432591fc81b7034c0008e871d9218cc01f804f1e26001c11d82531d3a3bd432b80db090e47f206dc04f1e26001c11d8e9d0cae094c77a80d31d921e4c0cd84911e0e0a0c9d294df01b639920cdc0011d0e18cc01f91fc81f703ec774413fa5f6001a069cec9000e023c77a844b01334bec6f5408f8f0e001a03fc251257d015e14f8dea809f1dec003402da3be3a72003ceaf009e37ac016807f1dea001c02b80011d0e189c1168033088a4a344908859011d001e0008e8700fe3bd4313802d000e3abc0278deb045a3c4c325809923be3b6c2228707251a05ac0b8891f1cca3934911810b10764ec204cc07f1e261e2477a8eaf00023a1c0278deb045a3a7412b8735046e218c22588591d92432c9738e4c80ff08e400b802d000e3abc0008e87009e37ac11680330f320e6c2c7877f1e224a3c42b80eb0e6a3a740ee86610d124c42016c02d00fe3b6c888866d072a0e6ca6f875e80ff005c01681dd0f321e5c03f8ef50cc2187411f8098811f023c0f4407f80023a1c0278deb1d5e05cc383402d86163abc0008e87009e37ac1168033072a0e6c74e833d0676226c06940079d5e0004743804f1bd608b401983950736001c185802d00fe3a7419d807d01a73b6c87b886310b24a3c7888771011e51a477a407f800e013c6f587990f2e162c1ca8077041201fc1098edb1cb6026477a844521e5026675780011d0e013c6f5822d071a0e6c31a863729663c44a8d82db198900b61ca839b067a01ec19f40079d5e0004743804f1bd608b43cc87970b16163c003807f00f63b6c732816b005a3c4c2ac83130a76334c6b5820d2a36111472d86371de900b603f8edb1bd6000474387990f2e19ac72d86870e0e3bd2003c0071e2600b402bc6cb1db500b674e8659000e3c4c75780011d0e013c6f5822d00661e5c3ca87731e224a3c42b80eb2246) (ReplayFast.packedGroup 6 0x4f0229bc3d70e8d14ce1eb91908a5717749ee42e980020ba2294c34721b5143e166870c89ff1cbc9be44c98fc61ec223ac3e10fda4dd21ccc399092e0e641e385bd004611d21e2c3490586524a1ccc39909922a440e893348733132401183c5075613fc1cc43ab8ffa53841dd85bd07564f8227fc1c9037a2702266c50b2375132e29190e689934d5c16d43c583021e4c1e244c58fd2472a144c6f505110bfe183878105fd123e0e3848e8977175c0d344958baa4dba247c1cb12e90536161814c891304dc29f44338ef6472a211c5bd0865101e36680dd19150f161ef83bb23590b6e3048015004e186c1e2842b0aca1cf409984890ad20af499b840725b60b6c247842285b710ac00a80270aca04cc96d83c50c1212242b482bd080e4cdc5388a3b1546278404681190ad20b6a247c11d091e022416dc611003a076c2b0843505b5123e0ee81db155628c438b848f1ea1101e3048015266e009c099861b0e7a07740ed898f136a269c4ce89810e2e101c4d0840f1f46443c11190e4880f2674308801d0b5a13cc95d91e1080e047c4ba448fa0c6088c8334489802a00742b4809688e305bc7a144698d4a48b221bc38d032510ae4008a090bae10dc21544618bae007401192b708b7069c1f480e681930f0c06444378b6215840bf8015004e186c2b285eb026625442858193071a0f0c9068594885710b42158996885b072c0e089d08857071c4ba44278fd61232212c611003a13d48f044058e920d721e2c5650ad2009ca4383c5133a07044eb43c58fee009c2b29487078a15a400a801d012e10143088561086a182499b813303b610944c78975023e0b6c213843f01f23f72213c0f91fbd10960ed8423023a022416dcf4b1e923d1421e8f4f0f0e1dfc7a382db1ea1108e0e089ce880f101c2119079089241c2211c43f088641ca203cf4b1e9210ec7a644058aca15842b489a7080a285c10e81cb151510165518ac314e2269c00e8611086a00540138133033204ec0ac948713c204642149050878b005401180c5078a51aa1cfc59f04990dde0bf8793078e46b21b5c0d901ae28021afc7d5263d0d761619480865b1ac419687cf0afa16248e783890d390cb61c28391239e0c862c0869c86130554901430182fa437a0b8c0b7016a2f8a0b1c1631ebe428c0b8905282c7058c7a6816b20d9058e0b281631f21031e00c800f018d08761ef85d7284a53e448281810f260eec64987ff07f6087423942f18f1a168445242df893a15dc28d42dd87d2481216cc5c709d210a426d42c78bba109a158c3e9002d0a9636384a4849b05e4126427f877216c48bd827f03250a7e8c5942502810a763b3876100590a168df80131c6109fea7c824b120909e6214853e84eb17543f983e10f99094e2eb82ee802f175c9028017034d092e0528049002d09268c583850329091e2d785d7078e064c8bd9395240a069c0528016848b1d64961424380f2478a120c6930cca00b211fc79507da46a211dc4fb0b8214fa11cc04d219a109432087b2846f1a540548484802f005c89f421b802e5292109c0172979078600b81e0841b005c3944209802e4fd20f5c0170e49079e00b945283af005c9f341d3802e25120bec0172271055600b87628283005c9d0413f802e4c8a092c017064103ee00b93ca81b7005c36940d3802e4f0a04dc01702a9026600b9398811f005c39c406b802e1aca034c0170e55015e00b8124809f005c3444039802e493201ac017247d00b600b861c8057005c015400b8bb21d5c3e44007800e034c016800b00721bec01a403f8a5a434201ac03f2a261df401f839507360cec365804f1d123a6c7478e4f089a0c4c6e880730069013e01f839507360cec365806b0ce2013c04d8073006a545c6ba8eac806b00041cd838d0602162c1ca81a7067601a422c8034809f00041cd838d06020e5419d86cb0b16069c027951700d200d4028852d068604cc300801b086a116412b856100ad01a65aa81b518c5013e000839b071a0c047568e63009e0c3c0b48b5480af33540de8c30809f00047568e8305b63c3a01fc671007e205403480471c6220543388069008e025c000839b071a2054338806925ae0c0400d806d009e02e407b80da8073002c016867101a600041c6858b072a160c39b90f329f6509402b8257007238c40ca801100be0ac4073405fa3322dcc0e08bfc80af034c016800b00d6001c02b8ceb039a2c8202bcb210396201466c40398082435a005c03901a60e541cd814101a6002c0e98039000e00b48ef877d00020e6c1c682ff006a34943ca8d59054a091c03d8057043e46f4366808e80af000402b8ea11ce23b5476c8e3d01f63aea02bc09900024a34490885900ae373c6e990cb1b91015e366813f103e3aa2005c00701a600041c6839b2596002c3be83008017001c069802d0072074c0eb877d23be026400085910b16160c2c7800b1cd639b4737817d1b9d002e2c583950e6e5094775809903ce017c02b864d03d6374c7558ead04623aec490891f027e002c75441eb81320b6c0be8de683cf2d640f38ea11ba60cb474f41e7845e05cc6ed82851bad075e1ca839b00a214b499b860123ee006c08591db0eee0cfa0e9c039000e034c01691df03a61bec40a41d3872a0e6c0a0c071047a4844083413f8f321e5414e4039800e00b48ef81dd0ce2)) (q (ReplayFast.packedGroup 6 0x26a42e481ad143253e410e81370c7218d2340c1b10cfb1594546467b819a29f233cc78f0b9218d233bc5d3100e19ce27985ea8cdb06c42b484e9150d199e1fb8ef70f55185e0bb80b50c2d18d620183ff0c6914ae86f904b0a55190e90b853e81b71c8c06d41b18362190c0e589a28c8716b430c85610ad2159433686670c8519b640084f30b5a1af436085eb0b124d1ca5d94a88ccf2004279866d141e199a336c5690fae06ec1ff8a1112fa0224274916b252a3efa335c04d12e119a6466844e88434abc8f18601001e108232ec7ef255e4c2c32e46678376289a331c4ed089d0ac61e18e790176064c05f82b08cb30ff420193530e2e48ba0d8c6590362072c4de4661885a22da32cc7eb0cb1197636a842e8cb74bdc2bd93d921b119662ea85611866195c0dd81cb12f9195e1f692f727b21092227c3fd07fe02242274645809a538a321c9b7036e288a0d8c5610aca06c40e589a8836306c432286430cab200430d46438362159432286510c8616c42cf85d70f1e121c2b483fd08060ffc20084df0bd21954469849d016247a48bd8117101e0e1428d81a711d2544c8a58eb10fae22a42e48ad28cab0ff420183ff119623b428d8117023a05b49d6844f14dd19462d885d70aca1e4c8da9367272a1fdc9ab813326c208dc01e4643890e200430d84df0c8626dc98d86488c87175c20087d727fa01144c28643131519160e581c712ed06c62b286450ca206c44be81c3138506c60d881b712ed19462cf878f0806100432888e911de23d4466865502f2174445446558ad21cdc1fe840307fe25f450d85c90a7e059c270844e8ca316c42cf83fd0806146428d870f022e539c9d68193078619444be811d140519463c78403080205e42e881b7115226dc4c289570fae241a322c645143119364a0851a8c9346d4a6186288c8b06dc4d445fb8bf6107a321c3e905ba069c31fc5b1078639e431ec015032518e62d485a3159518d621688f70a7d18be47b862b9046146a312ca2704fe27e2311c5ad0c31186e2eb85b10bd5185e964849c8c23172c0bc840308020bc447b85208c130ff4002870f097a045c96d856fa9c227722a4c5cb036e208c0bc83fd080610b43c68acb1532146c0d6811725b627ca290c40307fe04ec29f451f8e1e0012289c3b5248912f628f856f0a410d8e162836328064aa401544b18962457421f91708963112c222914a891f1afc3f1936088c30f3c509442d8802100c452442b8bae079c0d343f78962441201ec17f007a16521ccc3c729690dae1e181948497092c1b58aef023e2e0a1b5c119023a3032125cbed16b2046c6ab4015802a092a184c0150611090600a8240853b005414e42b1802a0ac200bc015002d0c0600a8300853f005414f427f802a09fa031c01500c5084e00a8212841b00541064209802a08220f5c01503d5079e00a81e683af00540eb41d3802a074a0bec01502f9055600a8154828300540a0413f802a04fa07dc01501f5036e00a80da81a70054069409b802a026a04cc0150131023e00a808e80d700540354069802a01a202bc01500ad013e00a804e805b0054016402b802a00aa033c06726050bde23e832285b715f40d3421b8b7251da10cc3d72329077e37b946e83bb433c0ee911f04463f020eec231044a3e1a0edc2190005039e25e8f8b21a608ac87f4027810e3cd2011c4291ed900560138803002a008c07389c1038225ea073c1b5035e25d200ec1fd204d00560138023056a005450081b5131100560138023057600544ff81b51305005600e80270772008c15a80e7262628140fe836b004e0ee40bf861b0c12185c15a86112082039c15e81dd03b6409c70b8015235a0fdc81d401d804e0ee4011861b0c12185c15a86112082039c0ee81db037a06d406a9313003a077c813401d804e186c3048617056a184482080e7057a079400a821b05b60db453b401583ba005400e822f045a088481e90fd1e69086e0ee903b03bf07f44c940e7857a27f40da89808047009c15d82bd056a0e641ef81810c2e184400a801d03b6008c0ef80e727be1b6c902858b235a0ed41dc80c5043629945208a5315b629dc4f586cd03ca02cc7f9421b839227c44e689c906be27da0efc01d00461b6417b40c98b3a4c649a94027935e0e640138a97039626d2013c0c9091e077c0118a090436158401383e5084a26ec3eb842b0ad20efc00393d2884b175c24a93de804f0074013815d08c1086e0e580c9941210b42d885d70caa175c2d8817f0c2e18443048015003a009c30d84f30df2109427a862308c2032410d8097150a144c2ca85490a4a142a216c42d132d03262d880150046064c06491e88c47005400e8027004613cc9b6461da1ce165216dc36d05b518662eb84f30ca90cde3fb903486630cdc19883a08c2b530ca4346138c8a24f2307c6010841181e2d1811f0a3917ee00791e2815302a425590d88be30f1ca5f45ef8026003c0ae45ed8fb21f545be423f8bba08fa208c3b50821028622380a085370d3414d43778c92465a196c7e30659080e0218202848f0ddc12341b387b606ca077c47701dd117e2e88f36848b1fac1224237895e08da1d7c45f23e90b561d782d485270f4c149457ba84a4fb2148c3cf052103ee1f180fa866b060c19a4557a7b2502a090d1050241084e1df82128647171c19145538762) (ReplayFast.packedGroup 6 0x12f629a81b10a1a15ac2b683fd07fe118c25e85970b3e168455d8ad70ade429c1e39367125222cc2d1c1e71d9d15be29a81b1078e0ff42b583ff08c604dc09e8a8107ca06540d1816900da24d4892456d83620ff41ff8eb11baa118c2b544d387b215b42cf84d28adb17242a4c3fd08060ffc0b3816d0c5e14fa269c089047606c455d8aa709e206c40438a4307fa072c07f817315260dc4893423b87b2143429a81b107fa0ffc26985491d6215ac231823b1ba915262868535036215ac1ec84d307fe11bc11dc59907fa100c1ff816702da18bc11d446f88ae11bc6ec44d38b3212f62e4878f07fa100c244c67b0c6a23a425e42db87be0b6c95d43d9836a06c424481b109a60f64290c1cd15b9147e208948a89a706c40e687e915b912f60b0851a8913073450f442d8fd20f6220ac3ed0bba4feca8043d9819e1b1c8e5873f08060ffc20085c70a7a23ec40c905f09b90c8e0fe831e836306c42b08521064610541ec8ad513ce09d41f0842c87b3105419184bd036218e41ff840107b2189406b851f1dbd0f6625e83d9036110b63bd88e2882b105424486390b460ff4201862b0859122631c8561023626aa216c42d082a15840d8832315aa129436384bd11ba0ffc20084d70b9e034486f8a1a885b10542b081b106462b549908ad3094a1b1c0bb84bd0c72100c1ff840105e223742694415864610542e5842d0912147e09d89bc891318e42d1817703620ff420183ff0a7e18d447b878d10462b7c28f8518885b172c31c85a302ee06c4286840307fe4c8413a873f0a7a198447b878d0a9226da20ac323097a06c420a84bd036218e41ff8401120a113ca7c4415944e0f66252866d04e90c8e0d8863907fa100c3c7842d0b920c8c0bb85a30cf623a41ec86790cc2146c28c81370e92045c08f870f29f2281c20a8a0287b30c8c21685c90f1e18e42d18177035a19ec474818707fa100c33c86610a3604dc0a1873f0cf90c8e21685c90f1e0f642b686890ad227640d884011386122448288fb01a22064191456d8ada16b41ec84bd036218e42b483fd080609fc95d81170ade284428d897d0cd223ba2b7c1b10ada16b495d811707b210b431c83fd080605e433d88e90a3515b61ec842d097a06c431c856d0ade18244ee827f142a18444d1460987b210b42e481b10c720ff4201868102f2182446788d311ea23b424485b12576045c28d44898362100c1ff89c3091253e2304c4bd03620ff420086088d030f6421684bd03620ff4200867b119e182624d849d0d4a02c48bf82bb139515be0d883fd08022afc4f9917f04fe02c4511849d02f219ec467456d885a12f40d880050e1e324c34f85c90c720ff420183ff0802146447488ef11ea19ec46a853f02f2126c09b94f914290f6621686390b42167c2e481b107fe10041ec89dd157e09fc15a8609142a297c47480dd0d9a236c26e43d9836218e42d08597085a172425e840129c213cc4f9924901860ad45118a5914d60f6406b86cd04b63252216c78f0a4206c431c8561085a279c34183b90ada167c2d08ab90f622b4a2b6c561036209fc50d81790b624aec08b863907fa100c200864c885b1e3c25e81b10c7215841ff840102ee168c2e6842d11ba134c36682b514c5148640281b0897b06c440286390d0216842b484bd09d22ab225ec6810c72168c2cf81b10ade06c4002870f0776137c34085970bd6175c31c859f0ada15841fe92bb022e12f447488f50f622ae450a852113451a060d8880509be15842b484e9154a1a5455886930ac215a455285c90b621a044ec46958ac215a42748aa509be06c4990827518fa2ab439f85b10f1a27640bb85c70cc11a4e3c785eb0bae16fc0d8863907fa100c1ff86810d264aec1dc81172626146c47488f50cf614f40bc8749140d1a4e4e1868992ee05e434446818f1e06c431c81770d02198431a83db06ce4c4c39f813721a91a063c783fd080610040bb89010cc223b43a4851b0236265233ec1b10c7225dc4ca811f01262642336c6c70e7e1a02227c13701a23b7a0d8c1b1133206c42b08a8f0cda274c0bb86390b46046c1fe84030a3623a4200844f15321e342e388a8889f06c42b08a8f0cda274c0bb86390b46046c1fe8569150e100c28d88e90cf62a7447788cd0fca137c227467b880610043c785c9115119b60d88569150e19ec47d88cd0cda113a33dc56103622a3c33e8a9d0b92100c1ff85210a7e282c09b813d0bae19ea33ec67d0c7215840d88a8f07fa100c1ff81b514160fb497b8247026e2a642d0851b11d223d42e3853e8cfb16c431c81b1022e04749d68a6c8c7306c433e85650c711a2609d86348d03100c1ff84010b8e134c9c4853c8cc3100c1ff86608c7326a42b08681159a4c84565878d0d12278c31c8177158a091453f813d0b8e18d2344c6810772159456682750fe60f843bd83fa8d0b17942d892bb22fe05fc3ca84a501521492340c1b10cfa1a04342827f0d251a1634286810d06201420183ff0d1228644e193cf0772280c989897d140e04f41e98405238a14fa344c6810d121a4e2b289e28d131a14340868902760f64341880507724c4c2b2852114fe23fc40b8749113225ac3e284050d9a29cc0328a608d1315944d446858d0215844f3827f143606d44d546838ac217242e889e704fe286a340c68102ee1e3c2b08565158a))) (q (q (ReplayFast.packedGroup 6 0x535c0d943d98b6245ec0c98049014b0f9421580a524090f16904938686f71b34271930081334d8404c86df0eaa10ba1bac5d70b620fb43f7934b0dd21f3a196c5ad09e64922166d0df0bba0fb43ca81810fe20aec936863129161b6415482f3082906c64029312801300240e481b084831e24343850f0059086616693b683b309840f341b1836200240e089b0839f1b44196400b87be176c00581ee8357176c04d81aa837f469c1e241b9817a0304015413584b60862004c13506f6002412081b907fe07340df81bd12f906fe2ce87d50b8a176c0e8899907be07bc11d942501a226a40ec899103ae268c27785e3121e236c1ba41b9848204d40e789ab037e06e450d41bf826a073c4d58ad3048200241bd81bf092e2ae20dfc487078e16f42e2878f07fa13fc35787f5158a499453a811d037e3b1c3ec88130c622a3a0e7c00904820dec0e783d9047217143c79367022e10040bc81b9037e210c4d44401839a25f21ecc241039a26da0e7c24107b22a640e789b687b30024120837b07b2125c3ec85c507fa100421684030b36178c48888d10a72126a216c4e30807073c4d143d993320734120c1b106f604d456781b1136206c41fe840107b22b5c0e58a930772100c52a81b5143e176c0f783df0476069c56385a1085a064ca8085bb01622aec35284a311a62354476895f0482241c08e87d3082229e2216c5a103620ff42008117002a09048e188ef1576235435280b70945100e0d881cb05762a4a1ecc1b1097a06c411c83d884830ff420185a10a3508e62ed81ef07be46d49b3800b802a069a004c37b026a06c40048239048210b40058acf08ea2a4a005c00b07ff07344d5400b8b3a1e3420183ff080217643ab84750fd24dac00591cb14ba1b1c50585c301ba05e447384dc885b2b4c23a8a9886ff1d5c2624241836207440e589b0847326f40d88520824b141c0a88123213100263fa823926c2002435e8ac0801308e400481fb157100261e392f126fe4d842de800909924992004c7230c7617f41fe80090bee0ffc3ab800b0482049436e91492212450c3a58813129e4494434831104522c9211cc48703620ff4201840126f613fc9be80990fea1a7c11c870f085a146447788d50936138c567837f15b910b65628acd06ff1b54005437b836227b40e6897686eb0ffc20085c309a90bf6272849c847306c411c8ac70b3e2aea11cc5990b362ad20f0c3e902fa068a0ecc5a10cb106fe1fe8403080216643264135836207644d88977026a16642ce89a909fe26da09ac1b11362170429a840307fe100409a873f293e23dc0df89bd047226dc3c688a502f225f40f087d30fb6147c4cc41e18802100c47b878d114a05e44be83ed0bba0dfc1ba837b11fe22644ac856b284a07844d4823b0a1907863d2870f026e1cfc32c89910eb226549ec85ef063a0d1c0f04239837e26f40d889b107fe100c09a873f293e205c48985c1078e08e429585e284730f1c0d889b107fe100c09a873f293e23dc41183fd0fa64dfc387851925e226a20dfc1b113620ffc20181350e7e527c40b896b11ee1704200878f085a0bf445287d30faa26640bc89b712fa4dfc3ba8630826b06c44d885c107fa100c1ff8401037e527c47b881712d604d44de878f085a0bf445287d513323b0c4db94e11086499209ac1b113620ffc20181bf293e23dc2e083fd080204d44db878d114a05e476b8ec3047225f20dfc1bf136e14f429f89bd026b1f8409a453f836226c42e0878f0fea0f1c2de83fd080610049b0937f25e21c3c4d4851911d2065445490cd1d8d14f60df89b7036226c41fe87d326c204d44de87d90f6e2664a7088431346499436f86f509de454209ac13512fa06c40de89b08a5706c44d884e30992268a0dfc78d0a6a14ac4de81bf132a14fc09b815b07da14f229fc78d036226c42e0840307fe15ac29f81430a9106fe29589bd0f1a06c44d883e70a7a15b44be81bf13320ee42d9456d826e4bdc4de456b8806100447b88a502f2152697b897c8a7b06c44d885c108060ffc200853f0c6a23ec0bc881912fa17749eb918b0d8e034426e452b8e922654269850d933206c40e889b089a70ee44b4442d8b82100c1ff949f0cc2205c1bd93688473115c29541d9839a08e40d889ed158e076456e842d07b1122602b918683b306c40ec83d9836a287a0ecc1b103b213fc56b41d9836212f40d881d9018629542db8949257602f402b83d911f622041dc81b110060af415a93131486299c54080d908df096c23043d98b9206c420183ff0a7e14f409b813d0e7e4ae4540807706ce0d020ecc1b10b6e0ff41ff8401157616941ec84e503962a4c4a480b1093a233c33d8eb103b23ad21ecc1b10b6e072c549852d257508ee1dc83df053d08e60d8840307fe06d41ec878f0b9208ec4f68a1f091208e456b85a10a1a2aec269857d0a92072c54983df034e04dc29f863511f611bc4668663154d14362dd84d3836208e456b85a10b92143429a83fd08060ffc2a481cb15264aec08b851b11d219ec237856a84730f1c2de850d036246d486682390e061fe425ec1cb152512260d881b50476287c4f683d909a614d4286856d0b921e3c0d883fd080612f42b78ad70b4212222b7c5350a1a0ff41ff8f99036215b42de83c726ce4e544098f8d02d218d47ad859f00fa042c55d81d70265) (ReplayFast.packedGroup 6 0x7340e883e9231618642ec8399056a18a69fe8b7c8c330ad459845d98bbe0ad460243c5878a0252099c3c70b7a46d49ca936725e204ca241c2b50129081e1038256878b0ad4a50415787c64912088c117269103760f290ec812b120c23a80dc80d30f842ec81a703de06043ca83bb0fce02543e682a90ece0e840348110828f1a941e240dd81ba055c0a381cd1691055e06e81cd1729051e06e848306fe051c0e68b3503922bc411c835f1725051e0de81cd1615037624180dd02ae051c11c85e1839a14560de8b0082af03741bf81cd16a2172c9fe8b2c828f073430c40dd8906177c40180dd0776051c989837f0a16498c06582bd07be055ca4a83fb039a18fc31485e10c6a52c428a92fe8c6b0724574451590061bd43c094e881bb120c1bf80dd039a145431a864d8a3a1f543204515839a120c06e837f0c6a147449b863e81bb0dfc0e685150c761f5406e4649837a2bfa320c1c915f518a60e494b1016e18a4575463f83922b9231dc1bd1629037606e931f15fd14760e48af889f313e428e4639a88a2b920a3c7310e4e051c1b6808f0dde1d6c3c4432386a60c8a31ac3b907be176c11d9437289e49bc20581a724ea063a317c38f27d518a60fe8ffc81331f8c04c442587da10921cbc3bd072d10563cd84148a270f6c289442b87ca10aa202c3d3080908663a9821887ff0ed41ff44ff80da1a3a202c13d08090a7627f862883a705fc0e940698fc6073c1e0862500d215fc3d686b7011e0a74164448389d6120a312c3c100d21eba30ac11b1a9d120e0e884828c131f4c3ec87db091a2e9a099d2f5298604ca241d4a10c12120c24681cd0c2915e63c68717069a0b0c08e85788c2b2dd45a28b7d16fe11f43ea80448907496c30491b5078e16f497a92f106fe1852131c48304c518261bf87d30fd207340e88b7f16624c7c5a24157a502055c80f86088c33072457346118afa4bb2304c157281e06aa2ffc0d701b23182110c0030bfe08bc11091188bff44cc11291028bfb036429945f78afa162426140c7818e50322e5cb530faa2d422e2cb2b0faa2ca212fd25501c604ca057c25f015d16ce6b28d63081e35822cdc57f2799048620e864102410c3637d830c8adf0f0c0c9456d81ae317a1cbc397278915ae3b587651cb514be06c8d36899f4c5405084cf228112c6258852e8a9314848e981328a0b1414386453f802204cc211442f817610ba29ec0971c6201b40d240398722509401c452b8bb60fa48c581a702a205f218cc1fd06310dee58a87d5162503761ea80dd06f50dfe15d94a1055e0aec1bf44b989362e4a057c0bb015e16041b5414d869a05321bfc52b03a207341bf87d3097212345bf44b9839a12e42f6437f839a07445a2852b01862dd41bf849b16fd14e624d8b748a570aec92d42958d9a0a54284443985261fe420143eb852616f420194e10872142a0aac15507d5148600d800f0265042602181088807100c29081bb03962c3a290cc83036a2de2201c4030a42071c0e58af48a43300c0e08b7888070a4c32884028a3f13b491c450da02a40443db9012848f0fa4123450b89fe1922217c0bf0055044e38481130a15100e201842f1739141e0fe9410893b103c24e44dd8afa4f1a149c29309ba2e7c0e58d99038206d4612827f1951138e04f8f7c89bb0a4c26e841509c62e3c2d681bb0c322c3a271c4e303762c3a271c4e30fae2e84122865689c7071c57a85b127fa2ce473c83c3056202ec05f8193169a005c1f684e289df1a343c444e389362e8226ec1cb082913260ae8557021647a2262c79723f50ac62d882b0801300242ff445f80122032216c3c307b110562168415056a2de2216c41516f20a4c5a6842d065a2c3c22f81af15e910b65a6842d171d117e3c6827f07722c3c0d9817907aa03545d088070d9a10b45c780c316720ec412d853321164d7444188532626117c18a8b6a885b12842164415882a13140e0829309920cb40da8bba8993305415d8bdd09420ad45f344c5882a070460144bd84b6154a20ac293082a12f48bf81b301620ad426280c3036a32ac62d8c4b01b2096c9ae88830ad2206c647808909d20402262c1b5192e316c25082bb189512f620a81b51905128e418880f23d1105614985b10bae09fc20a83e904a60b740d380df0c7e084c6888d5109461f4c30d84df09e615946c38d8f016e11f438b918c894709fc2d893fd0c32361a20ac29304fe16c469984150fa6186c26f84f509e635fc6c3847d0b4a128468883c306d60f6405886571b36489c46e88d10aca12742078d8e882b09fc20a8d11126e361c507931f1b35121e1df83d8882b09fc1e180c307b2361c32b849b1b350a4e20a8b9d052610be0e58d96882b0a4c201c1cd03a22de2149c403082a2e7414982cd085d0a4e20a8dab056a100c20a8da91a7e121c5ce82bb0525126e91388e10a110a4e3c68d1f0762347c12d83b907ae102c40182bd1abe4794318931319fa0d1c6b9808703ca0b0c0fe823510d622841498e84890f2e74217c1c1184505060708140882b0ad42018415039a0b340e48af4885b0aec59c4415882a07345a68ba10faa0aec98f8b38882b07345cf440388022e740da8ca6880306f40e68b0e87ff0f843f68c7087fb4a0410a807b257106ce96d917f0b6205fc3ca85d5094a09d463e80a90d0a32442ca40938126)) (q (ReplayFast.packedGroup 6 0xaec10e8b35172602cc2088b5b0e2e463c9928606821b014c5c78807056a0ee413f80a916922c2c5ca840726262da2029c80707e2014c3cd841503ee06cc48282bb01a2083459b93d5119e236c2b4841105ee0432106c2bb29f204dc48280d10f36201c2b48411021a13b49f441b380a606cc0fb82bb056a0a620d9c1f70366241415d82b507ce03441f884150f3618a40bb820d1696128459b420d8b4a1e3427d847d09ca171c17892dd11ba1a94a3d82a5167d06ce3cd81b30576125431481af1602128457f41f787e210542d2917f25b60ad413f80b1022e08342b4873703ee2d2c1268b0c83ef13ec207851b11de23540fb420d81520ad45a984a105762cfa029c807073e08343c7831905260e042e482bb0822014a18cc2b52636087414cc299035e2c04a228afe853318e4573420d889e2e9c57c83810f2a12941f085d505320aec21280b5030253e437493fb063213949ec8dff0a260834029444fa64208740d9439f856a09fc1f5844f0d0a2e645a8839f1625113e0548685174d0e0658981af15f106ce57d81af162904365998b8915de2e0c4b18b5880a72e7c59e8af91732014c5b0404580d201142b0810d16fe1e3c5ba84030b9206cc98d8b7d0b4a0e042b4856516e62ddc27684fb081e11f4227861715d9113e73c82b101622d140fb9279244d0e0698d8b7d0b4a2c1c12682af168906ce201810d16fe2dd459880b703662df435283810ad215945b98b7727fe233c46c88db10f612f45a282dd01a20bda1c0c5c9160e15a45b984ed085211f49ea80d724f213520d9cb75166202dc0868b7f080617242d787fb288a2d140d985d70ca20fa416e92990bd6032c37481a701a22dcca89813708520bdc804900b11be1edc40b85428367142c92b410d8ac212545a280d916ea139423e84030ad20aa41228b73160e464c5b2404580d201140dd81c716162bc41548b950ca22e4c3eb85690aca15845c08b8d080610a408683c305620f645a48b69093a1422086c8010ad22e042b082a9172a175c59a931f16920bbc8f182b31646027c0458fb2808b15a4086925700be06cc33480450653158420140458bae159433c82a90cc21f5c23e842909c2071c0228ae707d20b7422781a6836715a4086805f1002495c2eb85650cf2103c2cf82a90cc21e3c2d7931b0ac217ac06583e70806199c6fc847d0b8e198c0fb410d8ad220042b084030d0a04342eb82a90c36159426f84a303660ca43eb85c907020f0c15883d90d0611f4022865b16862d2c9aa849da4264b821c0c47d008a4ff45968b3716660bbc207842923c6452a194cb9b171613ec2e38329167e39e433d80b101b207dc93c82f6865311f42d2878d0d4a02dc9ea92dd11b20e0443d85528367128c2eb8b9917121a041948b3d078606cc1ec81f716de4cc446743298f1e11f45c48429081e167c05b862f03ee0bbc46791e31d6219b2086c6850ac2100c08685650b4a1e34400847d0ad21cdc21485b10ac219f4251840f065212743eb8ec7229619b48f188cf0036003c0fb80b112a10ca62b08569092a197419480e901b24112342d31b0a151a0e24d8b468d032e9c32886608cfb06ec586467b8cc20ac45a94679838e2bca336c5c726e119a60e38af88cc713ec9644309848a0c22330c1c715f512760dd8b14865306ec58041f78b3e11f4270849c821b2df40dd8b1280d3198415d8069174619845c88329167501a6330810d17220ad45a782bb167619a403481f6821b19845c8810d17460ca415d8b3a8a6f489c442853686530ad42508b4e821b198493183b906522c440bc8b910f260ad43fe9351236a4d9c5a7846b26fe2cec05883d504b6029c331810d07420f84334d4451749198e3fe93610d3e4d4459d879307720f6c0aa851307422e945af82c10f1e3c0a330cb9116f619845d18c8505522e943eb93fd0cc62cea330cb910cc2301435f93610fa6123c5d28663855e126c5a7405382ee4a4c27d80528cc3142c60241498d9a0b0c0a4465b96861d245a6465996de1d245cf462fa88a2d42314cae515ce128457c434f8c520d3c8f54629963a0d545aa45bd8ac208722a3c4850be5109e5768b77023e2d5a1f3c0b7016a2b920d9c0b1016a39e457c40a984ea1754252879502fe16c48bf81b318fa02a42a343098fd6033c21385b10c5d08362e38292839f18a45ba4155a6c21adc24785bd039e0f1c0bf879507ce0c240aa820c8c5f17741f687950cb5189609e813b18e50c263f181cf0c4a1804184453f8a7e2fbc08e8c128a7f046408d8d5a86131b541844511a53a04f42884133a6a204ca262d1c70e620f04a02836d0e420af43174335876a4c4a130c2c304c1083618486d5066a083404784c5205614fc1324657827a04ec6374619827a1d248d04609a38a4682277c3c10e62471c1b282c50d6e1ac49f580d309dd1506069878888e71c5ca474155839e1f8c0aa86b7239d0c662ee83ed27ee437a154c7e924a64f6a0fbc5dd07da509497b90df03021e541dd81f724be0aa42394261879e0c620abc26102ad07660ec93d285c30df4170431986a60c62288c7490a810f161dd851087331b7c3739360803f1d2400f4095812a120c0e681d116e90dfe1ad8357198d02561e283990fa602549bb81cd090618241bf813324b518262f6860916fd17660e88b3087330f142ed809506fe) (q (ReplayFast.packedGroup 6 0xa4c061806509a6200c15e8631068e4c7c0a443e7828e02548e180bd0b764aec12684af00ae15b403284830f360a4c00e8b5309a6200c2b382bd16e22e2c59583fd03fa10a488b4147812a030c00e85150c924c7c1f34095837a1e6c0328095052611ac2bc80c9092e2d2ca4282bb0162051a24bc0950f360a4c1dc801d0192125c2db94850576134c9e385572571125e5c6893705762cda0dec1bd0b1911ae28a81bd057611aa1f3c0650c750dee2a183e7039a0dec00e85a487cf0dec00e80c3039a14e21bdc065039a2dfa14ec531039a0a7428e8531053a06f40e6801d0bbe3014a7082b507761ff4578824d0b1a0aec065863f07ce0af4a58949509cd0a760e6829d06f612e415a8b50853b0a7424b81cd0b262d14157850a8b2707342e0859316e917060e6801d0186169698f85d88b27007424d44b9839a007425c80c3263e2cf225cc1cd003a12e22b6c07900fa4ae22a0c385034d14c603281cd15f607340328ba7053a01945bf451381be1e8a10bc7f5042d12be1ef85bb0772470c95d88b30a6111ae00e81cd161624dc57f40c98b82007406443e181b22eb2032c2a900c90dee0e68b7c80cb0194a5041cf803a07340e785d882670e24944406585760ad40e6813307720af43f8806529164794074801d021a40e40de860884df03642b641338552485200ec01d03a209ba00ec1330d5e0072137c1cd06f6496200ec1d1003a0dec289413386f609bc09994a106f706f40e6801d056a1632099c01d0fa61b6409941f786d2150200ec01d0fa60f840fb821704df073425741f787c21f4c10b83e107721f4c00e81bd039a4c4c15e82b505a616942e285cb06f60f3c0fe834b05760ff48f286150752096c0f28e6703ee09bc5d34217842e11aa1f0d25b039a0f8415d863e87c30ad400e83e1039a07242c98af1288a2b9a1f0c3e129c2496a1f0c01d039a19320cbd2a12306065a1d5d4d128190a761d5821780420a720bdc0d918b10076154861905760f8416987d3037a073490a83b9056a0af498994ab02f604343048b0101d2479410b801c8c330aa4a504191a542460c0c842e7875207941ac82e684df079412d878d079e0b0c1a5826f0f3a4b9230bc38729b5101e57d8ae115d6101c5734615967e1f5459e46098b1a2bfc0f28afc894b07f42524607975607945d44149965a052459f45ed884e170c30a45e3a3c645cc03c81a28b87046408e8c0082932cbc0a48b16828f2d245a98b51028e2cb22c6c24d02662c0a0e9c5c303a512961e884a48a23172428844838772120a239c5a108e515e6275804480170ee400544138826349a126c2d30499154e1d6857888cf119c33344e783ca3fd21e4c62d0d723114950858c85c30b8413642df91a2208c16f41bf837e0f24a1641d389ce0322092c3a30692014a00fd25b279e0b4c12694a103a6154c09285dd01c24e1420181d1039a2dfc5b2801f16ed019616980648b270734320417b839a2c1200fc4eb003d051e0a3817a80cb019412644818b2612022f0c6f50df64d820abc18502ad175637d86f50f5911d634384748b730094a2b45a3a46a4fc22a9c5bb1252084a257c5ed16fe1f6c5d34433895612bc37e41ab8f0a10ca092c3e9024a4e0c0be87a30355093612684130266154ca50459d8412063a2a9c1bd07fe073458a83d70b460ed42e09215098e4f3c2a9880326260aec15e8b050b722bf494e896d12de2204478859d01ee178a2d2cb6f0faa2dc22d1c7d3098a0dea2ccc6050c021db2200c803066909360998401037a093223ac67f0dc61bbc1afd23d005909362cc84130266025423a824d057616942d1835f0b7101ae33f806a8b73073457f45a5839a2c4a2d1c1cd1629167612d8a128b3304cca5045918166313a2a9c59d0b32328a209c1330bc101a6a028068820f041c20944efa90613ba099c553081604cc0e68b408aa704cc0e88543839a2d12004c869001104ce15481328a6349d4290941e89b3513c86b42d18b46076ea0a92b88267074426c85130576074426c85131006076ca7081330aa5076e0e884d90a260f7c0c0859106ce0dc41fe853103b607345b187d516c1076e1b883671006150c0ed82d101cd14c68ee946d257207bc8df42d183e607d400880130c0a0fe4168853083b71a2c8c0809f09d61be40ed459189b2074428988030c62154e0e686348a63000429881f48a87073458d4513839a2d5a277c0ab0055136615481c903a213643e9841103a2072426c81cd15da2dfc35785ec89b3102c0e68aed16fe14e4061931f1661120e241800b8b764aec005819489031644240404180824a1a171cb6d174a1d245ce426985860ea4457826911120b8a0e2c2c3079e0712134c78d115a22bc450895904d113561159026894b050c9978732893b3e447c984471f1912561c392d8889f516c6904227889e089c11482331f0d089e88f82271f81113e89d8f950456441a106cc4d041a31aa212c10b24810e7e18c9213292d0c662e4861885ef08249b340358d3200d2178c5c9080a1d2409e860882ab1f8c0aa42a587ae4d9214ccd431af207f4681427b89be1362126c5b9111908360f28c3a83ef0b0c3c7882f11461edc44a931c836709ec77f40698fea13ba029c3cd1161011603480450ac21594029410d81b2035c5804053900e014c5c78b8d09f6043457881af1616) (ReplayFast.packedGroup 6 0x874208813717b215a45f08bd30b3e2f5c38b840f0a3223a447a8278852b06d4572409387b60d9c1da82c50126487415e85b884ff174c403823b8b5a19ca0dec2b5037908e62bc800b0bf907be2bc81af0bf9076e423884510ee222c17041bd837a002c36481b50d8906f62a181c10d89068685b913302ca42020a4c0311b9611c204ac1710166306a03bc1b5187d009e1a682c30e2e1ea2005c2bb00ee009c0f780d10472002c9c6827f059a0ad415e850b0d4612e427584e705320f3c12d9359097901de03b8027001601142ed823b04724e3413f82bb056a0af42b686c10d2a1b2c05b86a5012a102c2094095823a025209acf2701fa3eda03bc28b0f6a009c0f780d107be176c0d3823b00164e3413f83b902fe1734366944f27be4fec055818f032a49d42c182f307f61f4c0a48295026a126c0fe862f056e15ca013c3df04fe134c15a82bb00ee4f649ef85dd004e1b14324801d037a1b3a013c02707be0ad41f584d300ee4f649ef85bf026e09fc0d087d303b61bdc35941db83421f4c01382bb09a60fac13f86cd263e18e414d839f0cce4f3c30c41a184fe0af415a81a105a2021c0ed42d181b218220edc0d907720f7c15e83eb09a601dc9ec82bb056a4f7c2be93e12576042ca2384dd12920b4413f86cb082212bc20991830ace07940118496834318c41a383df04fe0af41f584d300ee4f6415d82b527be15f401381a12576042c26e944712920b4416d80871e72076c3a4877b1e81076e1f584d300ee4f6415d83df056a4f7c2be83b927c209fc214841103b50b6e2ef837d0c11009e269807727b20aec26e82b507be09fc1dc93df0afa17740d0894925764f8427382d1021604cc06c807b057a0a640138a2e852f1b14324931f0d9d01de95c80d125ee0aec15a84d304fe0a5c03b86c50c92007403286ce852f0ee495c82bb07be069c2be93c701a24bdc15a84d307d609fc35186b30c721b34369931f04b60a5c3e9888311ae104416c81db895e159c3544077a5720f7c15a81a70afa2524939807703b64bdc26983eb04fe04f416d87d30df60af437946fb8df60fac09e83df034e16fc15d827f0e920a6c94e896b102e468430c93cf263e199a30cd31f0c311bee1f5813d07be069c2df92f7056a09fc27386f78e920a6c94e841312d64f3c40b91a10d290b6e1f5813d25720f7c15a81a70afa2524939807703b6034497b82db0576134c13f8631057a0d1c379837d0c12021c1b686090d96460c20981e51ea91bce14c86f3145d0df63a486cd0a660df493446f3810e3d5a378c25b0e9214ca26ec4d307be0ee42f788b3257213740d345738ae6126c30446eb9f72059c85d46e78186301234bc53903fa1a9a171c5f1078e1a5c8da401d803a0b8a372c01d28fd0a6600e8298808b007402246e1803a51d236ac01d280d1b4e00e94348da3007458846cf803a2cea365c01d1a0d1b2600e8c5c8d8b00745a746c1803a350235dc01d184d1ad600e87de8d67007469646af803a2fea355c01d1a951aa600e8d6c8d4f00746b346a3803a35e2350c01d19411a6e00e8b968d3300746c84695803a34f2349c01d194d1a2600e8d968d0b00745de4683803a3262340c01d18ed19f600e8c6a8cf700745bd4679803a3672336c01d1b1119a600e8d808ccf00746854663803a2d7a330c01d1ab9197600e8d528cb700745ce464d803a2db2324c01d1749190600e8af68c7f00745d1463b803a2e1a31cc01d1a1918d600e8c4c8c5f007468c4629803a344a30cc01d1a39185600e8b268c13007465f45fd803a30ea2efc01d19a9176600e8cde8b9700745ef45c5803a30a22e0c01d181d169600e8c168b2700745f8458d803a307a2bcc01d179d15ce00e8cf48adb007469d4543803a2fa229cc01d1a6914c600e8cac8a3b00746cf4515803a32ba285c01d1b4d13ae00e8dac89cf00746a144b9803a348a24bc01d1a71120e60380b51b1511ae839844fa10210f483c43e789ca13a460543d59782071c64443c98bae48149cb801687471e5c3cc802c84f3171c27d8278829300740a48d2c870716c49d6437b8d7a086c308866b268d0a7600e844e826716ec0dc802b02660652148c01d1a2636746c484a11a690a3600e8d1328b23672139c4b3106109a600e8d132336354a106c01d041909363eb8c8c84031f5c07341bf874606fa0e9c2011af507463a9850e839f0eb41fa933d0ae609a20e6c01d0ed1072695b81a7070a4f1a0a4c01d029235e20dec25b0bf9051e00e81471b3d052624d8d70828f051c98f8d12828f0074061849b1b1103760bc83ad0f1a0b0c1c1873281930f540bc83ad0f1a050c16187490e66322c4268851109e20244408895051a0a4204ac01d197e341c1398d2c80cb096c299401fa202535200ec1d10392007c04a82b5039a2b9c0328afb003a0aec98f863e812b496c00fc095056a073404a94a1053a007406e801f0a262d5c06483eb0bb614ac17780c109122ddc2b181d316e5032600e80952942037400f8b5701862cc42dd84eb07d20a7429a80c916ee159c5b985e308520acc58f8191013e07940458f6c81bb025414e879b055e073a04ac29d06f60734126879b003a06f404a80c3238616ec05e92bb028e120c257829300ae15b40a48b2d1006159c15e8631168e2c641e4842901b905261f3801d037a051c04a879b0906))))) (q (q (q (ReplayFast.packedGroup 6 0x75e2ad841e804300841df81d7298616720e6ce1304524b42083c2c507b6041a0e3c6c90a12145204dc3bb2675014e6428c05099e026c15783e9038e0e9c0e582990c9a17742ed86490cb61f5c02982b30da9071e1f483bf0f361a9c01c867b039a18a40ca93ad0b420ec40588117024e048c180852b03c205f428e841502ba01ec198831905361b1c47b82ad10e6208c12c82710f3a468a04dcc05077e32143cd81c7008a072c01c8195275a048c148842f013616fc067d2f700ea437a04dcc05077e1e6c0e38045039600e40ca8c85275a049c14880bb016214e433684cf0fa607ac27280cf01364bdc28e9227057223942ec882d010e0402067c79b0072011420a81fb0f2a033c8e587c707da152c2bd41fb8a3a1b3419841c7980a0efc2678c850f3616ec37381d7270624a40ca93ad058e02c408b81c70396073431485390a3a07ac2d083b104b64c7c366853326ba0cc439f887f052621cc41185db01364dcc0d2879d00f213e42ac41c78cf619240a6c7d7052d00f601e814d037f0114356804529c219ec331864d0d7a071c32081fb0be21f4c3879443037d071e02294e1038e19ea133c5370a3908e606b80d90d9108de18b9020829b18fc01ec03d029a082610b8c0483d7036429c418f816a099c317414d807a072c33c40d186324714a04403d900606d401e8531001613aa01ec1b5007902de31a800b043902be33e800b0b2502b613380b700161a0a01ec4c505760eec15a94e1038200f400584dd0b26150c10e80cb0b4a02dc15e823907fa142a01ec6350d0a19f434086830d92096c05b83a926c24dfc9b382c3069a1a7c387811726bd009e05685248047301401382af0cba19ec9c68689007a1a641f48039056606442ec8269010e159c33485e3013e008a01ec6790e2e047423988f3055e0acc40e862905ce1762013c67b0cba1a9c0138689007a1a640a682f10fa61b6428e403d8cf61a9c344813d007a177428e84050e92225c47e85670d12171c9778668807b0fa40c08039034e0bbc14f93d902ba0e341e1848900ae00f428194c3095a11fc3be81eb0efe1b5c219402787d2060401c852b0bb600440078027053e14042ae8489271604a41c68595009a030414691c10a9608dc27b87d300971dfc37e402787d2176c8c580d1034e04dc295800f002619ec32e86a7069a0b0c33c83ad00721a640a685a10e2e047401387d305ca1a7c9b5848d110e147446d889107a60d743db947b0cda06e484a91f7098612fc23d827a807319e42be8597180a16dc2dd86990cda19ec64282a90a3a00e432e83ad023a012c05786a7004e1a941578628815f4e34157868908d218a2025c6990cba1c5c1d6867b0a72012c353938d07ca1a240d3918b284a48b40a780af0d4a18a2057c3c3085e15240c7404b823a0b0c1a682e503e2221a01cc6790b721f4c6028c850552147424685bb0cda16142c1857d00960a4401c857d0b0632141df942304121a9c29c82a90a3a19ec2db86990b760b040d280af026e026c34482b906321d242ec88ff11320c8a160c3cb0a721474642867b0cda15f42bf819f09ca1b34913833110321a244b687c50e7e15642b1904b09b213dc3754039877e508c1048539055214748c59425290600e421783a1031e0bac176839709ca1b3414482b90dbe1b5489a420987ca4f4c0d3814f0071012e1df87d3091a19b41f482af05de069c8c58629026e034406f847d09ca4f5405b82090b3a4634467926f0e1e236c448804b28a251ec183834706ca1ee43db82c1063a1a9a246c5c70b9a1a24246851c8b7316e460242fd88fa0bf22dcc5bb0b7216fe28e866d051a0abc24d85388b730aa464241a1834217d22c0c16702da41422bcc565083d12a625484470882429a209c4130c4a35ba282c52502610b3e28282cf02b1076e1d481db0315099e05b80b30b49025613380948ae7099c05a80b3181515b62f685c317d515ae2b5856d22ee10ec8ad456d888210f48aa456ba2d24524223916e889f449c896843f1f2106860d0844f20e60594854444f887a111c22781652161138e10f84e289cf0d441ab86aa829b197433c8699029a1a9a1e5c3cb0a720f5c28e43cb879a0f2c27343a38cfe1a1c1d145118236198205ac0b5016e0872285d49503fa07947f442998396301414c804489d71aec0e0863e89bb1abc0e0864c89ab08e40e0861489a717140e08648899f4f3c602446389da351a14ec29d0c510aae73a82ab23e1088e2318f3d207a088c818446388c63cd41128f3288c708c426a434580065334a4c8f8280fb01f41a2856b261510962319294846714b4212422d845a3db411990e8845b08bc1168faa89730d3c94f8b5685e72df45ab871716ed07e61c2940081430bcc26780a103f112be9b18dc6895342dc859843b2155125e7a48f4d088e3d3a238cf7f1f3a08947b544138c4a04e464b439f873e0d6c1a98d62873f336c1a88cd086631a9c28e839f0d310bce26782f3089210ec7d542f39f3a110c8a142e18b024b3216dc33118cd06c61dc81b085a3079ca3c802a859b175c2d79296853713ec2884299a84a075a0d4c5d70fee16bc2f587930ac21e041b48813066e0e140d4857b015a12a49c042958382087657281cb17aa172c14a856104390a562b285ca84f32014208421d97b62f7427d85cb100e0a545d594f9065a) (ReplayFast.packedGroup 6 0xa2c3e987f1038d015605891c30159010681480411fd5012e02581fb00aa1cdc0cc8099009609ea069c1c1008901560e0863a8097034c02a86690096188c39b404b80aa1cdc00580df009634c206fc737001603ec02a82b101be343a025c7370016015407d83751b0a17346bd83d70d9a489ca2288191a1e25b42b0842d0f8a012c1f540df80aa35ec27280fb0b62091c12982dd1b06037c0e982131a9a15946be40fb80aa19a4069c00b0e6d026602286231611015602a87370c46017e0e5804480ab072c31d404b8e92096201ad2af0c1a182c025401f8f36015401e801f006a1e0400240358f36015401e805f0aca00d202fc79b00aa15a401e4035803e1dec3cd8055007a4d5c10b87f50132086c022805f0a7e092c044931b016a00d42d787af21c2032c00f837301a63cbc7948f2d0f6e06a40da83d481a74bec00f405f8f36015401e9357042e04c43fa8099066e1adc10d801f06e61a342b4841d00be1bd4128849701a641cc226907481a7112c224908081331e0400f407d816a304c0598d168097478c00c801b0999007e10b801f0dea007c03e879b00aa00f427987f50b5e026402586f908ce15849ab8131008a13d498d83370566027c8ea806902b640bc16e82a100be138c258845507e607045e34099803e1e6c02a803d0dea324a03ec79b00aa159401e404ba4ae1e6c02a803d26ae04c43cd8055007a175c0c0801f09e6011427a85af0fea1e4c2b0804b00d24f649ef8385239e1ebc358854680d300c40b4814880970a1426c81a4803f00d43fa804b0d1a1bf43cd8055007a0acc15e811f0ac24c6c9ab85690aca03ec03e81b3003e04c4069806922224a548f181a104ad007e358879b00aa00f498d93570f2605fc1e3937d01321c8c1f7813908465224132801e836701f43cd8055007a00d43fa804b0d1a1bf415982bd023e4c6c9ab8793022e495c0bf83c726fa026421183ef0273530c0d9407d8f360154166803c8097047c022879b00aa00f498d93570ad2159404f807d0b7a194407d804b0d3e04e41048131008a098c1258089093904e6377804b8f36015401e80350fea012c19b411f806a1fd435e811f0df903ee3cd8055007a15942b480350fea03ea03ec79b00aa00f42b285690b5e00d43fa807d0bd60dec07dc41d220a50cc19b407d80fa01543cd803d0ac2056c2b4809f0aca4c6c9ab85af0fea085c2f5813106f601140698163006213b41cf407d8f36015401e85650ad2158498d93572642324c00294e1188a1dfc10b804502b6027c065813101a6028488884e300fa33e46638cf119e60bc466840d38262032c022815b16ba092c1388fd680fb00a403e80d3186204f461c40d3827604e4669408f86a6351203ec5f920a501a611e846a80ab085c04787f500aa1adc35880fb04f21af435f856501a601a403e81f706ce0afa0fbc5690ac20f14107408f8fea015435b86b101f609e4069803506d207dc3918569011e082c3379513068101f615983e304f203ec2b285af00aa1adc35880d30d7e1af403487f50dea0ad42b085690bd6083c4098587070e08640478269042201f48f1427981f616bc02a87f50dda19fc04782190b0e17aa107d1050f121a7c622820e84c7032c7ed8f4720de41a42258270841f027c06580450262082410780291fb63d1c0448270841f032c022808709c6117478e9111086209c2104c20906b60d640e08bea841308240e08bc484130d5c66c8bc7196a336c28f8cdc831f332c1ab8ce281f70f141044055a6f6015498d828c80ab1fd49bd803500aa538408f86fd09e6301202ac3c526f61fd402a91cf0b5e301202ac0550fea063c0fa872d005a00d413c86fd26f60e1c1c283bb180a03ec1b482bf04d2084427a807d0ac2478a07dc02d01a603ec19e820b057d07d63fa937b066e53a46024055806a1fd413c86fd00aa17543d583890641015602a937b0b5e0f1460240558fea4dec9868c05006a1fd48e783890d3a16241c2930d04f21bf49bd85b500d213d402a82b304c64f7c92b40558c0610741c2838704c6032c0fa82bf0ee61e04098809f067a015410782d124ad09e69bd83c504f230120c7c723043215fc3d5411f8cfe1a1c01a87f504361ec4391838906bd00d637186df26f600d414680350dbe4dec08f94e11809047e3cd803d00d21fd42da937b023e04c4065818f1fc23f9c7f18621180a0fc4a7482bd06ce1ad43b991d51fb625cc7f28fd9045e248c3258674851b0aec602427b838207ea08fc27b0c82198c08f869a84f71b942888592806b00d436e82798efe0cda01ac0350dbe0cda11ec23d20f610ec83a423d888209e20d0c00f2189036e64181ad180500d62b285690dd2158498d93570b5e1fd439687230ee61e0487c83990dbe04c464991cf070e0e1413d80db080600d411e922b067a15ac14281a1075612fa0d0c04503420f9c254853b027a118c08c907b04f3111c8384035814218b44b8841d04ae013401a84c081b7036c36f827884f71b7c1cc8c9300bd09e6649931b057d09c62b993a281b71cb406d42698cfe1d7436b82110cdd07ee2e08269182207ec5da85bd00bd09a6577919917fa0af45e48087013e09a45f683590b821594606824b02621c5c7a387811ea109a68cc8bfd0b8209e439b425984b2358439b800b17ea07045b3425983962d9a0fdc1990e6d)) (q (ReplayFast.packedGroup 6 0x2d403e80e329f2175c48283df03020ad415e86f927be513c0558135016e3c940c38f19025e08949e48f1a830f105c0f9822105d23c7209ac07d056a00cc15d80770b7a0af4069821d178612845e840e3857a241415a91dc80fb0aec019807701960ad415e818700fa201c0718135051a08bc05a81d303de3f4477d915f0df908be03e8281026b038c03e82bb006601dc05a80cb056a0af407481d3045e3c52071c07d100e0aec0198077016a032c15a82bd016e0a6420b829b1e5e3c7c1108f1d0d72001479582a51e4603dc2488f15026a038c8c442a58dea03a47938f150f3a09ba110cf1f054a1be427a8f25045208d41108f1a854b3c7c79184911e4e1bbc79280a104520c9478d429b80fa0af42b4809e853301f405b8187057600cc03b80b501960af478c828d23a2027c27a8002851b0ad415e941683df074c05a86e90519061e0c382bb006601dc05a80cb056a0af407481d303de08bc78a8281051b13947ea4281857a13d404f422f83a603a405a80cb09ca3f5427a81df811201120c3c2bb006601dc05a80cb056a0af405b818703be027c0af8f250dd208940748f291e363c542688221864a3c820efc033057a0ad415d8077019602d403e8807016e061c27a84e51e464034a0b8225045e3f547fc8fff0502424c13a850d0bfd061e05b82bb006601dc05a80cb057a1be4377815f08ee3c8c793849108da3c7a0afc09f04b23c8a097cf1d045e3c9205bc087008901f603b8909008901de005803305760af403e812f008a06d405b8c2b0152511403b412f80160ad415e8c2d036a011203ec2bb057a01f40de917f29865194022815f036a021c2b082b5001606f405480e902b206c462d8c6118a63d9409e854d1e6215a47b184d123c63d7203ec07d008902de0058187016d01f6005818700660aec0da808700fa02de05b8099094200f203ec0d900160ad4074803309ca0aec15e80a922fe02c40af81011e76209c41485e111b621cc9138c51097a32c2019c2bb056a0af4146804501b201f400580e9036a1a0c6238c35015245fc12d8087193a02c4a32815f26ba1b3443f8f3f10e61b8c1cc86e9235e07ec0198f35044a50ea03ec045057a01f40e08bca80fb011403e81c1036a2eda03ec045053206cc03e8045010e0a3406c81012826077a03ec28d057601140e0821d04b60a642de8c19057a0ad448291dd289e520c04380d901fa077c43f8823025e13d437486f50df20c3460d83d70d9a4c7c2e68209192a3f2c7e185710aee1e7411a85650a3201f2097c807008a49242d5812f1e9a104429f41df851a0aec02281c1043a096c15a8299120a513c1ef94f90bae201c06c82bd08de4d745fb8c1b066a09d418681df055607cc1978220853307042d24209a6ba1b3444188d704110a3615a81bd01a62f940058c57050b06d40d1427b856a03a2138c27119020af413cc17b190209c60e58b0c82f730dc3508b0d0ac2327c13c8c7506a609c435080a9056a329462c817b06f909e63508b0d036209c60e08bb884d31994a69426581a2098c0d488c880971144025426388a6012a12ec44b0095022e045804a810b0214025425989c2012a129c4490095092e223804a848f1114025423d8886012a11cc441009508de21f804a846b10f4025421b8876012a0b8c44d009502560b8809481f70b1407d4021803600820e6c64f0399041e1b0810681bb0f4406e421982520f2210bc56d084d044e2aa811284274d5c04d42118b42154a107c35b06ae0d44660420d869e12e458f420b8b6247a402189508413136c2ba84d681bf139c06f41fd83fa0824812830f20850826188823683fb1d4481f41fb83f6411c0798fb483f703fc92141f78872100c986829283cf09741db83dd0741078e00585610362056a0e9c0d701b230b2044c089009506a62cf82de8347011427981b30352068c18580450186002c2d882b50cee03a408683eb02b6408c3a4814315fe019458041c789d2012a0d4c1a9036713a42b4804a835302a4022800b162a068c185856107d6056c0a182b509e6035c074902283470114061800b0b6202a415a8677021a0fac0d88b71165e2d0c582825b0d9a0a94441856911ae0b640254095812a346a0d0c17f0302495a0abc16f02d241520a9c06f237e481c0ac411f823e012a0a4c429009504e610e81c10d9d00568c581a70af6031400a8436818b4f642f780c480131a44004411f889e2e147c68443224903ee1b294dc811b023402540df8c9a0d2433140a188f2028402540a78a72072c362409b8f3600f404d8c85098e498a04dc2c507821e4c04d828b02ae0d940a982f7037a301204dc3e503020b143c9809b06c230149b382f905c5026e1f280a7272a026a053c79307824f4c1f280df2316068c2be81e7014e065404dc09b1809037ea1384ee81a3103c025405581321a049e786a10b4218d41d886c904b60ee41ff836d1006145415e83fb0da217f41c88353010e01540fe80d10d261c9c06f81e329d61c3c94892f90d3e1a0c23a80fb1106206c11c810109be1bf499480e9207503ee12d823908c1037e11a943b10e621b2056c6350762096c16980990d020af42fe820d069607f402a943b10e221d443e886f08c203cc11a40998c6a026419a87d30fe206f498f851481330af40de86350cfa08341d483b900aa50ec43889652626) (q (ReplayFast.packedGroup 6 0x17a06cc1cb180a0dac8da803881ab19b4133853881a7037c353834d0cb9032e0118c8481930abc0f0852b0aad02de0e58c0500724eb2059c1491f3102be66d8ccd197a11f40a4813d01b23b7a016c70d0059023e106808f199a0d34661408fa53e023a056cfa504363ec2055d15522d208dc7de40a99f5e086c7dd40999b1a36540a4847d1dbd024e007933680cb173c27d81430292190c39940418aca15a49a240338066015413f807d00ca01040198055065a201ca7082b5052606d40d78a0f01260cd42034093835e2ba203ec055050a0196019805509e60cb4a7082b5057a019408681d3010e024c13f82930ad2027c0d881e300fa03dc7af407d827a01f2049c0650066015419682b5021a07041f0407d81b2314a032c04100660154279832d100e538415d82b5057a01940d192db015209ec13f82e1052601f404988e307b6056c05580b3013230fc0578c7a813302b404c8c2a8167314c61680af827a5102056c11704b61bc4631812b29d64d74138870f27e621fa055ccb118be313c3788c78812700cc02a806501520104196809306da31b2049c36700aa01940d182bd00665384196804104fe0a4c049808702b615a43bd836d013e3d94631409386da30ba032c03300aa283c019805529c20194020803300aa0cb40498b0303822eba049c0ab057a0ad415d803300aa0cb40748535076a0db404994d1015e041c0568215016e07f439f81c115fa2c042838b14815f056c012927f09f9024e15a803300aa0cb4074836d015614d4049815b015a02cc7e98fcf015e02de0e08b04815f04f418783131602504458a40ad975a2f043788bb081570aec0198055065a0a5457f409998860d4c1be4093876a00cc02a84f3065a16b415d82b507b60b140498481027e130203ec41724c20a1c447407784b6071c05540618006018407f80f71e65019613f8292808300cc02a832d29c20104032807700fa06c40da8c7880fb0af415d803329c2015419684f30082019403b82d3293a06d41698bbf187a313c2c88c79023207941ac836720ba04b47f54065808200cca708055065a019403bc1a3070101960198055065a158402094e105260ad41a68065036a283c658826f06f901960da8c5e8083015401984f3057a0aec169949d065a0eb4032804100ee02b404c8b0515fa079403e8002813302b4032807704b600cc02a832d09e6010415e82bb05a6527404c83cf0aca08441384099813230c2056c06500ee096c01980550ac20104a70829301aa06bc06e81b503462baa03bc055056a01dc0da81a3035e2b9a03bc03300aa0cb42b084f30082056c03294e105260af415d82d3293a0ad46168b0118a60794043813d00ee3d52020c06500aa00cc19682b5057a06c402080ad185a2c045d681e506b204642d480b303b502b60208055036206bc15a81b515cd010602a8065006613cc15e82bb05a6527402081af036a06c4571809983ca06cc001404180ca096c02a81b106ce09143c6803309e60af415d82d3293a0cb40568afd162a2b840f283d70b5202cc00180f705aa010404c40ad80aa06c41b380330ac20af415d84f305a6527419681c11752181c04383591ed201de146806080cb00cc02a832d057601940d8821d035e070457f40658066015419682bb056a019462081b51659019601994e100aa1584149832d05760af403280d500ee32cc58b80c9035a32ec054821c80ef01dc1ac834b165d01de06a8077036a2cba03bc2c30949019657f8c2b188604f41308893104611cc2b28c4880ab00cc03285bb25760aec03283b900aa0b4c01985bb057a065c0058077037a0ad408b80ad0c2a1b3c36880d5015e02dc34585670212097c38540b780161b440bc81e5037a096c1d6878d068e07141b3864c815f06f4032800b015a1b4406a82bd0c2a015415d86cf03ca0ee416980330b76065c15a809f015e03a479940ad8576019402a8077001606f40da80ac80cb200c03240af8116022430a406580ee01541d682d3037a00cc15d82b5057a498c0cc83df09aa0aa426983d700ca04e40f280af09e21ba437a809f0116032c05b8f688197105c95081f30bee513205bcf751ee63dec7bb87b70eea3de2057c1bd0272498c0cc84d5293a000c07e80f700fa13740578367008102be04c83f92625026600180ff1ed101963c683590d9e190412d80b30b520b5202ac2bb056a02bc02a80650132498c26983df0bba1fc493d4099815e015400583ff0c9206d428a4065866a1fc42698649001606d404c4055815e100405b82bb056a015400583df29a2507ca0e80c480ab06f41eb80af00ee1e3415d82b5057a032c02a864d0da21b3c0bc80d50ba2096c1d8846110fe220c4048853033a0c540324055a4c606d402a40cb8bfa06d430a40b7815e00cc8e1840b24c502be33181b5015d02ae0a4820880fb096c07e80f704da4ce423040778066538431f84eb001606d42984033815601dc00f803301a61aea019c2bd057601dc0658033016a02ac0de80e300fa096435284bd10f222ac24f84f7201e1bbc806825d02bd01f62b3807c815f0704057407d803e200c05581bd00fa00cc03b8411025e02dc02284eb0382163438b8592825f0aec071c295008902dea1f84ea815701f415d803300ee032c07180ab016e15a40ef40b7816a3c8c2b48258815700cc15d80770196) (ReplayFast.packedGroup 6 0x21c33d8699190a00e49c68403003e19e423988e910fa301400482b300fa147415c8539287218a2043cc8500fa30140e58009008a192408386e70fae0acc14b4039804201f401e8039010e1b8406981cb055e192434d864d0d9e1f5c38b81ce810f029c0e586490d3609343264039807a0eb401080d300fa1a6428e86a70cf61c5c1e982c3023a0b94443887d11b600e429c81eb0d9a489c945866d0dce18a201cc03d0f36032a010c12d190a002415c809b190a008433c80530136002433d80b70246049c1df8039032a0d8c07f80bd0521008664280090136072c02280c30c7e24a4010836300a501f6154811880df0234132401d803a01140e58009036a31fc9e78279077e45ec0588383022e15a419480d10b3e13ec28d88ef11aa0bf200ec00900fa3212004c01d0c46002400e405fa792033410a400980120e0c0938123090e0efc8bd800b0192017c15f4057841e023a004c01d0612002201bc1af0361005e0a48f8e801300742b480170012007437c87830c35005e02f801d00160b7415f4009806e017c00e8087026e015c2d88191008a002c03a93c7002e06348d98099001201bc057837306164e341f580c102da02342b280be81833e747b58f7f057e1bd4374864f044a0a2c7cf8fa103fe48dc1bb40af9f1a05b4834409980be0074043801724de16c49e38387033e00dc02b8191008a002c0b78565015d00de02f801d010e002c01b8016810f16c42eb81c88013005c00e805700be002c206806f002a002401bc037271a319c15082dc806f155c1f2920505420afa00ac5b10bae03040dc84ab014a042c0a88037002901be30d878503390026022801d001600242b280d48013007402f804500ae16c40c8800b011a138c15f86f50dd20dcc197828b061640bc070878122263e147e38f711f863f047e281d50ca6081437f86330011005e09b801d00ae16c402f81910bae002c8bd91e904920e1c1c28117021601bc0438099002e04a415f82a705421bd437c84f301ba40bc02280af01b2039c06ac02701a20352073c04501ce02340ee84e306e60cbc0708f251f8e3dc47e1826b09321edc68d40e1846a3db41128f8081b301142d881910ac20fac0d680bf804e13ec05f80d58396336a05fc59f0a3623cc41f808902e902ee7c69125048e44a2057c045026e0d1c2948561031e0fac2f785c9067a1cfc01384fb234202bc47b80d10b3e18aa057c37f19b5009e0e58cdc802f45ec1c683850bae16c412491e90302005c0138950813317a400e4087a3ee149c10c406f8caa007202bc05700de080c34791e880af175c95b81a700da0e14a10401d810e017c00581cb020e011408680fd0fae00741df802100a64e0c07f8296803b002c08680fd079a1f5c02285bb0d9e0e9430a866306aa10641fa869b115a0afc4b283e90a2617343e193550d8e026414f81930282176c02b9385003902660228513070e0e2404c8057091203040dc852b022a053c00e409987d2006c00780e128be0782043c05f0016021c8da803901320652043c00b00be19ec04383c701330efc01182be810f002c02f8087013602dc01086790092014c07f82be810f002c02f8109057d017e04c80c3001601140e580d90786017c24790df25ee00e431e405f8132002c02f82af0186011404381cb01a9017e04c80c30016017c2ec4099815e030c02281cb0186002c02280871cf202ec05f83c30b62064c00b83ed072a0e442eb80e9022e02c415883d9030215a440085610c3615941f584df25e606a41a9813d013204040ba837305ea1e1c3bd883d1f8e3de44488225063d06a66b18d691a5216cc6b281a911ba489a04cc13d0e9214bc04c41019f1a09f437c85b31efa3e4c09e934105b608d47ae40af9cf202ec05f83c30b62064c00b83ed0016030c02282b10396336c65e8ce309360f0c00580c3008a0ac41ec87d30c36137c2b485610aca0fac0578cdc81d313fc10181a481ab03a406a81010d2d06f60e081cb17fd06de2d692b483673d1c835823720d104ae09591568363453c8b182371f6d06be0d7821b047a3e7a0d7d14504a63eb206dc0db036e070c5dd41ad811a11c20d1cf4f04723d2a0cec1a3033a094c1258f928347449c7c8825d226506767c681712251065e85b82532155061e11b90b082fb42ac85982371ec105e60bc821b047a3e9a0bccfb304a6452a054c0a922ce3eec11b915282bf092c12e8fba82ab45d41298fc08287092c12e8fb682733ec412e9148815302a48a3823d1f4502a612980a8826b115c0eb8434825f072c0198216825b00cc60240dfa266449c11a912c81a7037c069867a82573efc11b916a821b1ed406bc0fd02560432032cb65160e2ddc06b80648257283c022410d821a046602a8c84821b0aa407e4107803e18fa07ec1070c9203f458a85d704760112083c8010c9103f601981bb16fd03a6272866c81bb00cc06e84f509e203f402f8c85020e03a4084c01f004503a602284df0bb2021c64280e9020307ac0538c85008a19b41f280e301b202c49fd81010bba209c0f8851c820f0114642817f01360efc05b86790072049c0918053032a0f9416280ff01c64fec2c5827681ff0f940be81e12316162c0ec40fd89ea3012074c697061a0352071c66d0c520a4429c8155288a147206ec01f09ea13c415c82bd01ba0acc14840dd89e2)))) (q (q (ReplayFast.packedGroup 6 0x3c40b68063001b4bcc29684b3094e00340ca4063a10e091c83e405d8c6e029c05e841c805f02d40018fad018600ba02dc0b50192107c20e80110c0a180c2658485032900be0a481f6801b014408789512981000e0788003024e003406480b5005e378c05e80c3014e00d2017d51304ba3bb405a80c901e603e4824901700f203b4072400d824e000c0a181548007040c001806300b6477c09480b9223e075402e802f043e02140ee8227028a184ca7980c7210e405c9579173048643e49858647218241240a9800d062e04140518150805f477c88f80f12a262454860800d062e019c431886510b24aac060853501961514063932b096e0514843901721f60d0c017861f0c0207a48f082d30a41030607880c122ea090c07a9048817302e4094c00322b2049e061865e8207000c0939159257a040a093c4210252003c8f08601018e1072031ceed1d7a18dc0314103824e011205cc6370cbe479c00780c7266d000e001805b9f3e030c0ab4003827202240b880f1008a03040ab8535018e153c2a88145001a42e4001942b23be016c313823122360c5c033886310ca216495581e92656052c1699083020602e20abc0a70127478c95786010125030605a80c9094e03040ca854523c64abc00d94a2827305c48a780492a26049a09ac13522b23e7c1239144826b067c12e82351f59049e85681671f3d025602b804502d205cc7a1809520a2027c12a8157046a413c0238126812b01140b981691e8601cc4309059026a414c1d7940d019202dc04f905701a63f5c82d87c90f6e0fcc04a82b7295904d6022816902e63d0c09a81390496106c0ab413580e6011c09a413982d2413a090c1210472092c8384121a0f6086c83a409783463d3203fc07f024206d404b823502724bec898413982d205bc0d84097a5f644ac0b4816f035d01fe0908047036a01fc915861f02724bec8988e31012e42d403881cd222904e60908139036a08e40dc92fb226d06e602381691c6242f203fc1b5027214b40dc812102c205bc03f8239216a44c412892ac80ff011c89b807f217906e683f8239210904e609080a7017a066a090c1b5007a048409c8235048e3e9201ec03d1f6205c48b44121814e04847d8816d20fe06de05e92f282430fdc006814504e6091c7968f7904d606dc0288f5301a6062410e80bd024204ba0dbc0bd083d06d68b781b51f8e08dc11e915b22ee02d40b3816d21864224119852d00a2042c1398950836b027c0db90c3259e42240b781b4836f027c0b481b584a244f20d8d0b5259e41fa0d7d0af259e41da056c39307160fec0d040ab815602b4129823d229106b612382391e9906a68b881711f65030606080c90a4606520cfd16d046e3f020ccc3690bdd064e0c99171229609747d94193832608d41238fa6832b1654000c38d0001064e7e4823722b9064660e874917f100b63bf8687005904d63078134831f12bc022418d82de3d320bac175210105e67af8f5b04963d820afcfc502be3e8a076c18101b2069c03c824307d220e40764175a0f208d48394153a23e4124147917c82a3117c4318204801706dc0054135826a002a00ac0150015053e264800a80830104005414d8416002a0a3c15300150506447800a825b4984005412ba666002a094c1d70015049e2bc800a824b0b8400541238976002a08ec4a300150296052800a82334d2c00541158c36002a086c42b00150426311800a820f0914005410184ea002a07fc2dd001503a696d800a81cf53e40054005800a002a071c90500150376902800a81b34adc00540d3a3d2002a065c5d3001503262f2800a818f156c00540c38ac2002a060c5ab001502fe2eb800a817b13cc00540bb8bd6002a05bc5e9001502d62f3800a816316c400540af8b5a002a053c5650015013e02780a71f7a092c7e340a784ba094c8bb404fa2b63e940b89154807b08e41238fbc8003002c053804f007a159409880570bd200041ce8395013e1b0c2798045018e0a2404d8df1016a06f2053c00b009e00f42b2813100ae13cc01980450112372404dc1cb0ad9015e2b4800a809f00f4000839b05fe002c2b29467001652342b4856109e60e8c979804f008900f600585e9072a160c0ca803d279e15842b48273009231c427983a3003a0ae4a329491009f478c027404980ae002a01ec00b0aca002c2b4800b0b06064c290856123c6160c0ca82730326012493a8521291a00cc005803d009e015e2798044809f022404d403d8f320e541cd858f0ef21e1c027833f007a015a04dcddb1bbe08d46eb40078016001c3e984088133002c9588645295d015e7508dd3046e3a7a02ad3270015014e85490b1046a42da01ec057041900e6400800a80471d4ca2a402184363d72005c055190a00e401080230d4e1974154800a8047072c01e4021899e0082005c30b025a002c0698021003e00f416181cb0046147405382d7013500f602a80990da200e40df810d0c9200f4326867b00421f5c0298663024a026e2af8292813300cc0cc8c84811f05e40954087a8ce116203ec08d06b601de7c78f93046a02ea01cc37900663014004800b003e0acc05380390cf6011432481070186053201cc0090072002c159855f07d6072c28e807d03d601dc15c80e280ef030c2b38077053901f6005814680730154010c021007219740e586628073) (ReplayFast.packedGroup 6 0x12c041825904c5014e029853b224a05948384053a256059483b404789f619c41a08617008e146c47788cd009603bc02a404b823e02ac0b5853b0095011e08b8054805f006c3c187790efe19c400b8003008a00cc02b80c3014e00bc08a937f080604ec32b827118fe321c30b84fb01a2167c02388ef08e6146c0888c64808f233412c808904c500be00d87830efe005c00180450016015c023802f0efe002c0198057014e045c0b28217023e01e41c78122805f02fc0c08169000e04940d281a7023e00bc282806d298e093c9a7404780361e0c3bc877f002e000c022800b0066015c05380470276195c1388bb318fe041c30b84fb023605dc2d380d1191204ac28d878f0b92321c47488f3076622a442581690316122c8934047808a00cc06180da8087104c64d81070fae327200dc01700ae002c0338003008a05a400cc1c700a5005e37c80030016015c00d8019002e427c11a90a4802f006400d86f900ae0114005816102ce010c00b8076808741bc11a9068802f015c04f80a7002d006600d86f900ae000c022800b014e44bc850912504ba05847c7801920d5006e02b80030066030c2018045014e05cc0b4816f012a05247ae8019813e005ea4680870086006400d81ed0299000e02b8003002600cc0618403008a002c04480b2800700cc00180450342005c00980c30806000405a80b70016015c053805d008e018406a807d011a05247c78fab045a0d4c11482fb118e16cc7c08789066620d2030c10b018601840ac815d07ca0acc41c80dc80c3029c00c800f28ce07b44a9405d8df2000a00bc0130066030c201804500ae005c0b78098802f004c0228057001600cc0d980c3080605b400b401380ae030c718809f0026051c15984d8808f000405a80c9016e030c05380f9032900fe02b90968007011400580570006027c967803f0d1a05bc06f403f80ae027c005868d00cd00be8369069043641aa001c02f000500f6053821326fa04c2017c00b0dde0282001c0570016028434681c700ae002c0508783011e1dfc05480030f3a07d408f8045006600bc08b83f30ce2011402b80a719c2025c6c58d551b260184241806e80771a3412c839e802300ec7ae400d818242cc0b890b08017032c02b80c3014e002c0068011007a02f4022819b00d100f600080b50192009499b841f0c0a129c30e40118016000405a80c9016e032c02b80c3014e00441f281a7007a016c2538102807b015c02e40118016032402b80c3014e004404094ae8023015c00580c9007e029c13983f7028a00cc061803d008e018c008800f0bde116a031c00b016a02dc02b80c3014e4cdc4b8841f0f12129c2cc823f25ee033c18d4047a31603fc0fc82be807f011c29e403d801602dc02b80a7028a030c12b803f00c603642f788350079018e05b8057014e41343c4944f12e100fe15080fe8017030c01f800b017e018c040c5ef034a069c1f4944e80c7029c02b80e5007d002e01f80bf00c6015c053800a80c7015c053878300c63fba005c00b008e02fc1f281a701ba05140148207289d002e9a2841f021a0294005403f8072029c02b80eb009a4cdc4b894af0162046405180c3007e1e242cc804d266e180c3009345295e047437e86db27a20f8c15982a30676027c165808102650136026805101a503ae0199256807f030c0128057014e52bc0a280c3005200fc7188256819700cc0d040a38186029c02b80928043008485481871ebd0086010823d04a6429a04cc17302923d2a04bc2d305e60d6467040618ef21dfc3c180b10176161c1648057014e0efc04c801d00d61842020c13f068100fe012815b067200f64b8878880773d8411c8f5e8053030c0144037812e03d483d823d210100a6065803b005201040224029814e032c076803f0076034c0518365006e09a49568029011a04bc04b4029814e032c076803f0076034c05192ad006e09a41b280290112025a01dc0cb255a00dc13480ed01460cbc01e80a706ce1e1405c832b0f0200fc079830b028a01344a680a5266e07d42d1861f0c02180c36d828b01f603dc04481fb00c2025c32586751242247c42c80eb007607fc7c440fb81fa041407bc34501ee088a051c0a7006e09a406580ed007e03cc9568145014601344a6866b266e07d430286010c06439c01c8033048202e419c84e301f603f4082cb290fae2c7a07dc1c7005d028e053803704d2032c076803f255a034c0208045296e04bc04b80f502e641ba020c039024a02bc08484c1004a010201bc039014500be01780368147029c06586fd008212d4051403f828a08cc01f83bf01f5040e2ca80f98be6044c3c440f5812e06b40b8907881e7041c076403d807a45dc7e3823d22dd03c60c88c2081db030c06580a70bde056c072c109083d037e090817481974844a8980a0818f05e40cb825d02e242a2010c0211eb5030611e8247216d02e606081a9017208f47e440c1a2f245ac1238fbe817308e40d440a3804a021605f80ba80cf037c033821b049644ba03cc303060a0ef48af4067a25208e48924063815e02ea01bc18d1f2100be0b6817320d9000e0318003005e00dc0538fef015e52bc026934701761e0c031c02f0006018c7d68fb704723f02031c06302e208f48b64063a2ea091c8b1402f800600bc37c813500c60122006c0b501920032031c0b50192)) (q (ReplayFast.packedGroup 6 0x4bec02b800300021e1c0508011018e003402b80c32222478c12180d90066000c3bd80c3014e100c92b803106ca12542908054801b000c3c387810002015c006815f0022030c05091110ef6013c3c28125014e00cc02280d7080602bc09681410e9202ec14191e3048643e405f94d126fa004c1b7836905e606ec5824013850600cc2018749050e0afc8d88b1d0cb208045b2400d80061e1c00080570022031c3c2878102ce00cc02280af017602fc92b937f0186000400187870142015c121800d03f5004600080030f0e028402b9512801b000c3bd8057018600043c380a12222013c3c2878102e209748a9910b22ae08ac04480030186029c01980d7020a0dbc1b4801905e5002e00080030f0e015c002800100061e1c02b877b00fe030c149853b01123ea2004c00100061e1c02b80c3033200a2003c00100061e1c02b80c3012200a2002c00d0021000602b80c3014e032405a8001000a109405e91e3001e00d40c2817f0306063ca33802a800b02d40018057000a027c00383710012495c2b780d3017a5242004c057000a004c064805909b20362002c01b000a002405380570196032400580bd00b5002e02c80d9017a513c20f4009814e015c13980d301d5001600d80cb016a032400187810ef61e1c02b80c3014e001407484030ade034c02a8049070e01fc004800b004a48340ca90e7059e02f4a324009870a032400180c300121504a128369002a053a002c0490036032400187810ef61e1c02b80c3014e01fc00292570356005c1b2836907ca069c195809b003e419400e907b1e9608ac01340178806005c00e801f0236072c604874917e5007e00f8237048e41d200ec01d20f63d2c12e9070803b05b47d785171f31005e0e080f0800b000c3bd878700ae01fc00d80cb00021e0406180a706ce04040028293003a002e0058581002e05847a5401d800a0a4c0ad80e300ea0574193948303ce03140a4801c803f3d3c11a8f48803b02247d78f4b1f323c8428b818901e1006e001877b0f0e015c0618781007a06dc024807f0526006c00f800b003a005a00fc0030186029c00f83651c0a47cc0049466803f04c4290800924fd007600d80c300061e0401e87870f0a015c0db819300920a4c053816702763eac7cc801d06ce0d94098800904e202f4021401d826e006c00180570192029c00f836d017a0bd400e80d524ae519c070805900bd007e06180030f0200f4149813b026e015c053837301ce05ec05e80d10825006e001878700ae06dc0618781007a0a4c3bd80a706de0da41b88521009247cc03f800b002e059c09e8f99017a072c2d94017a1663d7412e90a6801714ec0be8247046a3d6a003c00300ae029c04f836f0035000e00180bd000e1e0c3bc877f001600cc02b80c3014e197c00b80d70806007c5bb8149038e45048b5916722d2145c3db907922ca00f436e8b7d0f3a458a00fc0c3002e035c02b80070cbe1e0c005801f0fae425c047401f8066030c2018017000e030c02b865f003e1a3404f8b290292071c0458fa8802f000c05780070f06030c00b8021010a056a010c0070d1a005c010807b0016001c3bc877f00064e74377809d0b36074423a40218016001c3c180170ef21dfc00180a70042008c87380af0cfe01ac8c282408043002c00387790efe000c053838f0042439c0038779000602bc005867f00d6461401640218a1e1bbc2cd401b8a42116200bc007007e015c00580c3000e197c08f81690041001e0058057000e0284a8980c70076005a00cc7d70cb1005e02b80c30016001c01980c7014244440ce824326160364027834106262c140dd8b64800f030c02b800b000610940038019021200947184007826e005c03680d900e6002c02b800300ce01c400380af0066030c053803901761844020840300ca0fcc0dd8b05038e42fa00bc057281a000c005814100720492003c00b00ae030c212816900cd000e005805701860114001802f002e001c05a801b084a00ee0b4819c800f00ec0648007000600cc02b80c3014e068401a404381a2010a01dc039010a00bc00b80570186000c0228033261600ea021c04318fd00ee8888341080600c60e58656800f015c0008006805f015ca8980028037015c061800322221de41a0896708ca011401980a7016202d4a3380310076058a00bc0c3002e015c32f8002802f000c00580570186029c00b80c7016e032405a8001015a00d200bc00301861092001c0570016000c00b801b005e425c010402f8036005c00180450066030c01780470096017420187830ef21dfc0058057027604f4029803d03862efc5d8810706822f0407787d7011d0176025804700361de400180450016029c030805300ba407409840618066030c201404b8066030c201804b00bb006c02b80330016011400b877900ba047c055816b0a7600ec7d4405d807e006a025c0450276011c0178003009602fc066404b808a015c053827101a2070c5db4047805e006c3c187790efe005c0018045001600cc02b80c3014e04549bf8403027609c402380d10826326c02183410c2e023c24980ef269231a2023c01b0f06005c08a80a7008a030c0198403027609c43bf937f0ef2000c00580570096104c64d85a1008d012e0058779018600cc2018053022e1e0c08a80a7027609c427d867100ae167c28d88ef119a) (q (ReplayFast.packedGroup 2 0x1349a293370126180430180b90dfa1b6c9e882a3056603ea002c00d0002000c3c380570186029c00880070bf6107c40780090009001e008800d00ae000400187850f021e1c06180a7015e02ec05f8007001e4d140fa8093038e002a007c00f00a2478c002c03702c20012008c00300ae4bea006c00300ae) (ReplayFast.packedGroup 1 0x2b800325f600040018785000a011405780bb017e035c3da80c30066015c053800d028a1e043c3925726fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33863 : (runProg 6 (evenMask 217) (s33863,get4 s33863 0) p33863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h76 h80 h88 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u120 Z3307 120) 124),Z6995,(R u1 Z3 1)⟩,⟨Z959,Z4198,Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5141,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6072,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z139,Z3540,Z7266,Z139⟩,⟨(R u88 Z1135 88),Z4495,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1906 109),Z5261,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2660 120),Z6392,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3733,Z7559,(R (R u8 Z376 8) u24 24)⟩,⟨Z1355,(R Z4923 u76 76),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z5410,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2916,Z6682,Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4058 u76 76),Z7844,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1480 29),(R Z5012 u76 76),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2315 109),Z5712,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6809,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,Z7057,(R u65 Z28 65)⟩,⟨Z991,Z4236,Z991,Z991⟩,⟨Z1761,Z5177,Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6148,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3589,Z7344,Z194⟩,⟨(R u88 Z1180 88),Z4556,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1948,Z5293,Z1948,Z1948⟩,⟨Z2742,Z6500,Z2742,Z2742⟩⟩,⟨⟨Z483,Z3794,Z7622,Z483⟩,⟨Z1385,(R Z4942 u76 76),Z1385,Z1385⟩,⟨(R Z2162 u44 44),Z5501,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2972 u60 60),Z6722,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z768,(R Z4086 u76 76),Z768,Z768⟩,⟨(R u93 Z1499 93),(R Z5046 u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z5759,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3176,Z6844,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z7122,(R u65 Z62 65)⟩,⟨Z1023,Z4294,Z1023,Z1023⟩,⟨Z1824,Z5208,Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6212,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z3642,Z7383,Z291⟩,⟨Z1254,Z4619,Z1254,Z1254⟩,⟨Z1974,Z5340,Z1974,Z1974⟩,⟨Z2777,Z6560,Z2777,Z2777⟩⟩,⟨⟨Z528,Z3848,Z7733,Z528⟩,⟨Z1410,(R Z4966 u76 76),Z1410,Z1410⟩,⟨(R Z2212 u44 44),Z5579,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3011,Z6746,Z3011,Z3011⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4122,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1533 93),Z5072,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z5956,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3234,Z6869,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,Z7207,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4395,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1852 108),Z5234,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2605 113),Z6284,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3684,Z7523,Z343⟩,⟨Z1328,(R Z4904 u76 76),Z1328,Z1328⟩,⟨(R u39 Z2031 39),Z5371,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2872 120),Z6612,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z566 16),Z3878,Z7770,(R u16 Z566 16)⟩,⟨Z1440,(R Z4989 u76 76),Z1440,Z1440⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5653,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3037,Z6773,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4162,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5100,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2455 16),Z6010,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u124 Z3291 124),Z6911,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,Z7005,(R u1 Z11 1)⟩,⟨Z970,Z4210,Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5147,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6088,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3564,Z7281,(R u8 Z159 8)⟩,⟨Z1146,Z4516,Z1146,Z1146⟩,⟨Z1925,Z5267,Z1925,Z1925⟩,⟨(R u124 Z2669 124),Z6408,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z429,Z3739,Z7588,Z429⟩,⟨Z1359,(R Z4927 u76 76),Z1359,Z1359⟩,⟨(R u109 Z2128 109),Z5434,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4066 u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1486 93),(R Z5019 u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z5720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3100 124),Z6815,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3393,Z7084,(R u65 Z32 65)⟩,⟨Z998,Z4252,Z998,Z998⟩,⟨(R u39 Z1770 39),Z5186,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2527 49),Z6156,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,Z7354,(R u65 Z227 65)⟩,⟨Z1190,Z4572,Z1190,Z1190⟩,⟨Z1953,Z5301,Z1953,Z1953⟩,⟨(R Z2756 u56 56),Z6520,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z503,Z3800,Z7691,Z503⟩,⟨Z1391,(R Z4950 u76 76),Z1391,Z1391⟩,⟨(R u108 Z2175 108),Z5521,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2978,Z6727,Z2978,Z2978⟩⟩,⟨⟨(R Z774 u80 80),(R Z4095 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z5057,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z5855,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3183,Z6848,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z7158,(R u65 Z66 65)⟩,⟨(R u88 Z1027 88),Z4308,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1831,Z5215,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z6224,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3653,Z7492,(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z4656,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1984 39),Z5345,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2801 39),Z6568,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z535,Z3854,Z7739,Z535⟩,⟨Z1414,(R Z4970 u76 76),Z1414,Z1414⟩,⟨(R u108 Z2219 108),Z5592,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,Z6754,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4130,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1554 29),Z5078,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z5964,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3258,Z6873,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,Z7238,(R u1 Z103 1)⟩,⟨Z1102,Z4404,Z1102,Z1102⟩,⟨Z1856,Z5238,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6352,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3707,Z7533,(R (R Z350 u72 72) u103 103)⟩,⟨Z1335,(R Z4908 u76 76),Z1335,Z1335⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5376,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6628,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u16 Z571 16),Z3882,Z7774,(R u16 Z571 16)⟩,⟨(R u124 Z1448 124),(R Z4993 u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5662,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3043,Z6795,Z3043,Z3043⟩⟩,⟨⟨Z907,Z4168,Z907,Z907⟩,⟨(R u93 Z1593 93),Z5110,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u108 Z2478 108),Z6024,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6946,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z7012,(R u65 Z20 65)⟩,⟨Z980,Z4215,Z980,Z980⟩,⟨Z1729,Z5155,Z1729,Z1729⟩,⟨(R u113 Z2514 113),Z6108,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3572,Z7309,Z177⟩,⟨(R Z1169 u24 24),Z4534,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5272,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,Z7597,(R u65 Z446 65)⟩,⟨Z1369,(R Z4932 u76 76),Z1369,Z1369⟩,⟨Z2145,Z5458,Z2145,Z2145⟩,⟨Z2952,Z6708,Z2952,Z2952⟩⟩,⟨⟨(R Z719 u80 80),(R Z4071 u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5024 u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z5733,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6831,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,Z7089,(R u1 Z37 1)⟩,⟨Z1005,Z4274,Z1005,Z1005⟩,⟨(R Z1813 u103 103),Z5196,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z6170,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3619,Z7362,Z247⟩,⟨(R u88 Z1232 88),Z4587,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1962,Z5312,Z1962,Z1962⟩,⟨(R u120 Z2762 120),Z6533,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z508 u76 76),Z3818,Z7703,(R Z508 u76 76)⟩,⟨Z1400,(R Z4955 u76 76),Z1400,Z1400⟩,⟨Z2182,Z5532,Z2182,Z2182⟩,⟨(R u124 Z2985 124),Z6732,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4103 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1509 29),Z5061,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z5886,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3208,Z6854,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,Z7179,(R u65 Z70 65)⟩,⟨(R u88 Z1032 88),Z4336,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1842 u44 44),Z5221,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2587 49),Z6252,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3672,Z7497,Z300⟩,⟨Z1304,Z4676,Z1304,Z1304⟩,⟨(R u39 Z1996 39),Z5354,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2815 120),Z6584,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z551,Z3861,Z7744,Z551⟩,⟨Z1419,(R Z4977 u76 76),Z1419,Z1419⟩,⟨(R u108 Z2224 108),Z5602,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3028 124),Z6761,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4146,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1565 29),Z5086,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2398 45),Z5980,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3263,Z6887,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,Z7248,(R u65 Z117 65)⟩,⟨(R Z1119 u24 24),Z4442,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1861 108),Z5248,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2628,Z6368,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z357 8),Z3713,Z7541,(R u8 Z357 8)⟩,⟨Z1344,(R Z4912 u76 76),Z1344,Z1344⟩,⟨(R u120 Z2068 120),Z5383,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2880 120),Z6664,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z579,Z3886,Z7786,Z579⟩,⟨(R u124 Z1457 124),(R Z5001 u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2299 45),Z5675,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3080 124),Z6800,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z925,Z4182,Z925,Z925⟩,⟨Z1606,Z5122,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6036,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u120 Z3299 120),Z6954,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,Z7029,(R u65 Z24 65)⟩,⟨Z985,Z4227,Z985,Z985⟩,⟨Z1736,Z5163,Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z6128,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3579,Z7314,(R Z190 u72 72)⟩,⟨(R Z1173 u24 24),Z4547,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,Z5280,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6440,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z3765,Z7606,Z471⟩,⟨Z1381,(R Z4938 u76 76),Z1381,Z1381⟩,⟨(R Z2157 u44 44),Z5476,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2967 u60 60),Z6717,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z724,(R Z4079 u76 76),Z724,Z724⟩,⟨(R u93 Z1494 93),(R Z5040 u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z5741,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6839,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,Z7094,(R u1 Z42 1)⟩,⟨Z1018,Z4280,Z1018,Z1018⟩,⟨Z1818,Z5202,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6192,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3635,Z7372,Z267⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4599,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1969,Z5318,Z1969,Z1969⟩,⟨(R u120 Z2772 120),Z6548,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z518,Z3842,Z7711,Z518⟩,⟨Z1406,(R Z4960 u76 76),Z1406,Z1406⟩,⟨Z2206,Z5546,Z2206,Z2206⟩,⟨Z2990,Z6739,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z784 16),(R Z4116 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1529 93),Z5066,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z5942,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3220,Z6859,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,Z7186,(R u1 Z89 1)⟩,⟨Z1042,Z4363,Z1042,Z1042⟩,⟨Z1847,Z5228,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6272,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3679,Z7514,(R u39 (R u8 Z310 8) 39)⟩,⟨Z1321,Z4704,Z1321,Z1321⟩,⟨(R u39 Z2001 39),Z5363,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2822 120),Z6596,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z560 u76 76),Z3874,Z7754,(R Z560 u76 76)⟩,⟨Z1427,(R Z4981 u76 76),Z1427,Z1427⟩,⟨Z2241,Z5616,Z2241,Z2241⟩,⟨(R u124 Z3032 124),Z6768,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4151,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),Z5093,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z5993,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3274,Z6903,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,Z7257,(R u65 Z127 65)⟩,⟨(R u88 Z1125 88),Z4451,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1867,Z5256,Z1867,Z1867⟩,⟨(R Z2652 u60 60),Z6372,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3719,Z7545,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1349,(R Z4919 u76 76),Z1349,Z1349⟩,⟨Z2083,Z5389,Z2083,Z2083⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6676,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4052 u76 76),Z7807,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),(R Z5006 u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2308 45),Z5701,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6804,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z933,Z4187,Z933,Z933⟩,⟨(R u88 Z1643 88),Z5131,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2499 49),Z6061,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 Z3303 124),Z6963,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u120 Z3308 120) 124),Z6996,(R u1 Z5 1)⟩,⟨Z960,Z4203,Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5142,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6080,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z141,Z3542,Z7267,Z141⟩,⟨(R u88 Z1137 88),Z4496,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1917 109),Z5262,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2662 124),Z6396,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z406,Z3735,Z7580,Z406⟩,⟨Z1356,(R Z4924 u76 76),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z5411,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z6683,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4062 u76 76),Z7846,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5014 u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z5715,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6810,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7060,(R u65 Z29 65)⟩,⟨Z992,Z4247,Z992,Z992⟩,⟨Z1762,Z5178,Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6150,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,Z7345,(R u1 Z195 1)⟩,⟨(R u88 Z1181 88),Z4562,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1949,Z5296,Z1949,Z1949⟩,⟨Z2743,Z6504,Z2743,Z2743⟩⟩,⟨⟨Z491,Z3795,Z7625,Z491⟩,⟨Z1386,(R Z4943 u76 76),Z1386,Z1386⟩,⟨(R u108 Z2164 108),Z5502,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z2973 124),Z6723,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4087 u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5049 u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z5760,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3180,Z6845,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z7126,(R u65 Z63 65)⟩,⟨Z1024,Z4295,Z1024,Z1024⟩,⟨Z1825,Z5210,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6214,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z293,Z3647,Z7386,Z293⟩,⟨(R u29 Z1255 29),Z4650,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z5341,Z1975,Z1975⟩,⟨Z2780,Z6561,Z2780,Z2780⟩⟩,⟨⟨Z531,Z3849,Z7735,Z531⟩,⟨Z1411,(R Z4967 u76 76),Z1411,Z1411⟩,⟨(R Z2214 u44 44),Z5580,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3012,Z6748,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z789 16),Z4123,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1534 93),Z5074,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5958,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3235,Z6870,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z7212,(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z4399,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u108 Z1853 108),Z5235,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2612 113),Z6288,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3686,Z7526,(R Z347 u72 72)⟩,⟨Z1329,(R Z4905 u76 76),Z1329,Z1329⟩,⟨(R u39 Z2032 39),Z5372,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6616,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z567,Z3879,Z7771,Z567⟩,⟨Z1441,(R Z4990 u76 76),Z1441,Z1441⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5654,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3038,Z6775,Z3038,Z3038⟩⟩,⟨⟨Z883,Z4163,Z883,Z883⟩,⟨(R u93 Z1590 93),Z5101,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u44 44),Z6012,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u120 Z3292 120),Z6912,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3318,Z7008,(R u1 Z16 1)⟩,⟨Z971,Z4211,Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6092,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3566,Z7285,(R u8 Z160 8)⟩,⟨Z1148,Z4526,Z1148,Z1148⟩,⟨Z1928,Z5268,Z1928,Z1928⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6412,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3741,Z7589,(R u65 Z434 65)⟩,⟨Z1360,(R Z4928 u76 76),Z1360,Z1360⟩,⟨Z2133,Z5438,Z2133,Z2133⟩,⟨(R u113 Z2934 113),Z6696,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,(R Z4067 u76 76),Z696,Z696⟩,⟨(R u93 Z1487 93),(R Z5020 u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z5723,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,Z6817,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3397,Z7085,(R u65 Z34 65)⟩,⟨Z999,Z4253,Z999,Z999⟩,⟨Z1789,Z5193,Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z6160,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z7356,(R u65 Z232 65)⟩,⟨Z1193,Z4582,Z1193,Z1193⟩,⟨Z1954,Z5302,Z1954,Z1954⟩,⟨(R Z2757 u56 56),Z6524,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z504,Z3811,Z7695,Z504⟩,⟨Z1394,(R Z4951 u76 76),Z1394,Z1394⟩,⟨(R u108 Z2176 108),Z5526,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2979,Z6728,Z2979,Z2979⟩⟩,⟨⟨Z776,(R Z4099 u76 76),Z776,Z776⟩,⟨(R u29 Z1506 29),Z5058,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z5856,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3205,Z6850,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,Z7165,(R u65 Z67 65)⟩,⟨(R u88 Z1028 88),Z4309,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1834,Z5216,Z1834,Z1834⟩,⟨(R u49 Z2577 49),Z6228,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3654,Z7493,(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),Z4667,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1987 39),Z5351,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2803 39),Z6572,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z536,Z3855,Z7740,Z536⟩,⟨Z1415,(R Z4972 u76 76),Z1415,Z1415⟩,⟨(R u108 Z2220 108),Z5593,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3020 u60 60),Z6755,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4131,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1555 29),Z5079,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z5966,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3259,Z6874,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3508,Z7239,(R u1 Z104 1)⟩,⟨Z1114,Z4415,Z1114,Z1114⟩,⟨Z1857,Z5242,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6360,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3708,Z7535,(R (R Z351 u72 72) u103 103)⟩,⟨Z1336,(R Z4909 u76 76),Z1336,Z1336⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5377,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 Z2877 120),Z6654,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z573,Z3883,Z7775,Z573⟩,⟨Z1450,(R Z4996 u76 76),Z1450,Z1450⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5666,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3045,Z6796,Z3045,Z3045⟩⟩,⟨⟨Z920,Z4170,Z920,Z920⟩,⟨(R u93 Z1594 93),Z5116,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),Z6028,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R u124 Z3296 124),Z6948,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z7014,(R u65 Z21 65)⟩,⟨Z982,Z4216,Z982,Z982⟩,⟨Z1730,Z5158,Z1730,Z1730⟩,⟨(R u113 Z2515 113),Z6113,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z183,Z3574,Z7310,Z183⟩,⟨(R Z1170 u24 24),Z4535,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z5275,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6430,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,Z7599,(R u65 Z447 65)⟩,⟨Z1370,(R Z4935 u76 76),Z1370,Z1370⟩,⟨Z2153,Z5459,Z2153,Z2153⟩,⟨Z2953,Z6712,Z2953,Z2953⟩⟩,⟨⟨(R Z720 u80 80),(R Z4074 u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5027 u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z5736,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6833,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3420,Z7091,(R u1 Z38 1)⟩,⟨Z1009,Z4275,Z1009,Z1009⟩,⟨(R Z1814 u103 103),Z5198,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z6172,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3620,Z7364,(R u8 Z261 8)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4588,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1963,Z5315,Z1963,Z1963⟩,⟨(R u120 Z2763 120),Z6536,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z509 u76 76),Z3823,Z7706,(R Z509 u76 76)⟩,⟨Z1401,(R Z4956 u76 76),Z1401,Z1401⟩,⟨Z2187,Z5536,Z2187,Z2187⟩,⟨(R u124 Z2986 124),Z6734,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4104 u76 76),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1510 29),Z5062,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z5890,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,Z6855,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z7180,(R u65 Z71 65)⟩,⟨(R u88 Z1033 88),Z4350,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1844 u44 44),Z5223,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2588 49),Z6256,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3674,Z7500,(R u8 Z302 8)⟩,⟨Z1307,Z4687,Z1307,Z1307⟩,⟨(R u39 Z1998 39),Z5357,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2817 120),Z6588,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z555,Z3866,Z7745,Z555⟩,⟨Z1421,(R Z4978 u76 76),Z1421,Z1421⟩,⟨(R u108 Z2225 108),Z5603,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3029 124),Z6762,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4147,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5089,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z5988,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3264,Z6890,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,Z7249,(R u65 Z118 65)⟩,⟨(R Z1121 u24 24),Z4443,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1862 108),Z5249,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6369,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3715,Z7542,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1345,(R Z4914 u76 76),Z1345,Z1345⟩,⟨(R u120 Z2070 120),Z5384,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6668,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u16 Z582 16),Z3889,Z7789,(R u16 Z582 16)⟩,⟨(R Z1460 u76 76),(R Z5002 u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2301 45),Z5693,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6801,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z930,Z4183,Z930,Z930⟩,⟨(R u16 Z1625 16),Z5127,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2493 49),Z6040,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3300,Z6955,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7039,(R u65 Z25 65)⟩,⟨Z986,Z4231,Z986,Z986⟩,⟨Z1750,Z5164,Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z6132,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3581,Z7318,(R Z191 u76 76)⟩,⟨(R u88 Z1175 88),Z4548,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1945,Z5283,Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z6444,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z472,Z3767,Z7607,Z472⟩,⟨Z1382,(R Z4939 u76 76),Z1382,Z1382⟩,⟨(R Z2158 u44 44),Z5480,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2968 u60 60),Z6718,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4080 u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1495 93),(R Z5041 u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z5742,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,Z6840,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3430,Z7096,(R u1 Z43 1)⟩,⟨(R u88 Z1020 88),Z4286,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1819,Z5203,Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6196,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z3637,Z7373,Z281⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4603,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1971,Z5326,Z1971,Z1971⟩,⟨(R u120 Z2773 120),Z6550,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z519,Z3843,Z7718,Z519⟩,⟨Z1407,(R Z4961 u76 76),Z1407,Z1407⟩,⟨Z2209,Z5554,Z2209,Z2209⟩,⟨Z2991,Z6740,Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4118 u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1530 93),Z5067,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z5946,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3228,Z6860,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,Z7187,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4375,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5229,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6274,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3680,Z7516,(R u39 Z316 39)⟩,⟨Z1322,Z4706,Z1322,Z1322⟩,⟨(R u39 Z2002 39),Z5364,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2839 u103 103),Z6600,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),Z3875,Z7757,(R Z561 u76 76)⟩,⟨Z1430,(R Z4982 u76 76),Z1430,Z1430⟩,⟨(R u108 Z2269 108),Z5618,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3033 124),Z6769,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4152,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5095,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z5996,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3280,Z6906,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3534,Z7259,(R u65 Z128 65)⟩,⟨Z1131,Z4452,Z1131,Z1131⟩,⟨Z1871,Z5257,Z1871,Z1871⟩,⟨(R (R Z2653 u56 56) u60 60),Z6380,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z366 8),Z3721,Z7552,(R u8 Z366 8)⟩,⟨Z1350,(R Z4920 u76 76),Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z5401,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6678,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4054 u76 76),Z7810,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1475 29),(R Z5007 u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),Z5708,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6805,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z934,Z4188,Z934,Z934⟩,⟨(R Z1655 u80 80),Z5133,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2500 49),Z6064,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u120 Z3304 120),Z6966,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3309 124),Z7001,(R u1 Z6 1)⟩,⟨Z962,Z4206,Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5143,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6082,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z157,Z3543,Z7270,Z157⟩,⟨Z1138,Z4514,Z1138,Z1138⟩,⟨(R Z1920 u103 103),Z5263,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2663 124),Z6397,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3737,Z7582,(R u1 Z408 1)⟩,⟨Z1357,(R Z4925 u76 76),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z5417,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z6684,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4063 u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5015 u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z5716,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6812,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z7066,(R u65 Z30 65)⟩,⟨Z993,Z4248,Z993,Z993⟩,⟨Z1763,Z5181,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6152,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,Z7347,(R u65 Z221 65)⟩,⟨(R u88 Z1182 88),Z4567,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1950,Z5297,Z1950,Z1950⟩,⟨Z2754,Z6512,Z2754,Z2754⟩⟩,⟨⟨Z492,Z3797,Z7688,Z492⟩,⟨Z1388,(R Z4946 u76 76),Z1388,Z1388⟩,⟨(R u108 Z2166 108),Z5511,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z2975 124),Z6725,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4088 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5050 u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z5788,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3181,Z6846,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,Z7128,(R u65 Z64 65)⟩,⟨Z1025,Z4296,Z1025,Z1025⟩,⟨Z1828,Z5212,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6216,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3649,Z7390,(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z4651,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z5342,Z1976,Z1976⟩,⟨Z2785,Z6564,Z2785,Z2785⟩⟩,⟨⟨Z533,Z3850,Z7736,Z533⟩,⟨Z1412,(R Z4968 u76 76),Z1412,Z1412⟩,⟨(R u108 Z2217 108),Z5587,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3015,Z6750,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z790 16),Z4124,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1535 93),Z5075,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z5960,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,Z6871,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,Z7218,(R u1 Z101 1)⟩,⟨Z1091,Z4402,Z1091,Z1091⟩,⟨Z1854,Z5236,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6292,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3688,Z7528,(R (R Z348 u72 72) u103 103)⟩,⟨Z1330,(R Z4906 u76 76),Z1330,Z1330⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5373,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2874 120),Z6620,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z568,Z3880,Z7772,Z568⟩,⟨(R u124 Z1443 124),(R Z4991 u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5656,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3041,Z6777,Z3041,Z3041⟩⟩,⟨⟨Z894,Z4164,Z894,Z894⟩,⟨(R u93 Z1591 93),Z5106,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2466 108),Z6016,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3293,Z6915,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z7010,(R u1 Z18 1)⟩,⟨Z972,Z4212,Z972,Z972⟩,⟨Z1712,Z5150,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6096,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z161,Z3569,Z7291,Z161⟩,⟨Z1161,Z4527,Z1161,Z1161⟩,⟨Z1930,Z5270,Z1930,Z1930⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6416,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,Z7592,(R u65 Z440 65)⟩,⟨Z1362,(R Z4930 u76 76),Z1362,Z1362⟩,⟨Z2136,Z5449,Z2136,Z2136⟩,⟨Z2942,Z6700,Z2942,Z2942⟩⟩,⟨⟨Z714,(R Z4068 u76 76),Z714,Z714⟩,⟨(R u93 Z1488 93),(R Z5022 u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z5724,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6829,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3399,Z7086,Z35⟩,⟨Z1003,Z4256,Z1003,Z1003⟩,⟨Z1811,Z5194,Z1811,Z1811⟩,⟨(R u49 Z2529 49),Z6164,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z7357,(R u65 Z233 65)⟩,⟨Z1200,Z4583,Z1200,Z1200⟩,⟨Z1957,Z5305,Z1957,Z1957⟩,⟨(R Z2758 u56 56),Z6528,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z506 u76 76),Z3813,Z7697,(R Z506 u76 76)⟩,⟨Z1395,(R Z4952 u76 76),Z1395,Z1395⟩,⟨(R u108 Z2177 108),Z5527,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2983 124),Z6729,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4100 u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1507 29),Z5059,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z5868,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,Z6851,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z7177,(R u65 Z68 65)⟩,⟨Z1029,Z4312,Z1029,Z1029⟩,⟨Z1837,Z5217,Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z6232,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,Z3656,Z7495,Z298⟩,⟨(R u93 Z1293 93),Z4671,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1989 39),Z5352,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2807 39),Z6580,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z537,Z3856,Z7742,Z537⟩,⟨Z1416,(R Z4973 u76 76),Z1416,Z1416⟩,⟨(R u108 Z2222 108),Z5598,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3021 u60 60),Z6756,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4134,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1557 29),Z5081,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5968,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3260,Z6876,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3509,Z7240,(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),Z4427,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1858 108),Z5246,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2617 113),Z6364,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3710,Z7538,(R u8 Z354 8)⟩,⟨Z1341,(R Z4910 u76 76),Z1341,Z1341⟩,⟨(R u8 Z2043 8),Z5380,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2878 120),Z6656,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3884,Z7782,(R u16 Z576 16)⟩,⟨(R u124 Z1452 124),(R Z4997 u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2297 45),Z5667,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,Z6797,Z3051,Z3051⟩⟩,⟨⟨Z923,Z4171,Z923,Z923⟩,⟨(R u93 Z1595 93),Z5117,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6030,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 Z3297 124),Z6949,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z7015,(R u65 Z22 65)⟩,⟨Z983,Z4219,Z983,Z983⟩,⟨Z1733,Z5159,Z1733,Z1733⟩,⟨(R u113 Z2516 113),Z6115,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3575,Z7311,(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1171 u24 24),Z4536,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z5276,Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6432,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3762,Z7603,Z455⟩,⟨Z1376,(R Z4936 u76 76),Z1376,Z1376⟩,⟨Z2154,Z5464,Z2154,Z2154⟩,⟨Z2956,Z6713,Z2956,Z2956⟩⟩,⟨⟨(R Z721 u80 80),(R Z4075 u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5028 u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z5737,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6834,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,Z7092,(R u1 Z39 1)⟩,⟨(R Z1010 u24 24),Z4276,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1815,Z5199,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6180,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3632,Z7368,(R u8 Z262 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4595,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1967,Z5316,Z1967,Z1967⟩,⟨(R u120 Z2764 120),Z6537,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z511 u76 76),Z3830,Z7708,(R Z511 u76 76)⟩,⟨Z1402,(R Z4957 u76 76),Z1402,Z1402⟩,⟨Z2189,Z5537,Z2189,Z2189⟩,⟨(R u124 Z2988 124),Z6735,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4114 u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1527 93),Z5063,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z5902,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,Z6857,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3467,Z7182,Z87⟩,⟨(R u88 Z1034 88),Z4351,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1845,Z5225,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6260,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3675,Z7512,(R u8 Z308 8)⟩,⟨Z1309,Z4691,Z1309,Z1309⟩,⟨(R u39 Z1999 39),Z5358,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2818 120),Z6592,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z556,Z3868,Z7746,Z556⟩,⟨Z1424,(R Z4979 u76 76),Z1424,Z1424⟩,⟨Z2231,Z5606,Z2231,Z2231⟩,⟨(R u124 Z3030 124),Z6765,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4148,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z5091,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2411 109),Z5989,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3267,Z6893,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3530,Z7251,(R u65 Z125 65)⟩,⟨(R u88 Z1122 88),Z4447,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1863,Z5251,Z1863,Z1863⟩,⟨(R (R Z2650 u56 56) u60 60),Z6370,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z360 8),Z3716,Z7543,(R u8 Z360 8)⟩,⟨Z1347,(R Z4915 u76 76),Z1347,Z1347⟩,⟨(R u120 Z2073 120),Z5385,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6672,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4050 u76 76),Z7803,(R Z589 u44 44)⟩,⟨(R u29 Z1471 29),(R Z5003 u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z5696,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3082 124),Z6802,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z931,Z4184,Z931,Z931⟩,⟨(R Z1628 u24 24),Z5128,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2496 49),Z6052,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6958,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z7054,(R u65 Z26 65)⟩,⟨Z988,Z4234,Z988,Z988⟩,⟨Z1759,Z5172,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6136,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3582,Z7323,(R (R Z192 u72 72) u76 76)⟩,⟨(R u88 Z1177 88),Z4551,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1946,Z5284,Z1946,Z1946⟩,⟨Z2731,Z6448,Z2731,Z2731⟩⟩,⟨⟨Z475,Z3774,Z7611,Z475⟩,⟨Z1383,(R Z4940 u76 76),Z1383,Z1383⟩,⟨(R Z2159 u44 44),Z5489,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2969 u60 60),Z6720,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z750,(R Z4082 u76 76),Z750,Z750⟩,⟨(R u93 Z1497 93),(R Z5042 u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z5745,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3169,Z6842,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,Z7101,(R u1 Z44 1)⟩,⟨(R u88 Z1021 88),Z4288,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1821,Z5206,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6200,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z282,Z3639,Z7375,Z282⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4604,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1972,Z5329,Z1972,Z1972⟩,⟨(R u120 Z2774 120),Z6552,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z522,Z3845,Z7721,Z522⟩,⟨Z1408,(R Z4964 u76 76),Z1408,Z1408⟩,⟨(R Z2210 u44 44),Z5567,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2997,Z6742,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4119 u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1531 93),Z5068,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z5950,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3229,Z6861,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7204,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z4379,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1849 108),Z5230,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2603 113),Z6276,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3682,Z7520,(R u39 Z320 39)⟩,⟨Z1323,Z4707,Z1323,Z1323⟩,⟨(R u39 Z2003 39),Z5366,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2867 120),Z6608,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z562 u76 76),Z3876,Z7758,(R Z562 u76 76)⟩,⟨(R Z1437 u60 60),(R Z4985 u76 76),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2270 108),Z5633,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3034 124),Z6770,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4155,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5096,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),Z6000,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3289 u56 56) u60 60),Z6907,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,Z7260,(R u65 Z129 65)⟩,⟨(R u88 Z1133 88),Z4471,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5258,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6382,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3722,Z7553,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1353,(R Z4921 u76 76),Z1353,Z1353⟩,⟨(R u45 Z2095 45),Z5403,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2887 120),Z6680,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4055 u76 76),Z7833,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5010 u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z5710,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6807,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z941,Z4190,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5138,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2502 49),Z6068,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u120 Z3305 120),Z6970,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3310 120),Z7004,(R u1 Z9 1)⟩,⟨Z967,Z4207,Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6084,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z158 8),Z3563,Z7278,(R u8 Z158 8)⟩,⟨Z1140,Z4515,Z1140,Z1140⟩,⟨Z1924,Z5266,Z1924,Z1924⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6400,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u1 Z421 1),Z3738,Z7583,(R u1 Z421 1)⟩,⟨Z1358,(R Z4926 u76 76),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z5426,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z6688,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,(R Z4064 u76 76),Z671,Z671⟩,⟨(R u93 Z1485 93),(R Z5016 u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z5719,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6813,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,Z7082,(R u65 Z31 65)⟩,⟨Z997,Z4251,Z997,Z997⟩,⟨Z1765,Z5185,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6154,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,Z7353,(R u65 Z226 65)⟩,⟨(R u88 Z1184 88),Z4571,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1951,Z5298,Z1951,Z1951⟩,⟨(R Z2755 u56 56),Z6516,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z502,Z3799,Z7689,Z502⟩,⟨Z1389,(R Z4947 u76 76),Z1389,Z1389⟩,⟨Z2171,Z5516,Z2171,Z2171⟩,⟨(R u124 Z2976 124),Z6726,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4094 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5056 u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),Z5810,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3182,Z6847,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,Z7146,(R u65 Z65 65)⟩,⟨(R u88 Z1026 88),Z4305,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1830,Z5213,Z1830,Z1830⟩,⟨Z2575,Z6220,Z2575,Z2575⟩⟩,⟨⟨(R Z295 u72 72),Z3651,Z7490,(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z4655,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1983 39),Z5343,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2787,Z6565,Z2787,Z2787⟩⟩,⟨⟨Z534,Z3852,Z7738,Z534⟩,⟨Z1413,(R Z4969 u76 76),Z1413,Z1413⟩,⟨(R u108 Z2218 108),Z5589,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3017,Z6753,Z3017,Z3017⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4128,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1536 93),Z5077,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5962,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3254,Z6872,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z7224,(R u1 Z102 1)⟩,⟨Z1095,Z4403,Z1095,Z1095⟩,⟨(R u108 Z1855 108),Z5237,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2614 113),Z6349,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3697,Z7531,(R (R Z349 u72 72) u103 103)⟩,⟨Z1333,(R Z4907 u76 76),Z1333,Z1333⟩,⟨(R u39 Z2035 39),Z5375,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6624,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u16 Z570 16),Z3881,Z7773,(R u16 Z570 16)⟩,⟨(R u124 Z1446 124),(R Z4992 u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5658,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3042,Z6793,Z3042,Z3042⟩⟩,⟨⟨Z906,Z4167,Z906,Z906⟩,⟨(R u93 Z1592 93),Z5109,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2472 108),Z6020,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3294,Z6916,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z7011,(R u65 Z19 65)⟩,⟨Z979,Z4214,Z979,Z979⟩,⟨Z1723,Z5152,Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z6100,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z3570,Z7307,Z165⟩,⟨Z1167,Z4531,Z1167,Z1167⟩,⟨Z1935,Z5271,Z1935,Z1935⟩,⟨(R u124 Z2674 124),Z6420,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,Z7594,(R u65 Z441 65)⟩,⟨Z1368,(R Z4931 u76 76),Z1368,Z1368⟩,⟨Z2144,Z5454,Z2144,Z2144⟩,⟨Z2946,Z6704,Z2946,Z2946⟩⟩,⟨⟨(R Z718 u80 80),(R Z4070 u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5023 u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z5732,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6830,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3410,Z7087,(R u1 Z36 1)⟩,⟨Z1004,Z4269,Z1004,Z1004⟩,⟨(R Z1812 u103 103),Z5195,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z6168,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3615,Z7360,Z244⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4584,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1960,Z5306,Z1960,Z1960⟩,⟨(R Z2760 u56 56),Z6532,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z507 u76 76),Z3814,Z7699,(R Z507 u76 76)⟩,⟨Z1396,(R Z4954 u76 76),Z1396,Z1396⟩,⟨(R u108 Z2178 108),Z5531,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2984 124),Z6730,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4102 u76 76),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1508 29),Z5060,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z5874,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,Z6853,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z7178,(R u65 Z69 65)⟩,⟨Z1031,Z4332,Z1031,Z1031⟩,⟨(R Z1840 u44 44),Z5220,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2579 49),Z6244,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3671,Z7496,(R Z299 u72 72)⟩,⟨(R u93 Z1299 93),Z4675,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1994 39),Z5353,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2809 u56 56),Z6582,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z550,Z3857,Z7743,Z550⟩,⟨Z1418,(R Z4974 u76 76),Z1418,Z1418⟩,⟨(R u108 Z2223 108),Z5601,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3023 u60 60),Z6758,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4138,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),Z5083,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5976,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3261,Z6885,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,Z7242,(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),Z4431,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1859 108),Z5247,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2626,Z6366,Z2626,Z2626⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3712,Z7540,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1343,(R Z4911 u76 76),Z1343,Z1343⟩,⟨(R u8 Z2045 8),Z5381,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6660,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u16 Z577 16),Z3885,Z7785,(R u16 Z577 16)⟩,⟨(R u124 Z1454 124),(R Z5000 u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2298 45),Z5674,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3079 124),Z6798,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z924,Z4172,Z924,Z924⟩,⟨Z1604,Z5118,Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z6032,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u120 Z3298 120),Z6951,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,Z7022,(R u65 Z23 65)⟩,⟨Z984,Z4226,Z984,Z984⟩,⟨Z1735,Z5160,Z1735,Z1735⟩,⟨(R u113 Z2517 113),Z6120,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3578,Z7312,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1172 u24 24),Z4546,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1941,Z5279,Z1941,Z1941⟩,⟨(R u113 Z2714 113),Z6436,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3763,Z7604,Z459⟩,⟨Z1380,(R Z4937 u76 76),Z1380,Z1380⟩,⟨Z2156,Z5474,Z2156,Z2156⟩,⟨Z2965,Z6714,Z2965,Z2965⟩⟩,⟨⟨Z722,(R Z4078 u76 76),Z722,Z722⟩,⟨(R u93 Z1493 93),(R Z5037 u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5738,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6836,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3424,Z7093,(R u1 Z41 1)⟩,⟨(R u88 Z1016 88),Z4277,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1817 u103 103),Z5201,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6184,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3633,Z7371,(R u8 Z263 8)⟩,⟨(R u88 Z1238 88),Z4596,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1968,Z5317,Z1968,Z1968⟩,⟨(R u120 Z2771 120),Z6540,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z512,Z3837,Z7710,Z512⟩,⟨Z1403,(R Z4959 u76 76),Z1403,Z1403⟩,⟨Z2205,Z5541,Z2205,Z2205⟩,⟨Z2989,Z6737,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z783 16),(R Z4115 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1528 93),Z5064,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z5922,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3216,Z6858,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z7184,Z88⟩,⟨Z1039,Z4352,Z1039,Z1039⟩,⟨(R u108 Z1846 108),Z5226,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2590 49),Z6264,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3677,Z7513,(R u39 (R u8 Z309 8) 39)⟩,⟨Z1310,Z4703,Z1310,Z1310⟩,⟨(R u39 Z2000 39),Z5362,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u120 Z2820 120),Z6593,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z557,Z3873,Z7747,Z557⟩,⟨Z1425,(R Z4980 u76 76),Z1425,Z1425⟩,⟨Z2235,Z5610,Z2235,Z2235⟩,⟨(R u124 Z3031 124),Z6766,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4150,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5092,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2412 109),Z5992,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3268,Z6901,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z7255,(R u65 Z126 65)⟩,⟨(R u88 Z1124 88),Z4450,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1864 108),Z5253,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2651 u56 56),Z6371,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3718,Z7544,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1348,(R Z4916 u76 76),Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),Z5388,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6674,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4051 u76 76),Z7806,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5005 u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),Z5697,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6803,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z932,Z4186,Z932,Z932⟩,⟨(R u88 Z1637 88),Z5129,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2497 49),Z6060,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u124 Z3302 124),Z6961,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z7055,(R u65 Z27 65)⟩,⟨Z989,Z4235,Z989,Z989⟩,⟨Z1760,Z5173,Z1760,Z1760⟩,⟨Z2522,Z6140,Z2522,Z2522⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3585,Z7343,(R (R Z193 u72 72) u76 76)⟩,⟨(R u88 Z1179 88),Z4552,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1947,Z5292,Z1947,Z1947⟩,⟨Z2734,Z6496,Z2734,Z2734⟩⟩,⟨⟨Z478,Z3793,Z7618,Z478⟩,⟨Z1384,(R Z4941 u76 76),Z1384,Z1384⟩,⟨(R Z2160 u44 44),Z5494,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2970 u60 60),Z6721,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z767,(R Z4084 u76 76),Z767,Z767⟩,⟨(R u93 Z1498 93),(R Z5045 u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z5746,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3175,Z6843,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,Z7105,(R u1 Z45 1)⟩,⟨(R u88 Z1022 88),Z4293,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1822,Z5207,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6204,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z3641,Z7376,Z290⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4615,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1973,Z5335,Z1973,Z1973⟩,⟨(R u120 Z2775 120),Z6556,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z525,Z3847,Z7725,Z525⟩,⟨Z1409,(R Z4965 u76 76),Z1409,Z1409⟩,⟨(R Z2211 u44 44),Z5572,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2999,Z6744,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z787 16),(R Z4120 u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1532 93),Z5071,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z5954,Z2382,Z2382⟩,⟨Z3232,Z6862,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7206,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4387,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,Z5233,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6280,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3683,Z7522,Z340⟩,⟨Z1327,Z4731,Z1327,Z1327⟩,⟨Z2030,Z5368,Z2030,Z2030⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6610,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z563 u76 76),Z3877,Z7761,(R Z563 u76 76)⟩,⟨(R Z1438 u60 60),(R Z4986 u76 76),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5638,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3035 124),Z6771,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4156,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5097,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6008,Z2435,Z2435⟩,⟨(R (R Z3290 u56 56) u60 60),Z6908,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,Z7263,(R u65 Z130 65)⟩,⟨(R u88 Z1134 88),Z4487,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),Z5259,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6388,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3724,Z7556,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1354,(R Z4922 u76 76),Z1354,Z1354⟩,⟨Z2107,Z5406,Z2107,Z2107⟩,⟨(R u49 Z2895 49),Z6681,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4056 u76 76),Z7835,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1478 29),(R Z5011 u76 76),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),Z5711,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6808,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z958,Z4194,Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5139,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6071,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3306,Z6984,Z3306,Z3306⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33863 ok33863)
