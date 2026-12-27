import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s34316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 1153055654153191432) (lf 57349)) (node (lf 8117414155484147122316) (lf 1135030259721961539) (lf 8707800059272789360708) (lf 8117414155484147122316)) (node (lf 8486466154191170060422) (lf 1008893185466564638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214430691536) (lf 1135024762163953750) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7305658333200028598407) (lf 3440993) (lf 8559964871516177481748) (lf 7305658333200028598407)) (node (lf 1908873) (lf 819738699360550936) (lf 9076870068527682142312) (lf 1908873)) (node (lf 130306155323589) (lf 1135024762163740716) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 101158828113947) (lf 15638257865) (lf 15638257865))) (node (node (lf 14026907785) (lf 878288799225069596) (lf 828752495148040224) (lf 14026907785)) (node (lf 65424767508503) (lf 963856087935991836) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307415701) (lf 109963242962996) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329169461) (lf 1130538759554515012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421443301511) (lf 1135007169977540662) (lf 972891879727824932) (lf 87421443301511)) (node (lf 4362575901) (lf 954849988058644510) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 1135023662652096576) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 6124994647185017716744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3473729) (lf 1071933684510359564) (lf 1335435)) (node (lf 35736342749209) (lf 7379400274593406222360) (lf 8560226107782356140102) (lf 35736342749209)) (node (lf 119310502125765) (lf 918833285130780716) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 1130512367248523272) (lf 1925283) (lf 1925283))) (node (node (lf 13490004101) (lf 3285391) (lf 8781478922788425629716) (lf 13490004101)) (node (lf 61026049777679) (lf 7822338305145354944536) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 12214255662) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 127553751547936) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004497941) (lf 107212987432990) (lf 140749836845088) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 7896026204447548293148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 900819985864589366) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 135805189939383) (lf 1130537660848177232) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1253401) (lf 1335360) (lf 9076861025044543668262) (lf 1253401)) (node (lf 4228309023) (lf 7379508364282998194206) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 954873079682203720) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 1098953083653980168) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9076842996352382992396) (lf 9463472261)) (node (lf 1351717) (lf 9297870665461944008728) (lf 1153055658313941062) (lf 1351717)) (node (lf 8560262142083443769540) (lf 109955995140140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 1071941932861472780) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3219847) (lf 828744798566613014) (lf 1155085)) (node (lf 31339638579237) (lf 117657945423896) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 116553870327854) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897103) (lf 936838890701586468) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136316053) (lf 98960543219756) (lf 118761215098912) (lf 117110136316053)) (node (lf 101717107974297) (lf 7822338307344378200092) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 100063074959414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007731) (lf 1108015261108060268) (lf 1007731) (lf 1007731))) (node (node (lf 119307280507029) (lf 1008918477656555596) (lf 8560226100085774745656) (lf 119307280507029)) (node (lf 1614019) (lf 918821190502973470) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 116561923440716) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 7674728314962298044424) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3490133) (lf 9076626824669780443150) (lf 1543626759)) (node (lf 1035927981061849222) (lf 83568118579224) (lf 1062977069904658536) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 112155421147180) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 1130538756333289492) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 107212584615960) (lf 8560172038198548529174) (lf 1171471)) (node (lf 103916265447573) (lf 86871887822876) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 138546787516462) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 138003206307896) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47830836387863) (lf 7516569635) (lf 140753058463776) (lf 47830836387863)) (node (lf 1548467) (lf 116558702215196) (lf 1548467) (lf 1548467)) (node (lf 1008925627771322520) (lf 112155421147200) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445872513900345000124) (lf 5460866824533992112136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221195) (lf 639043) (lf 8781713129760258621496) (lf 221195)) (node (lf 8412670172896167502018) (lf 9298077834343338311710) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348640) (lf 1135030259721961550) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211559) (lf 9076734907762302648328) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 5534689831825006821388) (lf 548883)) (node (lf 86440483642843358226989070) (lf 15033172035) (lf 1044953873959944260) (lf 86440483642843358226989070)) (node (lf 57729259987013) (lf 10604118046) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 15033303136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205143286557491204) (lf 3539297) (lf 118757188173844) (lf 9740205143286557491204)) (node (lf 7181033515) (lf 8264961083723387158552) (lf 9076870070726705397868) (lf 7181033515)) (node (lf 130305886822541) (lf 15033172012) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 107760394469408) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 107212853215260) (lf 118758396182560) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 10469359644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 112162266251316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 1130531063107223622) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118207768879239) (lf 109964249595968) (lf 9002947946860493013028) (lf 118207768879239)) (node (lf 8389107765) (lf 1134993975837818910) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 14362001472) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 972859992011096072) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8560117989505461846028) (lf 7158066364012550996100)) (node (lf 53328528777241) (lf 702645112269930520) (lf 1153035867104346182) (lf 53328528777241)) (node (lf 114912455614601) (lf 98963563118636) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 1062934733338279944) (lf 1876069) (lf 1876069))) (node (node (lf 1646729) (lf 3457393) (lf 8560226080294565445652) (lf 1646729)) (node (lf 1466419) (lf 112160387203096) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 116553870213166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 138004547862560) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 954849988058832926) (lf 1044942872669356064) (lf 46732801187861)) (node (lf 1515577) (lf 918820090991345692) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 1008906378532094006) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 138005085618292) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18143619768329) (lf 109964249645128) (lf 7674728341350577111096) (lf 18143619768329)) (node (lf 35738356228129) (lf 810734801861902366) (lf 35738356228129) (lf 35738356228129)) (node (lf 8389369933) (lf 117661166649416) (lf 8389369933) (lf 8389369933)) (node (lf 3195157) (lf 972867688592605192) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 9076870017950147264524) (lf 10000375941)) (node (lf 15369412773) (lf 918817891967926296) (lf 1108004269548552272) (lf 15369412773)) (node (lf 8560262142083443769480) (lf 117653516058668) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 882783600545136654) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888517) (lf 3441021) (lf 1062931982679539734) (lf 24740957888517)) (node (lf 64324987412517) (lf 10201464856) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 963886874261880878) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040935654) (lf 1130511269750145062) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136283269) (lf 10939383852) (lf 1098992666072973344) (lf 117110136283269)) (node (lf 516157) (lf 9298077833243826683932) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 116560447045686) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056427) (lf 1130537662861443182) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 1135019264605519939) (lf 9076734934150581715000) (lf 101715094446217)) (node (lf 1613893) (lf 1008893184392560670) (lf 1613893) (lf 1613893)) (node (lf 6510338127) (lf 1008918474234003532) (lf 6510338127) (lf 6510338127)) (node (lf 3473695) (lf 1153029265873731592) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 8781587005880947834894) (lf 4764917767)) (node (lf 1515687) (lf 83570400280600) (lf 1071986468182671468) (lf 1515687)) (node (lf 44535388872717) (lf 1135019264605519916) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 1130494776001740822) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863536647) (lf 107212584779800) (lf 8781587010278994346006) (lf 43433863536647)) (node (lf 134702859460757) (lf 85766202294300) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879364) (lf 7896026217641687826484) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896691) (lf 1130534360702631992) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 98960543318068) (lf 140753326932000) (lf 47830836371475)) (node (lf 1564851) (lf 1008892085954936860) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 112157702848576) (lf 1007709) (lf 1007709)) (node (lf 2105596) (lf 7305541231908302716936) (lf 2105596) (lf 2105596))) (node (node (lf 1269899) (lf 116561319690324) (lf 9076870042139403075640) (lf 1269899)) (node (lf 8412670172895966150788) (lf 1008893184392675358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179345) (lf 16912449614) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326247) (lf 140751984984072) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 7674521151578461880332) (lf 1204357)) (node (lf 105014031999119) (lf 1597552) (lf 1153049061109858372) (lf 105014031999119)) (node (lf 57729259986953) (lf 4295344172) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 17181925403) (lf 1876163) (lf 1876163))) (node (node (lf 1188989885655097348) (lf 3342691) (lf 1107966880112705556) (lf 1188989885655097348)) (node (lf 59926403915789) (lf 954846689523925016) (lf 1153055660998295662) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 98960341893166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 108859906113568) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 107212853329948) (lf 891813885987192864) (lf 14161191059)) (node (lf 135802102669479) (lf 7822230220953321111580) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 116560312827956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 1130534361642156102) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145171) (lf 116553870237760) (lf 8781695104366632828964) (lf 118209782145171)) (node (lf 12685058205) (lf 86866653462558) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 138546787516480) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 828737101985218568) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 972885281047347212) (lf 2483101701)) (node (lf 303139) (lf 711652307095502872) (lf 1108004268877463622) (lf 303139)) (node (lf 119311039013061) (lf 900819985864507436) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 1130538755527983112) (lf 7047258149) (lf 7047258149))) (node (node (lf 80396297311661228071944203) (lf 3252619) (lf 140751985082388) (lf 80396297311661228071944203)) (node (lf 7717969971) (lf 1134990677303214104) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 138546787123246) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 135250333057056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108257235091) (lf 1134993975838007326) (lf 1107993268392067104) (lf 117108257235091)) (node (lf 35737953558553) (lf 1008892084880932892) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 7896107283534492270646) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913337) (lf 1062977065811017832) (lf 7986913337) (lf 7986913337))) (node (node (lf 31338296188949) (lf 13423108168) (lf 9002893914660080746552) (lf 31338296188949)) (node (lf 1441187619047702560) (lf 7527091324072197799966) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305037) (lf 13422690376) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 7674674271766769500168) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 118756785520654) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1008889885857513496) (lf 1153049061915164752) (lf 10846928735012479320070)) (node (lf 7181279307) (lf 524332) (lf 7181279307) (lf 7181279307)) (node (lf 1892455) (lf 81366008160276) (lf 1892455) (lf 1892455))) (node (node (lf 10537246859) (lf 3383707) (lf 140747554947094) (lf 10537246859)) (node (lf 64325255864357) (lf 6641539521041959993372) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 14227767342) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040935654) (lf 1062940781927301158) (lf 16040935654) (lf 16040935654))) (node (node (lf 7822230218758660702340) (lf 123151745310764) (lf 129756868476960) (lf 7822230218758660702340)) (node (lf 516147) (lf 1008892084881047580) (lf 516147) (lf 516147)) (node (lf 123709622493337) (lf 123157516910646) (lf 123709622493337) (lf 123709622493337)) (node (lf 14020088513050675216444) (lf 140753461534830) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 828746454143238280) (lf 116561319460942) (lf 1071975470918910008) (lf 828746454143238280)) (node (lf 46734412128261) (lf 900806794409476126) (lf 46734412128261) (lf 46734412128261)) (node (lf 6375989279) (lf 138552156323916) (lf 6375989279) (lf 6375989279)) (node (lf 3244321) (lf 8707754990291166740488) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 8707908115977032499214) (lf 11208302727)) (node (lf 15637880999) (lf 7379508360984463310872) (lf 1108016364713328750) (lf 15637880999)) (node (lf 100344237589254090412032012) (lf 138546787237932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 1130531059885998102) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480971) (lf 107212584894488) (lf 1153049058022850582) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 954848888547016732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 98961281515572) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 891820486613844036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84022336846697872777953286) (lf 963869282075697204) (lf 140753863868448) (lf 84022336846697872777953286)) (node (lf 1466539) (lf 10469900316) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 117653516173376) (lf 1007711) (lf 1007711)) (node (lf 17249042656) (lf 972855593964519432) (lf 17249042656) (lf 17249042656))) (node (node (lf 85837127663781805736280084) (lf 14228676692) (lf 7674737355146901635140) (lf 85837127663781805736280084)) (node (lf 98530627489893313900199942) (lf 7896161313535881281566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345474265) (lf 1008922872280514644) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 9076842994153359736840) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 936825693675978764) (lf 1204359)) (node (lf 999903581552459918) (lf 5829873772398985314328) (lf 9076870048736472842308) (lf 999903581552459918)) (node (lf 57729796874249) (lf 376876) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 74775045341192) (lf 1892547) (lf 1892547))) (node (node (lf 10268778631) (lf 3309929) (lf 7231952420594004721684) (lf 10268778631)) (node (lf 11068532865973856059404) (lf 1134990677303099416) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523106831) (lf 100059853537326) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722712141) (lf 138002668584992) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1220629) (lf 10940022812) (lf 1062950674377408544) (lf 1220629)) (node (lf 135802505322647) (lf 98966515908636) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 123157382692916) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 140754334302278) (lf 7986896951) (lf 7986896951))) (node (node (lf 118209782145159) (lf 123151745310784) (lf 972885282792177702) (lf 118209782145159)) (node (lf 4362592311) (lf 86868935163934) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 918844282663174216) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 118756382867464) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 8560226075896518934540) (lf 4630618117)) (node (lf 1351843) (lf 711652309242986520) (lf 9076861042636729712710) (lf 1351843)) (node (lf 119310502109321) (lf 963870381587218476) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 738675560435449868) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3424633) (lf 9076861015148939018260) (lf 11476787339)) (node (lf 12282388627) (lf 954846691403137048) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 963882476215304238) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554371817676) (lf 17180876832) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 99516339658901) (lf 10603749406) (lf 1044943972181000224) (lf 99516339658901)) (node (lf 4362543157) (lf 900805694897848348) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 8265060179407863906358) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716105719864) (lf 1071986461069115419) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10330428900450345598984) (lf 112163272900684) (lf 9002902921859335503928) (lf 10330428900450345598984)) (node (lf 565315) (lf 819742001116659742) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 13690847308) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 8781478916191355863048) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 7674584203072756809742) (lf 1006706695)) (node (lf 12282290311) (lf 810731499300438040) (lf 9076870055333542608976) (lf 12282290311)) (node (lf 15772262603) (lf 963880277192015916) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 138003206012948) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758472325) (lf 878287699444989976) (lf 8560117995003019984918) (lf 13758472325)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 14362001454) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 140754334040102) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 17044108140563) (lf 138546787147820) (lf 17181638688) (lf 17044108140563)) (node (lf 417835) (lf 7896161312436369653788) (lf 417835) (lf 417835)) (node (lf 8265118743802991411352) (lf 954873077803057216) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304224653501) (lf 140753864188020) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 972878684850651272) (lf 13087146062) (lf 8707908139066776682552) (lf 972878684850651272)) (node (lf 112713432342661) (lf 7822338308443889827870) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 14227767374) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 8560226073697495678984) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 1153052356020912142) (lf 13355835527)) (node (lf 15637880997) (lf 8264952076524132401176) (lf 140753998905462) (lf 15637880997)) (node (lf 130305886871749) (lf 116555749425196) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 1130538756467507222) (lf 1908841) (lf 1908841))) (node (node (lf 14026924173) (lf 1135014318682636312) (lf 1153051257046138902) (lf 14026924173)) (node (lf 1499191) (lf 1134992876326191132) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 12080119860) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389566549) (lf 1130531062973005892) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517546408279848181766) (lf 12080144436) (lf 8781478931584518651940) (lf 84023517546408279848181766)) (node (lf 9224227824150015983770) (lf 819741997224263710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 104576584825608356753915930) (lf 639040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 7674512142180183867400) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 14362894422) (lf 9076689904751377694788) (lf 846763051944411276)) (node (lf 127007083520135) (lf 116558836432926) (lf 127007083520135) (lf 127007083520135)) (node (lf 1013431976714764496) (lf 14227996756) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408175) (lf 9076861008551869251592) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 972855594232954892) (lf 155653)) (node (lf 1302559) (lf 1135030264486920288) (lf 9002947964452679057476) (lf 1302559)) (node (lf 1035945575395639430) (lf 9298167906335885885470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843877) (lf 14362214486) (lf 843877) (lf 843877))) (node (node (lf 1122313) (lf 3473761) (lf 8707538824106122330132) (lf 1122313)) (node (lf 15637880969) (lf 7379517368183718068248) (lf 1153052362060709992) (lf 15637880969)) (node (lf 114912724033677) (lf 14362001452) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 101163324604448) (lf 15638241481) (lf 15638241481))) (node (node (lf 1712269) (lf 107212853051420) (lf 936838887815544864) (lf 1712269)) (node (lf 65424633159703) (lf 1008892084880785436) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 7822338320538517733428) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 140750642962500) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985504407) (lf 12215148598) (lf 8560226089090658467876) (lf 100615985504407)) (node (lf 8389140541) (lf 963857187447603230) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 14227767360) (lf 1810587) (lf 1810587)) (node (lf 3416479) (lf 6789077433839769534472) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1107962482066194444) (lf 1597579)) (node (lf 53328528793625) (lf 7526974227183351070744) (lf 8707800060372300988486) (lf 53328528793625)) (node (lf 128106595147973) (lf 98961281417260) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 1130517864806744072) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3375473) (lf 972885281584218132) (lf 110511187370117)) (node (lf 11142112669538808283150) (lf 7896125281440327368728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100949364644900102929465414) (lf 109955995140142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 138004279394336) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 918821190502998046) (lf 891820483057057824) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 8264961085922410414108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 918834384642506806) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259798) (lf 140754334384208) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 18143619768341) (lf 548928) (lf 1153051258119880742) (lf 18143619768341)) (node (lf 4228243487) (lf 7527082316872943042590) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 9298113886230101524552) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 1107960283042938888) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 8781713105571002810380) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 86871619387416) (lf 1044953874765250640) (lf 10773348923200854310916)) (node (lf 7969930299079227113608) (lf 112155286831148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 1130537656284774412) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 3375485) (lf 936831191234117654) (lf 24740957888523)) (node (lf 31339638579221) (lf 1008889886931681304) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396644407632502292552) (lf 117653516173358) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129856700463) (lf 1062939682415673380) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339626117) (lf 4496818220) (lf 1044949469739221024) (lf 99516339626117)) (node (lf 12416639129) (lf 7896125283639350624284) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509781) (lf 1135007169977630774) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007723) (lf 1130538762238869612) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462601) (lf 1008918473160097859) (lf 8707800052675719594040) (lf 101715094462601)) (node (lf 1630403) (lf 86866653610014) (lf 1630403) (lf 1630403)) (node (lf 9298167940976408625308) (lf 963882477960216652) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3359007) (lf 972885280778911752) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 972885281181564942) (lf 2617368583)) (node (lf 1368229) (lf 954846689523777560) (lf 1071984269159415912) (lf 1368229)) (node (lf 59928551710789) (lf 954875276826345516) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 140747891441684) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750411) (lf 819744752580083736) (lf 972891878788300822) (lf 25840603750411)) (node (lf 101716973625493) (lf 85764994334748) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 917550) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792527921232) (lf 1130531062167699512) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 47830433718279) (lf 1335342) (lf 1071986461069115424) (lf 47830433718279)) (node (lf 1548459) (lf 8265105201110486532124) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 954875276826345536) (lf 778333) (lf 778333)) (node (lf 9445872513899808129212) (lf 5534653800828964536328) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286299) (lf 1597518) (lf 9003074058645175894072) (lf 1286299)) (node (lf 7822338331541218279556) (lf 112160789856286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600452128) (lf 15033172046) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227943) (lf 1044953869933412360) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 666609712812425228) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798358) (lf 15033983072) (lf 1062968272469459012) (lf 86441664369572614550798358)) (node (lf 40136939708425) (lf 138549069316126) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 138553498501216) (lf 1892581) (lf 1892581))) (node (node (lf 1188989884648439812) (lf 3162467) (lf 1044916484389994516) (lf 1188989884648439812)) (node (lf 15771984011) (lf 100065759117336) (lf 1153052362329145452) (lf 15771984011)) (node (lf 8707854109071898132676) (lf 138546787516460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133265261412394) (lf 138001863180320) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3422740499) (lf 900827138327379996) (lf 1044926379994693664) (lf 3422740499)) (node (lf 101717107957911) (lf 7379508363183486566428) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 963869282075787316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980628) (lf 1062958374113345606) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782161559) (lf 112155286855744) (lf 9076734923155465437220) (lf 118209782161559)) (node (lf 4094009373) (lf 10603560990) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 123152819290176) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 8707538817509052563464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8707691942095406694412) (lf 1089541)) (node (lf 53330676293661) (lf 9297861658262689251352) (lf 1044953874094161990) (lf 53330676293661)) (node (lf 128107668906183) (lf 1135006070465789996) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726437) (lf 1130533257969762312) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490135177) (lf 3482023) (lf 8781587009179482718228) (lf 13490135177)) (node (lf 3691421747) (lf 963853888912998424) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 117653516058670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 130850138996768) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83418980840614172431630340) (lf 954870333990141982) (lf 1062957271447273504) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 85767141982236) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 100063074844726) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805122822326) (lf 138005219836022) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31338296188951) (lf 954873085252239432) (lf 972885284000137272) (lf 31338296188951)) (node (lf 11806208975238779568160) (lf 9297969747952281223198) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6241755165) (lf 1008916275210747976) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 7305658325498614562824) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 1153052355886694412) (lf 11074117765)) (node (lf 1026919682161262724) (lf 83568118562840) (lf 8707908152260916215888) (lf 1026919682161262724)) (node (lf 8560262142083443753096) (lf 123151745286188) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 1062934733740933134) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3473789) (lf 1071939182068498454) (lf 42334217805837)) (node (lf 64324987412501) (lf 138548666662936) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 1008922871206674478) (lf 14027432137) (lf 14027432137)) (node (lf 16040935654) (lf 1130512369261789222) (lf 16040935654) (lf 16040935654))) (node (node (lf 6641530511650192507012) (lf 116553870237740) (lf 1107999865461932064) (lf 6641530511650192507012)) (node (lf 499755) (lf 112160655638556) (lf 499755) (lf 499755)) (node (lf 123709622509721) (lf 9298122883533751631926) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 1108016360619688046) (lf 2072701) (lf 2072701))) (node (node (lf 119307280490633) (lf 1135019269370642508) (lf 1153035866164822072) (lf 119307280490633)) (node (lf 46734412161093) (lf 86868935311390) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 9298167931624653324364) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 7674737322161552801800) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 1044953870336065550) (lf 4765048839)) (node (lf 1368201) (lf 1134990677302951960) (lf 1108015265201700972) (lf 1368201)) (node (lf 59928820162573) (lf 13690830892) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 1130504671606538262) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 900803493189935128) (lf 1044953870872936470) (lf 43433863667727)) (node (lf 134702322458773) (lf 900805692213264412) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 100067638165556) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662547) (lf 1130537659237564472) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832446984211) (lf 900827139937992756) (lf 1108016358136594464) (lf 47832446984211)) (node (lf 1564843) (lf 9298167905236374257692) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 1135019264605519936) (lf 761883) (lf 761883)) (node (lf 17249042656) (lf 7674476113383164837896) (lf 17249042656) (lf 17249042656))) (node (node (lf 1286173) (lf 1135023662652096579) (lf 1153052358839484472) (lf 1286173)) (node (lf 1630279) (lf 86868935426078) (lf 1630279) (lf 1630279)) (node (lf 141302345490649) (lf 963886876006727764) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 8707908112678497615880) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 828739301008474124) (lf 1335429)) (node (lf 855771350710796430) (lf 16912769148) (lf 9003074065242245660740) (lf 855771350710796430)) (node (lf 57729796874309) (lf 116553870065708) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 1130481580922486792) (lf 1876131) (lf 1876131))) (node (node (lf 10268778631) (lf 3178857) (lf 140747420729364) (lf 10268778631)) (node (lf 11068316684945203691532) (lf 963853888912883736) (lf 1153056760509939822) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 963869282075574318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 138001997414432) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 936849882931986464) (lf 12013723795)) (node (lf 135802102669463) (lf 7896017197248293535772) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 8265105214304626065460) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041811574325428) (lf 1130537660177088582) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100615985488007) (lf 116561319460928) (lf 9076861023945032040484) (lf 100615985488007)) (node (lf 16980091061) (lf 954849988058660894) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 917568) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 882780298318970888) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 1153029266142167052) (lf 4630585349)) (node (lf 319523) (lf 6641539518842936737816) (lf 8781695123058330501190) (lf 319523)) (node (lf 128107132035269) (lf 918834384642424876) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 140747891343368) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3342711) (lf 8781695095570539806740) (lf 9597722763)) (node (lf 12282405043) (lf 10201186328) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 524334) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135037413930598604) (lf 135248185573408) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516339626131) (lf 1135014319085289502) (lf 140750642249760) (lf 99516339626131)) (node (lf 4362543159) (lf 85769423683612) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 9298059833138968330294) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986815033) (lf 1130538761970434152) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 13422362691) (lf 7674737348549831868472) (lf 31337759285257)) (node (lf 1441187619047669792) (lf 819741998834958366) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16980386013) (lf 138551887888456) (lf 16980386013) (lf 16980386013)) (node (lf 3424537) (lf 972878683709046792) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 1044913185855111182) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 83570400264216) (lf 9003074071839315427408) (lf 10847144907794593103878)) (node (lf 5167996939) (lf 918844280247222316) (lf 5167996939) (lf 5167996939)) (node (lf 7449944167) (lf 1130494775867523092) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472331) (lf 107212852977692) (lf 7674584207470803320854) (lf 13758472331)) (node (lf 64325255864341) (lf 711654507326717980) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 1008923970718318638) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 1071947981182058534) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957683957892) (lf 123158389325868) (lf 130856380121120) (lf 7822230220957683957892)) (node (lf 516139) (lf 85769423798300) (lf 516139) (lf 516139)) (node (lf 119311307448473) (lf 12214730806) (lf 119311307448473) (lf 119311307448473)) (node (lf 14020088513050138345532) (lf 140753461272686) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 972861642219094152) (lf 117660831105102) (lf 1098997068683182136) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 9298059819944828796958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 963886874261880910) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 9002902895471056437256) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 9076861011850404134926) (lf 13355786375)) (node (lf 1515685) (lf 7527082313574408159256) (lf 140753462034542) (lf 1515685)) (node (lf 100344827939109294114947084) (lf 639020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 1062934734277804054) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480967) (lf 954870333587488792) (lf 8781713111068560949270) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 963856087935975452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 954862082686713908) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 1130512371275055172) (lf 2007157) (lf 2007157))) (node (node (lf 84023517438318590189256710) (lf 1008905279020490804) (lf 140753998102560) (lf 84023517438318590189256710)) (node (lf 1466523) (lf 138548935098396) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 123151745400896) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 8559928836122088685576) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 1135024766928781398) (lf 972886384317087812) (lf 85837127663781805736280076)) (node (lf 98531217785703672605851654) (lf 8265096195010743402526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474257) (lf 9298167936022699835476) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506477) (lf 1153049057083326472) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 118756651302924) (lf 1335431)) (node (lf 18144022470681) (lf 702645107706527768) (lf 1153052359644790852) (lf 18144022470681)) (node (lf 12101532530700077023300) (lf 819754091852234796) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1892515) (lf 1130494775062216712) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3342697) (lf 7674674278363839266836) (lf 110511187370119)) (node (lf 11068532865973856010252) (lf 10201071640) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028331806735) (lf 100060793061422) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722712109) (lf 14495776795) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944596496403) (lf 10469531676) (lf 1071957873766367264) (lf 15944596496403)) (node (lf 135801968320663) (lf 819740898383806492) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 1135006070466281524) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798679) (lf 1062963868517138459) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 123158389325888) (lf 1153030367398641702) (lf 7895918115861830975622)) (node (lf 4362592303) (lf 1134993975837835294) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 9298077857433082495048) (lf 6510321749) (lf 6510321749)) (node (lf 3457291) (lf 1044909887320227848) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 8781587004781436207116) (lf 2483200005)) (node (lf 1368227) (lf 7895918115857467949080) (lf 1153051260267364422) (lf 1368227)) (node (lf 128107668971721) (lf 1008906378532012076) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 1130504670935449612) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3449251) (lf 1153051256911921172) (lf 13624270987)) (node (lf 16308953267) (lf 9298113859841822457880) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 1008918473160097838) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135037413930598604) (lf 17181925408) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108525703317) (lf 13087522846) (lf 1071965570347876384) (lf 117108525703317)) (node (lf 3825639449) (lf 9298059818845317169180) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 9298077847537477845046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206715971502136) (lf 1071986464089030764) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10330428900450345582600) (lf 954875276826345539) (lf 9076689898154307928120) (lf 10330428900450345582600)) (node (lf 581699) (lf 9297978755151535980574) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 8265096220299510841420) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 9002839845076273135624) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 972867688995258382) (lf 1543577607)) (node (lf 15503646887) (lf 83567179055128) (lf 1153052360450097232) (lf 15503646887)) (node (lf 13758980235) (lf 109958679560236) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1130531059751780372) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758603405) (lf 734173610880778264) (lf 8781478923887937257494) (lf 13758603405)) (node (lf 93091568025198314593222676) (lf 8264852999531353325596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 123152819290158) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171752) (lf 1130511270958104632) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 47830433718291) (lf 1335340) (lf 1062977062656868384) (lf 47830433718291)) (node (lf 1007667) (lf 8265096193911231774748) (lf 1007667) (lf 1007667)) (node (lf 1008925627905638552) (lf 109958679560256) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 139104127525053) (lf 140754334679156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269787) (lf 138546787237955) (lf 8781695115361749106744) (lf 1269787)) (node (lf 117111478853765) (lf 7896125284738862252062) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332689952801) (lf 117655261069390) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 8707800026287440527368) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 6789077440436839301140) (lf 11208417415)) (node (lf 15637717129) (lf 810731503327019032) (lf 9003074085033454960744) (lf 15637717129)) (node (lf 112713566560397) (lf 1135023662652096556) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161895) (lf 140754333909014) (lf 7584161895) (lf 7584161895))) (node (node (lf 1171593) (lf 10939990040) (lf 9076870023447705403414) (lf 1171593)) (node (lf 34638441930791) (lf 10469343260) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237829) (lf 7822320306140008218676) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389566517) (lf 1062957274601717828) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421443301523) (lf 13087703092) (lf 7674728330355460833316) (lf 87421443301523)) (node (lf 1548349) (lf 86865713922078) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 963886874261880896) (lf 1827037) (lf 1827037)) (node (lf 3260675) (lf 972858892499451912) (lf 3260675) (lf 3260675))) (node (node (lf 990878240020267148) (lf 123152819290147) (lf 1153030369411907652) (lf 990878240020267148)) (node (lf 1035945575462789314) (lf 963857189192777758) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153045214564942040) (lf 138552693194836) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457327) (lf 1153051256106614792) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 8559928838321111941132) (lf 155655)) (node (lf 18144022421519) (lf 15033172003) (lf 9076734940747651481668) (lf 18144022421519)) (node (lf 1646665) (lf 123155906297886) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 138552827412566) (lf 843843) (lf 843843))) (node (node (lf 40133852209159) (lf 3490145) (lf 828743699054985236) (lf 40133852209159)) (node (lf 1044936279761125512) (lf 819738700300075032) (lf 1153055660595642472) (lf 1044936279761125512)) (node (lf 130306960629957) (lf 123152819290156) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 107756703186971) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1712265) (lf 878300893853155356) (lf 1107975676205760544) (lf 1712265)) (node (lf 93694038668630720082395158) (lf 85769423536156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 918833287546896436) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 140754334285892) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171548823) (lf 12214362166) (lf 8707800041680603316260) (lf 118208171548823)) (node (lf 4094074925) (lf 1008893184392396830) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 117655261069376) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 7305586267904576503816) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3522881) (lf 7231952416195958210572) (lf 1335443)) (node (lf 53330676293663) (lf 702645109988229144) (lf 8781587036667273412678) (lf 53330676293663)) (node (lf 119311039013063) (lf 954862082686615596) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990819) (lf 138003205914632) (lf 1990819) (lf 1990819))) (node (node (lf 1253513) (lf 3408241) (lf 1153029266679037972) (lf 1253513)) (node (lf 11142328850567594852390) (lf 918817894384107544) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100948774286038799349235726) (lf 112155286831150) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 129752774836256) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46730922074117) (lf 86866653634590) (lf 936856480001851424) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 100066027552796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 100060793143350) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259766) (lf 138004280311912) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13745439023113) (lf 1597504) (lf 9076870032243798425638) (lf 13745439023113)) (node (lf 12819292319) (lf 810734799580200990) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 116561655005256) (lf 8389369941) (lf 8389369941)) (node (lf 3326223) (lf 140746615422984) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 9076861010750892507148) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 83565971079192) (lf 1062968273274765392) (lf 10773348927598900822020)) (node (lf 8560226109437932765320) (lf 5235015724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 140754333827084) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3391869) (lf 118757322391574) (lf 42333143932939)) (node (lf 64325255864371) (lf 123155503644696) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716465226540220488) (lf 138546787237934) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 61030076637231) (lf 140754334023716) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117108525670533) (lf 109964249595948) (lf 1062963868517138464) (lf 117108525670533)) (node (lf 12416622745) (lf 8265060165114212745244) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764553) (lf 12214452278) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072827) (lf 140753326931995) (lf 2072827) (lf 2072827))) (node (node (lf 119307280507017) (lf 1008918479804039244) (lf 8781587028970692018232) (lf 119307280507017)) (node (lf 1663171) (lf 954849988058808350) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 9298122895628379537484) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 8560172030501967134728) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 972886380693209102) (lf 4764852231)) (node (lf 12416508069) (lf 963853888912736280) (lf 1099005866923688040) (lf 12416508069)) (node (lf 51132727140421) (lf 963882476215304236) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577798375) (lf 140754333892628) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794827) (lf 83567178965016) (lf 8560226081394077073430) (lf 43432789794827)) (node (lf 134702591025301) (lf 810733698323677212) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 16912449582) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 1062950677531951160) (lf 1990771) (lf 1990771))) (node (node (lf 47832447000599) (lf 548910) (lf 1099008059235991584) (lf 47832447000599)) (node (lf 1548443) (lf 963856089681149980) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 963882476215304256) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 630578716770140168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302683) (lf 1008922871206674499) (lf 9076861034940148318264) (lf 1302683)) (node (lf 8412634141899923931268) (lf 954849988058923038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457250336) (lf 138546787516494) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 1062968268442927112) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 6789068428839538032652) (lf 1106053)) (node (lf 86441664369572614550798350) (lf 1335408) (lf 1071975471724216388) (lf 86441664369572614550798350)) (node (lf 57729796874311) (lf 98959536537644) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 16912449648) (lf 1925349) (lf 1925349))) (node (node (lf 9740205143286557491204) (lf 3195235) (lf 1062930883167911956) (lf 9740205143286557491204)) (node (lf 128654337392778) (lf 918817891968090136) (lf 9076897092324469669996) (lf 128654337392778)) (node (lf 8117504253868195217548) (lf 917548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 108856349032475) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 918841536836894748) (lf 1107976775717404704) (lf 10134659219)) (node (lf 105015777091735) (lf 7527082315773431414812) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 12080234548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980596) (lf 1130533262130511942) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615985488019) (lf 5235015715) (lf 1153035864822644772) (lf 100615985488019)) (node (lf 8389107757) (lf 86865713938462) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 1135030259721961536) (lf 1728715) (lf 1728715)) (node (lf 3383707) (lf 8781325793804024987656) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3293509) (lf 9002839847275296391180) (lf 872488965)) (node (lf 53330676293657) (lf 85772107743256) (lf 1062968272603676742) (lf 53330676293657)) (node (lf 119310502125705) (lf 12080021548) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 1130534357481406472) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3506545) (lf 1153035863748902932) (lf 1006739467)) (node (lf 3557187603) (lf 1008889885857792024) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 123151745286190) (lf 1712209) (lf 1712209)) (node (lf 110016824868412175078228012) (lf 134150821412896) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86321931657363) (lf 1008893184392585246) (lf 1071964470836232224) (lf 86321931657363)) (node (lf 31339772813337) (lf 954848888547180572) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 1135007169977516086) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 17181638811) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301641) (lf 109964249923656) (lf 8707746009480191049784) (lf 31337759301641)) (node (lf 1441187619047702584) (lf 98966650126366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369885) (lf 123158724870216) (lf 8389369885) (lf 8389369885)) (node (lf 3162391) (lf 972868788104249352) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 666610812324053006) (lf 13221601413)) (node (lf 1368103) (lf 954846689523761176) (lf 8781695128555888640080) (lf 1368103)) (node (lf 1663051) (lf 7516717100) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 1098960780235374614) (lf 9887797112474035109892)) (node (lf 33538930286629) (lf 711654505984540700) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101206733) (lf 116555749425198) (lf 15101206733) (lf 15101206733)) (node (lf 1958122) (lf 138003206160422) (lf 1958122) (lf 1958122))) (node (node (lf 7822122132367603810436) (lf 116561319460908) (lf 140751447654432) (lf 7822122132367603810436)) (node (lf 499739) (lf 954848888547295260) (lf 499739) (lf 499739)) (node (lf 119311441666201) (lf 117659958689846) (lf 119311441666201) (lf 119311441666201)) (node (lf 14020088513050675347548) (lf 1130538762373087342) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 119309428007061) (lf 13690830915) (lf 1044953873154637880) (lf 119309428007061)) (node (lf 55531042054213) (lf 1134993975837982750) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376054863) (lf 123158993305676) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 972886380290555912) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 1062968268845580302) (lf 9597689991)) (node (lf 1908903) (lf 10200924184) (lf 140753327816812) (lf 1908903)) (node (lf 59928551661581) (lf 123151745400876) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 1130511268676403222) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448981879698046982) (lf 900827138058944536) (lf 1071975468637208598) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 918820090991181852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 900818886352961588) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662515) (lf 1130538758749208632) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 918833285130903604) (lf 140753461166112) (lf 47830836371463)) (node (lf 1564827) (lf 123155772080156) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 13690830912) (lf 778323) (lf 778323)) (node (lf 17249042656) (lf 972854494452875272) (lf 17249042656) (lf 17249042656))) (node (node (lf 18143888187405) (lf 1135023667417153620) (lf 1153055657374416952) (lf 18143888187405)) (node (lf 47834058006599) (lf 1134993975838097438) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345490641) (lf 9298122900026426048596) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 8781695088973470040072) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 882782497342226444) (lf 1597573)) (node (lf 999886538786652302) (lf 16912449603) (lf 9076861041537218084932) (lf 999886538786652302)) (node (lf 44535120437257) (lf 123151745138732) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 1130484879457419272) (lf 1925351) (lf 1925351))) (node (node (lf 1122439) (lf 3211625) (lf 7674584206371291693076) (lf 1122439)) (node (lf 11068532865973856059428) (lf 1008889885857677336) (lf 1153056760912593012) (lf 11068532865973856059428)) (node (lf 8707854109071898083468) (lf 1008905279020367918) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 114359611818016) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 1008913529384468508) (lf 118759604289568) (lf 14161207443)) (node (lf 100617327796375) (lf 8264952078723155656732) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 117659824472116) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1130538759688732742) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 117653516058659) (lf 1153052357497307172) (lf 118208171532423)) (node (lf 16980091037) (lf 963857187447619614) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 16912449600) (lf 1663131) (lf 1663131)) (node (lf 3260681) (lf 891787497707929608) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 7674737324360576057356) (lf 1409392645)) (node (lf 352291) (lf 711652308303462424) (lf 9076843028238220197958) (lf 352291)) (node (lf 114912455598217) (lf 100060793061420) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 140754333794312) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3375481) (lf 1153049057888632852) (lf 11476770955)) (node (lf 12148170899) (lf 7896161310237346398232) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412361) (lf 109958679560238) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554371817700) (lf 138005219033120) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 117108525670547) (lf 10603487262) (lf 936857579513495584) (lf 117108525670547)) (node (lf 3825655833) (lf 1134992876326354972) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 109963377180726) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597305) (lf 140753058881640) (lf 7852597305) (lf 7852597305))) (node (node (lf 31338296188937) (lf 13423370312) (lf 972886383511781432) (lf 31338296188937)) (node (lf 1441187618913452064) (lf 7822239229252087496734) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15101304989) (lf 1008918473160114252) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 8560117987306438590472) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 1107963581577822222) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 1134990677302935576) (lf 9076861048134287851600) (lf 10847144912192639614982)) (node (lf 7181295691) (lf 109956397858860) (lf 7181295691) (lf 7181295691)) (node (lf 7047274567) (lf 1130504671472320532) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 112163272884259) (lf 7305658333195195957270) (lf 112710479093899)) (node (lf 64324987297813) (lf 7526983236581629083676) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 117655261069358) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 1130537658029604902) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957885309060) (lf 13087146028) (lf 134154915053600) (lf 7822230220957885309060)) (node (lf 516123) (lf 1134992876326469660) (lf 516123) (lf 516123)) (node (lf 123709622395033) (lf 138550679928886) (lf 123709622395033) (lf 123709622395033)) (node (lf 114852565098911132447113276) (lf 140754334629998) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972878684850667668) (lf 123151745400899) (lf 1108004267937939512) (lf 972878684850667668)) (node (lf 97926681115941660810297348) (lf 109961766567966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 116555749425230) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 1153030365385375752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 1153051256509267982) (lf 10134610055)) (node (lf 1351817) (lf 810731501045317656) (lf 1108019663248212084) (lf 1351817)) (node (lf 100344827939107644646129676) (lf 963886874261880876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15503777959) (lf 1071941933532561430) (lf 15503777959) (lf 15503777959))) (node (node (lf 86871016292486) (lf 1008913529116033048) (lf 9003074039953478221846) (lf 86871016292486)) (node (lf 9002857884217955877012) (lf 1008892084880769052) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 98963563216948) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566579) (lf 936856482887630916) (lf 8389566579) (lf 8389566579))) (node (node (lf 84023517546408279848181778) (lf 1135014320561684532) (lf 7674593222366639472676) (lf 84023517546408279848181778)) (node (lf 2056371) (lf 86864505962526) (lf 2056371) (lf 2056371)) (node (lf 1007699) (lf 7516831808) (lf 1007699) (lf 1007699)) (node (lf 3187075) (lf 666607513789169672) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 14362632278) (lf 8560181070686570725444) (lf 85837127663780156267462668)) (node (lf 98531217821732469624815622) (lf 954849989938020382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441489) (lf 123159530176596) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522861) (lf 8781713103371979554824) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1044912086343483404) (lf 1597575)) (node (lf 35736342749213) (lf 702645107840745496) (lf 1153055658179723332) (lf 35736342749213)) (node (lf 12101532530700077023240) (lf 98960341893164) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1990891) (lf 1130504670667014152) (lf 1990891) (lf 1990891))) (node (node (lf 10268778629) (lf 3457387) (lf 972878684514353172) (lf 10268778629)) (node (lf 25841409253391) (lf 109961363914776) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 963870381587218478) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478765) (lf 14496784416) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46730922074131) (lf 13087506460) (lf 1098979471933243424) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 7527091322972686172188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617996332616565440534) (lf 12080513076) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986667575) (lf 1062963871671484496) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 138546787147840) (lf 1044953871946678310) (lf 7896026202252887867526)) (node (lf 4362592287) (lf 10603577374) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 112163608428616) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 1062924286098145288) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 1044953870201847820) (lf 4630683653)) (node (lf 1400995) (lf 8264852997332330070040) (lf 9076870049835984470086) (lf 1400995)) (node (lf 119311039013001) (lf 1135007169977434156) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 882790748511567884) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3539321) (lf 9076870022348193775636) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 116558433779736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 1135019264605519918) (lf 62127843418185) (lf 62127843418185)) (node (lf 138554371768524) (lf 936838887815544859) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 99516071190661) (lf 3087368227) (lf 1107994367903711264) (lf 99516071190661)) (node (lf 4362543129) (lf 109961632350236) (lf 4362543129) (lf 4362543129)) (node (lf 8191327264458147414166) (lf 112162400469046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 1099008061853302892) (lf 2056315) (lf 2056315))) (node (node (lf 84122774184073) (lf 954875284275494988) (lf 1153030368606601272) (lf 84122774184073)) (node (lf 614467) (lf 100066161770526) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 954875278705459276) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 9076626821371245559816) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 8560027918612425900046) (lf 2617319431)) (node (lf 15503515783) (lf 900803493190025240) (lf 1153055658985029712) (lf 15503515783)) (node (lf 1053954476615417994) (lf 1135017065582231596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 1062934734143586324) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 711652308504789016) (lf 9076626829067826954262) (lf 112710479093893)) (node (lf 99517816152213) (lf 711654510547943452) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1135030259721961518) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 1130512370469748792) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 17044108140551) (lf 548908) (lf 1071984262045827104) (lf 17044108140551)) (node (lf 94905178124558540946620442) (lf 954848890426392604) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 977398781112287384) (lf 1135017065582231616) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445872513900345131228) (lf 140753998405750) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 237595) (lf 639011) (lf 9003056044246666379320) (lf 237595)) (node (lf 125908377247941) (lf 8265060166213724373022) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 14362001486) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326245) (lf 8781587002582412951560) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 7674521155976508391444) (lf 13355901063)) (node (lf 1515657) (lf 9297969744653746339864) (lf 9076861061328427384936) (lf 1515657)) (node (lf 130305886871693) (lf 14227767340) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161865) (lf 90168208162848) (lf 7584161865) (lf 7584161865))) (node (node (lf 1712271) (lf 10201096216) (lf 1153052356557783062) (lf 1712271)) (node (lf 31339772698647) (lf 819740897712652316) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 900818889037381684) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564533) (lf 1130533261996294212) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615582834835) (lf 100059853537315) (lf 1153029267752779812) (lf 100615582834835)) (node (lf 4362575925) (lf 918821190502809630) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1008922871206674496) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 8707529810309797806088) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651873428) (lf 123156241973344) (lf 972891881875308612) (lf 990895282651873428)) (node (lf 963880284776317062) (lf 9298122870339612098590) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214564942032) (lf 9298167937122211463254) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506479) (lf 9076870015751124008968) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 548871) (lf 3522869) (lf 9076437672385918910476) (lf 548871)) (node (lf 34636831121423) (lf 15033720928) (lf 1153035866970128452) (lf 34636831121423)) (node (lf 44535120453701) (lf 1134993975838375966) (lf 44535120453701) (lf 44535120453701)) (node (lf 843811) (lf 1135030259722092640) (lf 843811) (lf 843811))) (node (node (lf 1188963496369373188) (lf 3514795) (lf 936830091722489876) (lf 1188963496369373188)) (node (lf 3154485291) (lf 7896026202248525037592) (lf 1153056760107286632) (lf 3154485291)) (node (lf 121509793800333) (lf 1135030259721961516) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 107762541953056) (lf 1925227) (lf 1925227))) (node (node (lf 114358739894408) (lf 85766403784732) (lf 828753594659684384) (lf 114358739894408)) (node (lf 93696104730989123407855654) (lf 1134992876326207516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 9298077846437966217268) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 138003206422598) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615582834823) (lf 13087719478) (lf 8781587017975575740452) (lf 100615582834823)) (node (lf 4094074909) (lf 86868935147550) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 1135024762163740736) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 7674521149379438624776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7674674273965792755724) (lf 1597587)) (node (lf 35736342732825) (lf 8264843990133075312664) (lf 9076734941847163109446) (lf 35736342732825)) (node (lf 128107132035271) (lf 963869282075574316) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 1130531058946473992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490135177) (lf 3441009) (lf 8560181044298291658772) (lf 13490135177)) (node (lf 11142328850567594852366) (lf 9298077831044803428376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364581849158054887438) (lf 5235015726) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 59930162339885) (lf 129750627352608) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46732801155093) (lf 107212987547678) (lf 118760409694240) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 900805692213428252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 954863182198341686) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928128694) (lf 129756868862060) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31337759301653) (lf 918844288233209928) (lf 1153052357631524902) (lf 31337759301653)) (node (lf 12819284126) (lf 7822230222052832739358) (lf 12819284126) (lf 12819284126)) (node (lf 6241820701) (lf 9298122893429356281928) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 7674584199774221926408) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 1153051256375050252) (lf 13221568645)) (node (lf 12148056197) (lf 83567179038744) (lf 1071975472529522768) (lf 12148056197)) (node (lf 8560262138234951729288) (lf 116553870213164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 1130504671069667342) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217674763) (lf 3416479) (lf 1044917583901622294) (lf 42334217674763)) (node (lf 29140480991253) (lf 1134990677303492632) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078771784) (lf 639022) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16040935654) (lf 1130504672680280102) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136348821) (lf 112163272884268) (lf 1071971067906097184) (lf 117110136348821)) (node (lf 101717040857240) (lf 918820093407363100) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441764505) (lf 7896161326730020814902) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056435) (lf 140754334613612) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007063) (lf 112163273179212) (lf 9002947957855609290808) (lf 119309428007063)) (node (lf 1728707) (lf 963857187447767070) (lf 1728707) (lf 1728707)) (node (lf 6510338135) (lf 117661435084876) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 9002893888271801679880) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 1153030365788028942) (lf 2617434119)) (node (lf 15637733541) (lf 1008889885857529880) (lf 1108013066178445416) (lf 15637733541)) (node (lf 59928820162629) (lf 1008918473160097836) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 85222217744406) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750407) (lf 83567380529176) (lf 8707800033984021921814) (lf 25840603750407)) (node (lf 103915996881045) (lf 819740897712635932) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 819754092523339828) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1130533261190987832) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327059) (lf 1597486) (lf 1108015258624950304) (lf 30238650327059)) (node (lf 2056381) (lf 117658213859356) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1008918473160097856) (lf 761931) (lf 761931)) (node (lf 17249042656) (lf 6789032397843495747592) (lf 17249042656) (lf 17249042656))) (node (node (lf 1269907) (lf 1008922877850550356) (lf 1153051259327840312) (lf 1269907)) (node (lf 8412670170696942895236) (lf 963857187447881758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401323032608) (lf 917582) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309863) (lf 1071975467697684488) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1153002877862707212) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 917571) (lf 8781695121958818873412) (lf 86441664369572064459407374)) (node (lf 44535120453641) (lf 100059182383148) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 129752774959212) (lf 1990885) (lf 1990885))) (node (node (lf 1188989885655097350) (lf 3309923) (lf 1071938082556870676) (lf 1188989885655097350)) (node (lf 24741897609229) (lf 83568118726680) (lf 1153055660864077932) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 16912449580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 108862053597216) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 89620667285532) (lf 882806686598234144) (lf 12013707411)) (node (lf 101717107859607) (lf 810733700068573212) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 8265096207105371308084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513849524) (lf 1071965573368102982) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532435) (lf 13086867520) (lf 1071975469576732708) (lf 118208171532435)) (node (lf 8389107741) (lf 918821190502826014) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 15033172032) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 738665108095631368) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 9076626823570268815372) (lf 1409359877)) (node (lf 10625756950164884652056) (lf 711652306961285144) (lf 1071975471858434118) (lf 10625756950164884652056)) (node (lf 128106595147913) (lf 100059853537324) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 1130537656016338952) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3539313) (lf 1071975468502990868) (lf 2885804043)) (node (lf 3691405331) (lf 83570400542744) (lf 3691405331) (lf 3691405331)) (node (lf 44535523156041) (lf 7516717102) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 135247849324571) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516071190675) (lf 1008913529518686238) (lf 1098986069003108384) (lf 99516071190675)) (node (lf 3825655861) (lf 963856087936139292) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 12214337590) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913385) (lf 17181925592) (lf 7986913385) (lf 7986913385))) (node (node (lf 18143619751945) (lf 1135017070347386952) (lf 8781532985775163473976) (lf 18143619751945)) (node (lf 11806208975238779568160) (lf 819741997895434270) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101305045) (lf 1135017065582559304) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 8560036922513145774088) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 828740400520101902) (lf 11074183301)) (node (lf 56628540203047) (lf 963853888912719896) (lf 9076843033735778336848) (lf 56628540203047)) (node (lf 5302231115) (lf 138546787123244) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 140754333843470) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 1107967979624333334) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 711654506118758428) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 1135023662652096558) (lf 15101206729) (lf 15101206729)) (node (lf 1958118) (lf 1130531060959739942) (lf 1958118) (lf 1958118))) (node (node (lf 7822230220957885309074) (lf 123151745122339) (lf 127557845188640) (lf 7822230220957885309074)) (node (lf 1007677) (lf 963856087936253980) (lf 1007677) (lf 1007677)) (node (lf 123709622493385) (lf 9298167919530025418806) (lf 123709622493385) (lf 123709622493385)) (node (lf 14020088513050675347516) (lf 140753461166107) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119309428007049) (lf 13691805772) (lf 1062968271664152632) (lf 119309428007049)) (node (lf 55531042086981) (lf 10603724830) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376054815) (lf 13691125836) (lf 6376054815) (lf 6376054815)) (node (lf 3178785) (lf 8560181037701221892104) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 1071975468100337678) (lf 10134560903)) (node (lf 12416508041) (lf 810731500105793560) (lf 1099009165458571374) (lf 12416508041)) (node (lf 100344827939109294114947140) (lf 7516831788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1130512368188047382) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593105863866925062) (lf 918841536568459288) (lf 8707908120375079010326) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 85767141818396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 918833285130879028) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880275) (lf 140754334187576) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 954870335466537012) (lf 1108019656671526944) (lf 47832447049751)) (node (lf 2056383) (lf 1134992876326748188) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 116553870327872) (lf 778315) (lf 778315)) (node (lf 2105568) (lf 8559919828922833928200) (lf 2105568) (lf 2105568))) (node (node (lf 85835946946058649289785356) (lf 14227767363) (lf 1153056756886061112) (lf 85835946946058649289785356)) (node (lf 47834057990151) (lf 10603839518) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709890961617) (lf 117661971955796) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440941) (lf 9003056017858387312648) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 891789696731185164) (lf 1138823)) (node (lf 999903581552459926) (lf 16913031292) (lf 1153051260133146692) (lf 999903581552459926)) (node (lf 57729259970569) (lf 138546786975788) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 1130485978969063432) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3228009) (lf 1153011674492731412) (lf 13490004103)) (node (lf 11068532857727317475340) (lf 83570400428056) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028331806791) (lf 12080021550) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930667) (lf 114357464334368) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 1044936275599491104) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 810733702350274588) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 9298167918430513791028) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896983) (lf 140750777180230) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782210711) (lf 117653516083264) (lf 8781478932684030279718) (lf 118209782210711)) (node (lf 1564735) (lf 1008893184392413214) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 918844280381472840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 936823494652723208) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 9076689873965052117004) (lf 2483134469)) (node (lf 417827) (lf 7526983234382605828120) (lf 1153049061244076102) (lf 417827)) (node (lf 128107668906181) (lf 954863182198259756) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 76974068596748) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3408249) (lf 8781713109969049321492) (lf 13624254603)) (node (lf 16308936883) (lf 8265096191712208519192) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434569) (lf 13422362670) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307833233612) (lf 17181138976) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 86321931657349) (lf 10940039198) (lf 118760543928352) (lf 86321931657349)) (node (lf 35737953542169) (lf 10469507100) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068487) (lf 7896125297933001785398) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716105818168) (lf 140754334580840) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10330428900450345598996) (lf 112161125417036) (lf 8781541992974418231352) (lf 10330428900450345598996)) (node (lf 1597507) (lf 8264961087021922041886) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1135019264605536332) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 8707691939896383438856) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3244369) (lf 140747018076174) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 10200907800) (lf 1153051260938453072) (lf 88859811120685952352403462)) (node (lf 5302214667) (lf 954873077803057196) (lf 5302214667) (lf 5302214667)) (node (lf 7047274535) (lf 1130512368053829652) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246853) (lf 116561319460899) (lf 7674674279463350894614) (lf 10537246853)) (node (lf 93089501971846011145191444) (lf 711654508266242076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 1135024762163740718) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 1130538757541249062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 138546786959395) (lf 135254426697760) (lf 1237015)) (node (lf 1007679) (lf 10469621788) (lf 1007679) (lf 1007679)) (node (lf 1008925627905638600) (lf 109956397858880) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304224719085) (lf 1130538762775740532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 972878684850667656) (lf 123158389325902) (lf 140751985377336) (lf 972878684850667656)) (node (lf 117111747322053) (lf 918821190637289502) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 1135023662652096590) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 972891877848776712) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 9076870019049658892302) (lf 11208351879)) (node (lf 1908901) (lf 7822230218754297856024) (lf 140753864687732) (lf 1908901)) (node (lf 114912724082885) (lf 1008922871206674476) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 1130537656955863062) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171597) (lf 83570400190488) (lf 9076861016248450646038) (lf 1171597)) (node (lf 9002857885867424645268) (lf 85769423519772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1135006070465888308) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679221) (lf 138003206406212) (lf 7852679221) (lf 7852679221))) (node (node (lf 84023517546404981246148614) (lf 12080930868) (lf 7674674287159932289060) (lf 84023517546404981246148614)) (node (lf 2056347) (lf 810734797835304990) (lf 2056347) (lf 2056347)) (node (lf 1007691) (lf 138546787237952) (lf 1007691) (lf 1007691)) (node (lf 3195139) (lf 6789068426640514777096) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 14362001475) (lf 9002902928456405270596) (lf 103914386137229)) (node (lf 118210990497927) (lf 9298113863140357341214) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445746397716005191888) (lf 1135023662652325972) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359023) (lf 9003074032256896827400) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1062926485121400844) (lf 1204363)) (node (lf 53328528793629) (lf 702645109048705048) (lf 972891882009526342) (lf 53328528793629)) (node (lf 114912455614661) (lf 900818886352863276) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 1130511267736879112) (lf 1925315) (lf 1925315))) (node (node (lf 1122437) (lf 3244397) (lf 8560117993903508357140) (lf 1122437)) (node (lf 34637770711055) (lf 918817892102406168) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 1008906378532012078) (lf 52232104501263) (lf 52232104501263)) (node (lf 59930564993069) (lf 14496522272) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46732801122323) (lf 810734798842003486) (lf 1107986671322202144) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 819740899323330588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672278) (lf 138550545711156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13798700558169410289718) (lf 1071971068778758224) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551422750854) (lf 524323) (lf 8781695105466144456742) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 810734798640676894) (lf 4228309039) (lf 4228309039)) (node (lf 8389402717) (lf 13422411848) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 1071931485487104008) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 1071975467966119948) (lf 4630814725)) (node (lf 1466531) (lf 711652311524687896) (lf 1153052359779008582) (lf 1466531)) (node (lf 128107668906121) (lf 12214255660) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 1062934733606715404) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 1153052356423565332) (lf 7453250302387237781643)) (node (lf 1482805) (lf 963853890657894424) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 13690830894) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929839) (lf 936838892849070116) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108257235077) (lf 98959536521251) (lf 140750776483872) (lf 117108257235077)) (node (lf 12416639157) (lf 918820091125661724) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 1008906378532208694) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 1130537662727225452) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462613) (lf 963882483530252364) (lf 972891881070002232) (lf 101715094462613)) (node (lf 680003) (lf 900806791725056030) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 9298113888429124780108) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 7305793433487435923464) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3473749) (lf 8560117990604973473806) (lf 4764803079)) (node (lf 127005875298439) (lf 918817891967942680) (lf 1153056758496673872) (lf 127005875298439)) (node (lf 1679437) (lf 13422362668) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 1071941933398343700) (lf 7986798631) (lf 7986798631))) (node (node (lf 918820095354028164) (lf 878288798956634136) (lf 972885281718435862) (lf 918820095354028164)) (node (lf 134702322573461) (lf 9297870667660967264284) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 15033172014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171728) (lf 1130517868027969592) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 30238650343447) (lf 123151745310766) (lf 1108013059601661984) (lf 30238650343447)) (node (lf 1564861) (lf 9298113862040845713436) (lf 1564861) (lf 1564861)) (node (lf 1008925627905540248) (lf 13422362688) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513900345131196) (lf 140754334695542) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 253979) (lf 1335374) (lf 1153049060304551992) (lf 253979)) (node (lf 117111747289221) (lf 918821192918990878) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600452128) (lf 123152819290190) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162407) (lf 9002947931467330224136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 972859992816402452) (lf 13356032135)) (node (lf 1908921) (lf 98966247473176) (lf 1153051262549065832) (lf 1908921)) (node (lf 121510062301381) (lf 117655261069356) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960349040712) (lf 91267719807008) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155209) (lf 13087473688) (lf 1153055655092715542) (lf 1155209)) (node (lf 65424767508519) (lf 85766202310684) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 9298059832039456702516) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852433461) (lf 1130537660042870852) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 963870381587324982) (lf 7674737337554715590692) (lf 118207768879251)) (node (lf 4362575917) (lf 86866653446174) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 116555749425216) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 8781316786604770230280) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873420) (lf 123158389456992) (lf 8560226106682844512324) (lf 990895282651873420)) (node (lf 1035937878814244998) (lf 117658348077086) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564909264) (lf 123159664394326) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522863) (lf 1153052355618258952) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p34316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8140b9538184624e02a06c2332819504e3f187a391621e8aa08c52d0801503e1198253276a0232a06c65700ce0952a05c3c307f550261198109034e0bf412a81770fca501e45087ae85ef01e41ff42f385ee0d8417954058b5e500e2e985f8a80306142eb853ea7ff04ec2dd850ca7fb14ac1fd53fb8866190434253f9a7ee33dc1c68c1ca7ef0e0c1be837f18554fd688a93f3836642227c7cf751f420b547c753f1873a172c9b74713821a052a387c5af0a9e17e235ec7130c1e1c3a06ac01f01aa4b1235cc6bd0c1a1ae29f7c4c90b6212529f6c8cb0fe322ac3f853eb8df61bfc6c053e98ed217fa3fac8270fe94f9e14382a6a7cb193c12544f789ee165a462c2a7118a231c3fc53e38d1a1b229f0c6e90e194f7e325870c84330d941af85d504314f762d98768a7b7491c92186d324894f6640c889a8fab08cc9e18833106e230443d87d50fce09141978254848708c401b829104854f5e0868150a7a7051c178472b8e8a1daa393c7270c2e1caa9cfc35d273e230a96fc1e525be165a300c13527a517fe300857b0bfd205e1ae8827102d203645d880ca7ab1c7454553d38b760eca9e8c7250e460c6c29e41ff83c607fa9e7c5d50bf14f369e193a9a752023a9d5c05f27554f2e33186c6a7930bfc12a53c78036189a9e2c66127870eec1f953c187820f94007845ca4eb49d439a91d4a77f19b436353bd877601ac1fa51cd8e6247329ddc05102994ee611981a90606021c9dbc255276b1b3c3c753b3822a149426f53b181164ebe3ea93ad91821e4242ad38d10a94eae1dd83f301164ea641888bf0f1d4e9e27493a59192217645d885ca5531cfc95453a3878210e402383e68ddf189c3a386ef0b2d4e861dd82330fbe20c412a871d07e94e7e468880ea73b0e6c1d64783918a1e0c9cdc87f0bc14e661c083ae9173232439b87858f0a22e29cbc71d244d4e561c1874ea727167c3a6539187720f4a9c7c7d3271b22fc418538b8462090a3a7c73f0e9d41ee0d781a9036a41ea3a6c73f0e994e2639f83890e9d4e1e33186848dd71d1c37553858c8a1d5c35a5383877218bc20983d28dd71bac2cb5381859e18c401d8244a6ff1c243b0537d821a05329bdc44f0b3a11c295dc3a525754dbe9b785e0a6f316dc1eb848ca6ef077c1d0815f04154dd60ef83a301d608329aac39b26a94dce1c686a90ea54dc62f1936f87624db644288871045085e0f28216a6d7166c2ee53698b521a8495453678a3e1d8e98687c682ab1d143b087630dd21914313414f829e00440aa536580a20f8a3bcc00b0ef21dda201c07d08051ece45d87b288070f0c29c867108054d8e32083e0a6c318c4121533d87864cf29afc5030ab54d76295840085770aec1bc535b8b6e12429acc2b3063d4d5e0288150a6ab0e0c1d85249a37e490c3999248a6a70e4c1255351821a06729a1c3c326854d3e1e0823900a600a29a6c4d50b2d4d2e46087a8a693193c02983e4905b21ec416534791821f529a2c6e90e514d0e296842507f94d06213933f8cce4cda99ec52d084a10023eec52b0e511e063c087dca67700a405fc1e9017d4ce61e183fca66f0f0c1ff533187864cc299ac5cb0ba231b2996c01f033d1f0e99687c2a6671e1c3e453318cea0ffa130c23b04c14cbe26485f8a65b234443e4145828a04d4014532b826204fc01453298c3a1c320fec5bb03f94c9e2db850aa64b0f0c2015323a622178a990c3c30cea100a98fc23b0cea098298ec5b109921232426c8d110991eae45087aa913f22c444f531b8b6616d45a448078b6212323c5c78b100d4c662d98393262f1d143b15315918220aa989c87d10cb2344432484f8f7221fa3c3c787109d1fb646387eca6234a9443f530f90ca2344461486b910e21aa986c78510d14c1e0f19306a61720b443d87daa61316f424953078b824c0a982c82b11822252981c39503fd4c0637d83890ea14bfe3328684a5fb18fc38686170d094bee3058724a5f3185c97bc61d0d8d4bd6305860d0d8d4bce3c488cca5e319ac39252efa59e1a8c46592ed8dbe22a63c388a8a59f0e2c96752e7870e4b9a975c23d047e0de2974c3391a014afe39f92bea5cf1cfc2d686fb0ea14b961cc92c2a5c720743dcc8c70f714b8696483aca5bf045410b52dd903a200e4638802a5b70f141e38596a5b3134c27652d789a6147a953d2a70dc54b5608c86f30a194b4e35192caa5a31a8c14c52cf8b5a1a8c3a952cd83ba16b40f852cb8e7e0ce437d83ad0e9e4b26952881c8f1b1cfc1c686a30dbe228c452878d0f06213446287530ac64a7a963c39102720eca962c1ff03f60e440a852c385560c22960c34303ad4afe2d68750a57b05040ec52bb83ca060c10b52b98c7e1a1295bc64b07cd4ad63e986cf917e1f7a366c6cd0c2a1b3a445c3ad104b1e2c41247ff8f161ffa3bac7751116182204cc3430132061c0eb47fb91561fea959c8a30fef23443fb52b1821a00a2957c1e504314ab626a850ca557091c14252a98dbe1d4c953c8a5254b231c46252a390364a8646887c28f97221c3e5529f8ace12a294ec609112622fc44547bf86a60a623c4c7890f7d0ed625c85c90bc507f60f1813b03f90ece0f181fc86930ed41a483b2a53707742d08381045607c294cc1df0b960e7410540ab815607622f3c6c30dc117962f385630bc94a5e19883990765) (ReplayFast.packedGroup 6 0x51c4a23c26922e914a68bf941d0a520c4c3935445a6a25192a1fc23307e20a84a1f4529a2fe5074294917521a63e9ca1090d3288205cc3cb887b0fce5114a06541d82e645dca31917528fa434ca0e852f28855076a31917522ee3e9c02f94470f2e507443d918b0fce0242a23d1771f4e511ca20c0011f4d507611981730caa0eec3cc8797103221ec41c889b0fce0fcc12a825305f205cc39a946b231219ac8c386c3288219fc27f941ca8fb3e9c02f81730caa4edaa31d17702e6510c0b9865507763e9c02f94630a2a0fd441888bf0f1e45dc297947d21a5518e8bb81732886518c8bb547d835a0002a3ac31b28d705cc39a87290dd24622a31c67328af05cc39a9456a8b71914a2d546180fa0ff2a2ec735231121a643488bb10e5516605b8596a8a71cbc8c5544b86265132a24d18b288b0be439354438e66462aa20c1730cfe1cd4314862b231251f48c6540fa12a00bca31808ca8131d5c35953d98f324f6433f53b9a75a023297bc07d28e913d627a8596a3070f0c03e853908014166033940887ff0f0c1ff4173a5ee460c3338173080a0f0c82c83ff80e60ffa82cd45922ea3e9c02e92f72306503c03e90d320b219048bd80332882462c32f93b9220551060b9918323024bdc33383c3080a4ff282cd2f72306199c82c8172a81f4bdc0b98405267e460a97bd40f25ed1e8645f87a0a81f09fc8c153c9803e03d297bd18123064bdc1408fa6a5ef45fc0b99183081645ec47592f6a5f313fc2ae48eb8c8223aa97bd17f28b245d48c19177289601ac84a81b325ee19948c58a5d01214bde8bf918302e6102c8bd864120b310143424a5d8fbe22fc3c7808691d71404a24480f91a2203c1ae47ad8f5e22843ca4173a3064be40b9827f00fa01cc03f8fa700ae45d48bb90d3035a0bf43d4917b006602343cb887b0fce51123d4c66728c1181ea3593a322f505ce8c192f904fe05ca294c3110e4d05ce140917f1f4e4bdc8c0917700ae05cc03d807522ea4164a2594470cc20eeca07808d05421e643cb9187103221ec33188390fce0fd4048944f0a2a462c17c852882e7512c8bb805721a6181c0b991748c0f06b4a444173a2ee434c0d6944b0776015c006801900ee4164881820501121e443c98173118222c441587d10c0e05340f5822f0bb21dbc8c647778c7a023a303d46b28850fc632c84a1278505ce84a810900ee416433491770776015c00d801d0f221e643c788c1103222fc41587770f5220e43d6941b231623ac21b917b02e61454a4584e107aa04ac16986030c5218cc8c493c3230a1ba425093c90c4d05ce3c788bf0f5a1e6440c88390f2223043bb83bb07ea05cc1f8860701ca002a475d095021201dc82c866900ae23aca42800b0dd209643948a5d0a2a038c0b952f7a2fe015ca29807b00ea45d48bb8fa720b2460433082330342512ca07808d05421e643cb9187103221eca2e866310721f9c8c592f72881514ea29917ea9174254a4591890c6e139c1ea548b8c7e1ba4388870b0e520acc1c982eca91302349da9486a8a7075c86981a11f4e45dc02b944b011a1e5c43d87e728a6521e17e944e8a271ba4392442f8786199c21783fe8a1f143c2be8512a90b42548bb918905e60b4c53852f9a5f23e9c1409182a90742540d19102a9030f041f3547f8b7607eaa3ed45b230951ee45f87aca8f30bf412a448787820134243546b8a02140ca35917aa8ef0b942818710812308cc04854758cce0f0c2159410a8e7186430d8028a8e30eec181941b289e50c6a188836890f12241f2447b890e11ec2cb54618c825182a37c08d005e42529aec3c30cca10ac9ae546d81720a32a2ec05d05fe09543ef88bf0f1e5174045546b8c6e4622459c819116551a6460888d0c11519e1729465a12a518e0d79102a7931a348c340918cbe4f22047c68d0d6d00060478001012151862118684a8bf0ee401983d4a6a306fc9a8544987825122a2ed44b230150a6a1486b2a8b71ba43ab870aa5f3460c97c945b2301511611982550cb651129d6d3ad1055516e33383c308560ffa97cd17f2302017c8c1944b01161e5c43d87e725f20be4a27917528b309b48c15457a31251563748722a8930144a24544f8466198412a52f980be512c0458799103220e41dd945521a6506c8c592f922ea1984a2754558f1e22fca26918b0cba4e84a29c26d22e9510e270850107aa45ea97cc6692886514432c92f9230d51461dd944fa87a0fd2a26c52f0e4d512e0158033005e42548bd850107821904a24c43707cd4ede11981ad05fa4edc0475447836a440aa22c6cd230d510e1dd872925e214548c3865907e951061dd82330cc209541fa82f90a2a1ca29d4d3a907e950fe41b943104a550f628a8726a877003400e94398c9613fc1f354378a020532a1ad315106550ce28182e502a150c643d87e68dcb08cc20483b90cfe1b4c8c394310fc21fa44608819111a20ac41c83d307ea506c34c85152316182433586e50e4550c61198255283e0be48c5866b25ee4bc2a17c66b0a534bdc39645258a5214942cb542da71a224aa15c6b528531874385542780fe4cc2a12c4d50a7d508e32584ff27454ade1e092b68007016c0bb8003011950860d49102a83f0c0ca06541d8c5e45eaa0dc65d0a320fd2a0cc08d282f21ec3cb43258ce201cc200432386460da4192541580c2)) (q (ReplayFast.packedGroup 6 0x22443044873911e18222bcc8790af121c6439857890df21d42bc481390de15e2408c8770af11e6e438857886bb204c1ae477b90220d72058c79b0161002e3bd800a8ee71dcc005477d8efa002a3bfc77f001546063ab8645285545fe330806b09324f0a8bdc1e328fd45de336940a87e301941f851758b6a4f3a881c5432809434e035944e85ef0f0c17b509584724f92121c63504853e9e1e393b29d8301ac9e24ebf8ba24dd275ec3c126c9297603e9342916708e49a948a187824d8a44dc07d267922362d8931a822f079c08b46f18e8e1bc2146c23d051911761e2845c90d3089494c41f983c607e20fdc1e303f508060f18200849708e412543e387820f8a1f4c3c107d11d863a287608ebf1d143af475d8e8a1d72200c3c308010af611f82bc89bf0f1c26f421583ca0852109c1e504251d963a2876490630e3c95f43e587820f921f0c3c107c1205633891828fd308f4a3247af80fe4c7a272c3c12691095624183e482e705cc8bf825500d61ebc8ba43fd89aa14ea1f3c17b005105ce1f3817300de0f0c8c0842d0a5a0ff2192c2df06f105ce1f3817300e2434c192806922fe19d499b83e721a60c94034917f085a46020b9c4e502e51f7e2bc835d102a21da0b9d18121a645d48bb817300ce09541f3826f28850c968c083e704fa0c92294c07307ab19b499b432582e60f9c12a826f23161ccc8bb426f885a0f0c295832484ab0f9c0b9917f04de0954204918122f6508c8c487350e5e14a48bb425590d209bc0ab83d502e645fc32a83e71d823af439a8733066a46048c4888d284645ec3ef917504aa513c1e990948fbf05cc3ef918084df0f54869948322fe0f9c0b991810fd20f9c8bf883107ce434c1ea9103035609ba243c647090d20564438814911b0f9c0b9862d0c5e4624a11917a87ab0f548c0486989ca45da1ead17f07ce05cc1ea87e9881245eca1191890e6a1fa21eac3d507ce45fc3d78831a2ea09543f4c27d22ed181e40c87e884ab181c0b9865507761cd439991892316463428186e928b6461412a90d3283a1fa440c883911360fd433f85150da61ec48c342558c0e0f9c0e581730caa01bc086852f04aa1ec445f918711262232137c26f22ed1f7e399918b0ce614bca3a425584660eec3ef883104aa0fd417c8515033920ae086937d0052036c2df845b0921181e1f381730c5218bc30343d589ca0f523d8c66b0e451b9617c943c8a53512c8c544e584fa0f9a1ead18122ee05cc8bf83e707aa10248bd942328b90fce45987b087ab45dc84a817322fe19541f38ec11d7a14a486981c50dca45ec31787af22ea08cc399918b07a6095417c944c87a700f41dd87e10fd2230440c882b10720f4c1ea83f507e6139427185cd089e15e4434851e8f5f09ac1f346e587ce508c21c94848a5342548bb917f07ce14a413591748d0f50b433f452982e619541dd83e728e2507439a918b0fc21fa48c488c11032508c415889b22f618bc01e86e507aa4614270945b23190fee3bc883281ab16fc06a4089906222fc3c7808887cf3e9c0b98529080a105c208917b22fe46041e083e700ae017402d917521a619d4a0843e79f4e05cc294841722f60f048c0841122fe1014343850100a20f9c305864b23120fec29594528d0f3e9c0b98529082e45ec8c0841122fe1014343852d07825182343cfa7212a00bc75f81730a524604208917f080a434c08481a514ba1454295918b0d0e05dc3d788a10fca5034a13917494bb05cc7d38529230210448bf841722f610149a8918b275201fc8ba8a5d283d4ea60b98fa70a5210448bf8405082e45ec1e083fca6a30f04990c67127f93afe8bb8fa70a5210140b9841722f610448bf8ebf23014c0e43f885b918e216a75fc3c102e61cd43999189231650ec295867108012236369867e8f2f4b8c1d545298a524602375c07d264104563758597022a137a282c07f264113de28284f68d0f0c0ca23452982e63e9c34385150a5214ac8c5852d21a61ccc8bb826922ea507c18187df0fca22fc450878f0f5e508400146879f4e4ea4343805d288d1a6611982a104a51a1e343944921a64ea47d381731d7e1a648c5872f231a4624a0781c7021a140c172855b02a2053c35e85f100924c0a34cc6870a525124869807d27523e9c189944528811a1e294944921a601f49d481c71f4e05cc3c887990f2e518c460881910f645d4446882b11361f9c119865704aa0be49a8819d212a0044017946b23160f0c0b987190e5e46348c4868722f61084a1c468782e60ee431783d30c1219fc22f86870d3246143229408a8d701f49a8909502e619c48c19345084246248bd862d09ce519e1dc83d4a8933e9ca249421288151260b9879710f61f9ca319175283e5124a06546384d24ea69d49176a8af08cc12a53a9a75214a2a0ec2330cae51e29d4c1730e66462c33894568a533e9c8bf805f283a05cc32a83bb0a5214541fa8831117e1e3ca31883710f61f9c9d4852f2882462c397918904d245d4119825505f2519c1a353a9a1a63e9c8bf85290a2a50849d454658d2251b29d4c1730caa0eec7d3805f2751518e0d081cd28dd4e861c983788a5345fca0e946321a6071c294918b1f4e017c0b986550cf21cbc8c4826922ea4e8445f878f2882440c0d7909505ca0434281855d26ae1112a31c529231645fca0e8fa700be) (ReplayFast.packedGroup 6 0xcc90a80312326193c42b92550dae00bc85c802b0ca64d24946862d098a19fc24d889920e6505c05980790002459c9a781a923c9215e20f9442898b1e8c93e802b085a3fe401891930066485401790b926924a34316883524724a2432986d70cfe225c42b84c508be1394210926aa693193c175824a906b4a243d1927d0ca610b47fc83eb00be51ac9e193ab106a00ac0188033005e215c8c992152172516c32792550dae1a1c26293490c5a117c224928d0a060fa2a35c4a1092e41cc07c9254a8cb069404654638a023af2a2dc42d1ff200c40199193242a193ca21843124d51a1e32986d7092e1a1aa22c6410866510a9b0c05126c1510e0268254a87b519c9c885a309a65076239884710dd479608690f68fc70b44a2d47a3a51210b47fc9443287a4114016827f04da47948d0865b288a1014a0e9073015a0a8412987e30fce1e8ca0b80ef010e12840d6923921ee518603e933ea83b10142168ff928c248e403c918b084e145492a8415242a49ac47592f7283a42e2a30c42d1ff2103ca275445a51209b48d0842d1ff250f48229443288a4954a2ed4332635515631d9390884f199c21354338cb600b4a195445a51209b48d0865b04ee464c2168ff9287a4114016945528724c7ca22545b8c720912a2ac405085a3fe4a1e9045005a510c944808b0f224c549a8945524294d4631d9350a8ab108c91c94538cb24c7aa27c0fd24a94c7e016931ea8970acc1905449905e1e640455447805a021aa22d23920e6199c17b5443885a3fe402e826d23411f663ec812aa87b040ca1e54418cb6094aa1ed289085a3fe492a827704fe09b48c991e5234200c432d943d080a10542079215247249ac026864111d6520497b90b909c243dc0d98109059e29c409587ab0fc950f6944826d234210b47fc8277232600c4a1c80f720e550e632d805d28670a8404593b504a54e8e32c931f892e4eaa213c42705ed4c6e07e9072a60b196402f802d092e02249e1479d8352459a067c7730f3a033a343c68727854ad69c893050cfd2a0e01e82cf048929c603382fd28ad288642e8870905715ec29f47d582fe045a3c0c5850bf110fe4178781048910b6a1e926b105603ec83987d5087210b421e843f242a48e492a927d22fe20cc98a92ef01fe41123eac7d504fa47923eac7d52172459c07f904503da20ac0d88275014a464c51082cf03f20e44538482ba87249ac140827d24fa4794209943324291f5607d9073008649ac0e587d524720f0c039842d020a03fc140826b04fa09d492a904524fa46848f2919300c618c401b8a83082648549b08501251a4e8c1f182d10c2620ac12292b521ed2a0e3ea923900e649ac216827d23ca09ac8d0828124fa459c082925501f641cc98d9289263e14b487b81ab15051f56a1e866101f641cc0829255093203fc8228065050209f413a927d23ca464c2068631006e1f52a1fd347065e0912a1ec26b234150e60829254885f01cc2174a8382ae09ac13e80a50152468419191e505fa2a0aa0ed05921ed4ad695a941c8fb31eac3ec5433a8461cd4946543182720e44a16c5bf07654e162028421084a485492a86d72679202e32b8252892b202c184448f891e15fc24a53498caa10349e18835271a215c449938489fb4d2497744f589fa13d20b8c109034e05c2a15c3790d2202d21aec7f106b950862f0879b10fd506e0869356a8230acc176485590aa4f0aa07c50707d102d605a828ca81313842ad538388ce4e0aa02c7b925354ff61b181fe86170c2c0ce53f380ce50729f8c5b109154bbe01c92eea7cb1ba43d853d182ca0fd29e2c50129014e16262867f08be4e129d9c047275319041f253858c520f929bfc3a504254dee15a81169937330c0b78c9aa6eb1994a2a53738b1a12329b4c5b1091a4d962c385f8a67708542c2933a87f70fec9e153638baa08529b0c507256d4cee109821506d20dac2c3811726754d4e22d80bea6a311a49c85349a60a4cf29a1c65527854cf6317867ea63f19b4200531b8dae0a8465a44c790aa131a980d43121a54bbe2349382a5cb191c1f252d186be0c7a967c0d100514b1697a9386a57f175495752998b6a0e440ff51cd8b6a07ea54ac7ab001528f654a8a3d043a289a8c6c6750801462e3338400a313038c3bc4115a5b604528c3c67327a1461611293f0a3071cfc9b448d183c64b12463c73f25dd230632c943e917f1a349c248bb871a4b4212ac3c104a922c60e6943291570eeca0d489d80d6521a448c72f2399223e1189360910f06d49f948858e7e4dca43dc74526fd21e6258937a83e307740f8420983be0822106c1df04191d5639f8754848b08c412241f383ba07ca0fac1dd03e907be0ee81ee90ef0cac972420f83be083a105c1df0415095e119825684a308cc12843f587760fd2129c23304a521d639f92ce904f1cfc98047518e7e1d423a9c73f0ea51f3641387cc8f83209c3e04811910e2042430c8871109214644388609093221c4284819910e21223dac8870f691dfe40c877e8f4b20643d2479990321e623bec87b0ef920de43d88368d1722ac34540b1915602c2423c8ab108d20fe455883e907b22ec41e4805917620123cdc8c70f351dee463877a9087231c421481391a2204a404c8d11011215e45888568fa322c43e8479f91821e7a3b9c8bf0ee51a2e44e868a8c13))) (q (q (ReplayFast.packedGroup 6 0x1fac14a54ed854e1f2e3e587fca78b16bc9e254eb88e615bc2ee54e9823207e2a73c64d0c921d92a72c11909d9538e1438298a9c31aa42d48754a9bf0e5498b54dd8b522212a6dc39503f91fbe37f837f299e20741d6835306a20a6416c88050fdd533e3f68803299d53661d6835105b1535e08c84eaa9ab113c23954d3814a0d140ec54d18ba617f2a67c29906b20b62a66c5030ab9532e42e84eca8db233ca3654c980fa075aa63c4cd0b6217e2a62c2b305e1530e2c38490a9831af48e954bf891a52f632394809023204446654bb901252e638e8876a96f4b843a854b5903a0eb2a59c78b10c552c61128daca95f0aaca56c701101952ae1d694a9a5921d4a9a4d34908dd525e227846e901b0e24a4b43098742173c0b7871d041e0c2440687c6a94f192c1f254a5a5c25212a51c4b30bcd528626c8116a93f1f04431549d843a2cf2a4dc825117952662e880eb041d525e16c880511921d42a4ac13905e1524e26a853ca923174c2a585faa91f113c254548da6ca1242a45c14105e133ee37c86fb19f55226466948790c21772a42c5a5104d520e2ea92baa8ff4fb414a547d8ce2502aa3cc12103e151d630a8684a8e34a94413546f8b4a1be43a8546d8df220c2a35c147076551763548b6ea8b72174274544f87da48f2a21c2ab101d4f162e993c4a8670e142d180cb27b304a40fa53c98aa216bc2fd53c58a8617ea3ffc7ff10a54f0642387bca7430cec68e53858ce20ffa9a4c819119943ae835914f040a43aa98fc45d0b2d4c6e465884708e54ac6286850900a24b92946c5030d794a265c380cb15b9435635490469f5716d40ff4f8580fa4ce27c0d0d51f0a01ac0348f809f0b43547d580671f09435602d805d00be435293ed3af000113e62be84f90229495603a92b0a473198412951e58e221c2c15993a0857b043c15e51a180ea4f240cf480b8c6200c43c8878f268e1b3c447824510160e14143865700ba202ca2b82ab073e464e3bd87f9054d462603c83d487a70be41e99456a2cf1874388429f8c6200c432b80590f221e3c9a386cf111e0914405945705560e1414e829f21ef203c3f58298a0e712649d541718f1e51ec3678791046629c417e81090c0a09448c48170a08b193c8f246ed8dda0af27fccaaf09622b0a44dc04d07c5215e21093c48f47193c02983e88f3b195420880310c62225a27dc033011910b6366842c898b18743068710885b48e48d0842d113641ca216c7a324fa4a2427d8857232618c4329842d0cfe1b5ca27442d8f3a43dc27d84c5208a4a243d1927d0ca610b47fc8899282e49ac8398075269210b47fc84c5208a13ec8b35239885a3fe4944805d09f61314822943320e61e8c93e8857232618c47a1944e91371e8c93e8857232618c43ce90f709f613148229289085a3fe402c926b1e861e3c92a938d07e2226c91c526b805a485602c808a90af215c13191a090af4a243d1927d10ae1b5c92a84fb098a41142168ff900ba517242bd26b10ae505c44c84fb098a411494487a324fa194c2168ff9267a19fc98d92150c5218b492a8053251a4c7c27f9239270a520242bc79d21ee13ec262904525121e8c93e8653085a3fe442b80572693017402f91a12472226c92a86d709fa485493593318a5a10848c6489b8cea226c935485789f610b47fc84c5208a20d6016808a8f3b13ec2168ff9098a4114016805b0f3a215c8c9842d1ff2016c27d84c5208a4a243d1927d0ca61e44a0b9315113220d492a931f1e864bbc91c86290c5a4854946805324d64e1427f9480906b20d4935531b89f64a243d1927d0ca619fc99e86290c5a4854946843109fe47960299480906b1e3c9c686cf085a3fe402d84fb098a411494480fd20e60fc4a199239234220d4212933090af10b47fc805b09f6131482292890f4649f43188f4324aa215c91c91e50f1e4e341f8931aa3cb13ec2168ff9098a411402d802d0f3b1e740465167805a42e644c941701153d0e01686530dae225e9ec808a90af49ac212842d1ff2016c27d84c5208a00b4045878f0d9e20d427d84c5208a4a242168ff9266e19d407e91a1286641ca27dc7a324fa215c87b8897232618c427d4897885a3fe442b90f700b6131482284050f4649f420c9255082248e49358417242a00b47a18f410c9e1394029847708fe52043ec85012172069404393390f1e1b3c41a48578f4649f42168ff908324954208923914ba49aa27dc4c5208a10b47fc802d00b613ec3ce808689f710b47fc87a324fa105c90a926b082248e420c9255080a1314822802d1e863d043c8878f268e1b3c122883510ae13ec3ec8477266e182c30a93c089f711fc27d83e11d7a192c85c82d5251920d63d1927d251201fc03c883490af10b47fc87a324fa104491c8405267120d68d0889720e51f6629385230b2d13163d1927d085a3fe426284050832104420b9255247249ac90a804d0906215c27283e30c52182c325919309c2140444d928d006242e487b82d5034a0424375c7d9048913163d1927d22ce464c31892890ca61bac2629417113219fc36b810324a91bae41a9239085a3fe402d805d21ee4684935852d0dd51316262842d01163fe28b3c4c5085a3fe407b907300b2022c07b9073085a3fe402c87a324fa4a243c786cf04c6468444bc2a11015131694487a324fa20d491c842d1ff2) (ReplayFast.packedGroup 6 0x1c403f807b1c9638a47858e73093209941338ee51e6206b432a93cc936f14644e9490f82d638fc0f4804b03c612b42c1859503ce08ce9a7848b01bd05ae1198e4b136e05acaa38ed082d7243c0b5849b84ee3cc20b5c49b1c5200b402e808b0f1e4e34367879126964c54126890f0466392c25685950b06030424881e706ca07a40f286790cae4bbca2b8efb269e13943d1807900ea138478584491ce6548c1fa953709fe154c0b7816502d6397479e876514821bec095490f893638a401682331c1e076c761890f1e6210643188d971da201747a1880b0115365e11995471c9525261368ed0921f3b0c4878efb129226de24d87a18f4238a24a4c1e52a3e10dc793490f893638a4016841526a220bc13687991da20174045449b846603ec725404583ce07a40224233846638a4487849b09323cec785866d00e602a499b490f846638a425685950b060304248890f00e63c2c4a48efb00e63c2c0f280971d4a2bac9d9840d1e6125262348407012e365a487c2331c5212b42ca8583018212440f381e303d2243c77d8469136e554a487c1e32a72243c4db80cb1291554e4dc8b3f00523a9402181ed1cb91e862078419082a3c2c79887a91df5094620784191e163cc497b8f268467020c07080c1095a041a0b3c2330f421b3c129825101da18140b38772aaa315542a5940aa8e751cc99b554faa9e2f0c10d8a8eaa9f089c10e8a38aa9b003407a554b843e2f02aa4c62b0cfd551e0f481e500ee03d2aa2c5ad071e1d4aaa1d2a3075d550620c86311e8554fe3f88820a86f079c0f19436a8a7103ca2955239da239cc7858ee51e3a198420793b68dcb1b3c9c690d30dca0fd254aca95025510d63238047086a548aa8dd51b1d0d54f630f861109961adaa9dc68d279554e60f381e90782011c0144e3d91ea245410d892e808b08e402280289c73079c0f48e39269e38f2a9bc1e703c6013c17181cd029554be218952e9c7b00b40198e3caa6b312c574821f16f54ca699486b4a8eb18f4a3a86b69c7300c40168e3898af013c62b55338f22021aa96c6472a5954c621884812a5f13fc1f0479d80be1e72a96c481011d54ae02f83f4aa530f041e18446aa4f191ca91431186221c92044c0891155549632384312a4712041f2547383ce07a4a39527da4fa090aa90c1e52a3f2bac75243d5884a0f52a8ec05b034a021aa8dce8f08123a82a8cd4170001545e2fa84d0aa2b198c9fd5449a8924e42a89c5cb244154461ce83ae90f716e41c9887aaa1f032c0f940bb8b7602ec059859706ce07faa86c5a128f1542e983804918a506560c781950051315e1758c56aa130f041e2848a9b331674a6a46a78e0a1c1c313469f8d4e1a7c6cc5507874a175c0cb8216a9f7171c6c454df8c2e182c38854cf8896110c3339324a9830e940c18212a963175c0c28214a93b175c0c28216a6370e940c98212a5d31f0c2f252d38c964d84a40929d81ba0802910c20d05371f0c2f0429785360d2c14b50f58a8e31726d7c5cb179d369e8ff8fd9081648826d1c22511bd2bae5ea8d5f04422bac54e48118e7e20426ccd29d0cfd3576347845c9a670e543b04cff8b524c6ca704aeb97aa2baca588d5e99fb1704a6f4c538b82314a3f7c3390fdd33ee1bf94e299471db49474c578c9a092a618c5c118612cee09d917a964f0e44a7d48858b3a52244424aeb97aa52746af8bd5167a16d4651950518b2077c67e8c5f1a0236a41bf85cf15d60e546298c5703fa04646ce8da50b461bfc26984ed10b2218c3c582d906b6204c2278d9e95d731646808aeb19fa36cc37d8b3b164e04eca604b3b97aa31646d98c5f06fe33f41ce855119f62cea67ecc5925d1328e6cf84ad17aa0e7462c84cd18be34046d88d9d06fe0ce435283ad089e4b2c40e8db310860e5498381fd018236942d18472902320443a94c5d8276142a62dc18903ad2c9e57580a503b12bae5ea8aeb164e31662da92c6986304e46294aeb97aa2bac62c8c3118be36743528db098b3357c10e8c57967a315606d9306986330c46af4c53872a0eca618c21d0b6634041be839d06522cf462f8395260e07f41d983ad0182369408c881d0dfe533a59dcc5f17aa0e741d68d01103a4a94a3785b50df653846d08ca31b312bae1a18bd515d62cec62d93f7073a16d41948c5727d212b42668db318b230c460f8c5318aa0aac37d86a10b52113c9c4880d1196046442381fb018211ca62cccfb0276040c0fd4c57a7ee16d419485510a9607340e386bd03f6036c35c8c5719fe31746998da71b36368c0b786a521e9315e1ce8cfb1862307c62b8c5918a61bfc0b786a121e933ee35183ad103a4a9467d874e98b72f545758b3b27ee0e7462d8cfd1b5e540c6cc84cd01b64fa40e691cc994704ec620c0db03f52cee6208ced1a420aac1d08d5b1aba1a8c39f838d03be1bec9c488c3101e0a1c6514b0b8ed217ea575cd5f043a0e749fb8aeb16722c2c9698b3aaa0b174c2a585f8aa071aa49654b27964e527610e8d5e964f52745934da38df61bfc6d1480190122002a80c5d30bf553fe2cf8826a9fb0a1c35280cb053143be14380eb054d41c6877820520e1532ea6588c8a9f704e40fc54f981d61ffe15387ff0951459e32291670d6d53de2d48752a9eb0a1c87b54f38d4a3672a78c8b910610c260758308a9d30304a7454ef901e)) (q (ReplayFast.packedGroup 6 0x38e64128e38a6431634245530b8d4253da982c47325c320643f9417187220eca033c06702e113e62c684f88fa310343e852d38cae552205dc1e301754b2e2cd84ec8d0f103434344fd882613f206ac00f01a939ce3258e728fd718e43f5426580be099287ac4d521e936662588d98a4eb08a4a86526b805e547291cc39129291d0e1c394788d17103c982430b806e4d42089c113061507863a1868a8163078405851d387163c2a4a4c38f1291463601f9454a1ef01ac91c5095871a53827a1c5bb28d5215e02888569e8301f499848ab87864c82034c06911553cf61c192ca9e774b849c446eda4ea1cbc39991d285bf0b7c376492f8c9624ba699c5c11a653cc603f918c9e4f014c84a4f1d8b3a12fc2f14f0b8b56543a77dc5d50aa217ea772c5ab075e4b8ca874ed18b420e1c11485e1109e5432761c3b303fe02cc0a24ea58b4a048c1c781f08d3f1a9434f4e7387c216fc9694e5d81b62cea725c5c71c7f16842f04c9b8972326a71cc33d069138a69b3820a9c1f0e440fe4a95815a00d454a4d978b9e05841054c9b845a17922bcc44f0b4615e2541c183074a0c724cdc38328dd25262d681f289ef014427b94bc890b16fc0ff447988f212142cb46ed821e1bb2497c051281d243e01f863b28cd06f6037810d037a0672460c645285120e62fa87668fd70b5412247dd8c8e54c23e8c06b0d0d1e8613982f08f3f01d407a4793843a359a2cac63b007e1652375c06b118119be01f863b2715176e00e93c68b2b4e44985938a8937126c0d994190fb5127e11582251431127610f8a1e893718ec54144658fa651ec0bb44618c5e4e421b2c41f2a4d0a7e991875284f703d4083425180a250da119c049020d081e33793e283b7076c10e82251229076e484821f133505ae4908901045624ba057c2a10942326c5c840718c7a1ada022c071008a3c7412880af1df605ac761863b007e08c41dc8071080a011478e8e0f03b6081c785805f04f61e443c79315268e4e34a3393910b463c9c21d8f310caa4eac1fa8233048a173422784d30dfe204ca1e8859018e13b408f877884f7081c785805f015e3bec0b58ec3007e0954038420780e201141038f1c84ab1014045416b893601c40228f1d02d60946714843d1e4d05ae03880451e3a05ac7858207884a3c9a0b5c655015e3bec019862f00e2101470781db02d6081c93593ab0f221e3ca0b849f093a128498a938d1132519c9c8952b0cfe168c26988131146011436f4207808a3c7407e8e4a82d7011478e8e3f02d603e4725416b815e3bec0388405008a383c0ed805f0066022c9d587910f1e127c24e9315271a50f4a9540af808a3c7403884311e4d01c60228f1d015e00341038efb2a4201c4725807900da01d47858e291ce610447988f27288a1904475943b1c7e520472e8f3d04ee00b42708109034a3b0c0b3c63905aa1baa038c0711da254841038efb015e015c0228f1d02ce39cc037807d1c523c2c2088f311e4e511432088eb1c7e00b413b827f02d5059e1038efb015e00340228f1d02ce09447148031005a3b0c71f864f04a9059e0228f1d020602bc02b80951c523a940d480870f1e51ec038815701c2020476882071df6003471f80ad02ce0a8479d866d28161b2c28a860d282a042472e88571e4d01c6a9080af00fe01c47858e29082209b4798420783ca547c057800d003a0db41b982511c52105c2058f311e163c9c333820700fa09fc95c8ee5063a3cf439886851e82183c3ee4251808a041478e40cda75e4e02057c2511c7e02bc79880451e3a079c0f481e5020a03f47148ea51c9638e457580ad00b2104420b8f0b1df63c9c9a78ec30c6251cc0288e5d035e07b404387910f3e4d1c066824508be0b5479e82798c9654ba128c04502063c72057c0451e3a07949a081051e1638a4057826d1da2011478e93411e160794752825115d5099620593c284a309441408e2884a301ac0f381e91c72102c7938efb11d609fc9a7864102d73b0c72e836506e63b9417681b3010e1e443c793470d9e1f8c0488f3d1e821ba427f8710815f511477d840b2a3d01160b58e3f01fe05ac71f80af009a0f041328e4b008a3b0c70781db1c5200c402c8251040e3b443d0808b053e1ea479842519c523c2c20782651c9612640228ec300624eac32a866112923cc2103c1e703d208ec03f8028815f01147618efb0c7600fc1dc84ad0b06165424582651c9608c40b58e3f1c1e076c0f181e901fe38a420a8059011608cc3c88793262a4d1c3e880df28aa519c122804908ca11841c28e5d09c60b1c0938129023e1de40578ea521ee0a6410387eb045e176c40942338c7600fc03bd3b1271501160b58e3f095a16540f381e30b0607a4025823300ee011476882511e1609e4739807500de392c714917f10721e641398ea5000206d4772427984a201140b58e3f02ae099407f808084cb05ac07b8e3e84a301f40398e2900ae39cc03b80451da209dc7988657276e09cc7724077808a3b4403b805704ca38a42078419082a09447858f311df63c9c739807911d6392c72e802f04f254740b88ee484cb01dc0398f0b081a09ec798407782d638fc025823903ce07a49a7890f005101160f381e900ee09947148071008a4d3c487c3c31df6101c785426580ee079c0f4840f082a3c2c77d807f269d01de487805700ee) (q (ReplayFast.packedGroup 6 0x594e3dc91d2aca3487c92184111fad552eb28954b16515946112822b15a9593e49782ee893f44041489118893b127c24e849f146a08a4569449f845a127a24ec2230939593632383e0a79b191c9e6564b87020dfc1c18af88537172c14d820aaa1f0e74a875579a54255e2a78c6f929e1592625d8884ac8f167c2ce8d6aac8b4b241a456438c2e182c38555b1870656c4abd448581b61212b20c5cb073a1f0e2f187c3041958feaa1820cac7b0e6c9aa95c5171156f62cf859d0b3636faa98c57d022d48862e5839d24411ba617886e92b7a54c2b1dc5c70a3558e6608838d19614f1e00b93c699ff1aa41c68cfe84130e8c0ef8208ac6f12f4ab15635a3a64b8cae255d98c4618443884f0b81961a94785480190020b6284fc3a31b2d0c1681481ed213d0a76aec882684134a84404880f04120a74182563383fa1c42b18c5530d7958a633e8aeaac0b193438653458dd21c3430593449a2f58a4b028d16ac531becb1450f58b7643d224dc033093558be324824aac5b1ae492b448b9e4e092c324848aa7b30e1c2d393d8ac5707740ef8ada81bb16fc09b80dc8f7b4b249ce42c383ba1ef416181f4ac070484b0156298df2343a994c385051e0b441609328ac4f030498356198d465862b12c37d05b1588e3518f3cac43195c32d86da81bb03740fd4c95992a0cac64f561f86fa0ec2b0ec3830ea51bbe33886eeac370a1c1c2877aac331bec3a7561798a6542c0a842c98fda1dec1648294ac2b1a8c1c692a52c2615ac3a95613850e0e3439f87ed0ef60b04aac55db84da0c8aa3cd4791b96321c3528e06a8f3576c3509478abb7576c6425611866e50643a1560f8aa602aab06c3390691582e2b181f0ac1319ec37056078e3a1cdab02c6ff1be5510e1cf944282f3186c31086c682eb1c042d28127101900160bc800502e9580e0938b5aac0357d49799484abff0cdc3cb8742aaff0b4cabf435d86ba337a37ec14f0246421237bc6f70dfa1822afec1290dfe0b62afdc6670c4d0d76ac28e0885870b3c161835d05251ef61c287bc9e17538ca9b8f0a858f0b1c14955f99d7e31b2ae0d5c10f7557de19c83ae85a70e3c16947bd8f6e1ef440787f106b20b041495329902e233c3a752cd8c8a4ca2169c7b9254a4b341698830abeb0e1c2d3812903e152b62d6812929594cc61d09330abe7182c38655f18c7e1c32af7c04b00920bb2af6cd510e3a37faaf5c37f05291e863d082f4abd318c412255e786fe0a62af2c00d0299578e02882ecabc31c9c8f75565848e5592aefc3930e1216e43b255dd8b6e124c2c685109a531f044364a89abba2a2469455dd9b1e0cc456255db8d523722aecc5650a3d575e1cc83aa8e53187430a8728abab151426a932787ae4c9aae9c6450d6957469f6874eab9f192435a55cd89aa15142db83d70a11572e30a86b48327064c0c68028a69b16dc9a6556daada571294ec5bf07224a72ae4c6e925f61c2aae3c4dd0b2d57161bf83b0a7a71c249e955c38f8e57063d981b6938327044e28028ab7f230ca3755bd85da193417855bb80fa06723aac38d05324fb43aa534f85664d3aad3c2872b4d56e60db811918a556de021814cab6b54dc14c556b827a55aaab0c1192ac156ce1d892e32b2956c696483b0ab5f119c8c655ad824651b2ad5c6e90a721ec2ad4c6710e49569e361946aab4b19cc39255a38b1e160428555a18ede21eaacfc4730ae613b2714c5cf1c5156763b79316ab2b169caca559b8b82314c1728764ab330174a2b55978b4e0e04acac12303e1564e09192d8ab23186430f86c6ab1f0e3c9664fcb88123f2aac6c2b3063955761c785ad2ab9562e10b8075255d56263328724a8db0e3c96687c128d9561e26f8596ab0b1b0c6f142dd85ba0de2ac1c06f03390aa615482f4a76f16ec9db55818b5211ac3a95573823255caabfc81d26a955f615a810d05d955ee1c18750aaf3206c1a4557787020dfc57a55758d9a45b2ab9c0c103dd55c63529144aadf1a5414c556daa7e33ea0aad2db02a955ae12382f2aad31a543ab829504820bbaab3c3331aa10a8e07082a2aacb04f417655638cfa1b8aab0c24105e5557e23691a8aabb1d4c9798948a98715eca61555b8b324b1a1f3c18107cd50a61c194290761556635182870529555ea9192ccaaab173ca8e555382f65282aa4d2a30415551e2a384d527fd4d6e060935aaa7316b41c7953903e14a760a1929caa734bcc41855378fe21ef2a98c70b05e154be09981430051549e951820895130cf41998a88aa474b8c1d853c38b6e4f0aa90d2a30761547e1ce833d2a86365aa8ed50f07614f4e1c893d2aa1f4a8c106550d87360e745cb54f7818233eaa76c12f0051538610b92df0339525637c91708de30adc378547b915220824ffc1b70f6b1ed441149fd93fa27fc31354798d46319aa39c5a90b5a2d12990c5b707ae4c84284546b9d7e0e8ca76545588b2116c146543d809a112aa1bc39d07322edaa0ac39b282950a640e92a5133550669718348a82b0e6464f540f8c1e182c39453cd809a0fa29e3c01f03394f0e1eb848a817302e414653b7828e0802761c5bb1d854ece26b8508a76320941d753af90620464379850e98bb154c62e53898b9e08329b3c39d04194d4641283b0a69f0e941bc534b8fe233ea9a0c7cd0af13d0e1c88f42a66305bc991c5cf0415) (ReplayFast.packedGroup 6 0x102c330803300ba225c77087450fca3b9c36c8eef10723b7a321c7490e8e08e41e18e271dc6190cafd4e279d8e000c13a8e1d1c4e3bb432f83c3082e38ac3368ee91caa4cf43698e578fca3b9a72ac4170066017485c4e2b8e921d1c11c8627049238aa713c7470a721ba63388722800709d43a3836f06ea0c7413b80031c3a3b1c7718e6b0cae39547768e570dd23b6c7138e5b1dba19c4396852b1dc1389e3a3933d0fca4bc47138ee69cb7195c02e889311321b3c9c6941721a60fd40b284fa8dd309d470e82771dc6395c32b805d0e92164c1bb85890b0208e41e0864f0dde3b74374889311321b3c9c6941721a60fd40b280008dd35b5c3358ee90b1208e41e085810e92164c1bb864f0dde3b7402982751c3a09dc7718e571cb61ba47754e5b8cae18b43e8867f1dc23b7c36995251dcd1ba679383670e8a0dd462b8ee109fe1ba272bc41708223b6c76e86712dad395613a80031c3a3b1c02e8e6b04ee3b8c1b38375283e1f9ca0b8e55080a105c2088ee11db63b74b738f272d22411272ac72f1dd6315c72a802f28c938ae3a387450e5e58147754e278da63ba270bc46d2721000e13b80031c2b1d143b48f36913b13fc38540038e66000a3f2c7490e8a573a33bc749277d0bf63a487450da6573c715400384ee0dd41b7831d04ea1d1c00182fd2b5238c217ec74705fa3b5c338872d0a563b3217ec05d05fa19c47998e7927e606b43f3941709f63c040008405208a3cac27f96e889f7105c27d42fd87861d243a382390c4e193417e96e90e5a14ac3a385890b1e1c9429f42fd8e8e3ccc396852b1e49000e13b837506de0c7413a87470cee5b5c00196ef2dda3be477b872d2da6145417e8411082e3bca17ec2751c2a3882001cf810e8e000c3928e3080070bf40018e1685fb1d1c3928e7880070bf40d68003113a4fcc78440038e8e1f943f39407282e000c046851500661cb47804e178e8e5b8233bc2751f0209dc1ba836f063a194433b8ecf1c3639a47658ed70822385c3c7938d28a1385e0d68411000119de13a82770cee19ac7998e311cf23c5420893f3035a54643f3467784ea3e0413b837506de0c7433b8e2705fa385c73887271cde104430586510e8e16243a2858f0a2a14f41fa8833262a1cd473b870b09fe1384736862f28bd389e328827704ea16242c794570fca1f9ca039417106e1c9c28a853d1c4e3c247378e2120b206b472b8003080a105cb798ef29c4f09d41fa84051c2a10447388ef920b241142808e5a9c2b101413a8e271c2e102482c8e1f1c2a5bce2809044ade33c142058e34addf38c478a840b1e015bb670d8ecb08163b2277bce251e0e102c77b55898e8e5622b75c5030e155ba639a8f56adcf193c42b4a3d893a28f4b73822104362cc2b73cbc9044e2b6ab72ceef0e663d7ab71c52d1f095b863928ed6adbf1ccc78a56dd8e663b82b6dc60b0e455b6633586d0adaf1d243a382390782193c31356d58e6a3b52b69c6550cae3b2a77ccf091df2102c7134eff8c5e18b477f56d1897e1a8414f5373a6e61442ae0c1232b825652b67c39d0b964dc2ad3c0eb2b4d5b361c686a3053d5b2e10b8aeaabaf0cccaeb50b1806618cca334fe99fd206cc85856c981b6123a077c0ad054203bab63c03101154ef633093bcad8b19643ba5523a53608aca9156c39e620c72b60c5af0a111ab634486acad7f16342bf85089b7b31e43548dbcad7b2a9452980cb14515aee2db8508abcb0064af24f3b86fa1a8c79d52ad8b5e150c956548b85660d04a45474d917255ea231c6f90b521cfc26985c726d621f443f885b254a13a43a8874d069a118c40956b987061a8ca5495c4ad6f0ebc9b685e4ad6b0cac1d656b38bb21dbab58d143226a5abe333940aad5b171c2f054cba90a1c04a6556ab870e07c2b54c825069131762dd8c5c81ab078c06a5677870259dab47c2212d1d55ae1a2956aaaa704c4aa954738b3e51ca77dc5af1df51fae01d87eaa4eb0e1c93a5503871a540a408c38310210a7e2cf829ead4f5a9c480822911bd5a9e10f822311b110062968400ad4b0e6c1cc8ca0ad47088c49056a19f86104c7f1569f85de4d84176569d871a1d42b4dc38b03e559de1c59676ad33005c00680dead2f1c8c19147d5825e1f52b4ac9130df2245ab49c5cb0b8e2ffab48c4ff05e14bce97994dcad1f0e746cb5399873a4e62b46c4210abd5a2e43f85e2880301f420053cd89124f32b36d66b1f8659b47f1565d8b1a15fcb2e8510ad130e2c0f8568787261d92b42c369255d5a0e1b4835f05dd5a062f2967fa6da0d22b3ec46d203159ee2e08764acf3154c2245677871e313a9dbc391276d59d620b91fca69f07949a7552faa5e0ecab39c3c70c4618643928540ace30e040f9566bacd64824205922aacdf59ac7e1966d88123f32b35c411082e47cab34c59d0b36358a3eac4dd0fa90bce27283e11d7a192c17956678c7e190c17742b7856e0f8aacdc3932b3559962cf859b1b01598e95195c490a3214441156618b4216742cd8b40ab0f16742cd89bc9dcb0e2c77242b78722050c02681f8856b0ad41ba82b72b0d597e11c823b0509583e0a0960eacbb13941794055848e0152b2dd5ef01bd036606c80288fab0ad43ea5659873a0ec2b2bc59f0b4216745a4565590b613a25afc59f0b42166c5af555faabe470aa76c04929d9))))) (q (q (q (ReplayFast.packedGroup 6 0x105c7e54521a5e6474a271c235046e1dea1f7c5ad2692551201ec3ef007a1b044f387670a421d2c271946d13ce184431184e70e164522271c03d0d820fbc4f38767136a0e3c2d681eb03ba1d2c39f861f0c321844013801d002a188c01184cb1382170c4eb89fd0d66113c98586a1118623340228ea90f124b6cac785c509c6204a360c5210d821bd67128e951d3239348a646c1936a0f0c1e08697899e394a1f7c9b507de153c71343ef941600f629085e507de00f43b38521078221fc44187b9254a38b4454958f129220c4aa28119018200e437986370d2a20a4aee89e90d2e27a44e888d7076e1bd43ba86c12c110fbe3b383ef10fe1ee4952894908da55121f7c5210bc900f629085e511aa1d9c4da83b7078221f443f88650f724a94716958f129220c4aa289bd007a00e431b8e311052154c2a286f511de26fc08d85c713720fbc4a347678a4238bc3a587671c4138be7178e21078217b42f98e8b1d0e4b6a717c3c12249388e90185f5243914864da85211c4639541e08e2f1c86279c74591331d0e39362f885eb25b5390e72a8e230a9e282a717c74b0c22188c270870b1c5d38ee3dd885d09d538be1e086f9225d388e72a85ad1c4612c471d887f1c8615342a289d12b5a23c2711ce550b5a388c43f8e571cb5388e25683c10f72252406092a52a8a1a5424789ce8a4326d472a84ad0b5a0f047178e591c9a388c72d887f0f724a944a4954501821a5424789d887df030c34e87730eea058c1f7871b0a41396e2f08e430b9215144e84e4d9caa12b42a78e4d1379388e4f389c50b6e388a72cce2f136a38b443f8e579cae39542d695ad1cb2153447a85e10b9223c272cc5ad1416390e72185e09caf395425685551c9a56b44774e55895a0f041e18e538152110a726c5b11c45391e235912a9c8717242e389d29c770e3c3dc92a52b0225224ecce3b137212fc4ec4e3b896212e44e34e318f724a949d7958e9c5f11a4233955c9c5b1ee4952958f09ce20c2713c3c1078e16bc713850b1c571bcc08c95389c4f0f041e396c09c4b17d475b8e24935317244d44e258bea17a42f78ebb25b5388e1e283c12a12123434a80c12ab938861e0913280830104a1e4e1f8c16185435b4e1d80b210640454e1580b6385270dc6cf271a4f44a2b407780be00c403b4e178c6219fa70ac031035a0232044c05b0111384e384948a8c670e34351859f0ea500e631980389c23453c8a0840d226d076e2d785f882d7076c0b5489d90c2178241cc03f28cd01960328499268500e601c8e168fcb04040ff47b180be00bc0d9808c8ce75b2c75d43118e8e19cc18847a18a2a502239ecf370ddf1cbc7ad46e99b3e1b0c6d846ab8d121b4c355464d80664e0a321c5012d21000e131827300050f4e3a383d28a0f1d1cad443d38ce214ac39142fd8c5e105ca2f42eb8e8e1c8c392851505f2014a077c05d094203ba001c00304ee3852029d3012779000e321800304ea014c1758e1b1c3e09d417e8e211c4a14b471387470dd10bf632b827508121ccc71883d3267a1cd471282fd1c5e14bc9f28e2c87a7102403587331c62195c44986cf271a515c1fa934305f21454a178e2d0dd6125c70980fd1c450dde08681c103390bae029864300061d1c3a282390e661cd4283864d0e16581427082eb2b461cf41e98377082e517c414882f0d9e1e64377852f0e4e1c8c17c86510ce2566476546ef9dae398402e81b309f50dde3a4859306ee16242c08f011de60f0c377473d8c5e18ac3f28efc87a7104402f800300a6190c39987350a0e1d1c3a2960505d6193438584e107a6394c764802f03664ee4a2f43d38822017cad187330dca19540ab873d2dca3c147328e110a5e0f4c39346e58e8a1da2283c7470e8a3bfc7948f571eb63b5429787b100ba1c8c7a486711e261a1c41c8f2080a7190c70e8e2b00a6141c39a8f288a0f1b94283889c8dcb3b343d0841100be5b5c32887331cb23cac017808d0dca1e3a44ec64f0e8e1d1438547a183663962029c64300a6193c71d96d480a738ac70e96d70c9e190c00187470e8a391c335852f113a0d9c1ba80530f423c9a029c64f00a604340e0850107d241142188e430e6a3c82721c4111c9a224c39a8f490dae514c9698e4309123cfa726c6cf271a434c760917f05f2125c0ce80751c99391e32187332dd2193c71dc7470e8a2272715c64f0c861d1c3a28e2b113a09d439a8e2e9c5709d47124e1d8c9e0f0413a86430e92164c1bb85890b0208e470e8e210dde389e3998e309c3b387471387e51e19389e70e86430c9e0f043a4859306ee16242c082390dde1f94399842c9c3b190c0018e1d00fa389c2c4864f04720f042c087490b260ddc37787331e5538763218e1d2dae19440018ecb00ba1ccc78a8e2b11261b3ca2b82f9289a3c1a715d2d3080a1cd48228f0709fe3c4a70ed6d70fca387478686d31e2219acb6f4e1dadae193c1e087490b260ddc2c4858104721bbc33687331e9a1b4c21646438006190c76d8e1d1dba3b8403e8e278a5a108499c4e1d9c3a09dc7714e1d8c863b6cb6b82751c3a3b1c02e84111c4e38ac76f8e55112622649c6941722fe391c07b88351c7539569698e569c5710443668ee90dd603f47234e278fca3b9c36986d91dd23bbc76f866b1dda1d1441c96dc8c873b1c3218edd04ee3b8c31782751c3a) (ReplayFast.packedGroup 6 0x16842cd8912924310447e04917908e220a48ac9d302c223c2486c4050ac21d9a484d36d075d2416b29887e920712c42f148e191c2240247ac5dd11e751c443f48ef8b92172c49348e1807a24ca46fc121036d234e1e185d7030a541cb3948398b4e20a637f92d8901b0e6c1d547e5abea527c276475f86721bec1c18827101a233c1a893b08eb70a1c075946a8da3036c24646c789665352249c61f0c220f141e085bf01b61ad424946c581b64eda360d2c92a2119762e881df09a64d04b474637872a1c32100c395040116062dd851089eb02940e844e78b7e310221fc39305e10fee1e083c70e1216e428843b7870652da0b5c3892949052e3a281e30b824b6a092c6f90295008e034811d123a16bc2dc85b70b02160c1e284f5004600f450b40238c3e184400a8023024a05ac1db81ed01be1aec82383fb0452238435488f887f7280c3548952876f245448b89030d8e2444187c4b1110905ae092861f0c2205ac48b86bb12061aa485d416b824a005401183fb01be08a40b5900e824b2714486822911dd0476034812502390b567088921044e237a092c125004e00540a682d5122623641878915045a242216ac027002a053401182d5061e10fc47086f911f216f41db88ee887f08a41fd85bd0df2280a1fdc953002a008c4e283b781be032c807430f8782429430f86110bde16cc2d890ad0d7642ec23386f913950b561e090a50c3e1844479822913ce17bc2d985b1215a1aec4de84672175049630f8611002a008c18781ed024a139c479894d0452279c2d985b10d7627b44de80df21a9049618781ed002a0f04011903301be16c42de82d504520494479430f8c3e18441e0891311b2240c2738909045a24542d985b1122e1aec48686a9242d049637c88f8823b04740928e2109ce26ac12bc3c3227e1b04204916082d7032c4704125804e00540a69092823b05ac0138015029a047484980690b7a16cc12b82d5024a12b42f2887f0f72474c187812311c10c3e16a84ad0bca0c3c43f412580d216cc16a85bd04ae0f0409285e5240e21fc273830f8f72474c4a642d593ce048c47a41258962049212bc9bd024623ba092c8f10246274208ec06902d616f42d98027002a05342cc83c111a6244c46c8915121a095c3af86952126139c092811d05aa481c258891085ab0f041e191fb080a0edc256843b087a17949088fc910fe195402f884308de113c22983fa84af16f43088015004622cc3ad83931206037c4828127212e42ec148900e82d70f048998027002a053412b816b1225095e0138015029a00f44f6816b89ce424a034c06925b63cb40b58eb707823c0c1e18f1703c6079430c86111382095c2a78aeb08121a1479a425787823c0c0f181e5004e00540a68e6309ce24ac489821b11e505ae1e0806925b63c0c1e18f1703c6079412b81cb1c663adc205816b0aaa2baa12bc3c11e06078c0f283c71cc6144427389131d6e264c10e892a82971bec4b7406986ea0d9c0018f2f00d2052c12b80031d8a0f0478283c71cca144416a425780063b140e68eef05a225ea0a5c2f5039a0bba034c0690e8a1be450b40699e5e27c41e08f0500063b1401f863706ce0dd41e3851100d20afc177806b080a10fc41c406b936a0f0c78c83c11e0a1024b7882831e6d01a60138015029625ec0018ec504620f04782863707863c6430f8619076e009c00e862305a23bbc3f284050a8a20e43918829105a3d7c367938d0cba1b9c03488731cf6067418782f91db201ac12b8ec10d8a1b447aa47e58e8a1f9437d89ae8fcb0f0c78c83c11e0a0d9c20396f10fca3c8a716c3c5078e3d647ad85969c4f1f042bc4e2581d641e2708ce1111d2086c4844e118442087446c46978b1617ea220c4410c3218441e183c10d2e1a124aac5b30e8a0f141e3895493d3133c34249d7931e089c478495583ca275a220c3c3078227a42678440928f285c4a389c70d5225524a3c6a10d46251a508c2ab295927f62e9853c93d31d9c4da49bf8baa26e62da85fa8ecf1d9c14083c1137e26e43b349d78baa165a4e0d6a71c7926fe1e183c123e6101430c8611137e487c2098685245526fe0828766937304144dc91fd0812490a4dcc40d080e48224dbd30309d525d64bd891d02525aaa3b3c3c107861d9c360966a91af27b437f89748ecf0f041e184050c321844b3786851fc50b5627382d512dd1b1e2e48910899300f43a584c90ed21bd48a685ff136a0f0c89f8ebb0dea1d9c30f86190c22009c00e83c50c460f1c2a785550a921c2c8b896950b6a165c39185d522e61b1c0cd916d21a2125c4db44c989921dee37a89b4899313244e7874b007a1bd43b384c90c3e1844359877b0d4228423bdd1691d52235a3b3c1e31216133c0f1858b0c22188c38796950e163ab237ac3c30ef626e43b38e9d1d1e101c37a49b987863a4c20486c11d451d9e3b383c5078e235c4dc85eb0be2165a4dcc3c30d82384246bc3c5078e17b42f985968ecf1d9c37a91588ef70f0474591331d0e3934893403d91ae0f041e19123007a1dec360912908223e4c082912491af00f43bd86c111ae10242058f9b020a450a46bc03d0ef61b041e191352272105c0828f948ef700f43bd88d587860f0446a9123081a44a246ac407082644e23bdc6c100791d9e1e183c12266101c89f46c1880a186430886848b87)) (q (ReplayFast.packedGroup 6 0xce4011401d84ae269448e838100e20494505801d007a24ec1ce88ef05c64dba12bc071024a282c00e89a5007a24ec1ce82e3002a30c44bd837d134e0ce44844071936a04941718070824b099c171877a807b0054092803d14161544220403d85c6095c01e8a17024a269412b85a105c6269c43f87b9253604641fd8381111220944bd8339075e0e6c4b34257923a095c09243c58702575a092c125078a282c489801511a60b8c4d286190c461c8c4d3887f11121ee4412891d12ea0e04aeb8987074a060c1a0944a824b00540928c31078a57643b78d32824b00541e288d305c6005430c86110c461c8c3b5870b22e645c44e0812505660d0491c43c585c6099c26489550dea26ba171c0150c32188c17181e304ae0f14220854b0b6a3164aec872307ea520c2ea895513824b6c0928f5687eb0f141338aeb05c6095c00a8c592bb211041e089f112f6124c37f89cf140627ca1e2c9a51416089449d801511a627e417182570926561c4f389d90bba21fc952885b05c6095c4d2801513e201a42698c3118a625ec08c86ff25950b8e1718a0b088200542a8854b134a24744f8821d1276520c4aa89871382285c19994f085c727444d2426784ce005216ad4d718a50a7e42e884484cf155422042579e860054308862303fa18dc2c0414b8b3e24ca08ed40510fd008ea88936d004501ae1be8337075d01a64f8899b142d009e1c19184803b561c00e8912804727642f1401d89960f1200ac015136a009c50584410c320054308868507860f0400e899311aa546c2f785e925b500760138a0b08820054011874512aa0b540f1814b1c9a17a400e40238c3200543088685004e282c3b484410c4601ac2ae870b0ba6110403485b10bde16d44de8023096e0472035c0271416110430c80150c221a143b4806b0bd217544de82d50d6612dc1e2811d895e271a035c4410a8623642d786110c4601a496d870d18820dd41b3800300d60bb2013c0150c22188c2ec80270ece24342af807111d223fc2eb85bb1e861dbc0a5870d00d101c63b78256804f00544c489a911da08b419e8071004e242c2d083811da217844b5887f0f724a6caca811907f626aa038c9ad1312176430c86110d0a56443b889af22da45841c186d70da60a7a013c61f0c22188c983839518a6170406d89450d6e44648a894770ec9008e4eb8910803b11042d989550bfa0b542e98c53299a34ca00ac0a9002a282c4e98027002a0f0c1e0802300e20074223407188764562011c4050045009e00a876e804756441e183c10ede45b4899913f1f4a4534708865900664eaa00ec015080a56441e183c1099610ec3b7916d226644fc7d2803307e900561718619004e007400a86230882133c2a78549023a1d144aa819b0e46008c2f58e4d02960dcc1b6814d05aa0c844e0865c8047133c08e83c307821114171861f00460f140388cfc804716cc30c8623088215243918027003a25540cd83c3078211142a78405002a0534011849b0ec2576432e89c106460acc13382ec8cbb56441e1913d22d63e8c8a5911f2122125c0d988f08937186431187230c220f0c00a83c106c20d7c4598321138244f48988fa3220a447c848805f0935047626784410a92153c30886230e161da432e85fd0b6a0474011c44100460b5232ec5d50f420b544d283c50cb92366013801d03ca078c0cd82d511b2132447088f91ccd1ace359898e8f43009c00e819b229a43447088915124d1ace4788221124d008eac886110786188c2a785d512aa1c2c2fe85b5123a275c01192912482125c92e42e39caa0b8c3b789550ed10b8e71e84050786394c5058e43099610ec171913f11fe54f467e894724750b8e50587a10c3e18441718fa511fe040c98386b3128e3fea171c611002a0f041fa8033005e00c4852917d05c6092a1fac05f0cb2282c1e0808b0f221e3c98a938d07ea14542ad8e5713a644ca72bc4e10c3e184485882fd0d6e49fa3d0d59107860f049418fff247e486c32a805f0066022c3c8878f262a4e3417e87a107e9390e1e183c11c85394e1e183c11ca539561e183c11cae3954202959107860f04474916d226644fc7d2865900664e8c9d5914d094203f482b4e5787860f04b598e559416394e2678e4384fe111271ec27f2a5138c6886916b05424152717c38b2b2938b608193069c431be4b4e411382260de247fc8ff04522472708d591078644fc24b916c934f279c2f04945928a269c35289ac9b47103420c8fbe9883110430886232dd5278e2d284d3024e532a034c0691c5919764e789f913e223fc49d8a1713c61cfc32e4a03939e26d425789e2823b04748b849f38796388a4f6d6eb05d9279e2e489e293a723fc11689a48b030f041e3813b0b012746115891c92eb25d44f846d188d2119c80f43c5878a0f0436849cb873a571246bc8d713964a1c39891de93971cbc39a91ee91af47b494a87332509049609288d6920334cc2818c5285ab384416a8900938b4494b3e91449383261c38e89f8937b0f0c1e0920724521024928499387860f047518e8b08123a4a4b7c38b1e15254e50b803d12391b462df86d0929b0e0c985493387064dba495d68f2546544247cc16113e5235646a83c30782449489a84092285236647c803d11b123a64958da311d124ae11696a284af0f0412b91328927036c98384929227) (q (ReplayFast.packedGroup 6 0x26c014465d8066105402e94488cb302cc02480148c6f4abc313c35f03fd188e2d985d5072a0ecc7d5950b257e085c05980148c3f048419b941903dd186603c93388c230164a2346078b3617822f1d58f152a252212bc22104ad176e26985c70a3916562d884cd0bf916060be818700e11506112829a8a1701349e683e90a0f192c3b244c98d1e02dc22e4015802a4952263c0152a5d126e00a94ec832700540c943e7802a0f9a249c0151d85065600a819488830054995443b802a1a9a0a2c01502890ffe00a933a87f700543134029802a00a21fac4152b5d0f1e02d83c687a70eecb6243c38cae017401883c328ae0f4c19a808c87a718c4a1f87908787017431880310fc21f9c9a39417048a0cec04643c180ba202c0484375881a131c03240cf806a042406743718a020704a0d43678a024d5a18dcc0d184603ac5bb431189a60c2e2d294ca85d7011c1f142d185a20bac61086a118510bae35486a31a090b466838c2b0d4a346a141c63d0d6909be18593ad106909762e48ed081230174b6340138dca004a03fc6551c2d015e6ee8cd90d86380a029c6e9196d004e009825d1e6d004e0098f1900fe38d4029840d04dd014e03f8e3500ae014c1888ed900263c64175866b1eaa1bac07d8e4e80ff015c02983111db2004c78c86550b120dbc20882eb0c1619ac7aa807f2a56145439383130ce501fe0018ec50e921d1441b88991c2e1b4c35a8f4680a7004c78c831b1c6a10440018ec500623d7c32a86310cf20eec118874500fe3b6439e828305f2024486980531e8e1f843038717268e18246d9869d111d0a0e0098f190822000c76280310caa18c41418d350e3a0b44a95938f27150b4633c873d0822000c76280310caa18c41dd82310e8a1c7438c952b10664d1ca3482450d3a0afc9668f4685071d146d940918e921d14ae9407f84d2015a009c01500fe3d7c02b87490e8e0dbc1ba8f2f05a2024479b866725ee19044758e7b04e2176c3138e6505063b64193918b002638d41819481034a151c471409185a23cbc03f8f5f0cf20d9c0488f23083238d4a11873c81233cbc16880031d8a18c40488e6507821f5c44f807f1ebe19dc7aa83c309060dc472243c38cf209e439e437180063b14318845f09023d1c14886aa8123000c762863105a23cbc42b85010c8e3af47a3845f0122391414882430fae227c355837081230b4479785011d7a215c305836709063c8c20c809086cf16241b783670ce50f060018ec500761d1c3a282450fd60afc9ef8f5a86cf3cbc1b382d100fe3d7c29692f90ddd0d9e02b858906de071c33942d19e5e0b441b383c114ba39ea1e0c58906de055c33943679e460b440018ec51e0a18ec01f807f1ebe015c134827f1db23cdc32f836708be4ad436b83718cee3d521b3c07f1ebe015c1348ed90cbe09fc79b82d11e0a1d243a2836708ce3d1c35d86450e790d9e0018ec50c7600fc3a285951b364ad435186b91e8d0c6e13e805685a33c1412e8f37082e104c71a826f820a3c8a12ec27f00ad02461ff8e3480ff0f4c797405780ae3bbc03f95891ebe1cc47ad83c11e5d01fe77780030e8e0d9c3a283751e6e1cd4b728f2f1eb61c94ae4860b06e1015e03f80911e323cc402b8f372dca14ac797405780fe024478c867500ae0dbc1ba8f2f26ba1004190409180fe02441368f3681230fac03f8eef00063b141378e3500621d1c2c4836f06ea163c2088631012239ec1908e150f224d1c8c382d10489024603f831b2dc901fe17c8eef00063b141378e3500620dbc1ba8ed9063e0c7440a8f1921a61f849a387e31eb63cbc168852f048a4dd43188f3680af3bbc0018ec504de38d4018836f06ea015c17c807f01223b6418e819900fa3c6486987e1268e1f8c7ad8f2f26ea0b44af48f368123096402b407f86de0dd418f807b0641015e777826f1c6a1d243a385890b1e015c03f807b1e3239ec0488f5f0a820c0428c8d3104ba5bc420885db0c823cda048c7472b49015e02b8f5f0122141c78c409180ae3d7c76c8eef0e92198404887e721ee29c473d80751c9e0a84b6c8f5481233b6433080571ebe3bbc0018ec504de38d40188747105a3cbc0488f5b0fc61f4c36790f714e239ec03a852f1c9e1cb4150866b1ea902463a295c9287656242708f0505fa3cda02bced900ae3bbc0018ec504de38d4018874901221f849a387e31eb60fd403a807d1c9e3c641e186eb1eaa4f2c14243f59dde000c762826f1c6a00c476c805701221f9ca0b8e7b078f06b404343c3ade250ec79743c180061d1c1b3874506ea18fc4f695f086e34f8428182ec85a3000c7628745057e0b441678f5b251a3992171c675080109be08282e305023cdcb728f2304de09ac76c426f9e5e000c762863104de3c643e88f550cd60baa171cf2305023cdc2068f191e5e09bcb72426782224b7c1af83b284af0cdc495412589aa150c28440d986e20d8c176401d803a54d457a821d170901c600a80d301b101a600a80d7259d00f601e90c11f220694842403da0f63ddc0d18f828047552c5ee87931689007600e821f044a2ba200ecacd04562dea00ac12514160b8c4d2801507820f1c038801d142e254c2cf8c5d00d24c444d3401d80e200f449d8125141623bc17189a5002a0f0c1e083c7014e00742dc8c5d0aa6142c48e8443028216841c084cb12f6) (ReplayFast.packedGroup 6 0xd9403f913d0076447c8ab802f22be4244a1184ff1f46411420887b1019a44121b2c07f227a0d9401d911f22ae00bc8af9091080a10e42188fa32296017c3d8878f282e4e3444c93430e6a125c8b7917322d613fc232862b230210b2232c67f117e1b64216407f8076447c8ab802f22be108403f9105208a13fc4ec407fa2ae00ec88f802f22be01fc4f38fa280ff0d9401d911f005e457c232910d00fe0f0a232d1570842509a1b2c03b223e455c017915f2122195432b913d221a10841318f411e6209ac88290cf0a2a3e8c3d7938100b6069408482f908c900ee017915f0c06107c8488273220a0d9413e8fa30d9600ec026902304e644141b2827d1f46017441a915709fe1e449a38243085a46048b9403b84e64414017915f06ca09f47d1805d212200ec8ab8eaf1d6619b481186ab22de192c27f9481084210c489e914b28a627b440588348d571aac848466d84e644141b2827d1f46424433686cba2de1aae3f587db282e0242336c02f22be424401d91570c9613fc1f49481090610848a5913d07ab0f044f6905486cb09cc882807f04fa3e8a03fc405005e457c126915700ba104420c913d229601fc006804d07aa408c1b287d30d9e094c07e8e3086cb455c84887eb048645bc3ee842c80ff0d94216807f052213ce081902280ff0d94216802f22be424401d824d22ae3ac475a888f0fa61f5c367889f04a613cc8b58e310d5601fc22f860b07c913ce33686cb2816183429384f28c07195c20f442384e6441220fc26922190b3e13e911e836704148a54167917e45ca043c42122ad01fe20f82f680cf104403f402f93a642440b391570846452c82a802f00b209fc13b826d223e441488681b3059e021c3c88067268e433c12292f70c0644f44f6c40f20e5108ea22827f2046447c01a82811f4606cc13b826d220a0b3c21149d385023e8a211d10d20aa0164a229023010e1e443c793470d9e09141218603085a094ca968e3082cf108c0b384368847108c21bc2772209108e848842304da4432211c437227a108c8c591890a2a45ac32d827f223e41644e990ce886f00ec21b80fd229510de07d8fa3081e03dc04893a320461e448b593472a76090c216416781f63e8c0188641001a01d48679157086e23aca1d9481212245bc27081a50212059a0d9c1b322ae23ac84843c1878203dc81143c181c23abc75980fb1f46017420c9541078127a613e911f22ae279ea1189d98e6a45ba4ebd14b0a5245aa4e9c52d22ad27462c3858526f255cc99349cf801a4ce245cc59f0df622e441349c7872a59ea4e0c63f0c7a1d72313c215042615ec31344f387ca520423f847709e6165a4dec5970fb217a42ac49b5802200340ce49af82120c040d3817681df0a84077941321ed26b61c696450ea526ae93a884f132526a61e583ee934f0e049b749a58672234a4c9c2291c95095e1be8256907304a441c46ab8c561aaa2e1c4130b8513e62c284f891f316bc47c4623906e188a4c7c2272b2d04962d7812489930e4c7094065881a019223ec47d099114a6214852885930e14164498985224ca2161c38b0585261eac594e082ab1d140aa480b80ba202a263c39b2ad90dce1c884c6856b0dcc15a4983844a59024b5c225244124661c296189213089cb084853871a556227cc59109f10ade7a182b689530d14ab2434b8736158c2b384a90ffe214c1a5935091a724242f0466b8cd621f243bc61b0c2627a2392c4cf0aaa4f3a364c9a112d6256c48c88d306fe087450683970c42186c31286c912c6256c47d8937050e0e9448a872513064e7440d87f71012277c36182a701c24d8ca58815713ea1c748f48877068a25da4bdc4b324b125d6ab981d28cbb18ec32e496b923208ac50348db9342236c48c496786560aacb1249558702548a4a9c2e5068d251e309862518b258ca4a2c39b12c524ee26f931e8c3f0e0430f48e98cfa23a2499c1c3039e14fa495c3810b5607c2476c6f311d9231614386c3118a21d21bac49906e9236e113821d11b51a5eb2288748b07160c34b4927820a17fa48ec4cd1165245e2ea8216922b0ccc4c149138ed23bea488c2212a3d1d362d286f90e991b062cf822507060ce43608826921b4c44b564175855605d2485c5cb26ed23fe2cf957a8f2f0e043cb959691f3174c2a185f691e3172c477c59f0bc123b608c92ac8403170410048e9875e526c39c48e3850e4e7a470c4cf0e1d236620992b4910f221c7d981b11ef5221e44381af2139235646a81a9035e41fa46acf7b03463e22469c9a1044e2462459c5b129191a9e2e781610d4d215e1c382272bfd20de0f18745072a4baa419c61b04761894b4b482daa1e0d2240ac4b3291d1f962ec87e51ff22a923f2c4b9097e2a7a3e8c7d11f0e435c0d9907c8fa31f447bc81ad21351f460d381a51f61044e3f481128f6b05bc197871d07424b0a3d0d54304151c6600b800d0e311e4e1f692308ae711c42b984ea8ef717542ca4767873658d23a4c16105351cf62ce8225073a1aa4385472da5463afa38cc5d507ce03cc10a470d8b8e181a385c38329520ec237ac33d2b811bbe34a95de8dcb06ec3da83ae8d770f2c23746b3922e11ba353c221073a570c105469d844224aa33bc7b9254a563c96a87508ce70e4c3b0466ba5423afa051c5a70145197e26785fe814704a43f2409b8146)))) (q (q (ReplayFast.packedGroup 6 0x864b189df02f208ec11f839b0d8600844ad828700ba4a0c13f91eb122a0cf454188fa80bb256c1bf8f4f0472465411d91a71ea618c432b867d136202a47ff803100ba0f0c04883ad0f221e3c40d93470d9e203c12282ab28ad03364ef81790ed2258c3618a130c42184c066895a8043258c4ef801b004224dc07a8e24832f186c11d8625047e066c364831d063e1c8c0cb818b11b5066e2d986210c36184c11d801b004a08e49838837072a03fc08180db074a0a1435b8685138e00fc4a3819b1065033635a80cc85c71b4480a42e1938a1b4472342cf871a5374354947e84df4a5c0af95268367167ca44948482cf3e9c2cb41119192233c402882529b10336351928a811b0ce41db40878b3e1c2a03fc1ad1f3101962de8764807f1524a01403b862e0c541bc40398e821c7a017c03b22be00bc8988039082e3e8c20981b2807300bc898803b22be01947d180330072452c043911f007e1e4498a84610c9a117c21691730d721d5c4ec403f807600bc032803f0072112c222914b22623e8c019915f1c3a415403c808d00ba443433a807e810f00bc03291311f4600cc06690b900ca3e8c01d802f007203340b3914b226200cc8af933d0db210b48b9808d0f224c5417e8087084502360178065226204447d14039805e44c40328fa3006609bc89e805f011600ec8af826f227a19540178065095a44c47d180331d5e3acc3c8878f282e4c549c6889905fa1184046952b267a168c22784d30b9a21bc45480fd0206415481183f100721b7a137c03f084a455a046c65504c901fe02d93250a5a433a032c0650d9a45aa032c02f226200ec8af862f0ca601fc33f8893271a01948a584fd04dd019601f842900ca44f203fc03b22be00fc36b914b087a455a01fc2e122e600fc7d1802f226200ec8af8033011a4c54230914b08d2408c171862f059e45ac329867f1132505c70e807e810f4d1c01791310076457c31782450dfe45bc3ab8086859f00bc898803f1f4600cc04693150076457c8a59383085a0b8c167913d0c5e462445f905522de016439a911f02ce225a171c03b22be00bc898803f1f4600cc046931508c2117c17e93470c5e0b848a586d7270645ac21691730d1a22fc35b916f0c921bfc122910485c3455c01f8fa3011a00ec8af802f226200cc98a846108be0b82167c03b22be00bc898803f1f4600cc046931508c2117c17e84e10caa455c167933d05c60b848a542e3806612cc9d542e1aa2e45ca167c65500be224c44c938d282e54ac27d851503421572126c757118102360469156819b017420f408d8f2200bc898803f1f4600cc8b980cd0342023402e805b00be443486782e32279059e01d860322bd033644a8791005e44c401d915f0c5e033433f86550ca644f40b3916a819b1e440179131007e3e8c019803b22be033489e816722d61b5c8a585f50abe14b4867805b0115059e0179131007e3e8c0199189242a4152066c791005e44c401f8fa30066017c0454087a62a4634487845f09c22302032c3f1010d00fe066803f04ea441201fc03b22be195c017913100ca44f401f8895267a059c21686d90da6275a0b3c03f059e45bc3f0824d01f64154031816705c10b3e01d915f0e6a0b3a01fc065227a00bc898803f0076457c3179315268e1184487888f048a117c17d88930d9e0d942168e1f06ce452c977826e86cf093429482f720aa018c17043658076457c0179131007e4c549c181b285f70afc270845f0076457c32b802f22624cf435286ff085a459c8b742cd8c3a1ada032c1b3005e44c401d915f01fe03ec811905525de50d4032426f81fe408a01dc03b13a5081e4178799012101fe07b9054807701fc21b826d221a0174017913100663abc759863b0076081c3c8878f262a4d1c367938d231a243c33782450fc6168c16082cd04de452c1b28427227a43dc86993bd1d820a1c17d84d30b9a113c3ef4365a2de18fc0179131231a117c367826d05c2023c216803909e50b86886916b1c625102137c02f2262463422f826d221a0174019826f07ea408c216877701ee45aca1c9054840f09b4886805d005e44c401d81118066022a01dc02f226200cc202840b227a455c33392f7219e4ae48b787e30fb6505c1e3402f8076457c01789d2819b09ac886408781f6415201dc02f13d23e8a017c02f0076457c475915680ff09fc88f403b8076021c886403b80fe00ec218915680770334211914b00760444a0b88990cae01fc20280831c2e0f0436c842d0912041a01dc07f005e455c280842108621e8c89e914b00764412088c07f080a04440489104822309cc066c07f080a00bc88f83c3220a1cd462b916e810f021c89e807f019a45ac131910522ae10c48a5879d0db2081c21640cd810e44f48ab805f00fe00bc280843122961a1ca29862b20464f342164087810e01fe017936122de1cd4017807f220a4114280915680ff447c20f911f22ae09f47d1805d0cae0b8401780511d623ad40e685011d7a52f421680cd00fe120c23b847f0222043481189bd219e090c93e913d1c361f4a170c02f1d623ad413e8fa3082210648ab913d22960734280807f1d7a044423b847f137903367d1805d0cae00c4017936122de18b48a586d9112d01fe028850106ce3af40a682e1090611fc0ff403b8cae00c41ea402f8076447c017915f13b2) (ReplayFast.packedGroup 6 0x4c1c629850b0b460fc408c84eb10b22194409851d0da33a24778820500f23922346c5cf03be10c41dc83bf077a1cfc34692c7164e1664060881310821c641aa89510da2270a38cc3b9077a250c368898a86ab1cfc1aa468d8b9e077c34684378862279421b89728c4b01b421885bf1cba036c96381ff260e139c06e836106be04b432c8719125a280431289e512e6077c21b471982321c6438f8a148cb307fc1af8735042618dc0c08659063d1cd607980f100511c7e1df89290616247a38cc5c7023214541dc83bb03be1a344f5899d0ab208947448e911d3e194c2108371039a5b0c4c0468d83be1cfc2cf83550d191b2e41295c4894b213407084a48ca70efc1dd86528d1b264421b89688c6316943184625886217344ea44378e7e0ee41df83bd0b4a1c0421b455987720efc1de859b0c4913f64f785c707720efc2cd86070d1a0d3443f87312ca901b603688fc85c710e41d285bb04264abc0c6858700d20b8c364443981e64c6a1aac3bf077a077c112942080db01b448d434d877e0ef42f0835510fa0d3c1a6881280db13f40b086870b8e10e428a89a30ab227bc49c816502ae28544c2806d26fd156611683b9077e0ef439f859f070650841aa85591d0a3a6c0d385011ca101b61ca8c53063a01e403686ca8e23167c486882686ab0efc1de88d306aa0d5ca1046cb87720eec38881a90d951c461dc83bb1f7e14047e646cba246140489b44fd8d0e13f436546d18d5211d2365c9a30d0e171c1dd83bf0a3a38e443646c9828a45ea32cc58705c5191e07986588a170e542e0850b0402014449783e90c8e271a2acc43107720eec74d8e8d0ab23a12355c4b1124910e62188a09087213f611689a28873246c27e8a15086210e4504455988421562346c3bf077658ec989870c8873171c303887f10b610e227ec3b9077e17041ca86870b8e166c27e885b27351a1e2188a088cbf049c32f466f87720efc1de866e8cff086c6cb4675899a4f3a337c5a3053f11c414f84ea88730ee41df84388cab4b1c47e4431941e278421884b70cfa195441e88a70bce2592336cc551429197e37f84268cbb1334881465981e205142734657a54a1ee4ac788ed106119561dc83bb0cfa12dc20d42fb81ba0bea329c16f26621d8c28e464d86be3eaa31fc3e502490bde29e867105ed18c61dc83bf290a18b638093a68c570f84b26864b0eb9189651084ea886310c44d946218cfa106a30dc8191159157e4e783e289f71a94a7144ef870612cc2af4431899e10c42ea870f134613ec26784310baa1c3c4d183b9077e16cc392896513de23f41cd833d09de246c62a8c5312ba273408c83c70b46214427546138a9200fc301d3dd0bfd160643588228abf1b0c8c14529844e1e5a27ed4d7076513ee50a843d13dd13ce13f827d0895028e37f80a289df0ee41df84d78b4e048c71d898e89071c9c11c4441a9ba1aa4465884708e910c62188938887717542da85fc8863268c2678483087616cc01f89f7086223f450785f913c211041ce84d7014e13bc48d838109e627344ae89cb1036207495087b910b6082c99889d102ae26144f781d7068220e44bc44f389664502277c3b9072a07f49838c550a16449a26bc4830b66077c1dc83bf077a11044f089a30442087447e891b099e0e540fe930718aa283c4f7895d0182142c4e684b30b461a9477a941c8937239c4c894db120d10c62e7968f0f8e4c3421844938b6a17e2244c5a90d421c2a241c7690876197a23fc6a1102111de40995be88cb16c49974461814e074a220c5d113c110fe350954487df1a841f7443d87720efc37c85a5274e266a21dc55511fa15244fb85cf086221b43e6968f134510e637c85a509d110dea2d887088630efc1dd81610a3910a62eb9492884f13bc2b284f0884b0cfca624423856610fa20fc4d70d5e0bf21ffd485061623342b688610c0d0fee1998335065e29ba1fac5b30ec90b8e03493fd017d0b8617082e287e304b403443e78baa064c10b43d5890259321e3c37f07590f0e0c194c103a203c4079831684cf078c13385968783191434782fc8037006c32c437380361c6204dc01b01350d9e00d858080d3006c0344071803601c200ac01b00290d9600d83728697006c24d41938036064a18fc01b07cd055600d8154863b006c24941958036065218bc01b08810c5600d843a828b006c0a2430d80360ffa17ec01b07f500a600d802885f716c42fc85871cba036c11fd4bf123907ee0fc81fb06be15ec10b423d8b3e172425a88f4847716d4a8242398e3a00ba0cec3930e21066e1c88484832f0ccc445401b803628320bcc72d26a900863518020819b172425c937080bb12e436180eb0696260a012d37725464a5a010c4b90b3e4aa200dc179047a26844ef80cd0e8a00843b785b3128a258c4ad837f050e006c13f828110ee009448a8339032e25dcad38393269e24da012c6c3047608e41d691791f72465c8e2881b09661fdc32e82a7235e12643d491b68037256c143837f13be1b0c00d802503360eb402e881b0cfa1fdc4d882a70152133c07080eb2cbe24dc2ea93630e4a4abc01f830d0339066e11d823906520cf414280a511f501764ef86c30476467c11c919112b60a1c1bf83ad23b6206c410827d0fee22a47f682a70bce528c32e80eb095a12dc24c920f126e4f3c4d884212465)) (q (ReplayFast.packedGroup 6 0xde2211c87525920f1a024c5b51f560ecc02480b3874a0f9c05992be8037314c00d93068843174436180eb1d7e4ccc40a43f3ac6a1a9406591d306a654dcaf343bf867a14a21dec55b22b10eee19e865887730cf4b4043b7867a234a1abd46f2622181a1aac39b26e10d3e25c96cc819f1ee495280ce869b21f44774303873a598c3b140cf800e0e3c2d6958f03e64c2c0674301826a4c9a0bbc9051e3901b633e84b70bcd00261ec94ce800f1a1c2208007134627bc21e8a150f3a1e644bc806d0d0e16841dc83bf0c0e0d541a6887f02320ca4199885b130a108c2744007869e27dc26a80070bae0c040bb806d13460e043ce86870b4207741df83bd284217841a6800906ae0c0c444434f860205dc03689a307021e7434385a103ba0efc1de96ad28420d344448357067a0c0e19988250f6223f2180c4410d0d05de50a868708821cfc3ce806d0d0e16840ee83bf077a5082003c007127100e626d82fc801316e4003893903ca1d143ce806d0d0e16840ee83bf077a1784a108ed110fe0d3c4bc87b903e2577c38481190012144423c89cc800f001c343879d00da168450a873f076d001e34385cb0f3a01b42d084fd000e0edc2f08357069e21fc14d87b903e200e42a388fd034e0d344d140398f3a01b434385a11d3e0eda004c79d0d0e1a543378a0e800f1e7403686870b420024003834f076d00263ce806d0d0e16841ab83b6800f13f434385cb0f3a01b42d0843107720eec1db85e1053621fc3dc81f11d3e3a2474885270a56108429185610f3a145475980391d060eec7488009000e06844998e19060205dc18194271cfd0c06a03879524d500e60038605060226bc1f9803889fb194c27e44238de6108a27ec6870f3a268c27e89f68ca71e7403686870b42194c1db879d08620ee41dd8e9f1d125a3474846538d0e172c3ce806d0b42194c4cb834d06660ce44bf84c912e1194e34385cb0f3a194c03685a1076e0d5c1a796ad111220943d8c79d13462614afb84c912f11e7603686870456268a3ccc06d077e028a3cbc553014e0f5c265844a8eef0e0410e816f0b9e1e82378c0cb29c5136e26d86f08ec7087475f471f8d1e4c5a38cd2e129c51b4636183a321dd1ace0c982128d574b744b3448786fa575a16ac395090e39cc16a82008d1b01a4983466f87720ef42ce84bf0d663c72336c3d709965afc24646598d4626b224dc1fd16760d841af80d701a2126a32ac4e701b616fc06e812d0cb107ee0fd94b1026e04b439a46318bae13542dd81e3042a4abc31b819506de51620fdc185293a52c40fd836906be03cc1d9953100d1177e2eb8735042a177c31b462591e617822acc47d0fb1121e0289361297a271a1aac3b9077e166c4db8606828f13542dd86250e12577c0a393b7090e144216ad3cd138d01b62188a0905aa16744e6891b00da0d5433642d580da246c1aa82d514290ede1df83bd03be172ca1042d5876e246c2ac89a3044a08b41ca8c550c62237449181fd12521aac16a4631a60e0344a858c530bae065447e821501e60fc22acc559134518962e084d50e12051c2a2850c8ab3246c2ac85c10c4a0cf432a45598ab21896220834c8bbf03440ca4559867225e21dbc06d13ed0d561aa89f6861f172418743558d0e0d5449c859f2a0e26144b2839f134610f419989ef1e8625e437d83b686ab0d544d144758f7a5372220c5c913c1063e26e818f02664dea16ac59d07720ef416a962708e10b561dc83bf108a217416a43558b96167c1aa443789721772036c91b0c4a01b421884370276536c0fe8b3b06c20d7c06b80d10936110423a89c90b3a280223ac4310b3e16a44e14441818210c41dc83bf077a110450089c3125a254439f81df0b9e1aa4409884108e9110606083bf077a171c22081df0ab21cfc1aa881310821c622acc5c7133a089432989810ab213d627a85db82fa061c034455986520d32220c4411261126eaa98735063e084a21bc06d0c4a126c21b85590d0e27bc629811907720efc275885f108e4c1c06083b913c221e44e645598862177c4f285a3138510de21885590b32158c2b595bd258e10dc5004559942a156408c83b9077e27bc275885910ca110409c84310bb618c44b945db827204b409b81190776176c0ab871f0c4f1cd4313455988620efc1dd855913ca27ac49489bb0b8e11040fd81571296147498794dc8ab310c42ac8a0113861a3433789988d1b10c41dc83bf164e25cc380895109d24e9484a466f88620ee41de80c112a21aa44af847525c233ea2acca150b8e0efc1dd8441164e1564433851d02ae07ec318891e8ab30ee41df885b254a13a4380896d29ba2502220c0c1139a25741dc83bd0881126e312806d0ec6177c34685cf0936077c1dc894312b2252c1128c530a16046474485588bbf166c2ce89ba893701b431287630d1a173c0d0866f10b221f424d89c9133a08943bb85de89370ee41df8c53023213ac24d82250bc119be3b1868d0b9e077c1dc83bf07760ef443288130a3a1b44337898b139208942858e888da30ee41dd9307133a08947448e911d3e38dc3d184211cfa59341488ea68cdf0ee41dd80d70cde314c4ce82251d123a4474f842107c519be060811907e21b4428587770cde27aa3bbc4b113b51b461dc83bb0da11d8e34685cf03be10c41dc83bf07760ef450089e51386) (q (ReplayFast.packedGroup 6 0xc3c5f749c98d4a51724e2c6a91c19270e2e48c72937b12c425f8b529377474c06595b4936f17243de49b397be12e45eb49b199ca537460c4925924a117244cd0511132454a4d7ca5329ba2b1a4d6c6a10d4a29524d1c6a10d4a2e224d0c6a10d4a30f24cecb571d7e2b824c4c33b11bd24ce5c591d315c1249634983789247172444341a786fe0e0c634411d834e0472395c4b30e55240e028893284df088413747dd867a1f7241bc227106d0c0e10e830280bb089402e477787421dda336c5b70cd900961108024910f1674481461f844e187a173c8871249000e1738002869f17241a743b9845a0ee21f3c3a507cd01fe0d5807e91e3088c478491b86fa248a2c7c39d123513e62c784f891b31cfc4c4462f8c5e23623d0c39d0f41266611296ce8e93088c3a44541873a15024cbc39b073a2e724bcc39b073a2e6223ec3991aa50ede4bc83b708fa265c1168225146d239e2cf88e6932f11f46dc85c908fa25e44cb8999197e0cf4075882c933311f4554499788fa0edc5f148e78706234a427c69529ed0ede4bc847d076e08b455443b7876e11f44bc85d90ed6239c6dc884f2cae262c4c8c5c926dd213e1c18381169118c64278606876f11f44bc83b7045608b43188a22876f11f46dc863112f22aa41db898b873632fa1dbcb4b0b920e042d083b6930b16841c088d288fb11f425f84b11bcd260e07595129303474c622497992f235b24bfc393062a1d824bcc47d096212fc6ba4977966612e459549738d4258723bec5c917dd0f461c0929b034e54421e7c3d1079e1df24b8d2a11d7e35e2043c39b010d25a61bf83548f5734b4a6e8c2e80171eac005495f8b3a166c550495ba3a63142043c6a9010d252e43f87b912d121e619e96b688fb257c43c847d129521e623e895f10f20ee4536487992be11f443c859d0b92240c444882512b625b61cd95c492d3474c60c48e7831e239a395c6c30e552596816846d2361258e7178d6292bf32cc36685d90ede11f48b68d790d86364a4aec12319e51cae35286de8c4f0dfc9ce447d88fa08941168a4308fa08b431385d92a0e18c40c783fb068e1dac8e580bb12ba1caa05dc5d709aa080405d80f301f21b224aec6bd23da1bec37c8a768e571af42ec8a7d15761bfc3b891ec8c63176439582668c4f11f411685df845628b223ac38308e916ee4cd9311108108062dd85d70c62035c31b418f8bae063c10080d701a21cd40ca82148403175c0c781430c4e065439a820088fb11f454d822304522f3c2ec872b166d11f623e8d6d1af236542e4888518a1050e1c8814303f111f654d822304522f3c59b82678bae1d1467e85c1260e542c23e82670bbd1cae2eb81e30ed61cac2e08395260e314ca8585df026618041338877112f11f444b495b8772295a4accc8d0d42323a4a8cdcf0c6637424a5c3b9155121e61dc8ab284034abc1b588790c6d012e125804f009608024a3d64b12464fe24a2c5452849250e376926492831bfc5fb49398c1e4bea49bc6710a2524ce97293610ec924c61fb8080925b1684494c59b16c124969fa8f9892470e241c38b34924319ac1da491f9a4e348c1e58d20923b38e4444491b87322ef248ac56d0c0d243e5f2899b17d924361998d408e3f37040918aa882ab1c7c0aa4907ab9a38acaea48fd8b3e168459a48fb8b42166c59648f390fe1ee4476cd8319f257d459b42f7830a175c17b940091cf541c1a383fb2241237692886d324ad236e92e91cb0e62497a460c1e72b8d22fe028815291330a8488447c38b961f0a44bc4c5138d0fee44583fb15020cec6734893a7d633dc37c8cf289ef13dc87a482b8afa20aa27bd4a72a8d13b624684f709210b7637c84ec8007000c16e488f9b4e170c49091f09117222c545832b14fd222e198833719d50ffe09383fe90f315fc05f4877803e137498f487391122094b0f485f8312217a436c59b10d921c62cf859d1ba121be2cd859d17b121b62ce8dc090d71c045ec486789764daa42fc17f0051214625f859d0df21a849c988c91196233442e884710c217742b7856d08e653a4965484587ee110a04dc54d0052026c62d48418b9212c49b5432d8b9212c40d942cd8d862aca0bac32d02e90af616f82bd138e183c1664151803200340a84837867a50644c7483587ae153c22148338dfe1cea417c6a519f5209e08c8966902b0d2419e8a4e858f1fb41be839b050e0b1cb0d481187020df458944d9ab4e35c2180c4d90601202e36193e68fd716842ce8b428fc72224412960c8fbf1c4c84247dd8dfe049cb1247db8d8620523ecc55508c9076e2a881da88e30f2c23847cd86664e723e3c3d9091d1e5643a93ed11751df63be87948f7b0e341ab47b18d421a8c632426f873a09ba3cec6a5098d1e662d2961c8e8f0e646a642bb8e8e0aea2f1c1170051001e00385e28def001c37b469f800e1a7a005c00700151dfe003877e8ee7001c3b94795800e21ca304c0070c111dd600387748efb001c3be4779800e1de2343c39d07362e52337c67d0e71194e66a8ebf1bb50b8617089c48c0b32ac75f8d708a4f226c75e91cc8a4717d489340498722012227ed2a50e7e587427e93948a230e0c1cd83ab103a1cfcb5c86a3050e3cec27ec56b0591136e1cd8cd888f30e6c42b44418b922aaa010c38d004110f62e48ddc811b1bec0464431816a) (ReplayFast.packedGroup 6 0x2a362d494aa8e331c6416686b928f2382c704876d19123d1466f83832616232c3f888c30e7e0e6c143847529c6214c40780c101960b045b68b271a3129ee049802894eb12cca4b4a7381822c9a530c0fd24b51f6e07587da8e33382416687191bc529664128a5386720f1a38cc4b3089e337c644837f0d4a294c5b685ab01961c642394a538d4a4c1ca6d80c11bea538c2d1930494930ce49ce4a398ef254ca51bc12f027a00a23f7c6a50fdd288e2e092c729b6287667e91671a651086636842118290ff62a383fc93ff312c0658b308eef0ccc3bb49afaa220ebc1cd8b96935b134c0514973801604aa11ac235046e203a16ec4d305b911de269847692a31aa4a6e84c7a696232a166cac5098e25cc1668a9714d22a943a589af07362a9452986a90b52232c3f88cfb14f65af2166cac5098e25cc1668a8d148e254452d42cd95522b1426389730e961ae452b89ad07064c2c46588a90fe21a842da86cd14da0e6c23a82cd1e7229d24d6c3832616232c42386a10b5226b45308a1d01961b1a4d6c3832616232c3f886a109de27fc67d497395922aa454d89730d4a295a4b9cacb14ae0dfc536839b059a26b451193e701c24afc1d2897294470a1c3fc87f70fda228c14c872b13ff032c51249ad94da0e6c3119307074a03041bf8a6d29c61fb440e88a5078e1cac52c497386fe28b454580cb06661d5654f94e28de3037c08344c7951e2b1426386f1154a2a345248a370d4608741ce8a231e7a29cc1c88f431f562a8406085a50df21d541438a5e8de32a3c56284c70de229a454d8a8f0e9626b42638ac50de216a44b989ff1196211c54a8a2f1432032c3638a38952b087450e49ff951e131c5628a430e9626b43788a57073a16a44b988cf104a232c45483c713fe12b426796290dc527fe3a593e90b6a16a44b988cb1152232442e963715d6153c01f89ff14c629940b886f909a65392378c5a90de22a5c5298a3f152a25e43548a7b811a587453d88cb07221fc4a7b8faa8de31bc45238951a9ba232c45489508de31d2c4d685a907360e0c4b988cb119e1fc44548825273a13bc378874b135a16d459f8a388de31bc410e8a248de328bc3788a18967f077c5258a75a9c6214c39580c111b207fc1c88a74951f2a3c26344718b46113c2578470951f29b45478aa896270ce43134a9faa7e189a54aca97043a28a2547cac91536295c5218acb0d4a0dfc10e8a2d260e0304a7187ed114a1cac55949d1896617444e84677871e19da165c2cb101d2a161ce870a95070e440b8813300d207fa4c9c5ab0d4a032c8e993c10d8d131e4c98ac915362aa452b84c707e628744b6882111521cac51244c78d4a4c1c06084c714d92a06195877694fb16acb384a77899e184a538c2cd14d929be50f8a91025229ba333c44b0cce110a52cca8506662a3a4ffc9ff14b5285e52b85211459280e084800693ff0ce452c499395362aa45648acb07064c2c467882526aa29b24a8c72b151d22e638e88b88e93050c39a474386fe244238fc71f161a049c5a0471f8242048c681446382ee0edc6e385c71ada08b44a884631a7a280c0b28331130a2d2c1ca85c107660d2408c89fe88c705dc1db8dc712a235b4116871f16961d0c231886d142d1d0e0bb871f16960edc6e38d6d12a21d2411685c71a120df419b82e310da262c469471f82ee0edc6e389511ada08b42d08993070221fc3dc81f10e86046438f8d0907261c242124749845a2f8c4fb8257023a1d246848b4b08c621b24a8cd6d045a171c6e888ef10fe4a944a88c6a87430e8438e8e288d931b243db4981874a354a406d2a306fe203246fc33711bd1b2643292d6863b260459542e388720b8c078831d0d9205141b080d700d2064ca504a1392e6284a4ccc4bf1331288607b930693b70cfcac649b1873601aa231c2b3067e4f4a1dec5d9077910f6258846286cb265c035417793b605dc2ce83b706ca10f42e3822d0bc2222441296a5142a0cc44d84a15987e25b465049b18b8e08b42f088810f66234c1bf8383187e323c0b295b886cb276c0bb83b7142a08b42ce843d0b8e178443e887f11124a8495288252d1e288421c89b10b824c1c0688364936308b44d8896d26aa323a50ac3b702ee08b42ce843d0b8e17844448825045a29c450a8c9694e30e6c4b6806b185928865c5896d173910f6641843d06fe08b42ce84db26dd221e4438ddc93b70edc0bb822d0b3a276c50bc5c7123b24742f04a15866e0d224edc22d16ce320c21e91d30f7221fc4ed4177876e05dca7d8d931af2167425f85dd10fe210c62886a5110a3664b138d948a3f059438e851e9427537463f41779426171c59b8d93045205dc6284a13876e3622507c4831779283668689e31bb1282ea8593d718a528262e3843c940f0e8c3a44a03873234f2500c4c10bc927e62cf96b893ef0e745f149f586fe0df46104879845a21e208ec3810b42172c1ce85e111a6047414d49f389722cfa478c8f1262218ca4f8d67f076927be3528d9093d717246bc49e987065b42460c8c12c2d279e5c386a9180d279625f85e493c30dfc647493390fe1ee449949df93962b924adc95b166d276e2ce85e093b312fc44249d790c21ff2010c6c300412756065844f0962274e37d8cfe8fe712fc40c87f329c5274614383a3089e1b0ca7c48198b3a218440c94ea939b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd403887c68883171c22040cd819a2a942318aa914ae28b4564837f0d4a4c1c06087f2954b03342ec85bd18aa2a245168afb16e21a54116896d16ae208425c86c325d90336115839b0bb20334ad08aa4955b37a43618e0c819b0e042d0839b159203345594aa5870216841d889551046048c4308df9076a376208bd2c7164e035c0688116951f0d2c09e834b030a02740e949c3938631cc1aa8c8c93c3118c53649af8e3a1d324d3c5c906ab12e41aa491d89720ee2418c37f15f51f3e2e4891c8e6f166c48e472d82962dca38cc38313c1178e1bf8a548a2316844d3449585560e7cb0d8494853b1bec39b88b5116e2194952829c87530e8ca4c42d3967604ec55242cb813a07242f142c384420eaa02dc05b1b1d069e1eb81a726f10b061ce821d052b16b4b5c405b9a3203a402d8e0a845f03ac40541a788b2123cae9866c80b7016c1608203034e0b0c19583370752382464486a3052a07ac32a822f14ce2ab43e79615050e1b0c36787f9114a0a9415380632c42515a14ac3a9066e0cac1be82cb052a077459189af144d0b2e64a89af14cd0b0e1be8e0919be0e6c9ce881d0e5a322202dc2c105960cdc0d3805b0caa299c56182d314a1016e02d8c152afe2bd202dc2c3066e016c169c39b26aa585440e405b80b63252161cc8519b60b0c4b642cb9c12337c2888c888587207495287b910361cfc1be8c8519b62da41cd828703ba20c4165958e8583069c19c82c0852b0a1c351873f05290b0616082d32a1a0df40b583ad1976207416187190e5b1a8c14384fc85872e5c66582211a650b06169950d0e7e0df4b15801d0e5a2a3c35182c3043a2c0c1438295852a0b0446c94f4858758ac39f8b9715b60a1c2d682c311b20a52396d50d06fa05ac1d68cbb103a1a8c2118c2909f90b4ea86837d0762206c40e92a1254a52141698d310e5a0cdc6829615199634ce72e8a669a0b37c472e8ac28e5b0df4a8683b110364a846988d050e5934c660a95f917093416a86962285a70df4a8683b1103a58ac68282d315ea2c0cb098b689a0b54343968349103a206c950962b0e7e0df42718d311a0a2e12698c4230a222c0a690c69526b51c665c28c7704421c62682cc6d266a2bd4105820d01cb039403080ce8e5b0df43964cbb980237c4682821d158639745b442c58c8e080214ac73f29de0b1414a4a058b4a11da14ad5d105291c6672e8a50834f346438c81a7066e363a0d3c0e928f234846338dcb1ace069c65d898b140a0a1c693c4fd1039348607494791c160e242d48753119e20945028d8e9a2f0044006819e9a0b362c1108c0099ff5a847eb4cfd80a20f92050c00f2a99025e050809700511cb666d8c010e5a377a679cd1723d91c4e08693ba8a2726d438944298e4e144c2a386710851339e0be8a9e869752c43ea8734822f0c7c2be857b042e08541b480f30e6a0d2c08b4c65aa421d8a62ed3530051316e19e8ee485730e4cab44131857204c4a504c41843a26b2614c28716051d56038875497b32f640da81ab1f192f667dc81a921b52a7e05292c0952b533c03e84428fc3029408346b3871653f216bc70507810b1eac28cde855b0e94359428f8996154c99040e981d2363a133c15f066a5702074ce091912099cabb82d701d20a3c5b68227282a571440e87b905590a3ea0a8b6d044e571440e81dd1a320cdc090828f055635420a4c5bd0e1205241ef937281d3099c16b80e9044e2db2074c26705ae337c1cd95c5103a1ee45b680e9055b263cad08df481d30b5c1338d19066e337c1cd95c5103e1ecc40e881b0fee0a1c366957716da077409082c7051e030c0648237055a378c361880b054a03a43bc87e105f20cdc3b791eb04fe237ca06928295130e4cace4a39814e132c08342d784ce0b5cabb8ac52ace1b34a0a8a051036337c1438de30d8628e41a2876f23d528e63b786cd16da378c68c8d5103ba1b0c1558f53101d0b5e1339577158a0b5ca608439030603c44d7834117b126bea6080e1135e0ce468c49af940a26bc40d4a05a73a337a4d7c7f719be378c1cd880a85af0b5c602410b907252cc54f405baaee2b140c194c119be1b340708b6d07360a1c0ee8a051bc61b0c75590cb232603dc07d810b20423e7c06180c900b628e23aac48f09220f7c22d80288d7703843aa42d784ce2a5435d8cde858f1ee4b4d81ef0ad20b1a164c34503a10a3e40187b903e207bc16b82d90ad20a4414782c88eab598c10646a7867a1a9a133c395090a099a35dd5a71bc5099e1338dcc8d6f0a1c4b6953f2bd5191625e86ba84cf3824644845f0e32099c5b68421844e0fca133c76f08be1c6432284211a6606845448c0504ce314c9af895323ad19166448e090d4a1dbc210845f0e320cf44d7822716da1d140f18cfd1a664c1c32280c10d6e170430e86910eaa2e5a4d7c45f08420fcc5b6876f0e8a078c67e8d330c8a1adc30e8691180a1d561d282e323c917061bf87548843382422f8719044210841bf833d135d012e1ca85c129ce012a42bc5ab10ad26be66f82030e5a378a17bc2f729611cb639689ae972b200c5ca4c0d81e22f660528a3703a12e5640e8626968b02941a183c2901b203475f4b418d9a4a2a59fc383065613f4a5a47198e323732552c5db03a128763b78a1c8e331c646c74a9f870e57f254ac21d16d92a3e5b4821d1801) (ReplayFast.packedGroup 6 0x1e746e2414b8746172c0a58f430d89052e0a58e008d8b0e8c2e58737156a31d44788dec8cd7172c6248d851b0e0e3447883571526383c6bd44a98b9630c4254866b08c62a8c5278abf0b3a12fc4b4466b98620e8c2e586c50cd61cdc6f5466b98621b142e5805d0cd51cde2cd860726de22241bf8825102919ae55587371ba512a662484d91b09051e2e58147095219ac3ea81391c1e2c9ca1895bd01ae0344034885f012617840e8888906525aa2335c4a9028e0e8c2e583b70d8a19ac3f98ebf254225c23f9c14b1bc919ae1d185cb00ba1fcc411886111de181c6eb44a98592051c1d185cb076e1b14b3295130bc203ac43f92a5095235d46bb88f11889051e618866b028e0e8c2e5893d12e24a8475f8dd50e6e2aba4b8c81b10fa57143038c78927b051c1d185cb00ba1fcc4118861121f181c6ec47f3ab8a0d2419e8a4a8cd7051c2e5890f1aea19ac3f9490f828e172c4b8887d0c0e179425c8d6e8773243c5fd8bc7170625b440e92a50c662ff46188a3b077212e45f3490f92e6243c164c7d502722c9c06b80d100d2217c04982c8921f3d0c501893d103a208c95288610bca243c2e484b90c0e23bc6fb4a03979627a65bd8bcd00422f0a4b9cc3103360eda4b0cbcb09722f0a49ec39b2b8a0d2419e8a2e8fe7181c6bf45bd8d2a566a27ac11d192d0eee09c84f5164d0d2e2cf86330982522208ec5bd023a03341a583bb044a08ac5678e0f28622e4c5c785bb17210eee5c6821f15fe0e442428ca518220c3c653434b819a04742de8b9d0b96167c0d0834b077625846578b05073a0e0c1a68357254221a410685410f7221fc477454180c2280c0f843bb819a04742de834b173a172c2cf85e110fe4a9431987b90e960eec571893d070625ac2a081f300c202b4067434b973a172c3a585d90ee2167c1c881391c1e50b41a586b9073a0e0c8b483571b7a5ae460945bd823a03342de87f3044a087c6588c3115fd1fce5c68b9b04561fca48ec03512e5242e0b783a08b7b04740668b9d1216338465885cb123a32f478e8889104a16f248ec39d0b9650c42888b06921704746188cb30b96242c444882513963062485ce3f16111fce6188ace823b047464b4631876a2e421ddccb10b3e1e0c1dd45bd9962272c60b43bb995e18cc608425f8b3e166c667411d819a097c08e83b7192a118c5328a3114d229ac52f85c7044a27a208ec5d907a2097c31886c50fe60eec1ce85bd023a2b8c58288f1160d1fce5c68a5b195e30444788cb08c630d2c1dd85cb073a30640a5837f0fe6333a2deca6914d627e452243bb973628c45cc8b750b3e0eea1a5cb8d0b960d2a12fc9e10bb2097c1e8c19b1479097e2ec95a107a217642de8a890d5e0e4c3b78761062a5684a1682e51966265c5ce825f148a298c1b5c37f0c61097e2e58133253a036c12f86071239097e2e5887d11124a8441288692d1e242c1068157181e038412f872119b1097ea25832306d6097c62e46318b3646121e8c3d10c62336c48e85cb0c0e22244128cc1023a3412318cb8d1952337c2e5863087a3179443e887f11124a843dc882519be32ec4348cc107a234164e58ae299bf296c6088ca91c5e2bfa66dcb9909722e42660c9cb1489303e4e58c0e99770ee451840278b3e009a1a5cca9196258e41ab40cd869603346594c9594b605dc6524c298e4e49e259ac6172be504d61718647026a084cac1810686970d2c0668cf88ffb21243fe49b7936e2cd2548ca91166926de5958ae9136e2cb2548cb331656008457447ff8ffe15dc8c944a995322a447108a4686970334254834a95eb37747018c8300423812254c72d1a5e17646bc84a90e4e362438e876f1b261b3457a484990c2212494f85dc8f571eac691434b819a0d2c54d846303362cda3e7c6c31af10d2e066834b0f9e2a6c11485c90b421764ad085e110fe1ee46c18e2f18a11f3e1a580cd0f9e2a6a4c8c5c9096a17723e7c2291b2a364c1a78c50869735e4066c34b019a325a1a5c0cd0bb21dbc4c887cf185234341a58a23163130a63e78991019a30a24d7c333135d30a632a8b18932303343e789911a1a30a462a8b18985330a41168a7e985317241cd814b1a3d26462318a7e8f9f0e0411585a1073626440668d0c86ab17241c0822b0b420d521a5c5c91a12347c258888518590336066834b0f9e045c58447cf8f9e27821a5c7cf13c21cb4115834a8f9f066c584822b0f9e1cb41a5d6a5181a06141a5809d027a331c0e885c906522612606c727005e328438e8cd88f9f066c3e78b08923b298c666891d19811f3e536822b0b421f3c6634b4d866232824f9c9bd13e50f165ae84b9169903362ec80cd022e1cb43b783c516e22c942548b670e4e1c743668b5715eb1b0c94943c5819a1cb42d0822b09522a947018d4d078a208c43083b51bb92a96115839b0b8e1442254c34b293a0da41af84a8944b320c38e8c3e942f371c38e8d3c8e5b53041a0818308723032066c0cd0e59270e25885dc8fe7166c9b7472d8e5a118c50b472d8336592c4e187f32c96270c116872c93870e6c11583b1103a4a942d0936f138617246f388751bd1285e50b8a2d1e862aa45598acb0b762af250bc1eb0456289450b8aa88e5b29541cd872c94ab17245ab4a2b845614423f9c7f314552896553876714a91fce50d8a25004228a23e3c4cb01e6)) (q (ReplayFast.packedGroup 6 0x1774424887f115a1ee442d86df27b213ac34a80c10f390e1e066838703ba32cc2b494b1293a03841cb89eb1af234bc6c98c5109720aac36182870ffd15a665986cd13d60e1c0ee8d791b0634bc6c98c511b1204a41cf82ab09721b0c14384d30bba21f443f8883109a203c42d88a90aee3c7c27586e10946132c2048d5e87a30f44a6080e1166e29545ab8afb16e22c24153c28709720e6c36187fd054d0f4659b80cd06fa5a9452a8b5716e22c9425c832b075a0c96a43882282ef0afc0bb42a988c6177c54d4087857e021c0bb423593e61df2043c087057e03320b4c9d91bcd047660382350d4a040c92b408782d2021ca188c31023a302c5f1811d139908d660384bf17c1021e043811d0fe62f3a111cd172d324cb406f4169823a2e2a09cc34b15d5047608e80870272066c1128d9518a235b41878d788273021c1128223023a30c454d411d91e2021e09c8235064a0afc06682a902d21f54043811d2d5a21fc44492a5104a25b45e6863317950c960b488ee85530afc0668169000e04e426480870a2a283a11ace0f000d05a600381391c1e05a42d0859f05520afc08e88fd0f7a25b440d92a11d7e2d520b4c139000e383c15f80870b8e1784444882510fe1ee408e83a3053605a443e951301ce038c07582a90272138400381a1064a0e8c15f800703422bbcb3b823503e207cc4ab891c864b25b440a42a9864a0afc00381391c1e577c34a84c90e120e4c08e83a303be050404385150ad216844be83d1050e25b41bf86b71036203c12082a887a3033c5734325857e001c09c8e0f099204741d184e1010e171c28a81a12a26178414d80e310fa21fc444816f25421ee4412832512da2c6c1e8969b01921e9a192c0070272383c26489bb15cd04e615f80870b8e033408e89290272052c2f08889104a58f419241399252001c4ce82bf023a0e8c4948851010e171c00385e1053621fc444816f254a20944db813909ce0eec3d5896d131926de4de896d136d26f657c8af113362ba24ced55b16bd24a64288007186224a415f8087023a171c06685e110fa4a844ce4325864a2f32428c2bf010e03344288e4b1112209408e88ef12da2f3a477c2bf019a2e2a428c2bf11de16840438e4b023a0e8c444882512da2142477c2bf023a0e8c2d088ef2a2526ee15f8087023a0e8c2d0829b02de544c0758c348a83230c46692a10f1215024cacd87019e34b24becb1b019e2cba3d3c20d04160184084812b0f4e1dcc4be816f132915061058235a5421cfc0ef820d046a1502365c39d0d9622224d9cc7f0f6232024acc95918d5263661e899b186d0eee1a083ba92e7167c2cd8c7a92e30fcc604495b897235e247bc37f23090d3e6bf834f1add163e2c783b08f7b167c2d08af8864b2f143de8b7a85d30ba419248e592b635b2003c2bf000d0f4658d83d1185d1a0e1c595b52d351a062659378878b166c1e245e3881e48aa271cdd502462d4a1e8c38b0b4207c21dec6810d060bf20bbc0cd000e05dc52183a1844a2a6a0bbc22d044617641e8817717810b261c589ba819f4cc40b792a110fa5ab42b283a0804f2fd43198b80800f021c2e384f5019a0ef401385e3019e0e6cb2583b11036207441192a10f724a94430870d0592077c9c48ebf0416039c0b484e311ee28a40038ac689c70e6cb2583b110462184386881d0f722ac439f859f2d72138c2a08a1a85930b2451f40cf943e28d454b88e5019e2a622f1c0270bc521ee25a8d748bc7178c2cf85a10faa23f457c83a32cc65a3a2f1ca0710f5009e4b989710746171c4c680271e8626ca013c5c70b364dbc01385e293672aec55c89f91499263654b8a471532167c3c1863292e725c47a183a31b2e4a8443e881b140e1c342cf966512da31ea4b8c87b1e86052a43dd6ad10fe222495288252c7a2f2c5bd863317990ef604385150bb21dbc43d83bc92d3027453d493d97de1b0c60448f1843e089459b48ef81d631ca428d51301d635e240ac8fd0746172ca8985e1053603ac43f8b2b1aee26343dc96770a811fce1158ae08fab167c2d08ade8f3b0f24984477d937a2d1a39bc59f0b3637da362c4bf13650b2650c8a2f10ea29020a5c59f0b362fda043c4f5019a021c0a5822d044a08ac1648bfb14762b647079431072230c45f88bdb10a22ff2164c14b0456089436282c915b91b160a586c5044a08ac1648adf15ae08ac112802115991b160a58973093b08ac1128ae08297052c5e58d85043e0b24599414b82962f1c111821f15262cbc7079431072230c46bd8d6510a2361a0a5c14b13d2087c54882c98722121416483b68297052c10f8973166d052e6d7897315a6168424e85d91786258436185dd110622a40a580230e562dea0a5c0a5068a0e4c36f86e10d2a19e433e806515d61534265844903ae4f6cad59248819f16841d185cb0536544c2f0806101c621fc9528875019d021e0a580cd09ea021c36287370efa16844b580eb1bcd1df65a98ebf2542206c4b68af68e6f13d402e83a30b9614445ab46c58296033427a80870d8a2ccc2d083a32a2603ac6ba46c589ea12a40a5466b924235e2254cd7907733afc25c92e88297033427a808702960e6c3be851115c1052e0668bce828f167c2cd8dd6810f0ee42ec814709521dc4335814b164e50c406086b922d21b147008c7f010e370a362c7b11902) (q (ReplayFast.packedGroup 6 0x59c401a8109025602b4005438986aa05546048389097205545f74389871215d60aa8b8a87131794444882506920ce41c44429910622a4036422f874610a44eb822e8a7b50cca9b86b28a230e7443944db81821f82258c4b9161d12765d48b7717460fcc568443d82aa2b7456a87e313c90cb60aa832c886f0e6c31889788853172421b43c58b92270a1c4c889104a25b427a436b82aa2b821aac15509390c6e18d8155010e0d541b5838911f636bc47985e087130e242e5839d14560f141e1c37d23090e260aa8ae101462fe21b5c08706360dac67a84b919e10dae0aa836b0b420e048c2832c86d7021c5888ae506d62b421aac49d06aa087c4b04355893a25da196c08717590c6e0aa83550bca2224412887f0f72021c18d832d11d90c6e0438cf90bb21dbc0aa835520ae17944448825010e13d44b6831a86ab127459b821f179d0d2e0438cf719ea0d2c60e432d82aa265cb0f431d863a3582183c32f0e3a19ba17cc44f13a5060e2d0822b13e105a6a5d881a82ab05a418b832d1b120cb418382f902aa05a418b849b06aa530421c8183141203c426d8131005202741e183290712239a1aacd3718722c841158520865b0be40aa80cd06aa171c2cf8d6d065a35e21aac355019a0be4115871086ab05a417c80cd0b3e126c21e838701190cb625888f4860f0c1c17c815502d20c5c24d8b67019a320c6e389d51bb90be60b48317065a36240aa816909360c5c19687eb05f2021c4088355298210e40c18a0901e2136c0988029013a0f0c19488d3071308ac5b34355810e34dc6748c3916421d1c19c822b1dc90cb60b482f9065a2d14697432d865a171c17c815502d208ac1aa94c10872060c0788131005202741e18329130a392c1cd894b13150d562d08d3d187e2414b56432d8b8e05540b4849b010e2d2c58c859d0f790be61838169062e0be46c44317a96203cc078831706a90be618382f902aa05a4066832d04560e2440e88230f72218494d811906aa28244438dc686ab06142a3846106a90cb624d81e516ce2dcc2eb949d030a151c26a94b106aa1d142dc894506be165c07884291aba1d92183c32d18a20cb421e8511019603341c585a103ba0aac2e3899f1af232cc197871d0962113c1cf82870bba21f443f88811012219440788430f0a0c1c2ba874108e61ce4127963b07da1a7a288c32d02aa35b221ec16909362cda196c2f90a2a1c9c19682f902aa05a424d808716962c642ce87a6871308ac243415582d219540668b4502aa144421e8cd907121cfc5b38d4d190653fc0ee86b6887b05a40668b4502aa10f43be8d45187e00846a9443d8efa32820aac16902aa10f470285118bae06142a384d50a7a50041aa89372b9910f60aa86550a2a1c9c5b98d550e3a00bc1158d9482ab055421e432d845608e20aac1690bb20cb4288876f02aa3622288c32d0d9a176428a87270ede364c6bc85111a5d0cb60b486cd0caa17643b7832d02aa015c5b3822b22d905563a285b703ca0552196c6cd0a2a1c9c2ec876f065a2a945b88b570a231b0c38e9292887b05a465987450b6e19540f285d90ede10f466c81558bae52740c2854709aa14f4a00934d06be19c40aa443d8a2a30341158b0886ab135417b432d964a354c1aa8d44864b311c6b780211afd0c3e08c830a82d305a41878d8282d316ec192843d03f6282432a879d065a31cc0b48de8865b10f42cd80cd03f6282432a851109620cb42ee888311521cac706479d98d637446dc80211b9d10f632a81fb087a33622ddc30f064a03340fd865518a604642cd8d891ada1fcc6bc430f864a19542dd879d1bf631f46ec830f1b8116ee19280cd0caa16ec3ce851118e516ee2dd8325019a07ec32a879d14120e6c2cd87fd0f5602346f447ab8b361eaa3fec08d1ba11fce4209303105116ee19281fb0caa1e7421e8cc3197216ec66b443d998e32fc21e8ce48f3b0c9432a870d810e176450e4511991e0cb4635432b850e0df41958b950c4e259c40e86f30fda55bc4e340a3abea1ee443f891501450f4637f879c870f0e6c58443258e1a4aec2e283d1070e0c946688d8307361442386c3d1070e0c943868d83293a0e5c6ec85c90a211c366c196a5141214421e8cb61070f0c942cd80cd07a257d43dc881d10fe0e1c3f9870d019a166c40a87fd257617142f04387864a0f4406695f50f722074b00859b0ffe20541c38d94902b541c066848714291ffe06695f50f7221fc2cd8a090bc11ff62438c9d12da30e21e8c3d116ce2cdca4e8397019a0c941be8a550b3626921e8c325010e1c3443f88890f72209457d88ed12da2c22192c3250456360c1e89661064a08ac3f9c0871ada314467c943313d635e43dc84b110fe17723eac71d16490c961e89661064a4aec2e2808716321ef65a58afb166e2d5c58487ab89621774444882516250c961e8966114aa021c1928b188f4f171c192cb4b15f62c9459b8b5716120cac25883250c4d0f4649683d08f3b0cbcb03477d865e22e22b4cc7d1bb237e40108dfa87a315a406683d1045632cc3be8d832a0e08ac0948d95062236223bec0cd123608ac6c181dd1b2a34bc628873f290a1ade1cf82ab11c515de6ca8d791b260084628456987a208ac1c344eb85560cbc0854387819a0e1c95d94c12a0e161c0708cb313d635e46c18d931b1212e409486c309a6) (ReplayFast.packedGroup 6 0x1cf42ce837f1332089419c9511104621844918de4800b16741bf89990e7a346a000c0f9001601340888515004205540d08087029600d418594dd119a233c43088251246121c18d81d50d7a02945f286f9054e43347d080010f5a001218dc18b17650c2e1bf8339061607545fb86bd0dfe44748aa83430a9a2eec5e995d726da0a9a185c17f031201a459d8bf70d7a1bfc88e81c722a9052e005804d02220554196814b29ba232440280a50636075418586fb064a2bac2a68a9f03a6209c5da4325847a2f92185c0f9010e002c088831b03aa1af4026814b0d520084185431b810e05540058111009a03e4196814b29ba233c41286a906fe00840bf818b031201a459d86bd061604745da430b8bb21be40fec6b91945052e19680f900160134088802102aa021c2ec830b0296075609d854709aa07f48bd81d503a60d84068809305950c2e0aa80f9065a002c02681110042021c2ec817f031201a459d814b97ee1af437f814a854f12ec2f2403597565374466886100690a7e31694dc84e312ec2ce83cb10ce15bc23740f9809a03e42ce88f681f3002c62993070222030408c94db009a00840aa809b17f20a6c5ea409b98a64c1c1f880932a16034442f812d29b6142c2a6809b07ee110c22380f904e224c214dc59d09760f2c14d887f0bba15bc2b6829e8537210c42d8572809b0444010800b009a021c0aa802104be2f8c11285cb06fe56f414d8109873a0894084429b9a0e0d5c681404d8276151c87a917b009a034427b885f08c1097e0058021046b536c386422f8d5604720c1c5c71349052e35c8c070ee21a94947412b8f7e294a08ec3992d69044608e81550042002c08894db027645ec0959693010e21c40a581830f0653720c1c39d29b60dfc4d28d1e8297536c6e886c11a11051e6e786a31ba104760438021022221b40aa800b11ee5a4c43785e110fe047442d8c5302322ffc5d6882917f104e63548e00825703046058be329ba1aa446588471b322fba08ec87f254a302ca6e88ff10d62e8a088c22500160554b4980210bb2044409d94db22f61db435c811d181204ac2a9813882571a8c936411d823a2f82088c22502aa0084095886f06362334430811082570084386800a822304444378bdf078a2faa088d6930d8a1772056c0870535009eb0f8c228043002c0438e5d18aa009cb328021015a30746228c4f188e52144668861076a3132056c0210016315472e80272cca05546d78087030602b411a8783290902b65e6812b1b2100860058027004231546278087183a311462684b904bd0086010800b18aa3974013966502aa36bc273812d0232037406d85bf010e052c0888147045e08d438094851192217412f84f107925b24246845b08b200a435a809300f218f42228aeb015a21ea12fc00b1cba009c0a381551b5e06ca11accf506aa33c2117c4ad09962bac0d9834a829700840138155001636bc242836309ce04b406e8c5501b6397451c834f15d612b41a581110366051e1928ca8822359946c88d77045e32c2010c00b18aa009c0aa8b7b179a2f0c5c680211795009e005848506c60dec273812d01ba315406d8e5d0222009c2e5839d028e25cc11a814a828f12141b1837b09ce04b406e8c5501b639741ce85cb028e1aec0a5c34f095a4dc20a3c737028e017412f40278222002c273811918aa39740aa80870296009c5bb875f1711009e0aa800b1cba31540a58111090a0dec0138bed180e269c5cd4027810e009c20f8429119a1c0443084372b610446112800b18aa39740aa808702222ddc5c38b7f17122e042e484b90365044600581551cba3154112814b090a0d8c1bd84e7025a046406e80db010e0c2c07082a7004e107c214870106720442214cba9174a0d5601084f4854f08945f68c0717361724153430b82aa08940a5808714720d3c57584ad06aa009c46688610616107e5fa8be500422e4a1aacbed180e2fdc5cd85c908524daa185d36b0ada17241858ba4869f4d4c53d8106804f021c3198751004e1c045d4431b981218cc605421f814e11220c1cd81069e311a005c1831b26060c4ad83550306087c18d85a1001603843e18389874632ca1b5c10d02a5087e18d821f06ab05540c18bce8637060c59b428fa49647fc23690388307060c005828f07110a6e3038c24851f08ac1ce83810b9608d6070951c826305f4098418380160d541b580e10b960e7410692a11036021cb0f8b188213172c4d240619abe12d46bc40359746248c5d2400b8016364c0308035001604245748c110b422484622410980c200d40058108825735dcad38cb0821332ccad38d78815b130425c8d5680c300d410f800b166d00d60058155179d002e01a83550636021c030800b0b4216745868511046a1792005c00b00c3055403080ad170e25c45ef40ad82aa02b45be84bf12661792056c061010e055424e83f302aa2f5c19c818280c3021c0aa843d093900d61aa831b010e0e241ce800b0b3e168401a8af7162e2dbc36585e5095a018459c80a707ae154c333844b0cf20ce4b0f881f0f0a1cec379828f2d761ac420f40618b4212d45a940358016168401a80610a22179425c8aee80c3002c2d086cb0bca12e45ab4035810e277c411886109621792005c4e10b961784444882510fe1ee41ce829b12d606844e583c300c2021c4ef893f2536)))) (q (q (ReplayFast.packedGroup 6 0x25e04b805d019a001c0008a2d0b42028c54d839b14ae25b441189550306218408c8ac12baa2a744c88ab28147025c0008a2d00ba03340518abc812f017406680970002001c0c1864704022b0204bc05d019a025c0008abd290a233c4128a9b12da295a04bc05d000e055407c405d80ba2fbc0008177175a290c5e78c09132e0df4180405d8002017453684f5198e025c58485a124ea1ee443f83b519c5025e02e8cc7000229b427a85cb000e32cc12b836519b2208c430860719a2025c1a685e480bb01742d083a30b9600040bb82c313063b4468642c395922484559405d80ba2dc41dc8b5680bb00040bb83c306360e841db805d000e0e8c2e5837d06ca0cdc41182c310c203ac6ee8de7012e28046cf409781b6132c04b431b800205dc18d83b700ba0e8c2e5837d06ca0cdc41182c310c203ac48743b780020eda18dcd830b360c6a1e1c3a10786017668e805d1a190f0e0008257076f2b2402e8ab2874312a46c94301897221e20a2cad916022d3c4068af2812f1a0422d95d50a8a0f5c1808097108a05120d3c4cb034d02de05b811487131f545b3429f87960a7a1c3cc5514450d5ead38d0a869f264c6bc432bab4e3492192c7db26660ea2167ca6f059e2572109c71d1a5d01e699c8f8500f2084a167c121024e2cb2156c2a9045a033415689ab070e01ac411886119362d5a156c2a9019a26ac5b842a9819a060e0c1800115922acc2cf85c7097223d20c1c007000203e40c18001153628b419c967f1c95060e0c181b380022a6a0c1c0010bbd04d6242835f09ce036c09a411198aa001a07ccc551595001e00080d702222a6c00080d701f20edc560800714fe0df4554859d073a060a088c00101ae0e8407cc00101ae2a6c00080d71552000406b83b71582167400080d7069e03e41be800101ae0c9453640f98002035c1a782a9059e290c00083b701ae03e41568aa315422a9c2e3811103650ab600080d7076e11040888389159503e6000835706fa035c07c8177076e4c1ca858a2101a20ab4220811114da1774444882511164e72167c00101ae0d3c1548a4300020d5c06b85d905c60cac4f08aa914ae2b2cb52876d0d720a1c354847512a23d1446c82ce871306cc4428a4c86ab4f54560432b80020d5c17183b701ae4c1c62980c102320d545328a4f06562a1a1aac00105c605dc1db80d70bb20d521abc0d715350d563b7834707f64f54af0434f82ee033451942a980020aa21a6c4b5097232d21a5ccb3073e34ba196c71d0e710c961cd8182863732cc3358d9286170c7c3cf42fb8b721434481850885bb0e6cb0f92c929fd0b0e112963e854f16dc3aa42a58b46191214dc8d5211109c61cd82a484bf0e74161423d8b4a0b7211ac22711bd07f62d294ae823b0df408e41e78b4e564a0eac37d1491051e10e939882231f941664109873a0e2207cc95f0599035e0d08462819f079c43b409b899a0bea043c3ed0c4101363528146806b24f45ce40219a2e0742005c10d033d00060008c510016008401a813b22f6035c043804d09ed021e04381550042000407c800b006a536c04d9647027645ec06785e110fe4a94a6e8bcd132a04c4034809306860b4a04dd647178233bc6b585cb0c4900d601a85d901f2000404388930d7a1dc48b84035821200040109669001603e40aa808718a64c1c08c80c10222026c01a85cb0bc221fc421885b03fa35fc0ea8d5883fb0a6c6ad8ced0d4a12fc37f959e8223002c01080012cd203e40aa8087019e178443e887f2542216c6c18c53023233e44148605178d042600580f9000200840aa8087178233bc6b185cb070a0d5c3868d6a81f30004010800b02aa021c2ec80f90e9604243548111046a013435e889303f908d657594dd1196211c46688610d5209c425d88851032172c0608b3b178904460aa800101f2042408880cf0e96008404386b90e9617643b886a913b249b467a85530df61af49474111819e5924575410981f200040108155010e17640848aeb19de1bec3a58d690d721dc4351926d2c624a3a084ccef047a358207cc0010042021c2ec80f90222042435c8771015a49b42a3814a8213044407c80010042002c0aa94db18a64c1c04d81190182042457541d58b3a12ec2ee887f10861a946cc8d6e82230004010800b046a35aa07cc111010e05540058021000203e42ec825f0d721dc4056926d0aa6052e35e8893251d044604381550016008400080f915d63654a6d8c53260e046406081098536360a07cc5d9178233bc6b58d650096536c62993072cd2358c08c83f11052024c42c88090f6a348c2ed834304b22a7c5108285010210ac2ab40cf8b8e172c5e340ad8d5227ba01acbc505362efa013c9d11ae1000607c80010042002c0438027015a167411285cb006a22744114035806a021c9fb839d044a172c6158357069a3094950813b22f621a40ab81d5184e033c60d88e702620ca4034809305a502b661086c118d1009e00580f900020084a6d81090b3a0f0c010800101f2002ca6d81090b3a314c98380c102320e7411285cb010e02b4612811110fe222404d884310b6209461392d90de6271c34a8d99004d042604389f51842318c2cd81088223021c612829b183d03e60008574809b04ec87a81d522f60f6c068885e806b0e74112961e800b062c9604001809a021c07c8001000a) (ReplayFast.packedGroup 6 0x1de205863b0cc2017c0188e831d020244367938d04a6434c13293bd073e173404580770f220a1c98a934728ce09142698579070a0aac40b409188161e3c0484171a202446431a8231288a404c24f82430fa605c488e86410d0a5454332911b005e1a2437383d282e3511480982430fae227c31a911504f24ae427f845f0cc6590c88d874b0d5905562da817081cb03941054147873a1a8c14386d109fa1fe2095c5b10ce9016e00082dd00b604ac0748d1316c637f419c92e7119e20943138cd28257016c16e812b16ce051c2d987251a2a33647018da9074237720a3d4831a2a244c19c81dd0e8e0dfc1da82870c4e206c0a394430e7e38120a3cd4b02d6351a095c05b05ba34545b38bff0672051c40d87f71c0633643688ddc80b7000402d810b8216520c16e872702aa0754095832f099e155430187248257520cb528a53103e1e1441088a90baa16bc0ed8725095a133410f83070d4a04acab18d9e860f34f41838d9c843f0ce43ea866f16790756a41831b29060dcc2a885af0e4a4ce41b241558216520c39383731a3a07540aa85b30e4a4ce410f41d58216520c39383730aa216bc392933919d634341a68d0082ab055468f410b85ba0ee41e18339078a07541fb8bf91072042c431835114b10fde19c85510b5e2fbc0958be3099a4fa40ed85ff0b0a161c1848bd50cfa12dc8df827f248504ae1bf85ab0966032c352844f08e6212c41287f50255075619c837f073a173c10e8a81135a1e840ab81d51a922a7c2aa8da50cfa23a438a83432bb6445a0eac339028e20743dc85cf06fe08743d08157105a03842a881d5099a02944ba810683ab15440ea43c595c20e74529881b0fee2d5c3688b0887870b7458c8bad073a173c10e87772c6a571440d881d25421ee49b3820b01c2055c6758d09099a0f0c68885a709b65a6a1e1c551153d0ee616e8c091a3a2dc419c821d1bce203467143b78e4e1e4a16ec001078637fc1e182dd1c0a0b741db83c3078a520c3a385d5077216b404643c59c0a0ce45b392e7119e20940a38bfe87730ce4046816b0b522d641dc8b428787000416e83c51c160f141db82dd0786520c2ea8b730ed24f241fb43c3878a0f0c1db833906fa0b7420f8429099a133c0ee8c0b0ed237a46e88db3073a173c10e81471d7216ac22788e90f42207428b879a8853302c3b4821d0bfe26b42a88dfa883f0f1416e8b72878b00041e28c8887ff00045b643c5876e0ce416e876915f64b9c46488cf10ba209441c814717163bec1e243c39c060f0c16e8e0c87ef35542758dfa87870edc16e83c307b7000402d43c396e24b9c464885d1072233c41283c312260f1619c837d273a33421e1c33916e24b9c4678825028e30221dbc2dd1a3e34540008d191a3a0b7458c83b72906244c0aa43b7876e12b426684cf07861af41e28ba7174a2e8c5d086a1089e26a21e2c21d184a1be48b885f522a90f0e2d68383034213845bb8c21073a173c10e8541087d0ede3b483b6877313340ed43b78bfe154435e8bad1a220874a4a43b59992335c5088c9c860308741ce838118c9087e6758c970d9a3404686871d0d86513a0eac33906fa07545ce85cf043a1e841808c0c83ab0ce41be81d510362084950884d1152087c2e7821d0eee1d8c3d083011a89087e5f78be3006a173403694a3089e12cc2518bd50cf20fac267821e874301b4a3d81d486cb380c6d88d531bce0d3638e8792865f0cbc592811d16c10cbe19781d5194213ac668432f903a207c42d8785107235241838da48637380c6a98df909d62dc216ec2dd18590c261eb93c30eae142216ec00101d216cc16e837329061c94184855119062bec61f84eb18f90c2699c8c7319061c9c62f8a250f250b765c5800106fa03a416e855119062bec2e78339043a2a043d08c3f0603055c54f42dd990631f46208afa858b0b145d386f917550b1637d89408587250c37988910dda499a156d4f318bd0aa63528bc0853f33fc14f9243082a482214fc4192ce9097600086bd19e5095e0008dac847b174c2a58b0a845f0df4117422d8b020eb2115c5a5053d08a62828284844b0aac19788010f6904761e8949b0239080637f9277039a47b20fec5cf03be1cfc50241b38002382a0c1c001180905de0008c8882ab34444d78cea826b4e9411e41119b7a1a8c3508c6281f3038440540d7800257b2066c6a30d42310a051c2ab065e0c2202ec0011b1d001e6b98001819a001c000805d014608b4112822b145a290c56081110336139c1629507159629fc08c8abd1516222c0fe40cd80020174051822d044a0aa452140a380ba028c11481b28147028c3a585771965028e6ca8111166d01863a288c080bb028c07c806100ba0334584825d198d028e07c80d700c201740668ce31966331c64d8889104a31542438a1505c6028a07cc00100c229b2051c06100ba033467283ff19a1025e162813480c3055402e80cd01f2025c1ff859f02ee028c16e859f01ae27ac59b8d8924ea241c3dc80612d1505de6c1847916c105560aa80f90b3e1d2c04b80d700ba03342bb89b110462184b5682c515e9055602e80cd012e03e41ff874b0ad103e604b805d019a03e40aa837d136220743dc927516ae2dc41cd830082ab01740668b3713d63b42051c0cd1356028a07cc09701ae176462a876d155a55d2051c2ad166d)) (q (ReplayFast.packedGroup 6 0x36ca044c3730baa16d41f881370e6a18da016c0a50cfa014c1b994830d9a17540f2802d26c64afc10c94b102f60da41b78727054a1da42d9868d03f6076c9e78107038e070403880b701110a96949873324e6071c8f541fb820602940d087690bea49c439787331fce40fc93791d10eae09cc934927d231d00b6366867d00a607ec2d980f1014a0dcca4185d5144203dc07e85fd2a0a4f3c3939339005a1b640448a37068a074418f956b0eae10b439991e08113016c6af402d8342489492c8fdd20761ccc01691c50112071c87441fb8ed21dec35c928b0db229820b4cddd141a37a202fcb5707da2cf200dc01b00be3342030d3070ed1017e0b484cd00be025c65980cf00c229b46638cd9196e2c2425b83ed0cfa089cb584169998e017c1668cbf089e018466c80cf196e0fb425b8cb30cfa05a41cb96a500f20b8c58482272d6205d689b85f5227d05a6659833d00c233640678cb707da12dc2e6816916120e041138c0d075e0e9440d84a5257d05a619e82e31e8630646508c97078e05940b440cf8baa238205dc4cf0ab90186659805f00360184166865d14c50186030854319a10186095806119a232fc05d8b0908423062030d10319a1006e02f8a6d00c232cc00d8cd92a0e5a9417896a508e22bf2030c01b19b2541c270805f031e01846508ce502ea325a030c18f0b6a17543a28c552c2e01849838897019d077611383810de9006e66384d31966006c0ee84cf03f6133c02f845f059a32dc67283cb09ae38b458441fb889e253435088cb108e0a9465b41dd8036117c22784b30b4617342698cb303ba1d2c350847f0d723c6a0eeccb309a6173400d84b300be117c16681dd0a2a138467281fb1612006421c80f322ea4d8c21d850b2b0656ec65087270aba094c198871d04fe47220eec1dd044e263c74b8e2683f7339458485b318a64c1c5418119183203043f78c96803732cc2ea81fb042e006c95f41fb86be0e5c1d281fb197e328424282f1866214a458441fb80be29b200dc05f14da32cc65f877b02ae1da419e801b16120e0411395c0816f596c05b82f080bf0c5c663834d0a9652740fd8cb302560e5c5848cbf14ee017c65b434d998e0c5c1b9834d197e12cc22785e5196e133c3928555014e533c8ba85b307922c241f78ce48bcb331c65f8cd909c2520c20283cb07da4ce42028cd919421c9c33e871d246a22848fc434d99b2331c1b985d50fb24ce465b84b707da179218bc6050c0e33441b994830aa20c5c99c87271942331c1a68cd88c0f32dc302c5d5099e1c3c66845e599b2520c65084cd0e4e4e5a238cb4d0a51017e1c0845f00be0b3411395b280bf520c1e58471194220ec45b83330cfa017c4198cd90bca325a238c843198e11c40658c188bcb152c54745e1873a55522efc4cd0bed10f6074843c817307949a785970d2602e22eed2a72a89176e30595ca809b256402689c51b9d176657686a31691175e4d18b7d0d462f822e5c9e717bd172657b89c9168d10c616f84c50861171e37c843c8b7f2f6488d45bba28e3f740d490e88b4300bc7fe81b523d1167e8b28ff7036a478a2cec45b09870cf402e446f8932130a01cc24900710b2e16e846f043a13c20e1c1c30595166e0008581870652aa2bcc9c7072a50ac98345778e8a5a1caef81148aeb1d141c9934f074a17540f285b30566187430a86910d261c8cb4395df022a0cfc1904573834207ac37e42a7899a0a9a000c0012a1915b6000960286bb00041ae42c780020b1a074c00101d10b3600082cc8ad300044ff437580020dd22a9c00128f1151e00094368a8b0004a0a45418002253a28bc00114a114460008c148a1b00045cb45098002299a27fc00119b9130e00084c289fb00044fd44f78002381a27ac0011b9513c60008b6a89b700046da44cb8002327a260c001164512fe0008d38897700046a744b9800236ea25ac00117e512c60008ab6895300046be449f8002332a24ec0011be5125e0008b62891b000456d448780022f7223cc001176d11d60008bc888e70004600446f80023632232c0011acd118e0008a7888c30004687445b80022b12223c001158511060008a26887f000461d443d8002321a21bc001170910ce0008c6c8857000463344298002312a20fc00119090fde0008c7687a7000459843c580022c521e1c00116b50ee60008de0876b00046ef439f80022d421c2c0011a7d0d960008b0286a30004656432f80023722192c00116d10c6e0008df0860f00045f442dd8002300a155c0011c1109e60008daa82632cec09d81310aa203442ed896903a509960a087090a1901be03e806f0889094e22285f5088d087e00082cd044e086caa78bc109662f2a103cb3304422b720eac3ed096e48920b8d0c32dc644d2048d21f1f0a438a047c5d10649022e2a485d308c9021e3cf810680ef04b41b9806880bf12dc043404787c6226c0238f6a80633e448808031220e198402f808b2755017e7c89101220e0a1403b910f00be022e1428f912202441c03b910f0c8210142079113288a03f40b89013209e1204077808f2235017e3308f9100be44040188e831d02022c3c8878f268e1b3c12990d3073e024482780fd2226125c88d953b223218d49c5824527ce0aacb0d87f8812319847c8910100621bac4f6911b222654ec219817080ef102c03b82072319) (q (ReplayFast.packedGroup 6 0x3f3a0e2cfc5081e47d20c0d28b25061b6492d417b81d21dc4396872706ba1b3406b929282df1f3c659416d8212083a0b5c4f109fe0c041dc4065a97a0f8c95b806482cb016c44941418b621654a618587297d04ae2bf9364823f152c085cb3300ee2d9205dc69507e9025e1108d9280ef012405b8077088e047c16684cd18aa025c08e8a3e80ef012403b80bb064a126c23940bb80ee01242a880bb0936536c72e8f4316762fac60393e917be2e1c68e80c1095a0be205dc0490aa201dc28a8add16a6520c1b980cf1aa64ce40958b3880ef02dc02485150406047405d85b329b6154408584c902820994aef87090b0a143c0ed8165298e10d49728d1703a5012603b8b710092338c64683031bcd047e05b8a288093302415580490baa047c6d88165899e04c62aa8316823f3024155804900ee145408594830a2a1c9c20283732672379c1f68d5306661c741a291ba80930aac6048df9159201240ee815702ca260448b40778556047c09881eb016e05ac2aa8df902da4c1c6298077181105b626981eb016e03cc68e816d02de520c6a989af1c1905be5c38bd1180e08ac5ef416d8caa139c1878c0682d70b3451f877b027b31543b44131823e0aac0f580b7181226fc3b4930718a601dc178412b8e3a0eda08fc1eb016e077c2e780bb023a03cc62a8c531a3a04646e78df906720df426986ff0b46379c96c844f10b2218c409878b06b60b6208ece0d16e202ec2e7839d01e6347419c811d023e04c46a9816f0e3a0a7208fc3831a3a0ce408f839d02d60e740888f3c823f347437d84cd090a397427393e906c20d7c35e8119039615540e681c1062208947dd8da1238e354c2078321115646e208ec0f31a3a0b3426684e727d204641888ab90a025b2434a8f3c81e7316406cc19b059902ee2e781df064a111c07484f70e7e0e0c05d92c72862383c2cc832f063611dc22783b4817703a427b83830ee213f468e83390df602ec18d825d0d7a134c188874d0b4a266c08f81fd040249dc38b871b1192139c0e3885d065e43fc274845308a205b41e740bb81d213dc1ce8e5d065e540c20f40b780922dc405b8c5302321a9c60440b798121c6448840719a3a049c5ae404980e202dc02483a50c462dc2024c071016e01246a98b7102ca0cc40d08df90e3a0e54a8585150e4e3d0c3008d1d068e1cd4a5c91d521ba418440489010bea56ec45a91c923760dd439c40b78ed20cf403880490342145405b80d91aa61c7493c91ef068e2dc421d8f430175036628a8b7101b226fa05bc5150e4e0e9448b8403062646f48eb80b701b310ec17180ba816f2d4c5ae83ed019e2ce2038c04903421454192831b01d2130c3b88f4305c613dc68e8d53068e1bec0384049855602dc1d28b710092188c68e89e31c1902de2698d5308fa32341bf83311bce1734116851e80e31c748f7934523d900b62d9867280231b34095811700a600b4074876d002203cc07880fd01ee28dc163916d217e496c82584b703da0e7a008c02d01d21db408e81c50256045c02980b70022003409e8071020e1344074876d058e45b485f904b00aa091c0f68481232a2bec148928a816f00b4074876d025652c41a2811d038a014c0ea818102f63e140e0831f00e2041c2689353058e03647ff923f04ee1044941407181d2040c03880b70aa658b20eac02d025652c41a2811d038a07440a08556838b024c04e81c5039603fc07d830c825700b41ed411d805a03a43b682c70d9a49ca05bc4b7097a136a016c12b0a96520c02980b7003615441b986cd005a4ce408e854b0e4e07546a68ddd00da0e844578d15104a31645b383810f99075612b8d4507da07542fa923e84af1c74199928104fe47a208ec6c300ae08546ec83330e3a19bc4d7811d117a37a468688250b664b1c3e6838116ad04ae02980b70036520c01681850e4e04ac02b821506661c748ea827f24cd04ae1b986cd290604ac130866924c504ae1b981852672175418b86cd0256498c917828101fa040c7f382191f5609fc205805b03b2084c0a082f2842b1b0c6a24213a33248341509062816f061410983732906006c02987cf0d9a00b499c80b70aa21c9c0fd9281247a2284052921908163ff2109d4830036014c2d884cd2a0a1f3c3668727042612dc6bc4213a4b207ee1098d88830b152c17b40b7a9060dcc99c80531af21c9c6c482130f25014e0298d3504ae006c6af81fb18be0dfc05b84cd042a2cf419987cd103e1e141568a9d030a00b41968da8855b34d441b82271b4a440c2418da8842b02dc12b801b18be0a1c0298d351abe0e6c62a819b1b6634043518b3e816f317c0298d351abe095c00d82ad069a2cf405b8769260e030410a40b784ae006c21d8d9f1c5a02da1a6cd9d00a634d46af82570036032c10ac3330b81014e12b801b1abe0e6c1d292bf00a6038462f93e70ff620841bf9483153a0e6c1d88627044e0cdc59e80491a0107ee12b85d5042a038410b83a5072e0d7c029801b1abe34d40fd8485167a0e043e6881b0fee4f9c62f41fb9abe095c2ea8217074a34d41998d9f069a0c5c02986cd042a07ec6ce84b3228e471451080f7167a40ec11381ed059a0734855434d84ae175407e8214862f17fc9ee85f885ef52c417b857d01fa4f3a178c12b05990a96351838d07320cc4a5541fb803602de6af8d9d09de) (ReplayFast.packedGroup 6 0x3a42a08429087a10dc00e8afb2c96000407283b087ef0aac03683db01d2154c1fb8f4306ba1274214843d003a0004a39870a893b01b4074849d1b2a13c416583f309e91276036838d28e61d4c46587f11152538c0c780012d7216041c180230652583c244c445089e1b8a1fbc06d01d212741fb849f095212d425c83a3078612244a8822101822c9c166438f871e0e3457d43c3893a0fdc1e182c1096912c61d28439150615ec10b92af031a03dc3a444af8c824e1a20ed1ff28ea48020e4c54b00b504a62be882b270a27f2080c57f0251024e0e485b507660d848e681cf020203441638092880b10149c84053883a014a20dc41b00a5105e20b8052879b0f3402944ab896e014a253c4af00a5105620a80528827104c0294085810a014a208c41100a5103e2078052881b1034029440b8816014a204c40900a5101e20380528833106402944a58aea03a217bc40f05ed1126266936880cb0e4c03242678436099a167c1eb059d0226096808884cb16e413241258b721122031c06302490ab60e082ac86975a941a5431f863e25fa016c02d01d1006e00d806c89370c7cb4344978b52284a004c00d0011010e2da91cd00862342241c64119f91206255856f094d11fe35194aa87531f2c1d44433855625342a987990971039614a80e5086505e61b2848d02f20e7a0a6c0a1003e053223ec5b10bbd11de298852b0a6e0a7c23d892e87d355f417694112d0a067a0ced317033a1d7211dc4cf058e029c11d93ff026e0fa454a44739f9a06d48da4471924a165a1dcc5d70b9503b64e883b880b30164076446f813e025401442e7a6723e140eb95e483b3076417382cc88d3014c29d92ff2cd9119e0298685281659b2231c1af1fcd1186366816f03f649c2228d0ed03523f9a227c67d00a5112e1138d9288931c0c9d944479bf2048c085401f803e006407a429f853e112c0294445897a014a0e5c1cb03f51106235955e887f3f748a381af215510d668e80710242440c08541fda5ca07f41f243ed87da014a215d07122b5108e10d955c883f04840918c2487ff08841ce86e48603112418080528387089c0e143ef845a40942339026838b11140e28052879759b402943218796014a183c0c10b810be6351832085bb143414380e905ba000418382ab05f213bc46288c70f2a121c07084b7018228e402943cf8b6e16b41c787b9254a19dc0f995450b1a34821e2c6c92b2903961ce82951036207495080e480a736c465b805317aa0f146cf86e90eb6317a164cee506a60b22072c5d1073a03949b343c595d6014c6d843b7a0163d840d49008876b4ce400b8019127504a62c385fa81b303642208463025212c206cc56d01b20f121d7cbc704362cba1d0d0452d3d0e162e98316870701b451e437580da0aaa1aec0e909fe0f6c7a183510a220aac1b2806d05821432192c3251a39063e2b4846481af1d2c0c78f430ab61dac06b8c2886b70e0c1c68428861b02f41bc41c3834207ac09087de8127024c0e14301aca20c041868fcc869b06a47be432f8c1e5b6a192c6fb0dfe37da18fc5b301d10146028863e824b196c34c4051824a014495640719a3a0484038431b9ff61b4c7ff42a587c2593428341818302237436a86d724fd00c6018911082f717bc29240d982461182036c05d06260c6c1cd80d902ee0cb422d83db00da05ea06cc0d907fd09e6277839e81b30f6c189819b1e8603642d285a9097103661ed811701b20c4c18d839b04f20c7c15284bf09de0e1218fc38301d22bec21f8117033603642a9842b06622a3213cc3db01d209e457d819b0aa60c7a06cc0d9088109e613c859907b610e454183fe84f30c4c35183db0e5a0c6c1cd838304f10c6e18983db01d21444351831b06ca066c18fc6b90eda0d745a0431b8a220c4c1ed831b065a108c284872d0666132a18dc3130a220f6c2a2872d065e1422036c3db0626063c18f806d064a0c6c1b2832f844e167434b431b864a0c4c03686a307b6063c1cd832d2a0e130415283310ac615942d294730c4e0f0c40d881d1042219495288a9073e4e5436186f306350cb62d682272d710c96189806d0d460f6c18f818f0706110428485ad073609e62ce94aa80db0f6c18f851706260f6c0c78afb0b5a14441cd80e9044e4d54385881d1042154c3dc88a92b1e3a9408c83f72baa09e4036843286430e6c1438d270c4d0c7e008854d151d0c6e1cf86df096e09e4ae6851f092d0c4e07481b2862347648e0846b20510c3e1788b52861b10347f142f780b2126442a82f6860310642f142f9860e1434361847284f3014c13c42f7881e11ba178c97907020eac40d881d25421ee44c78bf5199a3afc6ea41dd83ba373a123c22702dd081e123820705b21b0c567822115fd091e123821b044e553c3618b8c845708ac56a82271781087e10f820705b212cc56a822116510b6656b8221165505be0b78d92858f15f43c042ad8a021c4a0e2c1c5111e170c6d1429da1923e740d2908c8537431c0d2908a84bb08841138ae084af081c123c22704362f2a116d1ad238611a4815422b8442086c5944201873a0802112c8d505363e640d290c4841f32a41d18bc484030e0c10e955682d705ac16e41fd8c960fd20eeccbf0d8636e20eac107014252f205dc6f30175019682295e300c9072e0248e02838b223c0e28415080e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b66ca80cd015a31320d8c29d036206bc0d18f8a83630d3484140ad8d4602b46e7419186fe0e6c1d6881d0fda206c3fb828710a622ec11880c1006e0a8c083418b872616cc2de805c82eb113c8b04167870220c206cc1f91f2d003638f964d001a059c0d7817501b255c403841678e3e059c0bac44500e1059e00682eb2c9a0f8432781731fb6011c14880d9883e2bea007d24524461004873400d85d622840d080d9001a003c7f985f51fc5003e00682eb2c9a0f840d080d9001e17d403892f50635003e00683e105d6226cb26864f1f323ea47f28f6d052207b457d400d87c21834305860f07c6003400788a1034203640a781af266e11740b3841102e9059e8a785e90bde0a6c7518ea102cd02d605a8fea82530c848954073800216c409485af052a01cc14c82b12a0e0cfc166822b055e0c840c591ab032206d40d88fc32b6e428a14cc07300020a642f99158853301cc301800080e700042f885ef05560ae414c914d0582104c039933f22c10b068a684151f490ae615580010be217bc2d785b12266453445082eb22c210647d242ab800217c42f795070b6204a416685af052a08ac157832105560ac619f82f2855f2fe410d822116590aae166822b240e129c13c4299a29a101c89f4279aa9e0b620c5c22b03160c845fc821b044209e20c5d0df035646aa094c0010a96062c1a0812903ad0a3e14782992252101c89c42998826103489142958b6a000201bc6a307320f1c41088a92c420dfc40e92a50e9e1fb42c0856b0ace206c39f85c105f20a1c4298037101e18e415882450fa61dd435f81e0851f44d489284092285051e22786e081f30b341558a2918aa2a5c26685b10ed201dca688abe80db0a3c0a38a4314da295c1438a9b06fe116c166877b099a16c4194829501f21fe43fd87ed10421da43e683390e8a2a2c53f9507094a0e4c15982b900da4d3a14ac45b028e290c2ea8a9b255e0e941998a8a851f2a6c52b837f028e290c22d82cd0ef629b49ce881b0fee03e41478a8b103e1e1440e87ed159213343b48295089e0a4c0548613157a2b041e8960714fe1bcc24d884f020d03e65648a57153629b41cd80f8852b051c521845b059a1dec3b48a9b14ae0dfc536939d10361fdc147881f0f0a20844548ac9099a1cec39c86f306aa440c55e86ff14fe126c34a8a710db50a3e5648a571536051c5218a6d0736116c2ea83a5255e03e607c8ab2828f295c5598a9b051e2b2c56482c1145a116c0798a7f028e29b2147c28f14d90a4e2668679089e153c1eb80a9053d0a3e54d82cd18aa28b410e8ac92b4e2aca13ccb2d06422ca2137c5f51fe50826902922708163f820fcd143082e44920c1c18303f1080e7e984071fbd07fea0792fe83f33e4c7cd84091f2906e61f691348007000c0a941b387da12020c7c71d1aa5060e0c19129081644e20c1c411082e448a0bbc227059905ae32b8afa82bf19ec38d87388287113c25585e6826b00042da85d5020603f431b41318002175409880108267113c36d411787521b42076c445051d03a65ec85bf1f3e06b4865401d82460072073d699020d035e7ee924d0822489205acfd908d63dba036d455016a124202ec0f303fe0cf418340258a9e19b2011cc0716de0e7410e9634800f12cc5aa40018626001c074855300ba00941ed806d0e5a00041dd816b0b4a05dc003870b0046035c1b282790555035e10e80cb12a21432036c0e900ba05ac00382ab00da154c2d2859d0b35009600383db004a0c4c1ad80e708ca10a423a86a929ba232c1a887f1050e0a640c7811701ad039e0128313000e0f6c0738375090e10dc23c94dd0662232c16682ab0a1a1fc4359895114e61232073c007004a0c4c0b585a505560c4c074806d0bae151c2c04025800e05ac27083db01d2080c0bb818307460a1c15585530d7204cc1bf80ed078e170440d881d103e03043f692a50f6657ac2198231006e13d425d8143018e2c9c166802502be09bc110857101ce082415787710ef21e4493681b904aa1582076c3db02d6001c0bb8183026603a4155813501da13d20a1c4f105960fca09ac37f01d2154c15583a30b4a0b04b5c8135044203041668b2706661302099c0e90d72154c1558d9508ca16941c6875311961fc435994e307a6030459382cd09860e440a181f902661be43b8928f24da22c48f3418382ee080c0b580e9055613fc1a88001099616941c6833308fd001e07481b3000e0aaa0bcc287104a1f043fa939d03ea0a4c1949560826b131c3a940e5931e089ca0c401d826a51ba003c0070d4605da003c01d085205e41c780e5003a05ac2d2875311861fdc036800708e90076072817900da05ac2d280e90736007435196b903060e0a00ec39b0b4a00742e395b0830703941cd8179071e01b40b585a50ea61c2c461801d0fee01b40c186d1043a0e7a0c1c2dd09190396036818302f20e3c0b585a500ba0e7414a96592d7215040728afa852b01740bc821d06c905e60cd83da82d70f6c07482ab00da0fdc0b584a903360f0a0b5c2ab00da0f6c0748f4302f205ac6ca417986ba0aac1ed8f43087a01b40bc83d308ea21d446187f7000f1b44003417985560f6c7a1835d087a01b40bc8383068a583c14a82c105b90a56155806d091a0e7c36180eb09561e320bcc2ab00da00041ed8f43087a0a540bc443d80da) (ReplayFast.packedGroup 6 0xbf484c830521361944317407980da01e42ae83df100e071422c827704da4b1413f828302924e8401882470581022616580b6807f0044646401b800217540f2803f011216c426694c7002602cc0fe84e70336036c62a96e306e213b400d96c908b20a0a05bc5d5298e0e9421c9483042e15740c682a6816700445b84089807e00445b881fd000204d48ba843b0b6a1da4059950b072a4c1c62980ff01a2022408681952b760a72059d50729060b8c2ae406fa78e26d406f4065a3923ef420791ba807f02a400080cf099e00442ea83170c26155408580f90b6a10ec0fe876918aa188c505850b074a2a0c0e5872700de09fc36685a102de02dc02b4037845a11041f7401b83fa000424284e703360a6410c401180221b3409880b900ca01b401b801b09560cf422791c504fe493200dc0110d9a006c00087690ef61ae4026928a80370004067813100da00dc00886cd0172006c032839b0b6600fc05d8c7d077e2beca85930718aa02cc6358727144a25ea05dc001026201b4008801b00ca0e6c1bf80bb074a4afc07093e70ff6208419e939c817701941bf8001017216cc01f80a9019e04c4036803700221b3400d839b01760cc49ce881b103a208440f87f70fda22a43c293e70e5603849b18219020e26d406094e30d2a0fd4379813326fa10fc36c873a82671c9c0368c5318aa282c1728a170b4102ee1bf839b1a920efc19e939d164a208462a88a90e5634f201bc06518e60dfc00d828713ba00441cd80010baa0cf49ce881b1042207c3fb88a90f0a09c49f380e104324abc1d28d45006e37a4099844f0db602ec39d413380ca31cc19e801b050e00441bf939d10361fdc13889dd000217541cd93e701c24abc1d28d45006e37a440f87850d9a02e406780a90c2637646ee8727077e0f4438e8b571a1a062c2d040118172019400d80010d8631cc00880cf1bb204c4538813316ae16d421d81fd0ed231541ca8a0b03ba1a9402e4131817204c2099c39b077d0046032801b0d8631cc1bf80b9073600042ea801114e204cca8383a5257e085c07b80f102ae064c0b48b57044e0cb44b78aad03ba531c2ae833d273a052440f8d0d0f6608d20b4c3a50002541c25882e30c4605a2099c01114e2019400d86c318e60dfc05c80010baa0854198813316ae16d49ce881d0fda064410c8637090a030427d81dc83231b0c63980fb1442064455641fd80024d8c48b80f70c9904ce032801114e2006c10a83310d8602e41cd8001044e14a46ec91030e4e08e402b40b9803601941cd80010baa133c26680fd026a004495782cd074a02e410a81dd0d860cc46398b57044e3b9205cc0010baa03f495783a5099a133c00893630d9a04d40828065003602e409982cd02ce12b40fe81b5273a2084454814683fb3ffc2fa8fe682673e7c099913b284e5b8c44c41338822102c8a9915d225a150c45040b9859a3e144da80b9044e3e7c89d8411081645749d4912c81731c9c1c492930bea49c2032c0010baa094c59b8065099e133408280fd00221b340b7936304324abc1d280b91f0a26d400081fb0e4e04cc7fe923d03fa102c90c40b98002175403280fd255e0e941b784cd099e0044166821926c605bc3668103020a12b41298b370036079409985b302f617d405c869507ea0a9438395df07c2084c9068fe722a609a4a13840b08e50a961a383fb23a1084e152903f042611b46b6417b8b664c5c3b093c50bf6387c8b382d702f502e636f88a50fda31443598d6c80cb094c59b80010baa1b340b7831700ca033c05486130aaa0ae43b480b9059e0b2c16e8a9a859f0b6454d42cb8baa0e9495f8217031a1f1a05cc0010baa0c5c366816f057217c43b480650aaa184c05480cf04a62cdc16682d9074a4afc10b80f105ba0b2c05c8393029e0b3c21f8f7f211e1b640da90b304fe428205cc7450baa07941fa81150b1a117405c84c485bb00041d292bf0e8a1d6408987e9269e053c16790a11efe06d484742d983f61c9c0178ffd035206bc87d90bd2bca0dda089c0010baa07941d28439257e044c10b42cba2c63fd40da81a9035e478487990b72bca053c19f8376857300042ea877b0bfa16cc35c80ad251501960b78253166e00042ea80650ef617f42d981339b2a02b4099406584a62cdc366816f00220ae4032827f0596035c2278fed081e48ca165c253166e1b340b78011057200042ea83172dc62a6c6bc84ab0b7501963b48253166e1b340b78011057200042ea831705ba0da41af83a5059609dc03296e305b1019616081c507f6190c03242dd84a62cdc366816f00220ae400085d5062e085cb7182c115360b742558d7885bb451c0da8fdc85970b2c10882d981d22a6a165c3a506be0da40009363020e5b8c16083fb2d060bb438495ef26f90b067dc91c5081e46da15cc0010baa03ec13e8275013e4d8c10c92af06d20e9415c93c722064df417682cf07f6428215cc09f08de0654abe81fb0e4e0fec8f442b1988e291c00e8c48855718341ee845c8267551446588a902650a8e25584451ac1094e000813522ea10ec2da876918a6542c9838a2118aa0e5404480ff016603449b182cd032a04340fd87272b760a74067850b04a609fc366816f0b410a762ae89030a060714a3a83f4853303ec1b881c483470edc0d781a31ec50a561108ae0819b172457d86a50bb1)) (q (ReplayFast.packedGroup 6 0xbc08c81d1015f088c8d0810680cb1c9c0fd82091ada11146c9402f869600042a8801102ce00bc03280af043a05945fc8321084e065c43140af8002047c3528afa80cb1c9c5f1821d07122c741998064805f1c9c2c7802f103a0e243dc81f11256169c6e0408780de0044166800100360294027855100421da400ac6b90022020405680151f4a44cc205913e81033fec91d840b242d01be16680010036013c2a880f300de040c2fa91cd260e070435e8727010209b446b40818d9a1ae407e8011009a468c83a928b247602bc87c406f859a0004027801b014a00442a88021038a07fc079808118a61da497e88db00de0c9422284ab1b7102061668001009e0294008801b0aa200840e2947504da07040968087026603dc04083f082670b343b486cd014a01347fd9047251648ec3459256810f1a345108080809f006c16680a5000200440eb81d9021a067c00b804f010e5a640fb801303c603cc09d83a702fe0af42188578809f04cc00082cd014a075c00d801103b204340cf807b0232055c0c88193257a0bcc02780df263203e20c9c05b0071064608182cd014a076409d930702ff1ae402680de814736145e58d751a5632bc0518d1c82670b3400d813282d3354c4d08d3b0d4630ca099c0010d9a00441d3834b002617cc2f68103014a075c0ec810d033e01ec00b811902ae1c9c3b493070072016c95e82f30726013c3b280df09f20b7c0998471006a05948e88f4b05fe3b4a027ce1f28ea119c324828480731c9c230401b859a029400080110ba6152c0eb81d9031205a40c881930b665414a4883a7099e06e401c83fd127233f400d403982fe062475e801b0a76037c2c88e1f049a51d41308285009e58bc001885f051600e20dcc7af28c24cdc142860b1c3e013c62b849b0495064e16680a502d200042a581d703b21ae43b493c50bfe133c75e80df28c2064c7fd419d850a182c12541959fca064e905841724c1037e75e80de832305fc0c48191000105a6000854b03ae05fc0c48169032316d4346823c831f1a8c3508c60811b158c2b8808d198a350c6388339092906366e78de50d5231ba0b4c0010a96075c0ab80110d9a05a40bb818b9b2606160c28ca51886045c6b041858d4a30440478c4482ef2dec1548bca82d30d2c0ec811902ae04cc01a91d1066605965dc8bb10d4a2de2099c1670266052410e81f125c6163a0a4cb0916e22d5c0478b4a826b2bf46a98b1f011e2c72099c1670ac6044c10e8afb16e204c63528b4a822755242c740f9802202b41dc80cd02ce00541ce83b11036207495087b92c16082a078c30d0b2d037e7f2920b019f102c91640bb8d7200bc00a842c8173016c35c81650d7a02de056927a812b185c3058e1f033902269098ff7082a494a03cc9cf26721864a058017020e185c30a80df03c60ed2010c3e31d7a0082037c06f23ee103c7e3406f882a080a01fc0ad002b00541dc401b927214d429c8468802b0874066401180020054a83803f003600446e785ab00f20b340379103019e150c9e284d501fa1b343b4821905f61c2468e82a5121205ba037c03f00f20b3400d80111b9e0054a83834b00de364a03cc015000217542a58185099e0c5a037c22718b60efc63c4015807e00446e7801b007e000400a9483059a02e4113801119c61d9c646401580020054267803f003600442ea80b9062e02dc393855502ee00ba00ac0110002175400a80fd26c64abc7c283a5016e1c9c03780bb1b0901be00a80110002175407e92af074a02dc393802f26c63e1401f8dcf0d9a040c00d81eb044e01b402d8345191a032c8039049206e40bc250890c802b00fc00d80110002373c03780f1059a00541d2843926724afc07d8079044e02240658c6f18fe129c0dc4079989a36146ba80cb07da129c81a4015807e03c4166806f0022373c00d80010baa00549b1891701f618641af8317016e1c9c646855d005e032c2d781a3044e0a7403c4015807e03c4166806f0022373c00d81eb000226d404a80150a2634749d08435038640340658c4c812b03c49e389b500de004c01f80010baa09fc13e81070c32084418081c50aba0f942d782ab130d005607893c7136a01bc009803f0002175407c85af0bfa02540838211002a261cb2e87090ed1025600085d501f609d404a81bd04320fa207cc0f1000217542ae831681e301bc01f801b002200042ea92bb014a0dcc0ed810701a203c41a28a3705e6015418581d080df00fc00d81eb002200042ea80f701fe5a649b18219255e0c5c1d2837700de076c0e3889b01a20fa413b8f85038903460f5805b1a3a34ac6c284eb1afd022680b9019081e3d9203cc03f0d721b340b780ad208500fe00880010baa531c044854b00da13348818079003600fc1c5834b0172089c1d8881d0f72263c6fc40b98022364a044c07900021754a63801101121c9c05b80b900da0dcc2a893391c06012405dc6cd02de35d41f6923c817301e43938011016e00bc225801a816f063c70140b39b2235fc00e8d848113004400085b10e4a01b405480cf00f21754a63801b03d61b340e58727005e089c0b782ce80f300042ea94c70b2a133422f801b03d600440f29507074a520c04492bf00da1fa407d80f701e20f9c0158079019e0f646fc88070ed2111c2c984590d621d649a781130576053c9d08573077a) (q (ReplayFast.packedGroup 6 0x3f9c9068415248d012e8a9914100ae1b54024404583de07d410e85a717f100860008a9f02ae02941a192bd29a602641598005004200fe0528001257a534c26793e9299e0e4c3d1964e80433af41738045079500162a5800480370b340018343014a000400d80210aaa15442a581c90a4e00fc02785f50ed207140258f310509013e01f8001059a000c010801b039215442aa8527014a0e1c35c804f00c63fec20b921680c70b34001801b000200840e483870099013e026927e807f000416680030042006c0e485510aaa149c2a58343014a09b4a3a803f0ed25abc02680808043006c1a180a500020264673800503b2016c3468069026e3eac014836327d203f405f87690201006e1a180a500020044010809919ce2a7c00281570036133c02782d3299e364c0b78f2700a2019433c80630db50196114967880c722943f68d6d18a232cc3598b36809f000426785ff014a07643b4868d117e533a00dc0a5068600840ec8005153e013c00d8ebd1f0a0f2a00dca9f02ae02941a181d9000a004409f8d931f0a0f2c972801b00a306140bb404f80422a7c0ab80a50686076400280990022120c8c58d930d9a05bc9068bcf28ea06140678ff4808b462c0528011179e51d40c580de80430d0c00085550aa2152c010826d28ea00fc0568769029500fe022866529be00fa022c68525720cbc01fc3f506c24b42017c09501e1008600085550aa2005c01085f50d9a05bc9414021802e364c67c8d6d18a232cc6c184450a7a0c848ff8527166d005e2278d92800700041668003002e15542a8854b039e0084022803f04fe00042d9872703f600bc1f0889b2c9a157c31592f5085a17d46c9804f1fe2410491a928128a6493a027c6d90da6035a017c0010b66013c2fa802f015d013e00085b30e8a0714027802e807f00042a5803e808b00841668003002e00042a585510aaa00fc59b827f068a02e422780d0807f0d1402d4021859a000c00b81cd039e00042a88555002203cc8e68c5302061af413f86b9004200fc162925324f610647fb403f8042005c16680010aaa152c00181cd18a603cc0e791cd02061544293827f00ca1ae42da83b306f603dc0f581c706520e7421583ad103a4a942278dcf023a125c7004021802e0b3400085550a96000c0e68c5301e6073c8e681030aa2149c03285b507660dec0f58329002205a41dc82d1007e0e641d6881b1012008201fcdcf023a04e463f40218f6a26cc3d886a51b89005e001832900020b34008801701e6024c01084ad099e040c07e91cd260e3eac59d8119037e3af435c837b04fe06540b480ad07720e641d68045104222a40a386d321d500861668003002e00042ff809304fe0a7c3b494db0a15005e00b803f0041008e0118c8a807f29dc00040218002005c0018329059a004401f85b32a0a52442568105020603f413f827304d20d2c36680510042498c0b7803502ce0eb441088a900ea018c0378f9a80eb414c82e9005043a2bec5b882910dc5018e03a80630fce01bca0b8611203901d6037910a80430b3403c918f20de3f9c81f84110c2248bc3c88021268e01d4121926880f30b340b7803500f21044044808700de4422044d06520a2400c82d8021043a01d457d829120d9021e03187e700de505c308901a80f33e640378f7080eb0f543ab92b080a3014403a406f843a08140a4405180a23e647d68fe700de3dc2028c417241a418c8188051233101d603a906b207a498c028919c80eb3e647b98fed1f5e01be150816f006a0874584405180c64ed4308403f8002005c2e983170002005c2e9800306520b3400881050d7209fc1a28947007e02b41dc80cd05a200640ef839d0756206c40e92a10f7257d4037811903a6055c028820b0ba206340c7808d1bae1c541fe406fab1e24ac6358db7060632f2028c1570312082c99b85d10c162cd40c6818f00a2375a01fc1950036008401f8189266e182c59a805107c100fe2e981d30a7e24e467e402189aa14cc75e81d28037498491684111fc90066008803e802f000c16683450325002e99c861901cd000e00082cd0022029400d8003099e155405581d70016043468b84430602067c320892f002e01d411d86f08007006c16680a5000200440108f310016000c07980192d5e0674a0540658d7a1ae40568893011101166a98325045e347200ccd17026e0742005c01103ae076403e800a80070004052806500de01e402d86b90aa23cc400896af26723e148bb947d28160a1495580170032074405d8615074e0a3400181cb008a3cd43698f5080f31ae4056947d03f610b2037c001014a154400985f50bd617c403c4065800202942a880130b6600bc2fa804f8bd601e2017c0952815008600d82cd014a0004008804f0aa2008403780870b6600bc04a8065015d03c64e08684815f1c9c36681fb02de48f490c840b1ff9019600085b300261544008805b072600b498c831f0e0a4ae49f183c10d221ca40e28183020617a41d382b506f23d741c48065043a070401a8e5f03da3902032c389043a2ffc01a8e750a323c3a017c0010b66004405285510042004c2fa85eb038a0e9c3939475005e011421681fb00b60e4c24d87052572185403281d1025e0b7c17484df01e20a32032c011015d00be00085f500221544010806500b60004008855100420714a3a849b0de6) (ReplayFast.packedGroup 6 0x86c1c5801f0042360c01681ef2d360464090856519f2242c1c98709084a34ba016c5cf02c2086c1c580211b061edc3dd92a110ca1ecc33f851d13120d4c2b28cf90dde1a0a010c4d32b2a34a428e401f8016000c07f8103000204241f58b37043631446cb87c50f7223947178d831af220d41f6400b8042000c00f800b0e86364a010c01f0016000c3a18cb300061d0c0b081171af1002e00f800b0006008460e8221067a55e4b4740218006007c19d8c5106fa1a7200fc00b03d6006c03b8011175a2e2c00f8c0b0d46265c79e401f80222e2c001833d18aa4c1c00f802c801700440108bcf002200845c5801100020084001833d00164a64016c0c10b822e72014c4b30d8e186c3714021800600040aa81190d4e05840cd8d6d1b2632cc0478d7880173d0c0cd8011001605dc024801f97161a945f1400b8002055408c819b00061a9c6288d930d4a35b2004d5e500fa0892002c0010a9e069a001c06d0016001400080090aa20124002800100da000c2d884cd2a0a380a005cd93000b00140088bef000201b4005801f000a000c2d884cd2a0a00445e78bff126a2e2c570803500220004004806d0aa200145fc85a709a615541f685cd003e059c0e484ab089e000c26686e11146229c457884d10ca20f425184810a36014c20d844d08aa115c070871b0e2e020c1e483cd0c12041c9f887a5018246040bc805880170014000800900da1554008844f17de0004004806d0aaa000c2d884cd2a0a12ac92892c50015007e000800900da15542a8800318aa1da400f40058006001409e8001001201b42aa80030b621334a8280210ba212ac014839d02ce113c016821d2cb2450c40d92c52d5e4a848a3913509420832016c02100020024036855515f62c2436892b3028500a6000800900da155401080030b621334a828cb30d8603ac25586cd20d2186491283ed1b1100866bc8021043a2d5a010c1670012000403681c9073a000c2d884cd2a0a596440d881d25421ee405283450042038408380c11bba4c8c0ab81d1023207bc5ab40218bc2377200fc4cd01ba036c0a040058002000c2d884cd00da00242aa95050d9a0014005c4ab24b6015c1f69229089e5abc92840058016000400185b1099a01b400485552a0a3774227800524a2453413f96af043a472c914805f067203cc68640058002000c266806d0b62541400485550d9a0294227801f0aa2004436a802107d6103c0028ffb279a0752010c0010006133403685b12a0a00242aa86cd014a113c005801f0daa331c2a88011004245840c09237043a55445ab8c550bb5008613696af2336001491d82a1297a0284833401fa4b63ffc941840f2d5e48fa005c0010006133403680090aaa1b346bc816f0956496a004c06d0002000c00480f300021334a63802101a603dc2ff82c7005a00e400f85c50b62541422f80110d9a0424a698345001628dc0eb809902ae01ec3938029007605bc0fd907724b2469491e8ffd0932329c692824f05ed00ee0b3821d022500a657d810b16ae045c5844021800213342ff82c7005a00e42d895051166041c3f483450042075c1598001099a17fca63858b0b1200a201cc001099a04ac2d880ff014e027411f402d84ca1da200fc001298e162c2c485b1099a541400f88b3020e1fa41a2802103ae0acc2ff8029a7d246041c982ef06f209dc18c82c2804300441a291a103ad007e06080d300360044a698345023228dc0eb818702ce007c0228ae0803f1ee440e8b9d0f9a2ef200dc011179d002ea698345299228da004c001000616c426695050016016c004400b8002133409e85fe80130004001816f0d9a002c05385b1099a541400480110036075c0e98a9f04fe13cc6c981fb0e4e1e5c940925902a61b6400f842d279a28e200dc001000616c4266812b0016029ca8280090916006c180850508060a141a18460803704ac16385ff0b6209fc9f480ab06120daa005c001099a16c4a82809b00b6002c33c80a504fe075c0ab801b06ce00e200dc00102de1334a6385c5002222cc083869501c22f3c0b687c911521b6c6c9400b814a00042d884cd2a0a026c02d83011f0a075c8bb947d00220d0c0b780a303f635e42559258800b0014203840f1f9100167ea841523f5000e0018001059a02941a18005003603cc15980210aaa1544179800b00520714136827728ea00b43b4839309360bb49ba81c1064500b60009319002900a60058343000215442aa82f3014a040c07e85f50bde00a401d802f002900a600085ef0bea17a4081800b068615442aa82f3014a00140c381c102fa00b402a81e9005100b60098001002a4c640168095063e1a3c08a403b86860bcc00080a503a200ec12d8259146e005498c831f0d1e1a4405f403b850a315c0168014801700042aa80a5000a0d0c798800b14ba22ac19140218006006c159800101e60b3405280050686026401f8001014a001454f94d31f0a0d0c95e80211d7a0f2ca3a80de804300040528343000a534c95e8099146e2a7c0ab80210096013c34a801303d2055c08c8001062e03e408180fd0d9a16cc1c9857705ce414405e803b22a63e64884913701de406a027cebd05ce00443668063043a00d49068fe7081648ba025cebd02320044000857b0d9a0b9c1e5947501be03e401785ed0096013c10e806395f604c4085404f806a)))) (q (q (ReplayFast.packedGroup 6 0x9400a80030022009c12e80010a92113c00a80130a86174c00181a11d42445c13e8f9b005a00e401d93bb09ba11ea013c22b222e09f47cd802d28c600e2012c035000215242a18025004e020c22780130ba6000c0d0802d00724eec128803b09ba11ec75e403b80060684008814d020d00e601c91430536103c2969138807306bc0d490a92102103c29690a6806b00042a48543004a009c041844f00060684008802d0a4e066c06d84e701aa054413d402d810607142968035035200b201ad0e5082a4382013c44f00021334081802725324c1c44986bd0d7202da013c001099a113c0018011006a009c1154035800217d40ba4027800213342568003034200440d482af04f2081c02883210b461b7430d8a74804b00042a4844f004200042a4844f002a150c00181a1002200948e091171f6a12ac13c80fb20be03fc88b8003034200040138043239a081408690d8804b00042a4844f0a8609f47ec80250546066c62a88930d7a3fba013c011178500960008549089e3f642558f9b00060684008827880430004082826e803f0e2c1334017a22609fc8a140158006004419e833b002a2e7c68e8c1d192233c4ad381ab022d0056001833d000a004400a8bc718923614655801703362cbc10d84d8802f00146c28cab1892004400b8bc6803b00146248011178e00042668017804e359200ac003066a0cf40088001002a2ebc6958c2f1932007400b84cd1a462744692401780060cd419e8c991a5600445d780010ba6007c2a4808b002e01fc2498134803f34ac2278c2f0002440c00b8b1b03360adc691891f088a1a9420e4017985e00445d780170005007664c8c2f00222ebc001800101fe4a6458d801784360caa00ac0010ba6000c19481a100220acc00b835f002a03fc08280a904ea0a0404f826b22064a6418b807305da5a0cb4f94d126fa4604191848f0a560a3c12b822b089e03b200ac01706de0db41af82b30002174c001833d0652007c2a485430742007426681030bea4a64366816f01d205ecb718014803b1b340008549002e0d7c15983290a860e84001833d034200440b780e903325b8c00e81c504ee0bb49be814d0465007e001833d0d9a05bc7f381b522a5005e159800306520684000801713b64d640cc85350a5e1c8429c801d00421da4012801f1fd200d426784cd27f6005201ac5d311f217dc389844300e500964938000804314bc00085d30b66008408285f880430e4c29c852f0a6a000c0d08001003e09dcb3382ef05da4bfc3848713099e110a00fc5d3050a0c0412484cf099a139423440178566000c19e832904b609ac131825904da007c6ca839305de0c543668003067a000400e801f1b2a0ca4159839305de1c241768021002e00940da914f0bea1524b4f802da25210540fc402582de3fb200bc2b300060cf40008025005a152400b402d82de3f9a012c32905da000c0d08001035a06d4012802d099e0a7c0b7871321d900b6b4f84170a460a7a012c5f50a925a7c20c81f880431d1498c86af0d2224bc17485831e6a38cc7818549082d007e001833d0e961da4366816f25063ffc39981ad252649cc29790fc803b16d4541400b867a000a002c011000a002c5e7401b91c21222005c0050036002c0018011067a007400f83b90042089c1a4881d254a55145c482c917c10086001801115f62b7c56a85a9052a196200fc005001600445708001000a0074001833d00360044113883706922fe440e8821103e1ee4952883f0f0a00842a7844f0e761bcc60586972b1e2524aa28b7f0232030434a84ab07da007caee40218002133400d93e8803f0f2420d401d80223022002c00b0006001419e81670d3900166c98003003e086c00e801b1b2a0014056954511864a8484f8c110a423292002c0030436006c6ca8001099a0014608909f0f8a1f241e787870a9e311407586c3095606ca002c0010526000c10d801b1b2a1a8c43a84230bba230c06092a1000a427c2558ca6803f002c59b401d80162cdc005801b1b2a0e3c00185150342004400e80b3056221d446192a1041e19fa00dc00b00060044010801b166e2f3c6288d830436173c0b0838b1c5e57041e287bb0e6221740f3401b8006006c0b080211b26009401a8c51003e0d3c6b6401f8042364c01a801f0002133401685151af20fb42558171012100d601280030436006a016c3d70a9e112200dc021003500960058b370043002c0018011067a059c34e8ae100060cf400581670d3a00445c58003067a089c1a48821115220743dc800b02ce1a74008883717f2007c00091d300421c24aef869518122f8c012844f0dc612ac5f74021803e002c0b38021018603240018227067a0d2440e87b923a6207c3d9869d002220dc5fc8515000200b4b4481b70376159c0ad8163010624d46048be3175a1dfc26680350a9e20d41eb931d0cda0494a6783f907824fba01ac81f0f0a057c00889351042113c39d86f7173a1afc144869b03c100b6001801102422eb2010c003044e0cf41a4881d0f721fb440d88650d3a004441b8bf90c3e07bcb4d81190ac6159428f80210d2a577c5d64021852e09045d683930e120bd41598bbc803f002c00180110182007c19e81670d3a2b845c5861f044e20dc5d6834917f22074aef87ed0d2a33ec5ce401f80222f3c060800b0006173c0b08b3718a2) (ReplayFast.packedGroup 6 0xe74b2c870b103a1ee400c800711190066aca80228027000c00885d7019a02b400c80250026008200dc009001a00042e994c7009a00042e9800d0bf2133c00494c70d72003c00a80268013003400085d30036531c004401b801a00042e98e2d092500260048db900060044004822b18d6003c5f195a7197d0026004801b166e002400d8001001e174c00181a1002216ac00f802d043623845bd8279089e032c014401f8012006c007834f18a1006e000800f0006002c00d8227084216ac1a48909103a1ee44958119255a1c24616401b8006004414a800f15f61a94000800b0ba60d2441088a90035002600180110056007c01785a3055e002200fc02b0006004400f8d630b4e2ca2015c02b005e35b4015802f0022000c00fc00b003d00be001800f0d4a2bec017800b01ca31f2017c00f0d4a3142016c22b0d4a2bec113821b02ed00ae000800f001a174c00181a10022002411582af062e133c13c832114ea210c4528488804f113c8e7827f24c1007e4fb8dc10a522d2a004c001001a174c00181a1062e133c08291512c9a51d470f818300124cda00bc00d0002174c4dc847d002e16cc00f402582ce175c0669659103a1ee44c7802383e631ec0658dbe804300445fc81111509007e35c9159003249b200bc00d2a020002009c1230401003e007800d070a0002007c001099a373c08180030022004c12b800f1a3a00346c9901b25120e7442b8b708027003400085d30b6a124c2fd810300c1003e00680010ba6003c24981032531003e00a800d0002174c001801104ae004c6c98017298e13542d78dcf003e0d24011800f1039007eaef87092561005e00085d311c1003e95294dd02d500360008543002e0034081800f2532004e0018011002a00846c9400f8002150c00b800d002a03f400181a10022003c12b814f00e20094010904d179603ac657400f8002005c0068015099a373c2fa8103020a12b42a185490006149c98386b90d7a0c94007827f2002388c20b9284801f25942cf400d802a003c000800d0026066c00b85430006004419f801f0043095c0108024803f2f2c6268d7f1666007c695402584ae0c3c6ba402185e22bec56e880d1609003e0018011002e000400680130336150c12b86cd16e2003c88d40138002004c00685d30b6204f42fe4013802e00042a18549000606840088257029e01c4842827f04fa009a007c2f102dd003600a802104fa00042a4800f28ea003400181c5002603640168f9308263e6a009c0010d7216cc2a48013002e000c0088257004a078c2ac400f80420034007802b005e00c400085d30b6a1da42fe40318002152400981e3002e150c00181a1260e542c629959b138e282c4588119068e09fc68e810f04d2071423b8327072e00c406c8d9306fa1b94016c419005900c66c98003002208841be83ad17f22074190885b0cbd00be015800f001a008400b8003002200bc12b8001002e09fc2a185490006068401883470936254c06c8027094e138a018c1a1067e053c0388026805f0034007802f002e00042a1854900220b8406080311afe02b4094403182ce25e41d5881d0f724a9453e8afb29ba2dba017c017005d00ae13e8020801f005c6e7400d802e373c00085490a860f84b26800d208a518c15f85270c1618a41f1802b11360bac4508017000600c401a8173006e02140d282450fa64d1c44a800f00ce40e401c924a801f003c01c90110a5a40d201cc23105222bec062811b0ee500de82281732c9a0bac0238fdb05222bec0f68f96806b00042a48003006a106420680370a5a00e423581b0807314b40d18f64806f3da42358fd0806b00042a48003007202d2018c01700021524013802f8006004412b4027a10e422c20c8f74801b00042a485430a4e0f843259463208a0bac45080170006004468e8257001a009c84584191f1d009e0069463210d008600b80010a861524001802111420baca31964d1136373c18880271f621f442088030804f10647b3846b1f6d008600085490042009c889910f0826101c88b842f2221009e01080010a923e4401391128043005c000854900060044010803501fe373c01b802584ae4c1c35c4021800600446e78021012e2f2a010c0110006129c1108bea802f00042a185490006004400a8021050209fc0128017005e228401a84ab088a0a8c1108bd6806b3ec48d481a90816435c018c52d236500be00b80010a92150c00a802104fe00941408003034200bc01880350a5a00f4af2933e806b00c413f8281002a000c00881a1040e4b1416040318002315406d96c9100e1a3c141402f84fe0a0400a80030342004425788eb0f52139c10382c0802f00042a48543002a008413f802504ee09b4140844f00621ea400b8f91004f105488740258006004400084cd0bea17bca3a802f004e00948904027815a479a012c2210772479a010c0010a92113c2a18003004a13342fa802122c206bc0d490b521e23af42969211081648da012c0010a92113c00a85430006009400b91c104fa3f64016803903523af48728035055900960008549089e009400a8543000600442228027006a149c016803b04422f8a01dd11704fa3e6a01ac001004a152422780150a86000c0d080110336315406d84e701aa4fdc0a886bd023203d4083808304fa0ffc16291dc804f00042a48445089e)) (q (ReplayFast.packedGroup 4 0x208400b837f000e00140d0855d0dfe197c3ee82db006618ec1ac823704aa1e4498a8779080a114c06395e701621a940718cd4802f001c0028c828013005400680090026006c00b9115000e0014008827f04fa1a1c8a78f992852113c20b8e0105aa449a00dc009000e00146b88d85095632ac00e86c30d9a491a00bc0030442001c002801117fd003e1d78221044e2b62004c0130036002407f8001099e003a004c0170011006e00c8015000e001400180e516cd006600380051b11005e13f8015000e0014366805723a1004e00380051bdd002600084cf0bfe0004267829f000e001400181a1002a004c02080170d9a002402b845108c64df4857401781b6142c3b4401380020034007d30727d1003600a8007000a000c008800d178e2cbc10d8008801b000c0028007002a2d9c0728dee8013001c002801100122f1c6248d851ae2569c6554009800e001400180110692051440d80e5254233246e98ebf17f1001e006800303420044000800f002e002400d85990b6216d42d785f30d72004c003821f2489001e00085af0b6a16c42cc8003228a001c6ca838f0ea623343c4831d0966310c4b18b28800f00042d785b50b621664001801102ce001c5fc80190ea623343c4959515aa12cc56b401997c212cc5f640078b6a059c2d785b10b32) (q (ReplayFast.packedGroup 3 0x140018011001a006400580011e86001c0028d15002600641a4881d254a002400380050022006c48c8bfc8037004c0048019073a001c0028e052c460062009c007000a380a004c007000a380c00380050012320a006c22117fd002698380c118aa00640038011000a1a1c00583c7103a1fb466c882f1b8d000600280071b120044002800717fe001c002800b1906003400480030442001c002837f04be206c9508653000e001466c83910002066c2da8007000a01743528dc68013000c1108007000a005c0048d1d06ae324a004c0030026049c004833704420e74035881f0f6606dc0ae81590376207442d88030fda) (ReplayFast.packedGroup 1 0x88003000a001c000800f0032005400b8bff1bba203466c4001800e00146418019000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34316 : (runProg 6 (evenMask 217) (s34316,get4 s34316 0) p34316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h44 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R Z6882 u64 64),(R u1 Z3 1)⟩,⟨Z722,Z4703,Z7743,Z722⟩,⟨Z1815,(R Z5303 u120 120),Z1815,Z1815⟩,⟨(R Z2487 u80 80),(R Z5858 u120 120),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z139,Z3760,Z7182,Z139⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z4991 u96 96),Z7838,(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1962,(R Z5497 u86 86),Z1962,Z1962⟩,⟨(R u84 Z2664 84),(R Z6305 u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u72 Z392 72),Z4124,(R Z7400 u80 80),(R u72 Z392 72)⟩,⟨Z1370,(R Z5109 u87 87),Z1370,Z1370⟩,⟨Z2177,(R (R Z5616 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2965,Z6564,Z2965,Z2965⟩⟩,⟨⟨Z543,Z4507,(R Z7539 u44 44),Z543⟩,⟨(R u29 Z1503 29),(R Z5215 u86 86),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),(R Z5736 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z6766,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R Z6942 u80 80),(R u65 Z29 65)⟩,⟨Z783,Z4911,Z7770,Z783⟩,⟨Z1846,(R Z5434 u86 86),Z1846,Z1846⟩,⟨(R u113 Z2517 113),Z5996,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3823,Z7244,(R u72 Z180 72)⟩,⟨Z1167,Z5022,Z1167,Z1167⟩,⟨Z1996,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1996,Z1996⟩,⟨Z2748,(R Z6326 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z471,(R Z4212 u96 96),(R (R Z7443 u64 64) u80 80),Z471⟩,⟨Z1409,Z5132,Z1409,Z1409⟩,⟨(R Z2214 u44 44),(R Z5653 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3045,Z6620,Z3045,Z3045⟩⟩,⟨⟨Z565,(R (R (R Z4550 u63 63) u96 96) u127 127),Z7625,Z565⟩,⟨(R u29 Z1565 29),Z5237,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),(R Z5770 u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,(R Z6790 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z7025,(R u65 Z62 65)⟩,⟨Z883,Z4935,(R Z7795 u64 64),Z883⟩,⟨Z1865,(R (R Z5454 u86 86) u96 96),Z1865,Z1865⟩,⟨(R u113 Z2551 113),Z6086,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3868,(R Z7296 u80 80),Z247⟩,⟨Z1309,(R (R Z5046 u63 63) u127 127),Z1309,Z1309⟩,⟨Z2047,(R (R Z5559 u87 87) u103 103),Z2047,Z2047⟩,⟨Z2793,Z6371,Z2793,Z2793⟩⟩,⟨⟨Z501,(R Z4319 u86 86),(R (R Z7461 u44 44) u80 80),Z501⟩,⟨Z1442,Z5158,Z1442,Z1442⟩,⟨Z2241,(R (R Z5683 u103 103) u120 120),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6682,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z595,Z4602,Z7706,Z595⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5259 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3458,Z6840,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,Z7126,(R u1 Z99 1)⟩,⟨(R Z988 u87 87),(R (R Z4971 u87 87) u103 103),(R Z7818 u44 44),(R Z988 u87 87)⟩,⟨Z1925,(R (R Z5473 u86 86) u103 103),Z1925,Z1925⟩,⟨(R u49 Z2591 49),Z6228,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,(R Z4064 u86 86),Z7356,Z300⟩,⟨Z1345,(R (R Z5072 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2136,(R (R Z5582 u87 87) u120 120),Z2136,Z2136⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6508 u44 44),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4405 u87 87) u120 120),(R (R Z7478 u64 64) u80 80),Z519⟩,⟨(R u93 Z1485 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2294 u124 124),(R (R Z5717 u96 96) u103 103),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3207,Z6714,Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4647 u63 63) u103 103) u127 127),Z7723,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1759,Z5283,Z1759,Z1759⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z5830 u103 103),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3500,Z6861,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,Z6901,(R u1 Z16 1)⟩,⟨Z745,(R (R Z4707 u63 63) u127 127),(R Z7748 u44 44),Z745⟩,⟨Z1821,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2505 49),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3764,(R (R Z7195 u44 44) u80 80),(R Z163 u8 8)⟩,⟨(R u29 Z1057 29),Z4997,Z7844,(R u29 Z1057 29)⟩,⟨Z1969,(R (R (R Z5502 u63 63) u86 86) u127 127),Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R Z6311 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4148 u96 96),(R (R Z7416 u44 44) u80 80),(R u1 Z408 1)⟩,⟨Z1383,(R (R (R Z5114 u63 63) u87 87) u127 127),Z1383,Z1383⟩,⟨Z2183,(R (R Z5624 u63 63) u127 127),Z2183,Z2183⟩,⟨Z2991,Z6580,Z2991,Z2991⟩⟩,⟨⟨Z547,(R Z4516 u96 96),Z7543,Z547⟩,⟨(R u29 Z1507 29),(R Z5220 u86 86),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5742 u63 63) u96 96) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,(R Z6772 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z6986,(R u65 Z34 65)⟩,⟨Z790,(R Z4917 u120 120),(R Z7775 u64 64),Z790⟩,⟨Z1851,(R (R Z5439 u86 86) u120 120),Z1851,Z1851⟩,⟨Z2522,Z6010,Z2522,Z2522⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3829,Z7266,(R u84 (R u72 Z186 72) 84)⟩,⟨Z1254,(R (R Z5028 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2001,(R (R Z5535 u87 87) u96 96),Z2001,Z2001⟩,⟨Z2754,(R Z6332 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z478,Z4227,(R Z7447 u80 80),Z478⟩,⟨Z1413,(R Z5139 u96 96),Z1413,Z1413⟩,⟨Z2222,(R Z5658 u96 96),Z2222,Z2222⟩,⟨(R Z3049 u124 124),(R Z6644 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z570,(R Z4560 u103 103),Z7689,Z570⟩,⟨Z1612,(R Z5243 u120 120),Z1612,Z1612⟩,⟨(R u45 Z2337 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3413,(R Z6799 u44 44),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z7032,(R u65 Z66 65)⟩,⟨(R u84 Z924 84),(R Z4957 u86 86),(R Z7801 u44 44),(R u84 Z924 84)⟩,⟨Z1869,(R (R Z5458 u86 86) u96 96),Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z6131,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z264,Z3876,(R Z7302 u80 80),Z264⟩,⟨Z1316,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1316,Z1316⟩,⟨Z2067,(R Z5566 u87 87),Z2067,Z2067⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6412,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z505,(R (R Z4338 u86 86) u103 103),(R Z7465 u80 80),Z505⟩,⟨(R u29 Z1468 29),Z5163,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,(R (R Z5692 u63 63) u127 127),Z2273,Z2273⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6692,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,Z4615,Z7710,Z605⟩,⟨Z1712,(R Z5263 u96 96),Z1712,Z1712⟩,⟨(R u45 Z2384 45),(R Z5807 u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3464,(R Z6847 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,Z7148,(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4975 u87 87) u120 120),(R Z7823 u44 44),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1937,(R Z5479 u86 86),Z1937,Z1937⟩,⟨(R u113 Z2605 113),Z6244,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z319,(R Z4080 u96 96),Z7373,Z319⟩,⟨Z1352,(R (R Z5091 u86 86) u96 96),Z1352,Z1352⟩,⟨(R Z2157 u44 44),Z5592,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2921 113),Z6520,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,(R Z4427 u96 96),(R (R Z7482 u64 64) u80 80),Z525⟩,⟨(R u93 Z1489 93),(R Z5183 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),(R (R Z5721 u96 96) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),Z6722,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4660 u120 120),Z7728,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1763,(R Z5287 u103 103),Z1763,Z1763⟩,⟨Z2466,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2466,Z2466⟩,⟨Z3506,(R (R Z6868 u44 44) u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z6924,(R u65 Z21 65)⟩,⟨Z767,(R (R (R Z4720 u63 63) u120 120) u127 127),(R Z7758 u64 64),Z767⟩,⟨Z1828,(R (R (R Z5420 u86 86) u87 87) u96 96),Z1828,Z1828⟩,⟨(R u113 Z2509 113),(R Z5950 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3774,(R Z7200 u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨Z1114,(R Z5005 u96 96),(R Z7850 u64 64),Z1114⟩,⟨Z1974,(R (R Z5510 u87 87) u96 96),Z1974,Z1974⟩,⟨(R u113 Z2714 113),(R Z6315 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4160 u103 103),(R Z7435 u80 80),(R u65 Z441 65)⟩,⟨Z1395,Z5120,Z1395,Z1395⟩,⟨Z2187,(R (R Z5637 u63 63) u127 127),Z2187,Z2187⟩,⟨(R Z2996 u124 124),Z6588,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z554,(R Z4527 u96 96),Z7553,Z554⟩,⟨(R u93 Z1532 93),(R (R Z5227 u87 87) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),(R (R Z5748 u96 96) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R Z6782 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z6994 u44 44),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4923 u87 87),(R Z7780 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1855,(R Z5444 u86 86),Z1855,Z1855⟩,⟨(R u49 Z2526 49),Z6024,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z218,Z3854,(R (R Z7277 u44 44) u64 64),Z218⟩,⟨(R u29 Z1267 29),(R Z5034 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2032,(R (R Z5540 u87 87) u96 96),Z2032,Z2032⟩,⟨Z2777,(R Z6342 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z489,Z4247,(R Z7451 u80 80),Z489⟩,⟨Z1419,(R Z5143 u96 96),Z1419,Z1419⟩,⟨Z2229,Z5666,Z2229,Z2229⟩,⟨(R u60 Z3056 60),Z6654,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z577,(R (R Z4586 u63 63) u127 127),Z7694,Z577⟩,⟨(R (R Z1630 u24 24) u64 64),Z5249,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u109 Z2357 109),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3430,Z6831,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R (R Z7075 u44 44) u80 80),(R u65 Z70 65)⟩,⟨(R Z957 u20 20),(R Z4961 u86 86),(R Z7807 u64 64),(R Z957 u20 20)⟩,⟨(R u45 Z1879 45),(R (R (R (R Z5463 u63 63) u86 86) u96 96) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2575,(R Z6173 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z275 72),Z3881,(R (R Z7306 u64 64) u80 80),(R u72 Z275 72)⟩,⟨Z1322,Z5060,Z1322,Z1322⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5571 u63 63) u87 87) u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),Z6430,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z509,(R Z4351 u86 86),(R (R Z7469 u44 44) u80 80),Z509⟩,⟨(R u29 Z1473 29),(R Z5167 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2281,(R (R Z5701 u63 63) u127 127),Z2281,Z2281⟩,⟨(R Z3181 u64 64),(R Z6698 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4624 u103 103),(R Z7714 u44 44),(R Z612 u80 80)⟩,⟨Z1730,(R Z5273 u120 120),Z1730,Z1730⟩,⟨(R u45 Z2397 45),(R (R Z5816 u63 63) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3471,Z6851,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7158,(R u65 Z117 65)⟩,⟨(R u84 Z1024 84),Z4981,(R Z7828 u44 44),(R u84 Z1024 84)⟩,⟨Z1946,(R (R Z5486 u86 86) u103 103),Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z6272,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4092 u103 103),(R Z7387 u64 64),(R u72 Z328 72)⟩,⟨Z1356,(R Z5095 u86 86),Z1356,Z1356⟩,⟨(R Z2162 u44 44),(R (R Z5600 u96 96) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2942,Z6535,Z2942,Z2942⟩⟩,⟨⟨Z533,Z4447,(R (R Z7487 u64 64) u80 80),Z533⟩,⟨(R u93 Z1493 93),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),(R (R Z5726 u96 96) u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z6741 u44 44),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z694,(R (R Z4672 u63 63) u127 127),Z7733,Z694⟩,⟨Z1787,Z5292,Z1787,Z1787⟩,⟨Z2473,(R Z5843 u120 120),Z2473,Z2473⟩,⟨Z3531,Z6872,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z6938 u80 80),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),Z4904,Z7764,(R Z774 u80 80)⟩,⟨Z1837,(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2513 113),(R Z5971 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3799,Z7238,(R u84 Z175 84)⟩,⟨(R Z1119 u24 24),(R Z5010 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1984,(R (R Z5521 u87 87) u96 96),Z1984,Z1984⟩,⟨Z2737,(R Z6320 u80 80),Z2737,Z2737⟩⟩,⟨⟨Z459,(R (R Z4186 u63 63) u127 127),(R Z7439 u80 80),Z459⟩,⟨Z1405,(R (R Z5126 u63 63) u127 127),Z1405,Z1405⟩,⟨Z2209,(R (R Z5646 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u60 Z3003 60),(R Z6600 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z558,(R Z4535 u96 96),(R Z7590 u44 44),Z558⟩,⟨(R u29 Z1554 29),(R (R Z5231 u87 87) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2329,(R Z5757 u120 120),Z2329,Z2329⟩,⟨Z3359,(R (R Z6786 u44 44) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7010,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4929 u103 103),Z7789,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,(R Z5448 u86 86),Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z6046,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,Z7285,(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R Z5038 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,(R Z5553 u87 87),Z2038,Z2038⟩,⟨(R (R Z2784 u86 86) u120 120),(R (R Z6347 u64 64) u80 80),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z497,(R (R Z4251 u63 63) u127 127),(R Z7455 u80 80),Z497⟩,⟨(R u60 Z1426 60),(R Z5153 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z5675,Z2235,Z2235⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6673,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4592 u103 103),Z7702,(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5254 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2361 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3452,Z6835,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,Z7087,(R u1 Z89 1)⟩,⟨(R u84 Z970 84),(R Z4966 u87 87),Z7813,(R u84 Z970 84)⟩,⟨(R u109 Z1905 109),(R Z5467 u86 86),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R Z6208 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4052,Z7347,(R u72 Z286 72)⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨(R u109 Z2116 109),(R (R (R Z5576 u63 63) u87 87) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,(R Z6448 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z513,(R Z4363 u86 86),(R (R (R Z7473 u44 44) u64 64) u80 80),Z513⟩,⟨(R u29 Z1477 29),Z5172,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2290,(R Z5710 u96 96),Z2290,Z2290⟩,⟨Z3199,(R Z6706 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4636 u103 103) u120 120),Z7718,(R Z617 u80 80)⟩,⟨Z1751,Z5278,Z1751,Z1751⟩,⟨Z2435,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2435,Z2435⟩,⟨Z3493,Z6857,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7169 u64 64),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),Z4986,(R (R Z7832 u44 44) u64 64),(R u84 Z1030 84)⟩,⟨Z1956,(R (R Z5490 u86 86) u120 120),Z1956,Z1956⟩,⟨Z2628,Z6288,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z383 72),Z4116,(R Z7391 u64 64),(R u72 Z383 72)⟩,⟨Z1360,(R Z5100 u86 86),Z1360,Z1360⟩,⟨Z2172,(R (R (R Z5607 u63 63) u96 96) u127 127),Z2172,Z2172⟩,⟨(R u60 Z2958 60),Z6548,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z537,(R (R Z4467 u63 63) u127 127),Z7518,Z537⟩,⟨(R u93 Z1499 93),(R Z5210 u86 86),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),(R (R (R (R Z5731 u63 63) u96 96) u103 103) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,Z6756,Z3320,Z3320⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4692 u63 63) u127 127),Z7739,(R Z718 u80 80)⟩,⟨Z1801,(R (R Z5297 u63 63) u127 127),Z1801,Z1801⟩,⟨(R Z2483 u80 80),(R (R (R Z5849 u63 63) u120 120) u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3538,Z6876,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R Z6894 u44 44),(R u1 Z5 1)⟩,⟨Z724,Z4704,Z7745,Z724⟩,⟨(R Z1817 u103 103),Z5305,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2490 49),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z141,Z3761,Z7183,Z141⟩,⟨(R u84 Z1035 84),Z4992,(R Z7839 u64 64),(R u84 Z1035 84)⟩,⟨Z1963,(R (R (R Z5498 u63 63) u86 86) u127 127),Z1963,Z1963⟩,⟨(R u84 Z2670 84),(R Z6307 u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4132 u86 86),(R Z7403 u80 80),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1380,(R Z5110 u87 87),Z1380,Z1380⟩,⟨Z2178,Z5618,Z2178,Z2178⟩,⟨Z2978,(R Z6566 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z544,(R (R Z4510 u63 63) u127 127),Z7540,Z544⟩,⟨(R u29 Z1504 29),(R Z5216 u86 86),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z5737 u63 63) u96 96) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3331,Z6768,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z6944 u80 80),(R u65 Z30 65)⟩,⟨Z784,Z4912,Z7771,Z784⟩,⟨Z1847,(R (R Z5435 u86 86) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2518 113),Z6000,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z3826,(R Z7250 u44 44),Z182⟩,⟨(R Z1169 u24 24),Z5023,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1998,(R (R Z5532 u87 87) u96 96),Z1998,Z1998⟩,⟨Z2749,(R Z6328 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z472,Z4219,(R Z7444 u80 80),Z472⟩,⟨Z1410,Z5133,Z1410,Z1410⟩,⟨Z2217,(R Z5654 u96 96),Z2217,Z2217⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6628 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z566,(R (R (R Z4551 u63 63) u96 96) u127 127),(R Z7626 u64 64),Z566⟩,⟨(R u29 Z1567 29),Z5238,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z5772,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,(R Z6791 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7027,(R u65 Z63 65)⟩,⟨(R Z906 u20 20),(R (R Z4936 u63 63) u127 127),(R Z7797 u44 44),(R Z906 u20 20)⟩,⟨Z1866,(R (R Z5455 u86 86) u96 96),Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6092,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z3873,(R Z7299 u80 80),Z255⟩,⟨Z1310,(R Z5047 u120 120),Z1310,Z1310⟩,⟨(R Z2052 u8 8),(R (R Z5560 u87 87) u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2797,Z6382,Z2797,Z2797⟩⟩,⟨⟨Z502,(R (R Z4327 u86 86) u96 96),(R Z7462 u80 80),Z502⟩,⟨(R u84 Z1447 84),Z5159,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2269,(R Z5685 u103 103),Z2269,Z2269⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6684,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z599,Z4603,Z7707,Z599⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5260 u96 96) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2381,(R Z5803 u120 120),Z2381,Z2381⟩,⟨Z3460,(R Z6841 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7130 u44 44),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z4972 u87 87),(R Z7819 u44 44),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1930,(R Z5474 u86 86),Z1930,Z1930⟩,⟨(R u113 Z2602 113),(R Z6230 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z314,Z4074,(R Z7370 u44 44),Z314⟩,⟨Z1347,(R (R Z5088 u86 86) u87 87),Z1347,Z1347⟩,⟨Z2145,(R (R (R (R Z5583 u63 63) u87 87) u120 120) u127 127),Z2145,Z2145⟩,⟨(R (R Z2866 u24 24) u64 64),Z6512,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z521,(R (R (R Z4418 u63 63) u87 87) u127 127),(R Z7479 u80 80),Z521⟩,⟨(R u93 Z1486 93),Z5178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),(R Z5718 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3208,Z6715,Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4648 u63 63) u103 103) u127 127),Z7724,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1760,(R (R Z5284 u63 63) u127 127),Z1760,Z1760⟩,⟨(R Z2459 u64 64),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3501,(R Z6863 u44 44),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z6902 u80 80),(R u1 Z18 1)⟩,⟨Z747,(R (R Z4708 u63 63) u127 127),(R Z7749 u44 44),Z747⟩,⟨Z1822,(R (R Z5312 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2506 113),(R (R Z5868 u63 63) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3765,(R Z7196 u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1088 93),(R (R Z5001 u63 63) u127 127),(R Z7845 u64 64),(R u93 Z1088 93)⟩,⟨Z1971,(R (R Z5504 u86 86) u120 120),Z1971,Z1971⟩,⟨Z2705,(R Z6312 u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z420 1),Z4152,(R Z7417 u80 80),(R u1 Z420 1)⟩,⟨Z1389,Z5117,Z1389,Z1389⟩,⟨Z2184,(R Z5626 u103 103),Z2184,Z2184⟩,⟨(R Z2993 u124 124),Z6582,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z548,(R Z4519 u96 96),Z7544,Z548⟩,⟨(R u29 Z1508 29),(R (R (R Z5221 u63 63) u86 86) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),(R (R Z5743 u96 96) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,Z6774,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6987,Z35⟩,⟨Z793,Z4919,(R Z7776 u44 44),Z793⟩,⟨Z1852,(R Z5441 u86 86),Z1852,Z1852⟩,⟨(R u49 Z2523 49),Z6012,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3830,Z7268,(R u84 Z187 84)⟩,⟨(R u29 Z1255 29),(R Z5030 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2002,(R (R Z5536 u87 87) u96 96),Z2002,Z2002⟩,⟨Z2757,(R Z6335 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z483,Z4228,(R Z7448 u80 80),Z483⟩,⟨Z1414,(R (R Z5140 u96 96) u103 103),Z1414,Z1414⟩,⟨Z2223,(R (R Z5659 u96 96) u120 120),Z2223,Z2223⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6648 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z571,Z4564,(R Z7690 u44 44),Z571⟩,⟨(R Z1627 u24 24),Z5245,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u45 Z2338 45),(R Z5779 u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3417,Z6809,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R Z7033 u64 64),(R u65 Z67 65)⟩,⟨(R Z934 u86 86),(R (R Z4958 u86 86) u103 103),Z7803,(R Z934 u86 86)⟩,⟨Z1870,(R (R Z5459 u86 86) u96 96),Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z6150,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3877,(R Z7303 u80 80),Z267⟩,⟨Z1317,(R (R Z5056 u63 63) u127 127),Z1317,Z1317⟩,⟨(R u72 Z2069 72),(R Z5567 u87 87),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6416,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z506,(R Z4343 u86 86),(R Z7466 u80 80),Z506⟩,⟨(R u29 Z1470 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2275,Z5696,Z2275,Z2275⟩,⟨Z3158,Z6694,Z3158,Z3158⟩⟩,⟨⟨Z606,Z4616,(R Z7711 u64 64),Z606⟩,⟨Z1723,(R (R Z5264 u96 96) u120 120),Z1723,Z1723⟩,⟨(R u45 Z2386 45),Z5809,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,Z6848,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7152 u44 44),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R Z4977 u87 87),(R Z7825 u44 44),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1940,(R (R (R Z5480 u63 63) u86 86) u127 127),Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z6252,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z4081,(R Z7377 u44 44),Z320⟩,⟨Z1353,(R Z5092 u86 86),Z1353,Z1353⟩,⟨(R Z2158 u44 44),(R (R Z5597 u63 63) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2927 113),Z6524,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z528,Z4432,(R Z7484 u80 80),Z528⟩,⟨(R u93 Z1490 93),Z5185,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),(R Z5723 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z6723,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z671,Z4667,(R Z7729 u64 64),Z671⟩,⟨Z1765,(R (R Z5288 u103 103) u120 120),Z1765,Z1765⟩,⟨Z2467,(R Z5839 u120 120),Z2467,Z2467⟩,⟨Z3527,Z6869,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z6935 u80 80),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),(R (R Z4730 u63 63) u127 127),Z7760,(R Z771 u80 80)⟩,⟨Z1830,(R (R Z5424 u86 86) u87 87),Z1830,Z1830⟩,⟨(R u113 Z2510 113),Z5960,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3793,(R (R Z7201 u64 64) u80 80),(R u72 Z172 72)⟩,⟨(R Z1116 u24 24),(R Z5006 u96 96),(R Z7851 u64 64),(R Z1116 u24 24)⟩,⟨Z1975,(R Z5515 u87 87),Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z6316 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,(R Z7436 u80 80),(R u65 Z446 65)⟩,⟨Z1396,Z5121,Z1396,Z1396⟩,⟨Z2188,Z5638,Z2188,Z2188⟩,⟨(R Z2998 u124 124),Z6592,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z555,(R Z4528 u96 96),Z7559,Z555⟩,⟨(R u93 Z1533 93),(R Z5228 u87 87),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),(R (R (R (R Z5749 u63 63) u96 96) u120 120) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,(R Z6783 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z7000 u64 64),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4924,Z7783,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R Z5445 u86 86),Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6026 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3857,Z7279,(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2033,(R (R (R (R Z5541 u63 63) u87 87) u96 96) u127 127),Z2033,Z2033⟩,⟨(R Z2781 u120 120),(R Z6343 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z491,Z4248,(R (R Z7452 u64 64) u80 80),Z491⟩,⟨(R u60 Z1420 60),(R (R Z5144 u96 96) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,Z5670,Z2230,Z2230⟩,⟨(R u60 Z3061 60),Z6668,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,(R (R Z4587 u63 63) u127 127),Z7697,Z579⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5250 u103 103),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u109 Z2358 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3434,(R Z6832 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R Z7076 u80 80),(R u65 Z71 65)⟩,⟨(R Z959 u20 20),(R (R Z4962 u86 86) u120 120),Z7809,(R Z959 u20 20)⟩,⟨(R u45 Z1880 45),(R Z5464 u86 86),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2576 49),Z6184,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3902,Z7312,(R u72 Z277 72)⟩,⟨Z1323,(R Z5062 u96 96),Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R Z5572 u87 87),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,Z6434,Z2841,Z2841⟩⟩,⟨⟨Z510,(R Z4352 u86 86),(R (R Z7470 u44 44) u80 80),Z510⟩,⟨(R u29 Z1474 29),(R (R Z5168 u103 103) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2283,(R (R (R Z5704 u63 63) u120 120) u127 127),Z2283,Z2283⟩,⟨(R Z3182 u64 64),(R Z6699 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4628 u103 103),(R Z7715 u44 44),(R Z613 u80 80)⟩,⟨Z1735,Z5275,Z1735,Z1735⟩,⟨(R u109 Z2409 109),(R Z5817 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,Z6853,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,Z7165,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4982,(R (R Z7829 u44 44) u64 64),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1948,(R (R (R (R Z5487 u63 63) u86 86) u103 103) u127 127),Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z6274,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4096,Z7388,(R u72 Z331 72)⟩,⟨Z1357,(R Z5096 u86 86),Z1357,Z1357⟩,⟨Z2164,(R Z5601 u96 96),Z2164,Z2164⟩,⟨Z2946,Z6536,Z2946,Z2946⟩⟩,⟨⟨Z534,Z4451,(R (R Z7488 u64 64) u80 80),Z534⟩,⟨(R u93 Z1494 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),(R (R Z5727 u96 96) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,Z6742,Z3317,Z3317⟩⟩,⟨⟨Z695,Z4688,(R Z7734 u44 44),Z695⟩,⟨Z1788,Z5293,Z1788,Z1788⟩,⟨Z2475,Z5845,Z2475,Z2475⟩,⟨Z3533,(R Z6873 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R (R Z6939 u44 44) u80 80),(R u65 Z26 65)⟩,⟨Z778,(R Z4906 u86 86),(R Z7765 u64 64),Z778⟩,⟨(R Z1839 u44 44),(R Z5431 u86 86),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2514 113),Z5980,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3800,Z7240,Z176⟩,⟨(R Z1121 u24 24),(R (R (R Z5011 u63 63) u96 96) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1987,(R (R Z5524 u87 87) u103 103),Z1987,Z1987⟩,⟨Z2738,(R (R Z6321 u44 44) u80 80),Z2738,Z2738⟩⟩,⟨⟨Z460,(R (R Z4187 u63 63) u127 127),(R Z7440 u80 80),Z460⟩,⟨Z1406,(R Z5127 u96 96),Z1406,Z1406⟩,⟨(R Z2210 u44 44),(R Z5648 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3007 60),Z6609,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z560,(R Z4536 u96 96),(R Z7604 u64 64),Z560⟩,⟨(R u29 Z1555 29),(R Z5233 u87 87),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),Z5759,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3366,(R Z6787 u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,Z7012,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4931,(R Z7790 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1861,(R Z5449 u86 86),Z1861,Z1861⟩,⟨(R u49 Z2532 49),Z6060,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R Z7286 u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5040,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,(R Z5554 u87 87),Z2041,Z2041⟩,⟨(R Z2785 u86 86),(R (R Z6348 u64 64) u80 80),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z498,(R (R Z4252 u63 63) u127 127),(R Z7457 u80 80),Z498⟩,⟨(R u60 Z1429 60),Z5155,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2236,Z5678,Z2236,Z2236⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6674,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z591 u44 44),Z4595,Z7703,(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5256,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2362 109),Z5797,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3454,Z6836,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R Z7088 u44 44),(R u1 Z90 1)⟩,⟨(R u84 Z971 84),(R (R Z4968 u87 87) u96 96),(R Z7814 u64 64),(R u84 Z971 84)⟩,⟨(R u109 Z1906 109),(R (R Z5469 u86 86) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6212,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4054,Z7349,(R u72 Z288 72)⟩,⟨Z1333,Z5068,Z1333,Z1333⟩,⟨(R u109 Z2121 109),(R (R Z5577 u87 87) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6496,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z516,(R (R (R Z4366 u63 63) u86 86) u127 127),(R Z7474 u80 80),Z516⟩,⟨(R u29 Z1479 29),Z5173,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2291 u124 124),(R (R Z5713 u96 96) u120 120),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3204,(R Z6708 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z618,(R Z4643 u103 103),Z7719,Z618⟩,⟨Z1753,Z5279,Z1753,Z1753⟩,⟨Z2444,(R (R Z5824 u103 103) u120 120),Z2444,Z2444⟩,⟨Z3495,Z6858,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7177,(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),(R Z4987 u120 120),Z7834,(R u84 Z1031 84)⟩,⟨Z1957,(R Z5492 u86 86),Z1957,Z1957⟩,⟨(R u60 Z2633 60),(R Z6292 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4118 u63 63) u127 127),Z7393,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1365,(R (R (R Z5101 u63 63) u86 86) u127 127),Z1365,Z1365⟩,⟨Z2173,Z5610,Z2173,Z2173⟩,⟨(R u60 Z2959 60),Z6550,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z539,(R (R Z4468 u63 63) u127 127),Z7523,Z539⟩,⟨Z1500,(R (R Z5211 u86 86) u96 96),Z1500,Z1500⟩,⟨(R u109 Z2313 109),(R Z5732 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3323,(R Z6757 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R Z719 u80 80),(R Z4693 u120 120),(R Z7740 u64 64),(R Z719 u80 80)⟩,⟨(R Z1812 u103 103),(R Z5299 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2484 u80 80),(R (R Z5852 u63 63) u127 127),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3540,(R Z6877 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,Z6895,(R u1 Z9 1)⟩,⟨Z729,(R (R Z4705 u63 63) u127 127),Z7746,Z729⟩,⟨Z1818,(R (R Z5306 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u49 Z2497 49),(R (R Z5862 u63 63) u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z150,Z3762,(R Z7191 u80 80),Z150⟩,⟨(R u84 Z1039 84),(R Z4994 u103 103),(R Z7841 u64 64),(R u84 Z1039 84)⟩,⟨Z1967,(R (R Z5499 u86 86) u120 120),Z1967,Z1967⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6309 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4140,(R Z7409 u80 80),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1381,(R (R Z5111 u87 87) u120 120),Z1381,Z1381⟩,⟨Z2180,(R Z5621 u120 120),Z2180,Z2180⟩,⟨Z2979,(R Z6568 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z545,(R (R Z4511 u63 63) u127 127),Z7541,Z545⟩,⟨(R u29 Z1505 29),(R Z5217 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R (R Z5739 u96 96) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,Z6770,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z6982,(R u65 Z31 65)⟩,⟨Z787,(R Z4913 u103 103),Z7772,Z787⟩,⟨Z1849,(R Z5436 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2519 113),(R Z6004 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3827,(R Z7256 u64 64),(R u84 (R u72 Z184 72) 84)⟩,⟨(R Z1170 u24 24),(R Z5025 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1999,(R (R Z5533 u87 87) u96 96),Z1999,Z1999⟩,⟨Z2750,(R Z6330 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z474,(R Z4223 u103 103),(R Z7445 u80 80),Z474⟩,⟨Z1411,(R (R Z5137 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2219,(R (R Z5655 u96 96) u103 103),Z2219,Z2219⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6632 u44 44),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z567,(R (R (R Z4552 u63 63) u96 96) u127 127),Z7628,Z567⟩,⟨(R u93 Z1591 93),(R Z5239 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),(R (R Z5773 u63 63) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3390,(R (R Z6792 u64 64) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,Z7029,(R u65 Z64 65)⟩,⟨(R Z907 u20 20),(R (R Z4952 u86 86) u87 87),(R Z7798 u44 44),(R Z907 u20 20)⟩,⟨Z1867,(R (R (R Z5456 u86 86) u96 96) u103 103),Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z6100 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z3874,(R (R Z7300 u44 44) u80 80),Z256⟩,⟨Z1311,(R (R Z5050 u63 63) u127 127),Z1311,Z1311⟩,⟨(R Z2053 u8 8),(R (R Z5564 u87 87) u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2803,(R Z6400 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z503,(R Z4332 u86 86),(R Z7463 u80 80),Z503⟩,⟨(R u84 Z1453 84),Z5160,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2270,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2270,Z2270⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6685 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z600,Z4604,Z7708,Z600⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5261 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2382,Z5805,Z2382,Z2382⟩,⟨Z3462,Z6842,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z7138 u44 44),(R u1 Z101 1)⟩,⟨(R u84 Z1017 84),(R Z4973 u87 87),(R Z7820 u44 44),(R u84 Z1017 84)⟩,⟨Z1935,(R Z5475 u86 86),Z1935,Z1935⟩,⟨(R u113 Z2603 113),(R Z6232 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z315,(R Z4077 u96 96),Z7371,Z315⟩,⟨Z1349,(R Z5089 u86 86),Z1349,Z1349⟩,⟨Z2154,(R (R (R Z5586 u63 63) u87 87) u127 127),Z2154,Z2154⟩,⟨Z2893,Z6514,Z2893,Z2893⟩⟩,⟨⟨Z522,(R (R (R Z4419 u63 63) u87 87) u127 127),(R Z7480 u80 80),Z522⟩,⟨(R u93 Z1487 93),(R Z5179 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),(R Z5719 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,(R Z6716 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4655,Z7725,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1761,(R Z5285 u103 103),Z1761,Z1761⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z5833 u103 103) u120 120),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3503,(R Z6864 u44 44),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z6906,(R u65 Z19 65)⟩,⟨Z748,(R (R (R Z4718 u63 63) u120 120) u127 127),(R Z7750 u44 44),Z748⟩,⟨Z1824,(R (R Z5418 u86 86) u87 87),Z1824,Z1824⟩,⟨(R u113 Z2507 113),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3767,(R Z7197 u80 80),(R Z165 u20 20)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5003 u96 96),Z7846,(R (R Z1091 u86 86) u87 87)⟩,⟨Z1972,(R (R (R (R Z5505 u63 63) u86 86) u120 120) u127 127),Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R Z6313 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4156,(R Z7421 u80 80),(R u65 Z434 65)⟩,⟨Z1392,Z5118,Z1392,Z1392⟩,⟨Z2185,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2185,Z2185⟩,⟨(R Z2994 u124 124),Z6584,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z550,(R (R Z4521 u96 96) u103 103),(R Z7545 u64 64),Z550⟩,⟨(R u29 Z1509 29),(R (R Z5224 u87 87) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),(R Z5745 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3341,Z6775,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z6989,(R u1 Z36 1)⟩,⟨Z796,(R (R Z4920 u63 63) u127 127),(R Z7777 u44 44),Z796⟩,⟨Z1853,(R (R (R Z5442 u63 63) u86 86) u127 127),Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z6016,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R Z7271 u64 64),(R u1 Z195 1)⟩,⟨(R u29 Z1260 29),(R Z5031 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2030,(R (R Z5537 u87 87) u96 96),Z2030,Z2030⟩,⟨Z2759,(R Z6338 u80 80),Z2759,Z2759⟩⟩,⟨⟨Z486,Z4235,(R Z7449 u80 80),Z486⟩,⟨Z1416,(R Z5141 u96 96),Z1416,Z1416⟩,⟨Z2224,(R Z5661 u96 96),Z2224,Z2224⟩,⟨(R Z3051 u127 127),(R (R Z6650 u44 44) u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z573,(R Z4576 u120 120),Z7692,Z573⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5246 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2339 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3422,(R Z6811 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R Z7038 u80 80),(R u65 Z68 65)⟩,⟨Z936,(R Z4959 u86 86),Z7804,Z936⟩,⟨Z1871,(R (R (R Z5460 u86 86) u96 96) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3878,(R Z7304 u80 80),(R Z269 u8 8)⟩,⟨Z1318,(R Z5058 u86 86),Z1318,Z1318⟩,⟨(R u72 Z2071 72),(R (R Z5568 u87 87) u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R Z6424 u44 44),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z507,(R Z4344 u86 86),(R (R Z7467 u64 64) u80 80),Z507⟩,⟨(R u29 Z1471 29),(R Z5165 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2277,(R (R Z5697 u63 63) u127 127),Z2277,Z2277⟩,⟨(R Z3179 u64 64),Z6696,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z607,(R (R Z4619 u63 63) u127 127),(R Z7712 u44 44),Z607⟩,⟨Z1726,(R Z5266 u96 96),Z1726,Z1726⟩,⟨(R u45 Z2393 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3467,(R Z6849 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7153 u44 44),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z4978 u63 63) u87 87) u127 127),(R (R Z7826 u44 44) u64 64),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1943,(R (R Z5483 u86 86) u103 103),Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6256,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4084,(R Z7379 u44 44),(R Z321 u8 8)⟩,⟨Z1354,(R Z5093 u86 86),Z1354,Z1354⟩,⟨(R Z2159 u44 44),(R Z5598 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2928 113),Z6528,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,Z4435,(R (R Z7485 u64 64) u80 80),Z530⟩,⟨(R u93 Z1491 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z5724 u63 63) u96 96) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z6724 u44 44),(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z682,Z4668,(R Z7731 u64 64),Z682⟩,⟨Z1770,(R Z5290 u103 103),Z1770,Z1770⟩,⟨Z2469,Z5841,Z2469,Z2469⟩,⟨Z3528,Z6870,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z6936 u80 80),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),(R (R Z4731 u63 63) u127 127),Z7761,(R Z772 u80 80)⟩,⟨Z1831,(R (R Z5426 u86 86) u87 87),Z1831,Z1831⟩,⟨(R u113 Z2511 113),Z5964,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3794,Z7207,(R u84 (R u72 Z173 72) 84)⟩,⟨(R Z1117 u24 24),(R Z5007 u96 96),(R Z7852 u64 64),(R Z1117 u24 24)⟩,⟨Z1976,(R Z5516 u87 87),Z1976,Z1976⟩,⟨Z2734,(R Z6318 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z4172,(R (R Z7437 u44 44) u80 80),(R u65 Z447 65)⟩,⟨Z1400,Z5122,Z1400,Z1400⟩,⟨Z2189,(R (R Z5642 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2999,Z6596,Z2999,Z2999⟩⟩,⟨⟨Z556,(R Z4529 u96 96),(R Z7563 u64 64),Z556⟩,⟨(R u93 Z1536 93),(R Z5229 u87 87),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z5752 u63 63) u96 96) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3355,(R Z6784 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z7001,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4926 u96 96),Z7785,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1857,(R (R Z5446 u86 86) u103 103),Z1857,Z1857⟩,⟨(R u49 Z2529 49),(R Z6028 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7282 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z5036,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2035,(R (R Z5547 u87 87) u120 120),Z2035,Z2035⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z6344 u80 80),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z492,(R (R Z4249 u63 63) u127 127),(R Z7453 u80 80),Z492⟩,⟨(R u60 Z1423 60),(R Z5146 u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2231,(R (R Z5671 u63 63) u127 127),Z2231,Z2231⟩,⟨(R u60 Z3067 60),(R Z6670 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z582,(R (R Z4588 u63 63) u127 127),(R Z7698 u44 44),Z582⟩,⟨(R (R Z1632 u24 24) u64 64),Z5251,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u109 Z2359 109),(R Z5791 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3437,Z6833,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z87,Z3689,(R Z7080 u80 80),Z87⟩,⟨(R Z960 u20 20),(R Z4964 u86 86),Z7810,(R Z960 u20 20)⟩,⟨(R u45 Z1885 45),(R (R Z5465 u86 86) u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2578 49),Z6192,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,Z3938,Z7323,Z282⟩,⟨Z1327,Z5064,Z1327,Z1327⟩,⟨(R u109 Z2110 109),(R (R Z5573 u87 87) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6440,Z2843,Z2843⟩⟩,⟨⟨Z511,(R (R Z4356 u86 86) u120 120),(R (R Z7471 u44 44) u80 80),Z511⟩,⟨(R u29 Z1475 29),(R Z5170 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2286,(R (R Z5707 u63 63) u127 127),Z2286,Z2286⟩,⟨Z3183,(R Z6700 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z614 u80 80),(R Z4631 u103 103),(R Z7716 u44 44),(R Z614 u80 80)⟩,⟨Z1736,(R (R Z5276 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u109 Z2412 109),(R (R Z5819 u103 103) u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3489,(R Z6855 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,(R Z7166 u64 64),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z4983 u103 103),(R Z7830 u44 44),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1949,(R Z5488 u86 86),Z1949,Z1949⟩,⟨(R u113 Z2617 113),Z6278,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4104,Z7389,(R (R Z352 u87 87) u103 103)⟩,⟨Z1358,(R Z5097 u86 86),Z1358,Z1358⟩,⟨Z2166,(R (R Z5604 u96 96) u120 120),Z2166,Z2166⟩,⟨(R u60 Z2947 60),Z6539,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z535,Z4464,Z7493,Z535⟩,⟨(R u93 Z1495 93),(R (R Z5208 u86 86) u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2307 45),(R (R (R Z5728 u96 96) u103 103) u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3318,(R Z6749 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z696,(R (R Z4690 u63 63) u127 127),Z7735,Z696⟩,⟨Z1789,(R Z5294 u120 120),Z1789,Z1789⟩,⟨Z2478,(R (R Z5846 u63 63) u127 127),Z2478,Z2478⟩,⟨Z3534,Z6874,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z6940 u80 80),(R u65 Z27 65)⟩,⟨Z780,(R Z4907 u87 87),(R Z7767 u64 64),Z780⟩,⟨(R Z1843 u44 44),(R (R Z5432 u86 86) u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2515 113),Z5988,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3806,(R Z7241 u44 44),(R u72 Z178 72)⟩,⟨Z1160,(R (R Z5020 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1990,(R Z5526 u87 87),Z1990,Z1990⟩,⟨Z2743,(R (R Z6322 u44 44) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z463,(R (R Z4188 u63 63) u127 127),(R Z7441 u80 80),Z463⟩,⟨Z1407,Z5129,Z1407,Z1407⟩,⟨(R Z2211 u44 44),(R (R (R Z5649 u63 63) u120 120) u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3009 60),Z6610,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z562,(R Z4547 u96 96),(R Z7612 u44 44),Z562⟩,⟨(R u29 Z1556 29),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2331 45),(R (R Z5760 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3372,(R Z6788 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R Z7016 u44 44),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4932,Z7792,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,(R Z5452 u86 86),Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z6062,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,Z7288,(R u65 Z239 65)⟩,⟨Z1304,(R (R Z5041 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2042,(R Z5557 u87 87),Z2042,Z2042⟩,⟨(R (R Z2786 u86 86) u120 120),Z6369,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z499,(R (R Z4313 u86 86) u87 87),(R Z7459 u80 80),Z499⟩,⟨(R u60 Z1432 60),(R (R Z5156 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2237,(R (R Z5679 u63 63) u127 127),Z2237,Z2237⟩,⟨Z3105,Z6678,Z3105,Z3105⟩⟩,⟨⟨Z593,Z4596,(R Z7704 u64 64),Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5257 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),(R Z5798 u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,Z6837,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7089,(R u1 Z91 1)⟩,⟨(R u84 Z972 84),(R Z4969 u87 87),(R Z7816 u64 64),(R u84 Z972 84)⟩,⟨(R Z1920 u103 103),(R Z5471 u86 86),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),Z6214,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,Z4055,Z7351,Z291⟩,⟨Z1341,(R Z5069 u120 120),Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R Z5579 u87 87),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2863 u24 24),Z6500,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z517,(R (R (R Z4367 u63 63) u86 86) u127 127),(R Z7475 u80 80),Z517⟩,⟨(R u29 Z1483 29),(R Z5174 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2292 u124 124),(R Z5715 u96 96),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3205,(R Z6710 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4645 u63 63) u103 103) u127 127),Z7720,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1755,Z5280,Z1755,Z1755⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z5827 u63 63) u103 103) u127 127),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3496,Z6859,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,Z7180,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4989,Z7835,(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1960,(R (R (R Z5493 u63 63) u86 86) u127 127),Z1960,Z1960⟩,⟨(R u60 Z2645 60),(R Z6295 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4119 u63 63) u127 127),(R Z7394 u64 64),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1368,(R Z5103 u87 87),Z1368,Z1368⟩,⟨Z2175,(R Z5613 u120 120),Z2175,Z2175⟩,⟨(R u60 Z2961 60),Z6552,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z541,(R Z4469 u96 96),(R Z7530 u64 64),Z541⟩,⟨(R u29 Z1501 29),(R Z5213 u86 86),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),(R Z5733 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,Z6759,Z3325,Z3325⟩⟩,⟨⟨(R Z720 u80 80),(R Z4694 u120 120),(R Z7741 u44 44),(R Z720 u80 80)⟩,⟨(R Z1813 u103 103),Z5301,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2485 u80 80),Z5855,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3542,Z6879,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3570,Z6899,(R u1 Z11 1)⟩,⟨Z732,(R (R Z4706 u63 63) u127 127),(R Z7747 u64 64),Z732⟩,⟨Z1819,(R Z5308 u120 120),Z1819,Z1819⟩,⟨(R u49 Z2498 49),(R Z5864 u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3763,(R Z7194 u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),Z4996,(R Z7842 u64 64),(R u29 Z1044 29)⟩,⟨Z1968,(R Z5501 u86 86),Z1968,Z1968⟩,⟨Z2681,(R Z6310 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4147 u96 96),(R Z7412 u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1382,(R Z5113 u87 87),Z1382,Z1382⟩,⟨Z2182,Z5623,Z2182,Z2182⟩,⟨Z2990,(R Z6576 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z546,(R (R Z4512 u63 63) u127 127),Z7542,Z546⟩,⟨(R u29 Z1506 29),(R (R Z5218 u86 86) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),(R Z5741 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,Z6771,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z6984,(R u65 Z32 65)⟩,⟨Z789,Z4916,Z7774,Z789⟩,⟨Z1850,(R Z5437 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z6008,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3828,Z7259,(R u72 Z185 72)⟩,⟨(R Z1172 u24 24),Z5027,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2000,(R (R (R Z5534 u87 87) u96 96) u103 103),Z2000,Z2000⟩,⟨Z2753,(R Z6331 u80 80),Z2753,Z2753⟩⟩,⟨⟨Z475,(R Z4224 u103 103),(R (R Z7446 u44 44) u80 80),Z475⟩,⟨Z1412,(R Z5138 u96 96),Z1412,Z1412⟩,⟨Z2220,(R Z5656 u96 96),Z2220,Z2220⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6634 u44 44),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z568,Z4556,(R Z7629 u64 64),Z568⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5240,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u45 Z2336 45),Z5777,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3412,Z6798,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R Z7030 u64 64),(R u65 Z65 65)⟩,⟨(R u84 Z923 84),(R (R Z4955 u86 86) u96 96),(R Z7799 u44 44),(R u84 Z923 84)⟩,⟨Z1868,(R (R Z5457 u86 86) u96 96),Z1868,Z1868⟩,⟨(R u113 Z2554 113),Z6128,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z257,Z3875,(R Z7301 u80 80),Z257⟩,⟨Z1315,(R Z5052 u120 120),Z1315,Z1315⟩,⟨(R Z2055 u8 8),(R (R (R (R Z5565 u63 63) u87 87) u103 103) u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6408,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z504,(R Z4336 u86 86),(R Z7464 u80 80),Z504⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5161 u120 120),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2272,Z5687,Z2272,Z2272⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6688 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z601,(R Z4608 u120 120),Z7709,Z601⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5262 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2383 45),(R (R Z5806 u63 63) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,Z6845,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R Z7144 u64 64),(R u1 Z102 1)⟩,⟨(R u84 Z1019 84),(R Z4974 u87 87),(R Z7821 u44 44),(R u84 Z1019 84)⟩,⟨Z1936,(R Z5476 u86 86),Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R Z6234 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z317,(R Z4079 u96 96),Z7372,Z317⟩,⟨Z1350,(R Z5090 u86 86),Z1350,Z1350⟩,⟨Z2156,(R Z5587 u96 96),Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6516,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z524,(R (R (R Z4420 u63 63) u87 87) u127 127),(R Z7481 u80 80),Z524⟩,⟨(R u93 Z1488 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),(R Z5720 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6720,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4656,(R Z7726 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1762,(R Z5286 u103 103),Z1762,Z1762⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3505,(R Z6865 u44 44),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z6916 u64 64),(R u65 Z20 65)⟩,⟨Z750,(R (R (R Z4719 u63 63) u120 120) u127 127),Z7755,Z750⟩,⟨Z1825,(R (R Z5419 u86 86) u87 87),Z1825,Z1825⟩,⟨(R u113 Z2508 113),Z5935,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3773,(R Z7198 u80 80),(R (R Z166 u8 8) u20 20)⟩,⟨Z1101,(R (R Z5004 u96 96) u103 103),(R Z7847 u64 64),Z1101⟩,⟨Z1973,(R (R (R Z5508 u63 63) u86 86) u127 127),Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z6314 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4158 u103 103),(R Z7434 u80 80),(R u65 Z440 65)⟩,⟨Z1394,(R Z5119 u103 103),Z1394,Z1394⟩,⟨Z2186,Z5633,Z2186,Z2186⟩,⟨(R Z2995 u124 124),Z6586,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z551,(R (R Z4524 u96 96) u103 103),(R Z7548 u44 44),Z551⟩,⟨(R u29 Z1510 29),(R Z5226 u87 87),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z5746 u63 63) u96 96) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R Z6779 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z6990,(R u1 Z37 1)⟩,⟨(R Z799 u8 8),(R Z4922 u86 86),(R Z7778 u44 44),(R Z799 u8 8)⟩,⟨Z1854,(R (R Z5443 u86 86) u96 96),Z1854,Z1854⟩,⟨(R u49 Z2525 49),Z6020,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3832,(R Z7274 u44 44),(R u1 Z206 1)⟩,⟨(R u29 Z1266 29),(R (R Z5032 u103 103) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2031,(R (R (R Z5538 u87 87) u96 96) u120 120),Z2031,Z2031⟩,⟨Z2768,(R Z6341 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z488,Z4236,(R Z7450 u80 80),Z488⟩,⟨(R u60 Z1417 60),(R Z5142 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2225,(R (R (R Z5662 u63 63) u96 96) u127 127),Z2225,Z2225⟩,⟨(R u60 Z3054 60),(R (R Z6652 u44 44) u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z576,Z4584,Z7693,Z576⟩,⟨(R Z1629 u64 64),(R Z5247 u96 96),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u109 Z2356 109),(R Z5784 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,Z6812,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R Z7071 u80 80),(R u65 Z69 65)⟩,⟨Z954,(R Z4960 u86 86),Z7806,Z954⟩,⟨(R u45 Z1873 45),(R (R Z5462 u86 86) u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2558 113),(R Z6168 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3879,(R Z7305 u80 80),(R Z270 u8 8)⟩,⟨Z1321,(R Z5059 u87 87),Z1321,Z1321⟩,⟨(R u72 Z2074 72),(R Z5570 u87 87),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),Z6428,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z508,(R Z4349 u86 86),(R (R Z7468 u44 44) u80 80),Z508⟩,⟨(R u29 Z1472 29),(R Z5166 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2279,Z5700,Z2279,Z2279⟩,⟨(R Z3180 u64 64),(R Z6697 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z611,(R (R Z4620 u63 63) u127 127),(R Z7713 u44 44),Z611⟩,⟨Z1729,(R (R (R Z5267 u63 63) u96 96) u127 127),Z1729,Z1729⟩,⟨(R u45 Z2395 45),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3469,Z6850,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7154 u44 44),(R u65 Z116 65)⟩,⟨(R u84 Z1023 84),(R Z4980 u96 96),(R Z7827 u44 44),(R u84 Z1023 84)⟩,⟨Z1945,(R (R (R Z5484 u86 86) u103 103) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6260,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4088,Z7383,(R Z323 u8 8)⟩,⟨Z1355,(R (R Z5094 u86 86) u103 103),Z1355,Z1355⟩,⟨(R Z2160 u44 44),(R Z5599 u96 96),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2933 113),(R Z6532 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4444,(R Z7486 u80 80),Z531⟩,⟨(R u93 Z1492 93),(R Z5188 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),(R (R Z5725 u96 96) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z6725,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z692,(R (R Z4671 u63 63) u127 127),(R Z7732 u64 64),Z692⟩,⟨Z1783,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1783,Z1783⟩,⟨Z2472,(R (R Z5842 u63 63) u127 127),Z2472,Z2472⟩,⟨Z3530,Z6871,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z6937 u80 80),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R (R Z4732 u63 63) u127 127),(R Z7762 u64 64),(R Z773 u80 80)⟩,⟨Z1834,(R (R Z5429 u86 86) u87 87),Z1834,Z1834⟩,⟨(R u113 Z2512 113),Z5968,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3795,(R Z7214 u64 64),(R u72 Z174 72)⟩,⟨(R Z1118 u24 24),(R (R Z5008 u96 96) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1983,(R (R (R Z5520 u63 63) u87 87) u127 127),Z1983,Z1983⟩,⟨Z2736,(R Z6319 u80 80),Z2736,Z2736⟩⟩,⟨⟨Z455,Z4184,(R Z7438 u80 80),Z455⟩,⟨Z1403,(R Z5123 u120 120),Z1403,Z1403⟩,⟨Z2205,Z5645,Z2205,Z2205⟩,⟨(R u60 Z3002 60),(R Z6598 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z557,(R Z4531 u96 96),Z7584,Z557⟩,⟨Z1553,(R Z5230 u87 87),Z1553,Z1553⟩,⟨(R u109 Z2328 109),(R Z5753 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,(R Z6785 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7007,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4928,(R Z7786 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1858,(R Z5447 u86 86),Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z6043 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,Z7283,(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z5037,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2036,(R (R (R Z5550 u63 63) u87 87) u127 127),Z2036,Z2036⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z6346 u64 64) u80 80),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z496,(R (R Z4250 u63 63) u127 127),(R (R Z7454 u44 44) u80 80),Z496⟩,⟨Z1425,(R (R (R Z5147 u63 63) u96 96) u127 127),Z1425,Z1425⟩,⟨Z2232,Z5674,Z2232,Z2232⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6672 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4590 u103 103),Z7701,(R Z588 u44 44)⟩,⟨Z1659,Z5253,Z1659,Z1659⟩,⟨(R u109 Z2360 109),(R Z5794 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3451,Z6834,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R (R Z7081 u64 64) u80 80),Z88⟩,⟨Z962,(R (R (R Z4965 u63 63) u86 86) u127 127),(R Z7811 u64 64),Z962⟩,⟨(R u45 Z1886 45),(R Z5466 u86 86),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2579 49),Z6200,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3946,Z7345,(R u72 Z284 72)⟩,⟨Z1328,(R Z5065 u103 103),Z1328,Z1328⟩,⟨(R u109 Z2115 109),(R Z5575 u87 87),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,Z6444,Z2846,Z2846⟩⟩,⟨⟨Z512,(R Z4361 u86 86),(R (R Z7472 u44 44) u80 80),Z512⟩,⟨(R u29 Z1476 29),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2289 u124 124),(R (R Z5709 u96 96) u103 103),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3195,Z6704,Z3195,Z3195⟩⟩,⟨⟨(R Z616 u80 80),(R Z4632 u103 103),(R (R Z7717 u44 44) u64 64),(R Z616 u80 80)⟩,⟨Z1749,(R Z5277 u103 103),Z1749,Z1749⟩,⟨(R u109 Z2421 109),(R Z5821 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3491,(R Z6856 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7168,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4984,(R (R Z7831 u44 44) u64 64),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1951,(R Z5489 u86 86),Z1951,Z1951⟩,⟨Z2626,Z6284,Z2626,Z2626⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4105 u120 120),Z7390,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1359,(R (R Z5098 u86 86) u120 120),Z1359,Z1359⟩,⟨Z2171,(R Z5606 u96 96),Z2171,Z2171⟩,⟨(R u60 Z2950 60),(R Z6544 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z536,(R (R Z4466 u63 63) u127 127),Z7514,Z536⟩,⟨(R u93 Z1498 93),(R Z5209 u86 86),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2309 45),(R (R Z5730 u96 96) u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3319,Z6753,Z3319,Z3319⟩⟩,⟨⟨Z714,(R (R Z4691 u63 63) u127 127),Z7738,Z714⟩,⟨Z1800,Z5296,Z1800,Z1800⟩,⟨Z2482,(R Z5848 u120 120),Z2482,Z2482⟩,⟨Z3536,Z6875,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z6941 u80 80),(R u65 Z28 65)⟩,⟨Z781,(R Z4910 u96 96),(R Z7769 u44 44),Z781⟩,⟨Z1845,(R Z5433 u86 86),Z1845,Z1845⟩,⟨(R u113 Z2516 113),Z5992,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3813,Z7242,(R u84 (R u72 Z179 72) 84)⟩,⟨Z1165,(R Z5021 u103 103),Z1165,Z1165⟩,⟨Z1995,(R Z5527 u87 87),Z1995,Z1995⟩,⟨Z2744,(R (R Z6323 u44 44) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z469,Z4203,(R Z7442 u80 80),Z469⟩,⟨Z1408,(R Z5130 u103 103),Z1408,Z1408⟩,⟨(R Z2212 u44 44),(R (R Z5652 u63 63) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3025 u63 63),Z6615,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z564,(R (R (R Z4549 u63 63) u96 96) u127 127),Z7619,Z564⟩,⟨(R u29 Z1564 29),(R Z5236 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3373,(R Z6789 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R Z7018 u44 44),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4933 u120 120),(R Z7793 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1864,(R (R (R Z5453 u63 63) u86 86) u127 127),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6082,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3866,(R Z7289 u64 64),Z244⟩,⟨Z1307,(R Z5043 u120 120),Z1307,Z1307⟩,⟨Z2044,(R (R (R Z5558 u63 63) u87 87) u127 127),Z2044,Z2044⟩,⟨Z2791,Z6370,Z2791,Z2791⟩⟩,⟨⟨Z500,(R Z4317 u86 86),(R (R Z7460 u64 64) u80 80),Z500⟩,⟨(R u84 Z1441 84),(R Z5157 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2238,(R Z5682 u103 103),Z2238,Z2238⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6680,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z594,Z4600,(R Z7705 u44 44),Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5258 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),Z5800,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3456,Z6839,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,Z7122,(R u1 Z92 1)⟩,⟨Z982,(R Z4970 u87 87),(R Z7817 u64 64),Z982⟩,⟨Z1924,(R (R (R Z5472 u63 63) u86 86) u127 127),Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6218,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z298 u86 86),Z4056,(R Z7355 u44 44),(R Z298 u86 86)⟩,⟨Z1343,Z5071,Z1343,Z1343⟩,⟨Z2133,(R (R (R Z5580 u63 63) u87 87) u127 127),Z2133,Z2133⟩,⟨(R (R Z2864 u24 24) u64 64),Z6504,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z518,(R Z4403 u87 87),(R Z7477 u80 80),Z518⟩,⟨(R u93 Z1484 93),Z5176,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u124 124),(R (R (R Z5716 u63 63) u96 96) u127 127),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3206,(R Z6712 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z7722 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1756,(R Z5281 u120 120),Z1756,Z1756⟩,⟨(R Z2457 u44 44),(R (R Z5828 u103 103) u120 120),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3498,Z6860,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7181 u44 44),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4990 u63 63) u127 127),(R Z7836 u64 64),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1961,(R (R Z5495 u86 86) u120 120),Z1961,Z1961⟩,⟨(R Z2651 u20 20),(R Z6299 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4120 u63 63) u127 127),(R Z7396 u64 64),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1369,(R (R Z5104 u87 87) u96 96),Z1369,Z1369⟩,⟨Z2176,Z5615,Z2176,Z2176⟩,⟨(R u60 Z2962 60),Z6560,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z542,Z4491,Z7531,Z542⟩,⟨(R u29 Z1502 29),(R (R Z5214 u86 86) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R (R Z5734 u96 96) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,Z6760,Z3327,Z3327⟩⟩,⟨⟨(R Z721 u80 80),(R Z4696 u120 120),Z7742,(R Z721 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5302 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2486 u80 80),(R (R Z5856 u63 63) u127 127),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3543,(R Z6880 u64 64),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34316 ok34316)
