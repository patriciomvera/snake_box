import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s31282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 9002947957855609290808) (lf 57349)) (node (lf 85835946946058649289785356) (lf 1008922875703066708) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548459) (lf 9371846808334429126708) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1071984265065775208) (lf 6510321741) (lf 6510321741))) (node (node (lf 9731907719) (lf 3178821) (lf 9731907719) (lf 9731907719)) (node (lf 12282355879) (lf 12214992950) (lf 12282355879) (lf 12282355879)) (node (lf 106115624272048) (lf 123159530176596) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990891) (lf 1098955282677235724) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 107212988088350) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 112160387203096) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 137998239318030) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9298226494919463764140) (lf 7969822183543728963604) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615582834835) (lf 918823944785068062) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460757) (lf 7896107270340352737310) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653084887) (lf 1071946881670430756) (lf 135804653084887) (lf 135804653084887)) (node (lf 958521) (lf 972891874627551264) (lf 958521) (lf 958521)))) (node (node (node (lf 1597579) (lf 3178785) (lf 8707908156658962727000) (lf 1597579)) (node (lf 86441664234464075638292494) (lf 783709907710230552) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4362575917) (lf 109963377180726) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 7969660047360073564168) (lf 16980353229) (lf 16980353229))) (node (node (lf 2885804043) (lf 3391829) (lf 2885804043) (lf 2885804043)) (node (lf 15637733513) (lf 14362476630) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 698140414741495816) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 666610812324053006) (lf 15906709733) (lf 15906709733))) (node (node (lf 936845489248239752) (lf 139648916652158) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131403384971407) (lf 7527046286976412385308) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 936833944576983060) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 1062931982679539734) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 11544059948) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 7527082324569524437036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 1130537658029604902) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 8560036937906308562980) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (node (lf 35736342732825) (lf 918820095554846748) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980091053) (lf 116561118134336) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 7674584199774221926408) (lf 17114587351) (lf 17114587351))) (node (node (lf 86321394720901) (lf 3211625) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936280432214152) (lf 7526983234382605828120) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7047028745) (lf 1130531058946473992) (lf 7047028745) (lf 7047028745)) (node (lf 16577798375) (lf 8781388847497343172622) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190509573) (lf 954870333587488792) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318524526737) (lf 7822320292945868685340) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 972862741730230294) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 9076770944255903072278) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48929945329673) (lf 900827139937992756) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 123156845821996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307448473) (lf 1107982275759226928) (lf 119311307448473) (lf 119311307448473)) (node (lf 1148555359906676926) (lf 8707800041680603316260) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 10773132750418740527108) (lf 900814493138354220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 117661166649416) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 7969930263337716285448) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 7896026202248525037592) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 85221546967052) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 1062930883167911956) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 819744752848519196) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308953267) (lf 7084333437505344225310) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 118757658394656) (lf 134705007239381) (lf 134705007239381)) (node (lf 140204310192311) (lf 96761721258016) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101715094446217) (lf 1144014371850010678) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 8265096203806836424750) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 127553751547974) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 936845484885590064) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 9518673074317735018500) (lf 3375385) (lf 972891874627551302) (lf 9518673074317735018500)) (node (lf 85837127663780156267462668) (lf 14362894422) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 116560312827956) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1108013062084804712) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432581) (lf 3342661) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503515783) (lf 1135012668878323776) (lf 15503515783) (lf 15503515783)) (node (lf 5704884297) (lf 9371954913417183887446) (lf 5704884297) (lf 5704884297)) (node (lf 1990819) (lf 7674584201973245181964) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015053) (lf 107214061830190) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026184060967) (lf 8265105198911463276568) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040730827) (lf 1062934733740933134) (lf 16040730827) (lf 16040730827)) (node (lf 69826438291503) (lf 1044916484390305812) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171548823) (lf 1134996726899245086) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 112160789856286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568621101266) (lf 1130500274633703462) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 860249) (lf 1044953867785797664) (lf 860249) (lf 860249)))) (node (node (node (lf 1089541) (lf 3195173) (lf 9076897092324469669996) (lf 1089541)) (node (lf 105014031999119) (lf 900803498022076440) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107765) (lf 9371900852629469298742) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 675614715594063880) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3408215) (lf 11476787339) (lf 11476787339)) (node (lf 12416491657) (lf 16912613500) (lf 12416491657) (lf 12416491657)) (node (lf 4899528713) (lf 747682759421771784) (lf 4899528713) (lf 4899528713)) (node (lf 15906676901) (lf 9002686725987477143566) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 734173610880778264) (lf 12013707411) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 7527082315773431414812) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513262256791060552) (lf 1130533258775068692) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007157) (lf 6789140491931134230550) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768341) (lf 1144008874291871788) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 100067101294636) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385241) (lf 96767425691696) (lf 5973385241) (lf 5973385241)) (node (lf 1139548161054703836) (lf 7969786163542802956324) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 10625612834976808796184) (lf 1134992877669023772) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 117660629778496) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 9002803816279254106120) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479126669) (lf 3195245) (lf 112710479126669) (lf 112710479126669)) (node (lf 15772000427) (lf 7527046284777389129752) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 1098963530357309448) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 1044913185855422478) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657363) (lf 13087473688) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460909) (lf 9298077833243826683932) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1130534358420930582) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 828752495148040224) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092911641) (lf 1008905283517022260) (lf 48932092911641) (lf 48932092911641)) (node (lf 1515577) (lf 7084369475098456277038) (lf 1515577) (lf 1515577)) (node (lf 977398781112287384) (lf 936849887965347896) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 8523849793) (lf 8560262117887677497380) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 10134610055) (lf 10134610055)) (node (lf 12148121765) (lf 954858788178526254) (lf 12148121765) (lf 12148121765)) (node (lf 17114325151) (lf 138551887888456) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 8560262102494514708488) (lf 876645) (lf 876645))) (node (node (lf 1215988393071165446) (lf 3473789) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 130303739125901) (lf 7527136356769936703512) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996941) (lf 1130531059214909452) (lf 5167996941) (lf 5167996941)) (node (lf 13429720636300764741676) (lf 6493992585651732906004) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230220957885309074) (lf 1008895937198424092) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64324987412517) (lf 98966650126366) (lf 64324987412517) (lf 64324987412517)) (node (lf 990910679573217428) (lf 130852286480416) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144050111280234678) (lf 1098975073886666784) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 972878684850667656) (lf 954870336271843392) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 138550143057966) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 130852286480454) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 8707800048277673082928) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1044953867785797702) (lf 1335429)) (node (lf 990878240020267148) (lf 16912769148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 123157382692916) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 1108015261108060268) (lf 8389369885) (lf 8389369885))) (node (node (lf 13490004101) (lf 3293511) (lf 13490004101) (lf 13490004101)) (node (lf 12416508069) (lf 963880281084444744) (lf 12416508069) (lf 12416508069)) (node (lf 1459221259950292996) (lf 139653010145376) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7852597349) (lf 9002749775282748817420) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559503) (lf 107215269789760) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026049777679) (lf 138548666662936) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 85222083526676) (lf 16040681615) (lf 16040681615)) (node (lf 17114718439) (lf 9003056024455457079316) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985488019) (lf 810742501865848876) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 117658348077086) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 936839992360697894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872483031964266987576) (lf 1099008059235991584) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 73733) (lf 3162407) (lf 73733) (lf 73733)) (node (lf 999903581552459918) (lf 1134990678645768216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 9371954895824997842998) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 828737101985218568) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217805837) (lf 3440987) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637881009) (lf 6346382606463792283672) (lf 15637881009) (lf 15637881009)) (node (lf 57730333745223) (lf 828747552714588168) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1107963581577822222) (lf 7047274567) (lf 7047274567))) (node (node (lf 7748434236364146507923) (lf 783715955561054232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 9297969746852769595420) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 738675561106538518) (lf 15101206729) (lf 15101206729)) (node (lf 7852433461) (lf 8560027923010472411158) (lf 7852433461) (lf 7852433461))) (node (node (lf 31338296188951) (lf 878307492130979886) (lf 31338296188951) (lf 31338296188951)) (node (lf 100617327796375) (lf 105564659515436) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 1130522265537675312) (lf 123709622509781) (lf 123709622509781)) (node (lf 9335178535360133824700) (lf 7674674287159932289060) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3375413) (lf 1543577607) (lf 1543577607)) (node (lf 303139) (lf 864777999537930270) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 139650862661696) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 8560117987306438590472) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 95667712540696) (lf 1417261) (lf 1417261)) (node (lf 118761216090248) (lf 698136016963354636) (lf 118761216090248) (lf 118761216090248)) (node (lf 15638257865) (lf 8707538824106122330132) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670547) (lf 1144021517937393688) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544912) (lf 9298113862040845713436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 91269867290656) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 1044925280483049504) (lf 8523800663) (lf 8523800663))) (node (node (lf 84628054252200188107210760) (lf 1135014320561684532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558553) (lf 9371765740242601426990) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 1062950677531951160) (lf 761939) (lf 761939)) (node (lf 1024097) (lf 9076861023945032040484) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1122313) (lf 3440955) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 900818891184865332) (lf 15369412773) (lf 15369412773)) (node (lf 4362543153) (lf 9371900864724097204300) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 6051198665889813790732) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577741) (lf 9371810764144247308312) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 698140415144149006) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 7969732111551181389844) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 8264961087021922041886) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716052) (lf 90170355925028) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7986913369) (lf 972878680487821344) (lf 7986913369) (lf 7986913369))) (node (node (lf 253979) (lf 918844280247222307) (lf 253979) (lf 253979)) (node (lf 12416622745) (lf 7822284277342989189172) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 135250333057094) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 9003074054247129382960) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 9002983999846767853648) (lf 1335431)) (node (lf 1302559) (lf 1144052854756982908) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 105565330604086) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 6051198663690790535176) (lf 15101304989) (lf 15101304989))) (node (node (lf 13490135177) (lf 3178833) (lf 13490135177) (lf 13490135177)) (node (lf 11879637129) (lf 1144024266179592264) (lf 11879637129) (lf 11879637129)) (node (lf 1468220762355195910) (lf 130852286586990) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7315693605) (lf 8707800028486463782924) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559497) (lf 1179683) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318524510351) (lf 8264852999531353325596) (lf 97318524510351) (lf 97318524510351)) (node (lf 130855844003982) (lf 792718756500865044) (lf 130855844003982) (lf 130855844003982)) (node (lf 1990771) (lf 828744798566613014) (lf 1990771) (lf 1990771))) (node (node (lf 118209782210711) (lf 900827139401121836) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 138549069316126) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 1130531060959739942) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072827) (lf 6789149506826970382372) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 53328528793629) (lf 810733704497758236) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685058221) (lf 9298059838636526469184) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 1044909887320227848) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044936280432230564) (lf 8264843990133075312664) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047094345) (lf 936833943771676680) (lf 7047094345) (lf 7047094345)) (node (lf 7986798663) (lf 738668408912248846) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801122323) (lf 878307490654584856) (lf 46732801122323) (lf 46732801122323)) (node (lf 167130062790702) (lf 8265006121918684200988) (lf 167130062790702) (lf 167130062790702)) (node (lf 123709085556881) (lf 1130500273559961622) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706483601589) (lf 9076590800270807924758) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 18143619751945) (lf 1135002774548742190) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 7822338316140471222316) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 1071953478740197424) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310388927) (lf 972867685371658276) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617368583) (lf 3506485) (lf 2617368583) (lf 2617368583)) (node (lf 1400995) (lf 10604380190) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 116561655005256) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 972852292208869384) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 8264952076524132401176) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874766045320) (lf 738675560435449868) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040960235) (lf 792714901499150356) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 878296495806578716) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 138548935098396) (lf 12282405043) (lf 12282405043)) (node (lf 7852433429) (lf 101163324604448) (lf 7852433429) (lf 7852433429)) (node (lf 140204310421719) (lf 792724797103849504) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119307280507029) (lf 963877534855512118) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543157) (lf 105564793733166) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 114359611818054) (lf 1007711) (lf 1007711)) (node (lf 3162371) (lf 9076861025044543668262) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205143286557491204) (lf 3375425) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 12080775220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 139651667968076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 828739301008474124) (lf 1925351) (lf 1925351))) (node (node (lf 11745239183) (lf 107212585435160) (lf 11745239183) (lf 11745239183)) (node (lf 8707709976289488486564) (lf 8265042148516679974936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1130494775464869902) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598604) (lf 9002758786880050085908) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47830836371475) (lf 783715955963707422) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702322573461) (lf 8265006123018195828766) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 972867689868099620) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 114354578571296) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 7527172400960118521908) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1044953871208480856) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 972878680487936056) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 8560262128882793775160) (lf 90117)) (node (lf 85837127537679366701088780) (lf 14228676692) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548443) (lf 7822338320538517733428) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1130534363923857512) (lf 8389402717) (lf 8389402717))) (node (node (lf 110510650499207) (lf 3195205) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419399) (lf 900825488254632000) (lf 11745419399) (lf 11745419399)) (node (lf 106115490054320) (lf 138552693194836) (lf 106115490054320) (lf 106115490054320)) (node (lf 1925315) (lf 1107962482066194444) (lf 1925315) (lf 1925315))) (node (node (lf 11745353871) (lf 94568939913260) (lf 11745353871) (lf 11745353871)) (node (lf 26941189349415) (lf 7896161310237346398232) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 936833944174329870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 8707691946493453205524) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118207768879251) (lf 918841536971112478) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 109961766567966) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1098968479434702884) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597337) (lf 1044949469739221024) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1335443) (lf 3211553) (lf 9076861052532334362712) (lf 1335443)) (node (lf 86441664369572614550798358) (lf 810731505474502680) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362575901) (lf 9371846809433940754486) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 8707529810309797806088) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 12416589989) (lf 15033565280) (lf 12416589989) (lf 12416589989)) (node (lf 5436416071) (lf 1130485978969063432) (lf 5436416071) (lf 5436416071)) (node (lf 16443580645) (lf 6051198666989325418510) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 139651064135806) (lf 1204243) (lf 1204243)) (node (lf 131404458746023) (lf 94568469331996) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395977) (lf 1044920335634071572) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 1107967979624333334) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 13087637548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104703966975552176150) (lf 7822230229749414133804) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401625) (lf 1130538757541249062) (lf 5973401625) (lf 5973401625)) (node (lf 8389566573) (lf 6789194542823244169252) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 11074084997) (lf 11074084997)) (node (lf 53328528777241) (lf 954848892573876252) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091037) (lf 9298113881832055013440) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 9002749773083725561864) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743109) (lf 3228009) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 8264852997332330070040) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 1062934733338279944) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 9002749776382260445198) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 963859940656201752) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 109961632350236) (lf 12953460911) (lf 12953460911)) (node (lf 7718215763) (lf 1044920335768289302) (lf 7718215763) (lf 7718215763)) (node (lf 1135041812513980628) (lf 9076861016248450646038) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846101) (lf 918833290969448500) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076626847213796245654) (lf 138550008840236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622395033) (lf 1130538758212337712) (lf 123709622395033) (lf 123709622395033)) (node (lf 9408965512754617893054) (lf 8781587017975575740452) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9597689991) (lf 9597689991)) (node (lf 10773348923200854310916) (lf 918828891647868972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 9298122893429356281928) (lf 17114325175) (lf 17114325175)) (node (lf 123709958062288) (lf 8560226073697495678984) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 25840603750411) (lf 3375485) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390292621) (lf 8264961083723387158552) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 137998105100300) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 1098959680723746836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283269) (lf 878307490923020316) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 7895990176750040891422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510599237781) (lf 127553751547936) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805189939383) (lf 972874282441244704) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119307280490633) (lf 1144021519950659638) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639157) (lf 116559910174766) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 138004279394374) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 972874282441424944) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1044949469739221062) (lf 1106053)) (node (lf 103914386137229) (lf 15033720928) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 9298113875234985246772) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1130538761970434152) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907717) (lf 3162439) (lf 9731907717) (lf 9731907717)) (node (lf 100617059360903) (lf 1144019868133081152) (lf 100617059360903) (lf 100617059360903)) (node (lf 6778691661) (lf 138552827412566) (lf 6778691661) (lf 6778691661)) (node (lf 8929278100447367282850) (lf 7969732107153134878732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059469) (lf 98966986424372) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026184060943) (lf 117657945423896) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027415695) (lf 1071941932995690510) (lf 14027415695) (lf 14027415695)) (node (lf 1648378493627318318) (lf 8707800032884510294036) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 100615582834823) (lf 1144003926154002462) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 116558836432926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917878962176150) (lf 1130504672680280102) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 860217) (lf 1071975465952673824) (lf 860217) (lf 860217)))) (node (node (node (lf 872488965) (lf 3227941) (lf 872488965) (lf 872488965)) (node (lf 855771350710796430) (lf 954846693550620696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 8265105215404137693238) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 8707538817509052563464) (lf 6510338135) (lf 6510338135))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637880997) (lf 17046831230) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852103) (lf 1130494775062216712) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 738668406630514702) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161191059) (lf 878288798956634136) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 7822230220953321111580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 1071941933398343700) (lf 14027432137) (lf 14027432137)) (node (lf 7852679253) (lf 738672806958759958) (lf 7852679253) (lf 7852679253))) (node (node (lf 13745439023113) (lf 1144021519279570988) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 9297978762848117375020) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 138000521019440) (lf 6510288969) (lf 6510288969)) (node (lf 1139548161054703804) (lf 8560081973902582349860) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 738671712145571973) (lf 3211569) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10625756950164884652056) (lf 1144000076923781148) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 828737102924939272) (lf 1843297) (lf 1843297))) (node (node (lf 112711552868493) (lf 3244397) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452171) (lf 94568200896536) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 1130537656016338952) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108016365787996326) (lf 8560262105793049591822) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 99516071190675) (lf 1134996726496591896) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686289) (lf 9371864809538799108124) (lf 11879686289) (lf 11879686289)) (node (lf 16309215443) (lf 1130537656955863062) (lf 16309215443) (lf 16309215443)) (node (lf 1135041811574325428) (lf 90164651393056) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48932092846089) (lf 12080930868) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558581) (lf 7896026214343152943150) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905540248) (lf 1130517868027969592) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040481) (lf 8781695104366632828964) (lf 1040481) (lf 1040481)))) (node (node (node (lf 11208351879) (lf 3309881) (lf 11208351879) (lf 11208351879)) (node (lf 11611185285) (lf 963865987433283630) (lf 11611185285) (lf 11611185285)) (node (lf 9371810785588483047582) (lf 139651399532616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843811) (lf 9003074032256896827400) (lf 843811) (lf 843811))) (node (node (lf 1215997189164187654) (lf 3506557) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 97318390243469) (lf 7822284261949826400280) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241787981) (lf 1062934733606715404) (lf 6241787981) (lf 6241787981)) (node (lf 139104127639757) (lf 6789140490831622602772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230218758660702340) (lf 1008913529384468508) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 9297969747952281223198) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 747687708499165220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1112522164304265398) (lf 1107982273275625504) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850651272) (lf 1008913531800387648) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416639129) (lf 139649654702126) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 138004682096710) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 9002947953457562779696) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1062968266563715142) (lf 1597573)) (node (lf 990895282651873428) (lf 16913031292) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056371) (lf 138550545711156) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1130538762238869612) (lf 15101305045) (lf 15101305045))) (node (node (lf 10268844169) (lf 3342663) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 1008916277358231624) (lf 11208532105) (lf 11208532105)) (node (lf 1459221260487163908) (lf 9372081019704308629600) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 860261) (lf 9002803818478277361676) (lf 860261) (lf 860261))) (node (node (lf 97316510998665) (lf 109962102702152) (lf 97316510998665) (lf 97316510998665)) (node (lf 91276186993368266130636814) (lf 139648178307096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040845455) (lf 738675560972320788) (lf 16040845455) (lf 16040845455)) (node (lf 140203773452463) (lf 9003074038853966594068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532435) (lf 819749701120606252) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 9371909846634584522782) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1130517866820010022) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 1108015258624950304) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 711654512695427100) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 138550679928886) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 74771488571400) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887652997285959254020) (lf 3318163) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15637815433) (lf 7084252369413516525592) (lf 15637815433) (lf 15637815433)) (node (lf 48933166964745) (lf 1130504670667014152) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 6125057700878335901710) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 878297595049787416) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 100066027552796) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027399313) (lf 747682760361295894) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 747680006213517334) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48930482233367) (lf 900827139535339566) (lf 48930482233367) (lf 48930482233367)) (node (lf 135801968418983) (lf 7527172396562072010796) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441764553) (lf 1044931880975925296) (lf 119311441764553) (lf 119311441764553)) (node (lf 2089087) (lf 7969822192339821985828) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 900806796556959774) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 9372081002112122585152) (lf 4228243487) (lf 4228243487)) (node (lf 6510223393) (lf 8707691939896383438856) (lf 6510223393) (lf 6510223393))) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 6715425574329711493144) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557309112456) (lf 698139315498287116) (lf 127557309112456) (lf 127557309112456)) (node (lf 15638241481) (lf 9002686729286012026900) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321931657349) (lf 734173611149213724) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 117658213859356) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 137999849668640) (lf 5704933397) (lf 5704933397)) (node (lf 8523800631) (lf 1062939679260966944) (lf 8523800631) (lf 8523800631))) (node (node (lf 84628054252200188107194376) (lf 1144013272338382900) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362543159) (lf 7379562416274619760686) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 1071957876786708536) (lf 1007709) (lf 1007709)) (node (lf 1024065) (lf 9002803832771928522790) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1188963496369373188) (lf 3473723) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 99517413499013) (lf 918833289694380084) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543137) (lf 117661435084876) (lf 4362543137) (lf 4362543137)) (node (lf 1990885) (lf 8707529812508821061644) (lf 1990885) (lf 1990885))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 130304812884133) (lf 7527172385566955733016) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315496973) (lf 85221680873486) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590573) (lf 8560027921910960783380) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650343447) (lf 1144003926019784732) (lf 30238650343447) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 100066161770526) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 137999715713060) (lf 1761367) (lf 1761367)) (node (lf 974953) (lf 1062950674377408544) (lf 974953) (lf 974953))) (node (node (lf 1286299) (lf 918844288233209928) (lf 1286299) (lf 1286299)) (node (lf 12953526425) (lf 8265006135112823734324) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 138005219033158) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 9076861030542101807152) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 8707908152260916215888) (lf 1597575)) (node (lf 18144022421519) (lf 702645114417414168) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150015983770) (lf 9298023804341949300790) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 6789068426640514777096) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379382255801213173892) (lf 3211601) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637815463) (lf 13691387980) (lf 15637815463) (lf 15637815463)) (node (lf 1468229558448218118) (lf 698134917183275016) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 958565) (lf 8560262104693537964044) (lf 958565) (lf 958565))) (node (node (lf 792713258540826760) (lf 1335440) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524477583) (lf 86871887822876) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159822) (lf 1130500273425743892) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 111830139851395719213236274) (lf 82468069965846) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6715326495144419672198) (lf 918828892922937388) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 139648580960286) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 1062940781927301158) (lf 6510288983) (lf 6510288983)) (node (lf 2089211) (lf 747687702794911780) (lf 2089211) (lf 2089211)))) (node (node (node (lf 172037) (lf 3326247) (lf 172037) (lf 172037)) (node (lf 35736342749209) (lf 819740903752515612) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685058205) (lf 9371846814931498893376) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 1062924286098145288) (lf 17114603743) (lf 17114603743))) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 1044931881714614408) (lf 85772107743256) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436416009) (lf 972862740790706184) (lf 5436416009) (lf 5436416009)) (node (lf 7986798631) (lf 7674584203072756809742) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004497941) (lf 900827138058944536) (lf 29139004497941) (lf 29139004497941)) (node (lf 167130062790700) (lf 105563585773596) (lf 167130062790700) (lf 167130062790700)) (node (lf 123709085524113) (lf 1130504671606538262) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664461525) (lf 9002839852772854530070) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31338296188949) (lf 1144009973803499566) (lf 31338296188949) (lf 31338296188949)) (node (lf 135801968320663) (lf 112161729380396) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441666201) (lf 1098975076504469552) (lf 119311441666201) (lf 119311441666201)) (node (lf 1148555360443678942) (lf 1044925280483328036) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764852231) (lf 3522869) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 783720902826508332) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 9298113886230101524552) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 1044909887320539144) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046286980976582794) (lf 3424633) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926672416781) (lf 98966247473176) (lf 59926672416781) (lf 59926672416781)) (node (lf 1486246156249423882) (lf 747682759690207244) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 15906726091) (lf 828743699054985236) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 783715955829489692) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 139648446742556) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 10402447392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421687) (lf 972868784883023904) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101715094462601) (lf 1008906383028650038) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 9371810776238875213870) (lf 3825639449) (lf 3825639449)) (node (lf 778267) (lf 138002668585030) (lf 778267) (lf 778267)) (node (lf 3187075) (lf 828759093157494832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989885655097350) (lf 3408193) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 10847144912193109418018) (lf 1135006071808557108) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 869299194305118384) (lf 9372081008709192351820) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 936825693675978764) (lf 1990887) (lf 1990887))) (node (node (lf 10671480971) (lf 89620667826204) (lf 10671480971) (lf 10671480971)) (node (lf 8707655931444491223180) (lf 109961363914776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 792718756098211854) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598572) (lf 8560081965106489327636) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 105563719991326) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1044925283906158628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986683961) (lf 118753161953312) (lf 7986683961) (lf 7986683961))) (node (node (lf 1286173) (lf 1008918479804039244) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 7822320306140008218676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1130531064315183192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 1044936275599605816) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 9076770962947600744504) (lf 155653)) (node (lf 85837127663781805736280084) (lf 1135023665269669972) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2056381) (lf 112162266251316) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 1099005862830047336) (lf 6510321693) (lf 6510321693))) (node (node (lf 10268778631) (lf 3227973) (lf 10268778631) (lf 10268778631)) (node (lf 12282290311) (lf 1008911879311720512) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 139652204838996) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 6789140486433576091660) (lf 1925283) (lf 1925283))) (node (node (lf 6420178585566483398790) (lf 107213927612460) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349391) (lf 116558433779736) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 1044920335231418382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 9002839851673342902292) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 1008913529518686238) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 9298059819944828796958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1107975678689460260) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597305) (lf 1062963868517138464) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1597587) (lf 3244321) (lf 9076861061328427384936) (lf 1597587)) (node (lf 86441664369572614550798350) (lf 819738704729260056) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 112162400469046) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 9002677715489687502856) (lf 16980353181) (lf 16980353181))) (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 11879620745) (lf 1135030261064368224) (lf 11879620745) (lf 11879620745)) (node (lf 5973286983) (lf 85221278220296) (lf 5973286983) (lf 5973286983)) (node (lf 15638241445) (lf 9002677718788222386190) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 734172511369134104) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 95667980976156) (lf 131403384938639) (lf 131403384938639)) (node (lf 184723389907016) (lf 1130531059751780372) (lf 184723389907016) (lf 184723389907016)) (node (lf 16577880243) (lf 6125057705276382412822) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 1135001675037114412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 98967589650476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 828759098861748272) (lf 6510288981) (lf 6510288981)) (node (lf 114852565098911132447113276) (lf 792723699068698660) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293661) (lf 1008892088102420508) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 9371900858127027437632) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 747672309632122888) (lf 2089183) (lf 2089183))) (node (node (lf 112709673787525) (lf 3309929) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154485291) (lf 86871619387416) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 1071941932593037320) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 9076536752677232869390) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980732527781374738436) (lf 1008895936929988632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702673) (lf 7822338307344378200092) (lf 11879702673) (lf 11879702673)) (node (lf 14430150867) (lf 1130531059885998102) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980596) (lf 747687700647411744) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31338296188937) (lf 954862087988478004) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653869361651826838) (lf 139649520484396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638600) (lf 101165472202808) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1040509) (lf 9002947946860493013028) (lf 1040509) (lf 1040509)))) (node (node (node (lf 10134560903) (lf 3178809) (lf 10134560903) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 11543904300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 9371909869724328706120) (lf 12819226783) (lf 12819226783)) (node (lf 123709823844560) (lf 8707800026287440527368) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 25840603750407) (lf 3416479) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304007577771) (lf 100065759117336) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 936833944040112140) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1107966880112705556) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 918841536836894748) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 95668115193886) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 138004279394336) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050111280365782) (lf 1062946276330831904) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 119309428007061) (lf 900827140743299136) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974297) (lf 123156980039726) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 129752774836294) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 1044931877553094704) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 1062963868517138502) (lf 1138821)) (node (lf 121506572181645) (lf 15033983072) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056383) (lf 8265105214304626065460) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1071986464089030764) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499205) (lf 3211591) (lf 110510650499205) (lf 110510650499205)) (node (lf 8486322024707295297670) (lf 918844284810657864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704884229) (lf 139652339056726) (lf 5704884229) (lf 5704884229)) (node (lf 1876069) (lf 8560027917512914272268) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015049) (lf 100066498052150) (lf 97316511015049) (lf 97316511015049)) (node (lf 25841409253391) (lf 123155503644696) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966988943) (lf 1130534357884059662) (lf 14966988943) (lf 14966988943)) (node (lf 17114718443) (lf 9002947938064399990804) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879239) (lf 783720904101576748) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 9298113863140357341214) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068054) (lf 91269867552806) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 729145) (lf 1108004263508508704) (lf 729145) (lf 729145)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 999886538786652302) (lf 1008889889079164952) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107757) (lf 117659958689846) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 9002686722688942260232) (lf 8523620447) (lf 8523620447))) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 15637717129) (lf 1144052853481914492) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874311) (lf 792718755695558664) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 792711602964267022) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 774708756306296856) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 8264952078723155656732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206733) (lf 85222217744406) (lf 15101206733) (lf 15101206733)) (node (lf 8389566549) (lf 7674584207470803320854) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759301653) (lf 810743601377476654) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669479) (lf 9371765739143089799212) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 936845489918836784) (lf 6510288921) (lf 6510288921)) (node (lf 1139548161054572732) (lf 9002803831672416895012) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (node (lf 10625756967207516225560) (lf 774706006990356510) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228309039) (lf 9371954901322555981888) (lf 4228309039) (lf 4228309039)) (node (lf 53332689952801) (lf 7674674271766769500168) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 95118293049477) (lf 3309933) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772016811) (lf 7084333434206809341976) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 1107970729612066824) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 9076861011850404134926) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 1135014318682636312) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 8265096193911231774748) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 1130538756467507222) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 936838887815544864) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210772) (lf 13087703092) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772813337) (lf 100067235512366) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627771322520) (lf 1044936279022436408) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1040449) (lf 9076843009546522525732) (lf 1040449) (lf 1040449)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 15369347237) (lf 11678122030) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 9372081006510169096264) (lf 1581121) (lf 1581121)) (node (lf 13060808272824844976162) (lf 9076861008551869251592) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 1215997190170861574) (lf 3539325) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130304007577765) (lf 8265006119719660945432) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529805) (lf 1071941932861472780) (lf 7315529805) (lf 7315529805)) (node (lf 139104127639725) (lf 738671707447132180) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957683957892) (lf 10940022812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 7379517371482252951582) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098997070630109332) (lf 792723704772952100) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1144050110474928310) (lf 101159767834656) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1269787) (lf 12886237248) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 7084369478396991160372) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 134150821412934) (lf 2056415) (lf 2056415)) (node (lf 3383707) (lf 8560262124484747264048) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 1108015258624950342) (lf 1138823)) (node (lf 990895282651873420) (lf 17046986878) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 139650057355316) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 1130538762373087342) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 3244363) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637733541) (lf 13422952520) (lf 15637733541) (lf 15637733541)) (node (lf 1459221260487196676) (lf 139654889193596) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7047258149) (lf 972854491232124940) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697043081) (lf 109964250185800) (lf 114908697043081) (lf 114908697043081)) (node (lf 91277957943850287122169894) (lf 7084261378811794538524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130856783577290) (lf 747682760227078164) (lf 130856783577290) (lf 130856783577290)) (node (lf 17114718383) (lf 9076861015148939018260) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985488007) (lf 878307491996762156) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 123155906297886) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 1130522264866586662) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 1108016358136594464) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 2483134469) (lf 2483134469)) (node (lf 18144022470681) (lf 774704907478728732) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559197) (lf 139650191573046) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 936823494652723208) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15637880969) (lf 7379400274593406222360) (lf 15637880969) (lf 15637880969)) (node (lf 57729259986953) (lf 85221278531592) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 6493992582353198022670) (lf 7449927751) (lf 7449927751))) (node (node (lf 29138736029715) (lf 810737553325326360) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369129474381430828) (lf 9371765730346996776988) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206673) (lf 1130494776001740822) (lf 15101206673) (lf 15101206673)) (node (lf 139104664576213) (lf 9002758787979561713686) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301641) (lf 918841538044854318) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418967) (lf 7896107278036934131756) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764505) (lf 1130531061630828592) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523800687) (lf 8560118002699601379364) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 963857191340261406) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 112163608428616) (lf 8523341855) (lf 8523341855)) (node (lf 106389051217826615441096736) (lf 9002839845076273135624) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 7084360455804573614104) (lf 24741897609229) (lf 24741897609229)) (node (lf 127557845983368) (lf 698140415009931276) (lf 127557845983368) (lf 127557845983368)) (node (lf 128108541542600) (lf 738671705165398036) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339658901) (lf 878288799225069596) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 123155772080156) (lf 3691421747) (lf 3691421747)) (node (lf 7852466261) (lf 96767425511456) (lf 7852466261) (lf 7852466261)) (node (lf 7986667575) (lf 1098968476816801824) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 878307492667850806) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655833) (lf 7527136368864564609070) (lf 3825655833) (lf 3825655833)) (node (lf 778323) (lf 1130534360702631992) (lf 778323) (lf 778323)) (node (lf 8389402689) (lf 972868784883286054) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 9740205143286557491204) (lf 3522875) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 954862086713409588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362477601) (lf 123158993305676) (lf 4362477601) (lf 4362477601)) (node (lf 1876163) (lf 9002677717688710758412) (lf 1876163) (lf 1876163))) (node (node (lf 96217938927759) (lf 107214463729699) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739076749) (lf 7822320290746845429784) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 738675560569667598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 8707601874500905631764) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836387863) (lf 774708756708950046) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 7379562407478526738462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 936838892849070116) (lf 65426915254343) (lf 65426915254343)) (node (lf 974905) (lf 1098979471933243424) (lf 974905) (lf 974905))) (node (node (lf 1302683) (lf 963880284506996808) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 105565196386356) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 1044949473161969744) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 9076897059339120836656) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 9003074071839315427408) (lf 1204363)) (node (lf 34636831121423) (lf 711652313672171544) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 9371810780636921724982) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 666607516339306504) (lf 16980353237) (lf 16980353237))) (node (node (lf 1138699) (lf 3244369) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 14228258900) (lf 12416508041) (lf 12416508041)) (node (lf 12027736550504451858438) (lf 698136016694919176) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852564517) (lf 9003074034455920082956) (lf 7852564517) (lf 7852564517))) (node (node (lf 936828446616682632) (lf 1597584) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403519221903) (lf 9297870667660967264284) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783577230) (lf 85222083837972) (lf 130856783577230) (lf 130856783577230)) (node (lf 16577896691) (lf 936831191234117654) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 918841537910636588) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 7527055302971760164908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 1071947981182058534) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056435) (lf 7674593222366639472676) (lf 2056435) (lf 2056435)))) (node (node (node (lf 303109) (lf 3375405) (lf 303109) (lf 303109)) (node (lf 53328528793625) (lf 864776900026302492) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980091061) (lf 112163071557696) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 1098953083653980168) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049483) (lf 3309923) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044936279761125512) (lf 7084261376612771282968) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7047159881) (lf 1130522262853320712) (lf 7047159881) (lf 7047159881)) (node (lf 6912794663) (lf 7969732108252646506510) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190542357) (lf 918841536568459288) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 9371810766343270563868) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229187940496) (lf 85222218055702) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664461493) (lf 9076626829067826954262) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48930482233365) (lf 819754099167117364) (lf 48930482233365) (lf 48930482233365)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 1130537658700693552) (lf 123709622493385) (lf 123709622493385)) (node (lf 1148555360443678910) (lf 7969930278730879074340) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 810742500590780460) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 9371900862525073948744) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 1062924286098456584) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 7084369463003828371480) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679563) (lf 792718755963994124) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 972858889278324756) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 878297595318222876) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308936883) (lf 7527046288075924013086) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771155) (lf 16844898336) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310323415) (lf 1071947978161569824) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119307280507017) (lf 13087719478) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543129) (lf 109962840309806) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 118757658394694) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195139) (lf 7674674293757002055728) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188989885655097348) (lf 3440961) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 10847144907794593103878) (lf 1144013271063314484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115624304824) (lf 8265105231896812109908) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 972854491231813644) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 107212853870620) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488486540) (lf 9298059816646293913624) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472298815690) (lf 1130504671069667342) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1067481769849749676) (lf 8707655917696434176020) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546404981246148614) (lf 819744752982736926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 9298023791147809767454) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 1130531060825522212) (lf 135804250415315) (lf 135804250415315)) (node (lf 958569) (lf 127550328717344) (lf 958569) (lf 958569))) (node (node (lf 18143888187405) (lf 13691805772) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564861) (lf 109963242962996) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1062968269717995608) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 7969930289725995352120) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 9076861034940148318264) (lf 90119)) (node (lf 85837127663781805736280076) (lf 1144030864524427348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564851) (lf 8265096207105371308084) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1130537662458789992) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004103) (lf 3293509) (lf 13490004103) (lf 13490004103)) (node (lf 15503646887) (lf 12886081600) (lf 15503646887) (lf 15503646887)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 738667309400621068) (lf 1990851) (lf 1990851))) (node (node (lf 79724190736521) (lf 95668451541038) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189316623) (lf 9371900836136794882072) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298815628) (lf 1130531059349127182) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826438324271) (lf 936830091722801172) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985504407) (lf 13087522846) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 9371846796239801221150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 792724804284579878) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852466233) (lf 1107999865461932064) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 9076870070726705397868) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 864774701003046936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 116560447045686) (lf 4094074909) (lf 4094074909)) (node (lf 9298167940976408625308) (lf 6124994647185017716744) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 15637815461) (lf 1144037460319125600) (lf 15637815461) (lf 15637815461)) (node (lf 7047028807) (lf 738675560167014408) (lf 7047028807) (lf 7047028807)) (node (lf 16443613413) (lf 6051207674188580175886) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 878287699444989976) (lf 10134659219) (lf 10134659219)) (node (lf 131404458745999) (lf 7379508363183486566428) (lf 131404458745999) (lf 131404458745999)) (node (lf 184724396580936) (lf 1062934734143586324) (lf 184724396580936) (lf 184724396580936)) (node (lf 9224480056519836713138) (lf 6493992586751244533782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 1135014320024813612) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 7527091331768779194412) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1130504673351368752) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664527037) (lf 7674638258362913259556) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 53330676293657) (lf 10470162460) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592311) (lf 8265105220901695832128) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 7674638242969750470664) (lf 1826975) (lf 1826975))) (node (node (lf 95118293082253) (lf 3342697) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 7379472332187444281368) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 1130534357481406472) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 972855590743752718) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783057) (lf 112160655638556) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 1062934734277804054) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513849524) (lf 792723697592205344) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48930482233353) (lf 963869287243235380) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 98967723868206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638552) (lf 138001057890360) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8523849825) (lf 9076734923155465437220) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 900815592649981998) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 123158724870216) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 9002947931467330224136) (lf 843877) (lf 843877))) (node (node (lf 9961448981879698046982) (lf 3441021) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130303739125925) (lf 7379562404179991855128) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448843) (lf 1044920335097200652) (lf 5436448843) (lf 5436448843)) (node (lf 68726792233005) (lf 6125057704176870785044) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822122132367603810436) (lf 954852741669879836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140480991253) (lf 7822230222052832739358) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854716114) (lf 129752774836256) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050111280365750) (lf 1071953475719790624) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 119309428007049) (lf 918841539252813888) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526455) (lf 9371954891426951331886) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 138004547862598) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 1098975073886847024) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1098992666072973382) (lf 1204357)) (node (lf 846763051944411276) (lf 1135030262339436640) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 117659824472116) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1099008061853302892) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778629) (lf 3227975) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 954873081829687368) (lf 11879637157) (lf 11879637157)) (node (lf 1459212463857270788) (lf 138553498501216) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7315726437) (lf 8707601870102859120652) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059465) (lf 105564056191040) (lf 114908697059465) (lf 114908697059465)) (node (lf 34637770711055) (lf 9371954879332323426328) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730767) (lf 698140415546802196) (lf 16040730767) (lf 16040730767)) (node (lf 140203773485231) (lf 8560262109091584475156) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782161559) (lf 878297596391964716) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 8265105202209998159902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621101206) (lf 137999849930790) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 7047159865) (lf 1108013059601661984) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 2483101701) (lf 2483101701)) (node (lf 999903581552459926) (lf 10201727000) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107741) (lf 123157516910646) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 9076473698983914684424) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957888523) (lf 3359067) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416589961) (lf 5829873772398985314328) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 1130500272620437512) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 972855590743441422) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161207443) (lf 878296495538143256) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 98966515908636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 82471626735638) (lf 14027432081) (lf 14027432081)) (node (lf 8389566517) (lf 7969732112650693017622) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143619768329) (lf 819750800632234030) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669463) (lf 7527136367765052981292) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 972874286937866288) (lf 5973286937) (lf 5973286937)) (node (lf 1139548160517701820) (lf 828752496087728164) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1006706695) (lf 3309873) (lf 1006706695) (lf 1006706695)) (node (lf 10625756967207516209176) (lf 783713206245113886) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228309023) (lf 138551351017536) (lf 4228309023) (lf 4228309023)) (node (lf 6510288977) (lf 7969822176946659196936) (lf 6510288977) (lf 6510288977))) (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 7379481339386699038744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557846040777) (lf 1130538755527983112) (lf 127557846040777) (lf 127557846040777)) (node (lf 1621353597059760200) (lf 675621310113693716) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339626131) (lf 1144003925751349272) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460881) (lf 116558702215196) (lf 12953460881) (lf 12953460881)) (node (lf 8929188018558074372242) (lf 90170355646496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 972867685371379744) (lf 7986896951) (lf 7986896951))) (node (node (lf 84628054252196339615170568) (lf 1135006073083625524) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655861) (lf 9297978763947629002798) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 1130531062167699512) (lf 778333) (lf 778333)) (node (lf 8523620417) (lf 9003074047650059616292) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 747680011046158471) (lf 3391803) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12148056197) (lf 864790094165835828) (lf 12148056197) (lf 12148056197)) (node (lf 35737953509409) (lf 116561923440716) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892581) (lf 666609712812425228) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365067) (lf 3359103) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511117) (lf 105563317338136) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448781) (lf 1098963530625744908) (lf 5436448781) (lf 5436448781)) (node (lf 130307900154029) (lf 7674584206371291693076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957885309060) (lf 13087506460) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 7527091324072197799966) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 828752501791981604) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 936849882931986464) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 13087801408) (lf 237595) (lf 237595)) (node (lf 106115288703129) (lf 100067638165556) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 138005084799046) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 9076770958549554233392) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 8560262142076933308496) (lf 1204359)) (node (lf 8117414155484147122316) (lf 17047249022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 8265006136212335362102) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 666607513789169672) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490069641) (lf 3457357) (lf 13490069641) (lf 13490069641)) (node (lf 12416589991) (lf 1135017066924834888) (lf 12416589991) (lf 12416589991)) (node (lf 1468229559387750471) (lf 129752774959212) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 893029) (lf 1044912086343794700) (lf 893029) (lf 893029))) (node (node (lf 114910844559501) (lf 112163273441356) (lf 114910844559501) (lf 114910844559501)) (node (lf 91277957943850287122169870) (lf 7526983236581629083676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122059750981774) (lf 1130494775867523092) (lf 122059750981774) (lf 122059750981774)) (node (lf 1144045712696983726) (lf 738672804677025814) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171532423) (lf 900814494413422636) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508503) (lf 9371954882630858309662) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 1044926383417786406) (lf 5973401685) (lf 5973401685)) (node (lf 1007731) (lf 1108019656671526944) (lf 1007731) (lf 1007731)))) (node (node (node (lf 106501) (lf 3260711) (lf 106501) (lf 106501)) (node (lf 35736342749213) (lf 783712106733486108) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980123837) (lf 109964048269376) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 972852292208558088) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720907) (lf 3408225) (lf 86321394720907) (lf 86321394720907)) (node (lf 828759099600830600) (lf 7526974227183351070744) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5973352521) (lf 137997836664840) (lf 5973352521) (lf 5973352521)) (node (lf 7449927719) (lf 6789140487533087719438) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509587) (lf 819744752580083736) (lf 46731190509587) (lf 46731190509587)) (node (lf 167129056133164) (lf 7527136358968959959068) (lf 167129056133164) (lf 167129056133164)) (node (lf 114912724066449) (lf 792718756635082774) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576181) (lf 9002803823975835500566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846103) (lf 13087653934) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015642742935) (lf 9298059827641410191404) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 1062946279485440048) (lf 123709622509769) (lf 123709622509769)) (node (lf 115457101795695841518534718) (lf 936838887815823396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3473717) (lf 1543626759) (lf 1543626759)) (node (lf 1368227) (lf 1008893187614048286) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 9298077857433082495048) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179345) (lf 936823494653034504) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7526974222789667537028) (lf 3506547) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 7379508360984463310872) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874766045320) (lf 85221546655756) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449976939) (lf 747678904554356756) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 774708756574732316) (lf 117108525703317) (lf 117108525703317)) (node (lf 7717969971) (lf 9371954881531346681884) (lf 7717969971) (lf 7717969971)) (node (lf 5973385237) (lf 101165472088096) (lf 5973385237) (lf 5973385237)) (node (lf 69826975031351) (lf 1107975676205760544) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462613) (lf 900827140072210486) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 8265006131814288850990) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 1130538758749208632) (lf 778315) (lf 778315)) (node (lf 794689) (lf 1044926379994955814) (lf 794689) (lf 794689)))) (node (node (node (lf 1188989884648439812) (lf 3350935) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1368103) (lf 1008905282241953844) (lf 1368103) (lf 1368103)) (node (lf 96716463925156082222497824) (lf 138552156323916) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876131) (lf 792710503452639244) (lf 1876131) (lf 1876131))) (node (node (lf 10671497359) (lf 89620399390744) (lf 10671497359) (lf 10671497359)) (node (lf 6936768500368374268044) (lf 7896107267041817853976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 747682759824424974) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127393965) (lf 9002749779680795328532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447000599) (lf 878296495940796446) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025331) (lf 7527136360068471586846) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 1130517866685792292) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 1107986671322202144) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269907) (lf 13423370312) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 9298023803242437673012) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1062963871671484496) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 936849882932101176) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 9076861048134287851600) (lf 1335435)) (node (lf 86440483642843358226989070) (lf 774702708455473176) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362575925) (lf 7896107283534492270646) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 7674512142180183867400) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 15637880999) (lf 1008923973939626070) (lf 15637880999) (lf 15637880999)) (node (lf 1468229559387742214) (lf 698139315229851656) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 827429) (lf 9076861010750892507148) (lf 827429) (lf 827429))) (node (node (lf 936845489248256136) (lf 138549405024380) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131403384971431) (lf 9371657643955939688476) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528078) (lf 137998641971220) (lf 130856783528078) (lf 130856783528078)) (node (lf 16443662547) (lf 972859988789952534) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900690) (lf 1008900885470511148) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855654) (lf 95669054717996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 1098969578946330662) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 7969741127546529169444) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293663) (lf 900805697045331996) (lf 53330676293663) (lf 53330676293663)) (node (lf 12684992669) (lf 9371864829330008408128) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 1107960283042938888) (lf 1827031) (lf 1827031))) (node (node (lf 112710479093899) (lf 3178857) (lf 112710479093899) (lf 112710479093899)) (node (lf 1044936280432230536) (lf 7379409281792660979736) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5973286921) (lf 1044920334828765192) (lf 5973286921) (lf 5973286921)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801155093) (lf 954852741401444376) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 7527172387765978988572) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 137998776188950) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 8560262110191096102934) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759285257) (lf 900818892459933748) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493337) (lf 1107982273275625499) (lf 123709622493337) (lf 123709622493337)) (node (lf 1148555360443547838) (lf 8560226089090658467876) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 4764917767) (lf 4764917767)) (node (lf 55528894341157) (lf 864785696119324716) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 8265105225299742343240) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 1098953083654291464) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7527046286980976582788) (lf 3187075) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421238059478307651620) (lf 7379517368183718068248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 828747552983023628) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1044916484389994516) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670533) (lf 810737553593761820) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 114359611818016) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310323383) (lf 1107976775717404704) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 119309428007063) (lf 1135007172595253302) (lf 119309428007063) (lf 119309428007063)) (node (lf 11511056563710617616408) (lf 9298059828740921819182) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827037) (lf 138003205521478) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 9002839867066505691184) (lf 3219847) (lf 3219847)))) (node (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144912192639614982) (lf 900819990696493110) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624304816) (lf 117661971955796) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892515) (lf 1062926485121400844) (lf 1892515) (lf 1892515))) (node (node (lf 10671480967) (lf 89620802043934) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488437388) (lf 9371846792941266337816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990906280989769868) (lf 85221681184782) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135037413930401964) (lf 9002803822876323872788) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87421443301523) (lf 878307491057238046) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025301) (lf 9371810767442782191646) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1062939682415673380) (lf 119311441748119) (lf 119311441748119)) (node (lf 958553) (lf 135247849635872) (lf 958553) (lf 958553))) (node (node (lf 51129505521685) (lf 1144026466477916236) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548467) (lf 9298059832039456702516) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1062977065811017832) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 8707800052675719594040) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p31282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213c8bb8fc723031ae4880517f84a61af413f428d80aa00c403b87f51166213c3fb887711260a348bed0f31f3945ee3c08fc4a2f31544249428d8d86095c146829b053e0c047d391751f6145de3618257053e0eec7d8828d05360c047d3917588e20ce28b9c03100ed439e12981b50726439c03d5171838a3d328b7c30704f945b612986bd04fe12741c885730ed545ae448915104f945a603d91678fee459643b889321e5458e2bb8498a2c3011485a45758d7215d424e515f88d2192411742ef91be1fbc03c42e385de0b8c20d515d8efa3f121b7c36f1075456e005801722b315948abc37f02d545563b98fc6a2a71da43b586c5215945464598838a29f17ac27e47db8fb622022c1c6810e2d15fe2c1857f0bf5453686688be8b1f0c2413e45558d361554249436f90ee224c24d414786de051a2c6c58d0bd2163a8a5c557092505f60d88f4c800b01440be800500f145260d78f4ca26f0e6c89b51478d7215e424e514580f20f1645987f487870f0c20383c4a28700fc083876c8073094401c513784a644da8a0c1a1033e003c07b809a81cf094c183827d01ce44fe41a913d91b2200a89dc00f0016066a89cc00b033944de359805d04fd23461298125035a0e4c13f817d106e201e4688806871f14d485d416384de058c1c5c38f07fe0e2a89ac6130c6e1972899c6390cc1420e23390829dbb068c76d81c11ee1068e0df81cb1db9067e0d18017033d44c626e8516a25f049c0b2474b8c2616f432e47478e9619cc3a34703803a02fc82246ff8e0619c437f48e991d2210646a884098871cbc3988c42a25b0b1418b512b81460352894c71d0e8908c631e8230a24f03ec01351258e0a1452891c45f077944863448026a23f049c0ce511d8cde19c438b48c790ee231a88dc45b08f944663ed88be84c7094401a82dd04c5445e093816aa22b028c08251138c7e17ea3b6c0a301b11da63b4867b0ed9444622d847ea0a307d482885faa21f1b24146510d8bbe178c28a510b88021024332c34908fd198e33285df0cc521d61fd887f10e9218646e8860a213187c817410388ca040a10ac1f30429441e31e865ca20b028c06b510383f207cc06b45478a8e1c9a880c05521b143fe81883f302c943f61ca827ea1f7116423c50f980aa00bc86c50f78fde1f6e3ed888b093543d600c868aa1e71af424d50f180c21272877c359083543b60f28166a1d7100c20a82f6a1d3095c363868aa1cf09fc872d03d0fdd438e03b88299052438647087f0909b236442650df8d9e09f481e88bea1bb237c42450dba19a226286cc49b21af01dc86ac88b11be1fba451c8dd1145434e38a81050a2d43465438a47046e2962867c3dd07aa306246dc25120e2099a3f3c7e711b5433646f888aa197179c2fc84fea19330dc5c1823b15f5431e1288262a18b019404d50c380c6145a687cd0f194206a464f4d0f837206bc68750c18d7e1b5285cc79d217142fe34984b9092142f626e84fea17718e432e50b98e3e17ea01cc36b0d2a00e413250b78e7e1eb285ac12702cd037e32484690f81036e06d800d01bd061e2308186a1671e6c32087610f7d42c60f8844f02e6088a857c73b0e6a1a2a117c1f5045d1ebe3cd845d0c761efc36284370c2e1ebc36c816ea15b18ec855c79b08ba1f02854c57b214f41dc40f50a58f8a3242851cc4b19221f2464750a18c421eba241c4e10f3e191438687c108121b8a0b7c7990f5a1ebc38e86a70d1505a60b4800f02dd120624183fd09011f7e00487df0fb9417619f905c901b2374406509f88ce1f0a84ec69504c5426e23187bca13315942e3509786c2106a84ac359077d1f0e3cd87c290d32344434509391c22012686cd0d1a1617ea443c8b3110d42464708828a11f1c743b5482f824e01241c1816a8fcb1f9441740ab83f202aa40dc61509ba14b427f415982b2206a846c6a90df9422e3cd828d0d8e1b243e1508984ae0a32843c12d0335205e093819a82bf186440b415991e222d20a8c15f02a2009a0a6c14d02b2009a109c61f0425421630d85688207191c0fa8103046141d60f99074a1071e6c32287150f81420621a847e8ffb23643fe507f886e11fa839c1f320e5232e46c88ca90b71c743a147eb8fd6216a83ec617087a41ee3cc87aea0f3238444148a791e2229a45cc811116d20fe472883e915b22e445650778fce22aa431c8ad1172218a835c1f320d541d63119073886a0852838c887116620b2837c85511ba204a835c62520d51ef63cd87bca0db220c47088c0a0d7110c10a506990aa237447350678fce21841d050658d821b52831c6a30e8a19ec36a50618cde1d9a475c7e911d5417e3628766a0bb10cc23c432f881e0cba82dc0cf0429416612c825b0835415e16382fca0ab21ec408c8e51021414e134843905ed4146097822e90a72394429504f890a121c2fd4913922a244c013504d8b2e15042ad504b8a8215ea824c1ef0c220812823c43b02aa40ba3f6c7ed114e15ea822c215042210ec0b5504386aa0e82820c3eb03d1061e0fa8187045d40fe413903d91be20c245dc7db117619b2423c8d5108d210e4788842a077049c013503983ea08c281bc5450ad540d643c903391e2206a477c8f111dd40c61f6843108f1205e21f82148fd31fa440b421383e6055c109502f83e6084a816c09903d540ae37184150bf5) (ReplayFast.packedGroup 6 0x3e747d88fa702fa12847df8803024e3d3423788051062237c42486d50d7e3f0c1848338900b01844454803959e2b7c72081471f6205f42508fbf2322077436085850b92172c30988030e3a1c8c2b748038eca06b631d8660828f2b3c56f8e411f3a3ec47d3806102fa12847df8f2d072647244198831106a238446f88d911062014432880322f61a3435186a11f8a3f040a38eef238a06b475d8307109e03b20d6c1071e9a3a240d8846f006e13cc1ef87310929051e3518fc5035a21ac01d8146a2f72b3c7ce80611f623cb48e4883b10ee224c35e917b231f3f1c8bec579093d45ee0be84a120ca3efa56fc071056d21b6478886d07f52b3e7df82a10feb05f42548e40828f04940a342298d4645ea0bec2291f7e05f415a87f48b032afc2c08ace8feb3efc114817d1c821fd47ce8fb70d7a2b7c8c780691d7601348b791719062237c3f79172a2df094c8b74adf9c823cb48a48adea2c746b424e4adf9c8200c402680790fee21dc4498ade9aeb15442e44adf809a3edc3fa917c90d71a8c8d247f5853e05f22c0c465045505f62c08fb110d60214033806300ca3cb47d884cd02fa3e747d88f2d07263aec56f82b31f4e0c1c8e78ace8b033edc720858123423ec402687f500da3e74018917122cd1fd60188fb1009a3cb46ba87f51f3935d60da8d748feb3ec479681b500620134005801700d63aec7a6821b00ea1fc43f987f511c22364441882522c6059c0fd8473049146be350807ca2c746bc8bc47f58d8601343f887f711c221dc4418893228e3f1c3fa857322c6154424991698cce126a3fac7f710ee224c24c45819f6e01342c0806d1f3a39040d391688b033edc3fa8580a2c73bbc8b18fc5238f1a6c2ac8492a2c71a8c38e87490e861dac1ac843d07091fd679681a71c823ec4026800b002e00543fa807b1f3a1fdc035829b050a21dc44991471f8e471c8b18fbca38f39040d3807b0fe6236441287f111c2220c7d38ebb0da23ec401885bb0b821dac38e87251f8a1a6c24984910ab213947778f4d023e086c237824903f6035c0b68e89070e02c4218843914bd16062c08fb69aeb01e487291c88feb1af4873458183d201347d88f2d034e390401880790fea22cc41c91c91f3a01ac75d829b0fee21dc44991471f8e35d47a691c7023e160410d822d14a547261c9917ea38f3d347968d7500d60a6c1428ebb023e1da410d8a530c9208b28e2c1e30082026a8dec76b07220a36030828d22fd15c62b285cc8adb15b42f08570a2cb01848de428da2ca20ea118c43305ed08a61468e411f7e0ad47db82291f620a841598f9d1f4e08c42668fbd03923d32822c6bd00c20f542d18a71a2fe454424e4231834e3ec46ba8a71011605f48e28f2d04623d340dd81c91dde3ef48d781270b9a42d430c904494e3069c04d83d507ba0f6c0208a7114fd471603081a702fa3cb41188e891e9a06ec0e48eef1f7a049c8e2888ba2fe43f41c8888b1f8d471635e8061106620ec47088771106224c24e85730b9200dc8bc42318d7a018412981a71aea041c7a68ebb037607241838eef1f7a09f4093883b10ee224c24e85730b96447c0d0846104611f76075913d111d08a67db91c9238e3cb47d882a105663e748e28fa71d123ec46ba8229145207547778f4d03fa11bc51f8a83086a083a114cfa71f62022c04987dd1d763d342378ae723a2101c1fe822908ae2b7c40b83cf070a2b5a8e8cfb11f4e3d342378ae708f240c421a8ab5225e07f477747dd8d7a01841298307013e09f407388331076086447088770fba224c24e8573223e0674777812300660022538ca7115060d642188384a39f448c22f840f0651471e7db805f02e23ec415082b31f3a3e9c12986bd072609fc41d8877112612742bb8fbd099a473c53f8f4d238e11bc54151cf9f4e3ec40498adf1e9a471c2378ae6a3930a848e451cd84fa0ce486ed0dd106147267d891c505663e9c7d88f4d08de472404991cb89022a0a8e4cfb11f4e3d342378f9d14522b9c0838ebb060e2b3c22c847908020ca28e3c457077a0ffc23c51c5899a21aa8e1c39304fd46be2b291aea38316141d7819ea37f0dfc2b28748a37b15d48a890fca2cf459c03c51bb89ba146a87ec25321f946e636b86e8a36f15cc3b451b58cfa19fc01351b38736451c8bf9151a2a22242445c58503410bbe177888aa34b15647e243198d6a126a146d1a505190b9618c82e501520b3a8d8c617071d46be34d8fc4a35b435403d51ab80aa126a8d4c0550ae90ee6390841a87670ecc1dc841aa34f199c88051a59f6e199c8c251a38bd619828d0c86b1f61000e00180eaa33f007406e519d84a6014c87ec6bb21f901f636c86fc80f701ec000807ca33700c424951998d421b528cbc2d10df9465601891938d7a44028c8c7751f8d463e1588fa6a31b03e408f518b902220728c4c2cd083543868708882a30f082c0b6517780621552435c78d1f79213e10d8f4c851b3efc7db8055006201dc3fb87f510ee22cc4498839051a0e448bf8f9d109e3ec41d683ab1f8e451c796484f9f7e015401880770fea22cc41c828d072245fc7ce886b0fee21dc44987f111c2220c4278f2d228e06d47e3829b22ee3e9a8c2c0312201460e23783dea2ef1e042388fc507be1a8c38e836522f21d22427c055006201dc3fa88b310720a341c8917f1f3a)) (q (ReplayFast.packedGroup 6 0x84285bc0eb227e09f27decfbd1f7212b47e4502ba1421af41838e71912620ec13e459f896e128c7dc436f80ca02741b78a9f024e167c738902b054242dc0dd8ef11d463bcc776805b0d6212b48b1c49b111e21cc8aec5270c96172a85bc2a1216e2bea8acc48115cd45067d48ee91d6a3eac02d86b10936223483c8693007635d424950b7a0aa027284ec4b91f7540ae815908b8b92172c3099132a05740ac2378fa89ce30dbc032809b153e049c04e82b30532044c1a79055211606ec7738ea31de63bb473880590d66428404f888f112644f441d80e904fe08641c8819ea11711cc573505b8c8e11a481c50558972128c7dd4ab995da2b0c11b8ab8a08b2aec1228aee8b3f027432881c90b263aec584859f15f12a7e0ce81a108c2191c81c488b8b26027475d8fbd15f10dbe04e81dd01260dbc54f44c39f523e7c18380591f721af413e88391122128c24d436f86de024c0ee8065013a0acc14c84c31d7a3f247cf80590d66222c13f8391034a191c7dc8517095a138c489488b8d66016441c88911f7212b424d44c3813a194475d84c309562a4a261c09d0ca23aec7dd84c315251c2e445870a86df024c0ee809d06de2a7e54f8fa908de40ac1508fc91f7212b454a502b9f523af47cf830700b23ee435e884e9f7b130c2558fba953f02743288ebb153e167c549436f82fe048c04981d503ba0274159829906de3bc4779865109723ef21b7c09d20563f247cf8ebd04a6016435984b90076294c7dc90a106de223413e80e30fbd40ae04e8651205612ac7de502b8f1e3eea7dfc65115253ef65498ebba17618e482a48f180c245b2073c05901cd2396034914091c31acc7de48df8d6a3efa46ec5af2089236612b908a91af1e7c81548d583ca456245ec04f15bd22ce029916e916301848d948af80c2472244ec2512139068e0e281a2912f1e6485b47af8f5e42b2102c1ef0409087e0f8821e844b07c4112487f8c46416a3d2c7930f49099e128826684c30944130426584a20992103c1ef040d08260f78208840307bc100420383de080a113c1f1044d088e0f88222844307c4110427984a609e213ec25304f909ee129827a8f6f1e543db4877897a3aea40cc87f10311fde43b87f68fc722cc3f14891916622423ffc8b30ffd225646a889690ab237442a47e191ca1f82438c8f110e12176478885c89b7236426d487391b22272412c8d910491fee47087fa8fb3237c3ec471b91ae1c6a336c8bd0cd9177645885dc90e322bc2ee44db912a136a1fdc87107f521be43983fa8fc321bc1fd40098fc200223ecc7d900111f8e3f180088633016c18c515b83ca456a89ac5b1226943ce030917ea16712cc8d445478f3a151a131c69904c5428603090f2a0bb1e648504fb788b241720afc1f302bd04c60fb81308e4f1e7439342cf84b20b3a3ddc79b0f751efe3cd87be8f831e6c3e0420f83e6083a108c1f30421085e0f9821684eb095413a46e38f3e1b8a3d6c7990f591eae3cc87aa8f531e643d4436384b60d8a2a7c4870a9d08b60fa822c846707d4119422b83ea08aa3d8c7990f61233e32288ce85cb09641724f9d88c642ca06fc79b01bd212602d80611d6502767db809d00c221247ce51578a8a16228aac17f004d45360778026a2930de420d42ff824e455a17dc2fb08020bfa88cc10d0209443e04f80ea9d7700ec75d50df8bbe41562f185169f8f18f42e54fc586ca05aa41dc87710753f0e2f0858891a70e442b981a0813b3edc04e84a711a53f0626e850291a7234c7db4fbd84a63ef2469c09d0d261ac446986ce9f7b0c2486f48d39f7a0272424c8d3053a21227dec6b122313d368a686ce9e5b1f7c4464e4189ba1452381c6230e052126720809d09822122450c8e511413aee349914a9aef415423b484990923aec7de427f84a609fa464c2530d66470a424c09d109223242c2915491933cb47208fb7109215cc8a488c885cb1b7417248c9813a1ac4720805522c5212642488d31e9a0ebc46488d310ca0ebc3b4864908d235dc3e04fbf84a60c64188916a9e9b3edc7968e4122923d3472080551f6300c403c48c9813a1b144644fa780da095c1dd910e91a7234c7d84f4d9c8201543fb887711260274777c6b109353aee3c4809c81fb03f40134e898aee12722c7c2530b1d22ae2ee88ab11ba22c256fc6b322dd2b3e34986af0d9d234e3c5809c918f1fdc46386ce91a3231c3fb48cf8e2a427a464d08f22b921267e387730139157e2af85fa8feb017446845eb894208a635186d4813b3efc4248e41056a02720bec21b01d902767db809d109239040338f9d0d7a0194796804d1f7e3ec48e4883b10ee224c0be86c1231d05f67d88fbf045205f425086d51f7d147647088c88a3314642f5851c813b3edc3fa809c9003237c400488b91b2233a3facfbf056a1fd2441c2db0d2e13cc8dc486ba1ba0cda432c1df2381027604e91a0909f094c8e6409d9f6e3efc04e884905663902424cfb7095205f2418c70b107621dc46948059062237c3f780729007128436a409d959e3e7435e806104a63ec47d3809d1d760c1c13e883111be21247a6814788de0ce204ecfbf109e1a847e086770cea2b3c56f8e41028e07747ce8fb11f4e05f42508803024e01048e28805004e041c419809d1d12238401b82db09e61fec05a484f959e2b7c720814703ba) (ReplayFast.packedGroup 6 0xcc7954279855e000c0438099012e024425082790e1635f46bd8fbb1f423ed402d90a111be208414688931f960e441ca883b0342067c7e6827d003a04b409786c505c51c2e385888f9f36016c8ec470b9042167e3c580331f5d1606324903885c70c0486f8647226217ec06c86df05c611a438b45278c2a13f213cc2af0006026425085270f163ebc7cc82791d09149e7dd8fa11d1a09e602c809f21420a344478391227a067c10c80e8800716042cf82790a4e000c753829d05323ad475b8eab036211bc8ac45818a4e0a8404e80030b3e09e42938581053a0a64385809d00ae2afc54991a90362458c7da4a939f7e02745498ebb17023ecc10d81b71e9d2afe57b8c5f0aee086c8d48f4e8e173e943858fae94ff00dc8bf470b9e96086c0d8846f157e474457345819e623cac358805b0936223c439829d22ba3cba293c5810a4e3ae475980031d4e09e415a8f268b03149c38580030b3e09e415a85811f8e29fc15a8f9923823cb40d88c5e94ff016c81591c91f45160615a8f9b1f4a3ebc1838d711e563d2c10d81b10b011c2e15985278a4e3acc75f82790d663ae4019c033214119a647088350cd21c2a293c2790b3e000c53f809d239e015c8d9821b0a4e317c7df82b9170205dc1468b6d1f420f9c3588b750936091c7514c5f9f7e2afa53fc2790b3e000c1578c5f1de229fc0898e8695f32be48b48abe9d0f3efc55f8b8102ee3a1c7cc81b11e893a1e1468eef013e3a1a549c09d1d76436c0d88fb294ff29fc8a08a9298bf0abc7958f251e2e3ca41468c5f069e3efc8644c5f87aa28a213cc59f211609e2541c1b104363efc50e48218d661af47dd44c3860e42da13cc09d098609e475e84ab1d71130e1508fbc84f309e48d0809c84f30274001909320da45ec54191b904f212ac261427988de086c0d88057213a3e6c1268393060e208481e827895073ba404e459f8126317c0f38a831d6e3aac001859f239a0a648e58eb4a39b3a9c7598eb903ce3c9e8e48eb69507317c2cf80031506024c1508f2722824702793c1e714fe0acc7e34a7f9e563d2c7d78f9b04360e4c52991cd14fd2a0e0f391d31506024c02d82991e4e45047a891d98d62475e24d8033a19a00ca8a0c21b22813c9e78b8f291e4e472e23791ca9507078c0f3809315063bc48a04a939e9247247a24a839e2e437c7df8a53150644cc5494a83847208fc51f8a8323ab10d481751d39e563d2c10d80932281474622d822a9f8f016c7e38f249e5f3cbc794878f1e61473e79280591e563f1e8158f269de33bc479683931f8d4736230822a9f8f3f1c79686b300b209fc41c889121423cac10d8f4aa3930e4c14650dba1b63d2a8e1ca7f02f62a4282ac35b0261167e04e859f03c6027482a85192322437c8e1856f226617128e1c6bf045146e67d484ab1f494696540817b1541468615a8fbca27f20040744c5fa27e02742cf8c5ea27f02742cf80031d7644fa8c7c8731109317e75e80031d4e3ae42bb809d1d56194475d8c5ea2d318f4116513f81262a44549913f22833efc529513fa13a436c10d86511e5d436e7a785771e2d3ece7948f491f5e3ecc328857718bd42767dc86511e9508ce3248232a1273ebc2558fb2a0db3cbc2558f2a9ae735c46b985fa9f8f3cc410d8f509f7f191c1164f2d9e4a086c7a24ef19e52086c7a44e8b89de124254fd1690921000e54f8ef10006010401f8e8a9de30194001800f013a167c0ee819d034211847e39038953f0194001800f153d3a2e0ee80891522437c8c88ebb042215a45498a3f151e16547458f4f03fa3bc2779d06d02893bbe02c80e9227a20d413f90f30d663eea445c1450d2600ec46090790925149e7dd8eb91f363e941b7c6b304a72b7c091d03d006722fc0a2400380060dbc04e82b305420ad47cc8eb71f463ebc02c84a32055000e1b78065013a222c0ee809b153e048c09380030066094c14e8eb71f6a46947d742538b2602742e5864b04a6149c75c8eb31dd73a8c85045278a4e226481e90cd1dd63eec8508fa09dd72b7c7cd88491ddd2b7e02c8ade9aeb1acc13e4253a2823e920a2c6930d9d00ce157829902263adc7758f991d0a094c02c809f00663ebc79690a08007019444581dd153e049c091836f013a436c001829d1f7d000e04e913f2342463c6ba909d095a21247d08ef30d7a03b4183827d109e20cc41a823b046e424c89e8003028946867d284ad1f5544fe25c8ebea1b70abc7dfc4b91f69222e1b7913f11153bb6358849b1d47436c293488b9d7602747de80651f7e2a7c093888b1e920a748d9488b813a3bb4751829d1f66222c7754eed813a3ee44458eec9d4702747de91b91d46222e32881bd11153efe0ed80931f663efc7a4513f86de3aec04e8fbd00ca0abc14c8fb31e923e647d78651051a2a4c1c880930342222c09381bd1dd503b602c830704fa44fc0765151a2a243ca8bfc4ef217d0dbe1b7917f2342470615982a1236546e64248ebd1f5240ac7cf51b39d563d2c7a28f47235b016c8154e719ce242828d0d17f06de02748d081dd23533aac7a88f4b234b016c8b1c6b122c546861b78f4f0f1e3d428bfd17f03ba422a8c8c5e90be2145a8c7cf51095a3d2a8bfc36f013a45ee7a784ab1e953ba61598fbc9dcf02dc0134ea390923ba4751902b1dcd45b631e90388987130c75e516b8c32))) (q (q (ReplayFast.packedGroup 6 0x93e0be901f1d4e3aac7f982ad0542024c7e88fd907be3b340838e9f05f63e4c16b846f0a02093c2778baf07aa0f6c5d08ba70b97115c81843df95f23aac7f98059060e3e4c237884e82fb3aac7f98e8d1fb22be40be806500c63d0c7668651060e20d489e8ac682fb3aac7f98e8d1fb206cc75384cd15f205f429a91c51e2a1e0415690291fa21a8c34f86d511a61afc4139015204e40f4030858e82fb3aac7f98e8d1fb206cc75384cd15f20f7c7668059060e45bc41a8839227a22440be85cb0ae6127c80a417d836607747c9817d1e850f7e7558ff31d1a3f640d98ea7099a2be4087850f238a40548138f1500c20c2413e8837107221a4448849f0ae6172c0d381dd1f263d0c237839307be0dac1568fd09d1b0a847534e8580b217726bec2e31fb10dbe25c855f1d3e051445f90cd0936016c1b78ecc95f33a9c75c8ec2958f05f47c948e5806a0b5c86348d380760dac132486780c201940d981dd1d563fcc04d8029008600fc7e88e9f05ae431c413903d219a43cc1c888e5104715cc24f465180ba0e4c13f45dd813e130a1b7ce8505263f4217fc55b114617720c1c183026106ce0d98ec11fa109368488eee836f15148894057813e0b5c01a805704a204940fe8eb2836706dc049824d1e86408c0d9901f1d6e0bfa0d9c24d1e8609740db90231d563fcc08a8e9f05f63e4c16b81b3012e234c56342ffa04612dc1268f43036e3aac12781071d9a3e4c10d8651012e2be2127c52104ba3fcc74f82fb0a020b5c2778ac8849b06dc8118eab1fe6019417f8e8d1d3e041c08a8ecd1f26407c25b865106de401c23781c91afa208c433824f049a07ec10c8f171e2a07547784f17807a1a7c8a5836b1de722243f282649de344bc40b836507220f7a6bec03d0d3e41e4848914b0926099478a855106ca35f488b436fa046407c25b836f053a3f621b7ceab1fe60dbc75ac2b52049093e23781c9049d3a367558ff305fe00f434f81b720460b5c863882b105a1ff444388d32296124c2488f150aa213bc0ea90b5203e07ec08780b3013e3b32469ce8d20450bfe04581b7a0463aac7f990151d823f440db8029008200fc78a8e9f094a155c16b8ebe836f408c80a84a5204606dc80a8ec11fa21a7c17f90251fa23bc44698127007a3c548a588890fca09941b58eb49de30bfc8128fd106ca0a847ec803d04ca0b8c41348d380ca3bcc419888d007a3bc444487e504ca35f41508fd900c21af487988d3093935f60ea81db1af93bce83c8ef1807a124c2a885571e2a07540b54d7da00e0dac78a42ff9fa23bc417f8d7c9de33aac7f98029008200fc78a8e9f0aae0b5c77442ff83b612c4358878320523bc42a8855705fe3c52778c03d0d2a124c83c8eef91821b3a760cec120453ba625e8ebe9d47016418386b3109d06de7a190231dd206dc7ec829d05423a8a0dbc0990942405413b8ec11fa21af40db82e3056a22fc81286950d9d3bb6287901e9dd3408c7a1878d200e0ad481290150b1a12c4548c57715213b162bb84ab09393b0e1508fd89d830aa41568ea29d7f1a7c863907109253ae635e90149d6f06cc7c94a53952228a40ba8a529d6b0ad48034eb381661ff40044eab855e401c1598ea78f164092570c29b204906de2c981710b1a15dc7ec9007078606dc1c98ae09d4735f48124e8d894a4052744c78b200d3a1e0aa843b0c4640ba742c03d0d2a1b3c46090792122124486384e505a2450a6bec78f200d317e01e849304ca15447e2450790be0e82280c5010bc6141a5c0c6bd00c20c247384b758bbe14525b6c3250d8e42222b1c127229a447a2afcef314fd0eee2b1855e81db017c7444003877603b40018eb916da3a9c02f84a10542476475f4b6d87763aac75c80ed00061284150829d05323afc75b8eb50d6211bc0a288c3109a0ce41808fa70ef23b1255fc41b05d30ba436e80a4913300dc27785251136226483c90cd153d1f7602d831906161f72549c3590709223e1b0854690430b3434543bb81da0a7400183bb1e922084266878d1e9d20867a4878b1ea10eee04e882101da000c25082a1012e02645498fb5111e0eec3ba8fcc9527016c3298eec950717bc2fc8516911f2a0c79843bb87763e9c081819e904303b4001888f10420a743c58fae91931b84052c0a5059d223e07687891f761e3414f8fae82fb015c0be48219f7613347dc478789da42fa3bdd18f0a49167e231841a874f185c3d44279874e0682129c05d119103b600184a101da133415986d1056a094c7cc878d1f3d094e1298eb71d7a3ae43c3877b1d863b1438e91bc84a701641298fb920563ea2129c253235a1e347d742538f1a3e8a076c003094209e40768ebf1f423eac8d68fba8247184c2b440ed84f2000c25080ed02463acc75a805d0d663ae44588ec50d26051447088bf1d8240f486686c511e21c743be8ec28247000c13c80ed0942015c09191d91f35048e00184a10d66094c35984a10b3d03b600184a101da208475940ed800609e425091cf111e128404c80590d66048c1c8819f043203b42cfc0331f49048e35984a1024609fa13cc00309420abc13c859f1f423ed48e48fba8b3f000c2cf82af0f163e62424cf4d0935167e15784a10d66167a13cc003094209e47598ebf10431acc75c884923ad1c2e45f82e3a19a428213cc003094209e47988f250d66) (ReplayFast.packedGroup 6 0x3aae0638214901720444054e9f85020ca2736c61920e5391611a8b429c53186410a43e988ae0fa423e4e279cda38a4030805f1c4d38a67368e4500ba38a2736c05100a6015479944b380a612cc35e807921aa1272709c1d5223d2be60df88d3105201ea106c04502da07cc10685fa830301a481d417d82fa39b40188e1315f2060480a817d1cda143c80f84af1e5a01da709caf9030240540be8e6d0a1e407c25785110a263cb47558e131c221fc43f7907921224334850849b1fb2199c12b806b05360a5414f8ff31fa2401c472802f218e099474f82d106d6028c78a80450922139406e820d209e17ec09580269f371af413e4f93a1c62392796c17d1e5a39b2755c17d1cda3cb480a817d1cda00c40be8e6d204a12d43588eaa9e873a2420d4eed80d62db2423c695005e1fc43f79091207a22741328d75084a0b144234ecd805e438c7cc486f8c8608ba423c6b300a635d413f8355089a0c5c423886e9d871af487c4eb78c761efa570c047024129c62b9839114e122f6428837484bf0d9413241b38d021d220c0c17d1cda06cc766804f006201dc3f790cd0302097c7ec430f8d2a00bc359804f0fe21fbc848903d113a099445e8d7504fe0d54212830d061e2b1e436883d05c117ae1b281e502d10ede01684bf229509861b58260863f12a403b425fa14240520c0cf9b204a06047614249905209920c0c18102fa39b47668ae11fe6013c18f8fd1005e3adc3f887f320f242444128eb9205217ac7a181b5076e0d941b5869f1e2a097c12481688bd705f47368ac71f3640940be8e6d15c23fcc18f8fd1005e3b340278eb70fe2424475c90290d4641e40c08af90d8e0edc1b58f15024e1b5425085eb1d3e317e34f88e48bd701141b7c69f18bd0c8e3219038863f3e6c14a902483033e6c812817d1cda3b34027818120523b0c0be8e6d00623adc3f890911d723bb20c0c1a71f36409476682951fa20edc0be8e6d00623b340278ae11fe6069c57c86c71f3640942f580750fe2424414a8fd10d3e23940c08e9e849307ec7c9821b08de09220c0cf9b204a3e8c1b2817d1cda00c4766804f034e2be43638f9b204a17ac03a87f3104a1fc48489079092612442a884e5063e408c8a58f15008a0a547e890c705a206048cf816c863f3e6c81286a315c22be4363817d0daa0a542638fd1218e0b440c0811f01b5097e0be8e6d006215442b2836f092506065708ff31f3640940c08f43034e3b340fd8f93043609242378ec28303069c7cd902502fa39b47668ae11fe62be4363804f1c263844036829f200e0604844829506020c8c18f8fd1005e01cc3f887f320f242444268eb920520edc1b2836b1e2a07640938f93204611bc19a825f05ae3a7c25f84930aa23e8420d87218e420d8a0c0cf9b204a069c76681811dda0ede0be8e6d009e00bc03987f121221a7c132418187620edc0be8e6d15c23fcc7cd9025034e3b3457c804f1c2638440c0841b063e0a547e8802f00e61fc4848869f02fa39b40178af90dc2431c47282d1014a3a7a0c0c17d1cda3e6c812829f200e069c766804f030200c403987f120f23e9478a836b1dd93e960be8e6d0062076481184bf09263e8e34f8eec83033e6c812817d1cda3b345708ff3009e15441b2818102fa39b414f9007034e00c403987f121220a547e8836b0d3e3c544728e9f1f4301148c34f9ba02a1ac40be8e6d096a46127ccc69511c93d4635884b5005e1a544634e898dc20b3a570ce8915c13d363228f4a9d130a5c7444f4b88c61efa7a4c6810ce21d227a2c6950d5e09344724f3180563cbe02780769e5b015480a4f2580561abc463c8c700ed2be657c902502fa39b42608f249e570f1403d4f2989ca1242792cf2520293c9e03b83c5118a0512792c17d1cda01548138af9204a1abc8eb4ef18d5e2122777c69f0922431c27282d10ed92be60be8e6d202a12a4813901515f23fcc7778b811fb13bbe81390150d6a05f4736829521f23f42776c2951fa13b0e14f90069d83149427280dc8b1f1adc2c74eb986da1a7275bc17d1cda01dc2549014836706cc80a4eb589ca3ace34f84909d5705f486c8e6c8d3b1a741324e8b8d3e3a2a753c6b50dc700ac88044df89be1b8a746c5571d7d2be6158900715f20a6c7ec817d1cda014c1538fd1005e40540d991669afb0b8c3f74af982fa39b4563c1c51f25289630b907a90cf01dc872827c86df12fc81141b382fa12a4736417da02a05f480381b30d623ad20d9c17d200e3ad42538eab1fe61a4c0d980671fb2018c7668adf207a093e45f86ce8367093c01f81b302fa401c0f38eab1fe60dbc04d829d022a041c7ec901f1d9a12b48d6436f8d2606cc25084c9203e0f0c1b78d7d117d093e0be9007053a3f647558ff3049e3d0c02e82b5204a1acc1548fd11d3e00d416b889d104e40f48b78ecd04fa0c24813909111821a4c80a8eed078712b4367424f9d3e05f48038eab1fe60aa415a829d1fa240947ec86950d6623944139091207a230456f8ecd049e407c36784ad2029093e0d984c9021e219c80a417d83663aac7f98ea7099a05f480f824f07863a7c1568fd105f60b5c53084a320290f0e12781b31d4e133401f83df07863d0a1efc1dd21890f0e75382ad1fa200f434f824f03660a847ec8af9079205c41c98651078620cc84888d304ca3c541ed81e31449)) (q (ReplayFast.packedGroup 6 0x9c923825d2486102c920832b1336495a4ccd2430806105417e81f70bde102c2f381f9249a496491f89990656095c01387c120f626ac3e289a6933348fc0fb81f9131e495c4cd8e0d1afe0c2401a8d9b04ae26640135257931e07dc0fc8ced0612336c12b89a3004d48fe92b923f19d549662fc85e70a09495e16b82db1afd3436686830b060e3672686c5f90bde179c2fa8cf70612343292ac1f903ea4952926c403082a0bf42fc85e71b6e493466e52558a5e0412921c403082a0bf42fc85e7248636dc66e9247249b14146b682dd1335491e66e8db70bf207dc2f381f904aa009c28284f30d2e00dc6d48917249a27cc2488097111232b43fb9246a49b129c2548db3055a32b2921c403082a0bf42fc85e72486493492a92590a0a495c66d8cd119c2016481584a70952339c1568c9aa4b3102c201841505fa490c92a8329249a17e42f3925905b614144cd525999b6334466c830705b2263a92bc2db133713cc4cd5255a49a100c20a82fd0bf2179c28785030a1e495416d9256a4ab143c92a8cd905b2495e929899aa4ab143c0fb81f904aa009c92989fc933b439403b499b83ee07e44cd899d004d494e27684f319c94936201841505fa490c0fb81f9249a009c201841505fa366c12a8d7f19d60b5c2fc85e718be1414413899b207a13bc6fb8de50d7a0184929524d8806105417e92431b3633ac2fc85e70a0a379401b86bd00c249346bf82d70d3e267486384ef104e37dc81e9253a2de143c684524d9b36379435e80370cea09d49268dff055a330c928c4a9220149366cd8de500c21af42538693249a4944448849aa4a3018435e81f903ea20e44628adf04fa0f0c68483011bee493e0878104a49b379425386cd1b36018401b8cc3057e0dec1be80771a4e383c3f89245a0f2471a921c1f703f2095c013924519d6379401b92431afe0a4c14a8cc31bfe492e26092498d624402921c03705ae26664cc8dff0d3e00dc6f282a1198612a49214999920a3794253889d133220b404b83c51986491e02a8076a48b179c2fc850524820b644d1524380aa3e4a920d24105b613cc4ce524183ee07cc6708cd90d2e0a44149829519be326c67380310982015435886cf1182231483c83c5092601e42a881a7037e059c669498f83ee07e44c7898d004d48fe16c8cd8a47b1abc67084a7052646ac64d523b8052010c0248c9b19a6130436788c5078a48ec0df829119bd48ee03c805519c108860ba8220912f187421e8896a47302c410352378d4e159a91ac79f0dbf1b7c2fd52338c0a3f32918d06b008a47f2917c245048e286a0cbc193032e009a916c58d0b2215142e643838706484a915c48509f948a639b873d0d15489e2308643033208ba33dc67b0cde1d22912c643031208b2911c643031208ba910c0cf042d487e51e823914a1487673184a92015486e0798518a43315f42fd50c98a8216642ad4e459c8a2e0c8648c37047e319a8fec62523f9485e32287bea41b1084199920ca42b189422187aca36718948d952138d5609d2901c625240548461f58285056d483e31f851ea19339145c190c9046e30da906c2c505c1432672290c9186d0e3e2dc838ea417186433050c98f9a482c9068a9923fe4322906d1d11685482e29a8a94a4131a9413a52078ea2461a902c619208d480e0aa91fca403032483551ff8c2e06b28fec443205d47ee221906b09f241728fcc7d318d147de397873118b539168f88e44a3eb11748f450db86aa436a8f9c73306e947c679f8a94a3df10dc1f451ed8a5a19728f5c43720f547a621883ef08f9479e39487aca3cb117423e46078856181c399881911da46e28f1c7ad20f6478635381b383661bf22c1c67b0b05477e30c838ea3bb04ac391854ea3b70b4c1b951d9875601b440b51d78c2e40ea8e9c43108f9459e2188fbc9c8b2e0c8b38e4515f5459e5c191d3152a10d430c902f23ae1eb429a9166a3af186429a9023035a31aa8e9cc67047a2bea8e8c6192075473e32290aaa39b1f8442f839ca39746e447582089e5b184c7965109886a44228e0c43508f941d60649074a37b0d0c23f51b98dce18343d251b3888641ea8d4c4dd09f946862218212a30f15042cb857aa2ff18dc330517b8d4e01f28b3c6610cc618dc8b1c5650b91448e1459122a2bb0d3423f5159869212028a6c3ef0901424e2408433212502e606180b8a2830b1c1a080f90e2a119c196513d84d20e12452c6c30da902e605c80268fd71fac452512f8c324092889c6192225447e31d865ea227057c8178045017a052401350f98c6e197a86dc44f0c6605ec3aa822721b30e8486ac861103d43263e98a96a16f10fc85b50c59032229285bc6191d5542761f98480a12741ac31282f120f53ed6219833f1f69422e2a2858aa0e7031c835506d8f8a2a5a834c5350cc5307e3a98c1ea07714d489950298c6e16e432f415b82b60e22813c6130b7e0e3a812c6390cbd408e3e28c68a03f1cb43978bfaa02b115c23f50078ea60e827f9c63d030d3f6621b8fbc9f5711947d54fd1a1721d227e6c13b04093f2e83483749f8f11e420482f89f8b05848174fbd868e3ed622c847e8abb15742fd4fb38c324752796c6371e59181e212860701623ebe0a182089f5703d48b64fa58b7e3e8e309865e9e7f0fcc799c34f09013cb62d8865e9e2b3b2c7c4821b1e7d) (ReplayFast.packedGroup 6 0xcac9218cfb0622022c53442678082010c1338cdc863f00a466e841508160c7c35686bf0d8636e46c3832b1b524944656804300821ffc133cdad219613bc13347ff808234640f992431aaa33ec0fe8311011628da18fc08919ba1054201831f0082012465682f7119a1ffc6dc46e989421ba2466c6a10bf2179c36c91990dfa131c27f431f81121a8418f86d92332131c26690cb009609ac37e431f811233746dc831f008632b43ffc51d1b5a12ec374cea71b51147635084c70da90c7e04486a10096133436a42679ada3464201841101160ad46d2838506d629ca131c1f5011b39146aa4089811233746db89990d2e13cc04682dd1ada010c6568029026a12444408889207a1fdc0248d19008632b40fa807b034e06ac0df8d371b4a44ec14883911b0e43cc6d4408d8bce17e4282808919ba36dc27989990806105417e808d00860124656826304de2e82131cd190dd204d45d9408d8bce17e4282808919ba36dc27989990052100c20a82fd011a32b46b684f30d2e098c4168887092204d62548da8811b07cc59080411a3207f46aa4089933200a4201841505fa17e42f3851d19d6141418f8cc30086010491f8d7f1a4e022404681351bee132c2648dff1bfa155c774413589de298a044cde50112342409a8df709de128c5d94135882a102c08792430a1e0cac53084a7054237fa044cde5008635fc34f82510082349c01481f3013e016c6b381fd146a02cc04487f90ffe2ac43ec882d026a099a418ce451acd0c7e28e8999005233ac18f8dff098220c48808de490631ac46f2431f863e1b5e2548de4863f0c7c6bf86d70fde43346f290a1052a366a36bc07700aa379218fcc5f105a0f146f28055063d1a3e04f80b48a3b1a3c201841505fa266428e88310dae0b6c2fc85e709e614140fa8b5d03e62c84201840b194a08dc23f8bae90631b5c2f385f91061231e6ad84a71ac51b5e01485f90806179c2088c9b00860104282923f19b2231c67386d7119a494c04782b51592337c1c283db1741233635f84cb04511b5e6698cd90806179c20885f519de0e342b786d6918f1a5c44e90911182338425386b10d9d1a3e463868f19c11dee3bd84908d1f231c28e8999134e334425480290d1e339c02a80770fe21fbc848903d119a0a5466d86bd22dd233666c86991199269e014868f19ce143c67284af00aa01dc88087f10cce1af48488cdb052a233691f90c719b1231e201841505fa2332347c0550d1e12d435888c6919b0b6c2fc85e70a0a2332468c4c51bc1232e25f8ddc917711c45d846e983e62c842f385f5028604ec5dc8ac90b8215a236bc55906e22e8a28ec4150dae0c044cc840305fa1ba401488cb0a3a326c021923f11763362425d0911095232e2fc85e719da3314418c2db0a0a13cc0458a628dd31b5c1808999005220c491f86e911771a64863882b109a0cda418c41508161b5c195899908060bf42fc85e70a0a0c0401488311176232c28e88d091af0eac89d48d189523382465c0770fde1fcc866884d066e0b6c91e829519cd22ee67682db09e609bc140829117422e9c1e78dd29107066c1d58d1d037e3712418c05519c237a428ec2db0a391ba691f8cd91b02147619b884b0a3a220a36bc9990806105417e8831247e345437486d7194e22ec4d38d6a917720c437486d7194e100c20a82fd1332345491f802911764224465829f1ade23443f9884d067611bc6a748d1805217e42f785e70bea234403b80551ae523462548d70919700a465382c11af60eac69880511196130403b48cb8d5e1a3c2fc85ef0bce17d41e288c50d9e12d46b948bb8d5a1b0c6b88d7b00aa1a3c25a88c68e33234403b46d78dae100c20a82fd133220c49208d148daf1ba4201841505fa26644188d15247e179c2f785f90bea235c0148cd919361a648638827207a1b5c66d80530b1d1b5e36b8cd90d3200a486390911182209c12880110026100c20888cb19ce1b0c14f8cdf173a22ec38c868b0d4633bc1c3836d17492e7635a8ce091971abc26086ce8dd3100c20a82fd133220c468a923f173a336434c86d70052431c41588cb109a1ba4929924324763342921c1f903ea493a5cec5e70bf226642828403082a0bf44188d15247e2e74920c2631056232c441523b86160cda5cec1f903ea13cc5ce830b0116041467a4d15a47e360434c8ced04c620b44438ced005217e40f985e70a0a13cc5908491092a26ac6628041011e34ac09e8ac8935712a46f448319332100c20a82fd0bf207cc2f380490a0a20c46768d2b09e60b6c59081fd1ad120c62f385f90a0a2664201841505fa20c2466c4f3177520c60248043005209bc4668830934f0c2435b805313370cdc86e827c919b0b6c0f984f30d2e220c5ce8b21174223341848887092212540a18d15193e0a542608d2290631b5c0218c9b0d2e20c466d829519ce1abc91d483186121adc029883104f92666201841505fa17e40fb840b0bce07e4921899904aa097492380270a0a266c4d382db248233b466d832b061226da4d3c5e70bf2141420a81f3081633ac7068de5134e0cac6cd8309136a02c44ae49a78d6a00dc1498295198637fc25480551e4d266e201841505fa26640fc81f704aa009c33a827503e6102c0fa897712b2266c6b39031046e26524cdc403082a0bf42f385f903f207dc4cc850504aa)))) (q (q (q (ReplayFast.packedGroup 6 0x5e464d8cc5082a102c45d829506560aac14a8ca9061232c4201840b08f611c45ec48bb91ea329c16b829f1962100c205847b117523d665382d7198a10542058ca906560c245cf4179811205e45ce88f4919712a44654bb9805e00ac66c4b9d8d4201f435f852b0da923d604481790166012c6738cbf005623d46bd869f14e63e4c02a8de094e712a46f048f58d5223d43548a7300f90e0e024838294e707d42958bae82f30224059804b082a100c17b8a73173a339c16886a911ea05e25d7ce451ac519ae02a90d7216505e66f0802b02f2460470441799bc219ac02a802b00ee05e43f98301109a0cd2335c4751ac505e6015805500ee1fbc40090cd0fe2143c68291010932428404f80e90cd6365c3ef8fa702f2350a5d3c41508161c5c2878328973b1afc0448403082a0bdc35481f903ee095436a826b004e2c86299891c94e702cc0448403082a0bdc65f8a7319760aac579c78d19612b260fa8a6294e71afc28e48f58942220c8608cbe9107128425490c11bc102ce05987ff8982193e2538cb481671ffc5908ac9005602cc924802b03ee07d46f48acf0d2623044629079078a124c03d80770aa2069c02980510c9e36344418d3c81671ffc5798b21159200ac0fc81f701121aa412a81f30db229cc349850f19fe027c0278f310fe241e43fd84930922154427286fd05a209ac13480b3004e05b468e8137028623d43ef4b6d89ca465a539c7ff14e62b22590c7ff16423364017924919c12bce3ff8ac90ffe2bcc590c04b0ffe29cc5904b5d8fe241e453f4b218d9a17e42f785e70bea35cc7668f4500a6013c0288de91b1a33fc69e8b6d07560b02579c6cd0bf2179c27f84d300562bcc9248dd895e709540fb81f303f229fc277855f111227cc59f86b10fee009c137807b00922fe409d8d1c95933384558c6b100aa00c47934a7380564922534c0551ea1298e7228ca48fff012c3ff840303e6102c0fa89a7194a11fc23a8e4521a22dec59d853b0472312a4d3c5f90bde1452470c06111c126662998e448fbb027c3ee47ff81121b6464d80370d26012c20a84030bce32d43588145118241e4848849309223e642a884e5194e1aa437e86f90f5a1f6c38e90530e911f6e3b98ccc8c9f07dc0f9804902cd099e36c90e8838307cc0fa8927125608dc49c404b809607043c48db2809707046d989a7038236cc3278693005236bc66e85f903e6179c0258043008202346b68d191b5a13fc53f84ef11121f9413280391b4a079c133813b01222cfa133c09115e5012e0e08db30c9e1a4c13380291b5e32b43ed80770f1636943f8909120f200a43b98dc10ffe012c0248d19238e36ec38e837d0e91012e01481f31ada012c2f582648fff41e401491788fb701546d442678c9e00a400880131b5e07046d9808903f207d434686a90d4e35b46dd87db195a012c26087ff0aa2053424988890fee1f9475c8da500ee014c02882668fff36cc65684c1195a35b40f981f505820aec0f291d902d234dc1b28265105a0f1403d81af1aa91f6e6dd8d6d0806179c20885f5008234642b7838d0ab20dc40458a748c9f36bc0fb81f91332009c33a8daf1b52193c0e08db3094e023465680550d621a4c66e80370ffe15443ed84928fff36bc32781c11b66196c66e87ff1b7636a46d784a7011a32b402a803703ee07cc03b87f120f2471c3c28d1921da36924ccc64f038236cc4cc89a7894e36a24ccc25504ae0aec046c1f5099202323ffcdb31b52129c66e874904c6132465687ff0f1636923ffc365094e1a4c01b81f703ea0df446a8d6d1a3209944168773078a370403d8865035634da32dc1f703f21a1c890464f811210540fb840303f2193c01382550cee1a1417b89988c9f36b40e08db319ba17e40f985e703ea13fc2778965130629fc442887309de12e46aa82390a51070666e85f903ee179c0fc81c10ffe009c6d489a71b5a13fc27784a313e6193c6d784cd0242245a327c5931b5a17bc2f3865b0c9e27ea4d3ccdd03f207dc0e087ff004e00dc6d486830d0e0c7c04486a1082a100c28e8daf094a298c17b8d6d0dfa1a7c27284911102222481e90cd0fee29a465690b3134e37046d2829f11e2361a534c1f5099602324d3c055134d298e6d48daf094a00dc34386d5099632b402a82ab052a36946c389a722ca1fbc6e0903d219a23c24d3c1cb00f11ffe0e0831f01121ffc6d7851d0806105412a82f70d0a022435089998bf2179c466c4ff0df91ffe66e82551ada00d4201841505ee1a140e0831f01121a848cc86fd09ca128412a8d6d1b521a7c3ff888109211ffe12b8d8700c21af40fb81f5207a4334076849d1a6e15cc0d283b7872243ca18fc1f703f246d20e0c02901121a8420a8403063e36bc0e086d9076e32b4021804105ee35b468c86fd0d3e155c272849511121f9415a88d31b490ede0e086bf01121a8400880130db21a2c18f8daf097e36a41db857580aa12fc3f887ef20f243348bb85751b761c746e042679a6e47646c341c1863e36bc1338cad097e00a404486a1082a100c0e0804905ee35b434f83b70fe241e484891770922124c1328dbb036713942a8836503650ede6d7807b038e35520e0c31f1b5e099c65684bf005234640e0807b0fe241e41db866724a236a2133c31f1b5e179c2fa80411a3215a42ab8267054236e420a840b1b0e) (ReplayFast.packedGroup 6 0x100c20a80070072010c17b836b00fa012c2058cd71ad201d419582a1118e257203ac0431a9e0b5c9218cf3061601d24aecd6319ae353c7a28d689107487c54247fb846a28d22eecce7094e33821b5c0890d4e100c20a80070072010c17b85e70f5a1bfa0bcc179094e12f46ee417986d6378201cc1f703f200e433a8677004d00e60448007082a07dc20181f91106009c3418039055a05e201cc97703f207dc44180270112001c019804b0806102c01c807d0bba0a74149847b0ff6245c16b8d7b1ade129c23889e48ff71fec4ca45dd882a07cc205832b248634344ae898f016226d201cc97703f207dc4418027000e00cc025841508060b4417b82931306365c6f086bd00c200e428785dd1a0900e62fc84150bde102c01c4983882a102c4c1832b248634344d984a71b1a33fc6f48adf21ba48ea4c1c50f13ee129c6c68cff0d663a124bbc1f903ee220c01386830112001c20a840303ea338437e82f7055a339c2538cee9107022420a840304aa1a140bc47e588fe28f21b5c4a51bf100e619592430a3d00ce003803304ae00e404489a70db217e42f384ff009610540fb840303f20a7414982f711060dac01386750df90dae04e8dc908061044020808b1a420e141b58a5c8073001c019804b00720a8414987e51af63784277803705ae1a7c86384a312cb41c424847e58bf217bc2f385f5097229fc2af88890d621f947cc8d7292b31a541264039800e00cc0fa82a1053a0a4c6738cdf19b212e401c809119dd00e601e8693097207dc0f98ce10d620f0c46090792122124c13280390aa20d940b68cd29137129c6ec488399ca0b5c04e47fb88ea11c46ab40338066269a05ac88319ad00ce02580b500661fec44d49178bf217bc2f385f519c20b5c6b9489b8bf217bc2f385f519c235cc6f08d5b05ae3e64415884d08ea0cea292cd6b060e33d203ac08b14b500ce2928403082a02d417b8075000e012c04485f90bce00cc27f84a303e6226c048808b119b2a3451f80b114c1226e0fb81f9004e226c04b891a913707d4722899711070b5c6a747fb8112100c20a80b505ee27c2019ccdb21961af42518b8119da46bc0198ce68a4b100c20a80b505ee02242fc85e70cea1a0c46640b58bf217bc28b807503f207dc2fc85e709fe09540038043004e02d40fa852519b6128c3fd8cd7012e39123fdc6bd00c207e40fa8105060239c2292c1f903ee0954021802709de128c48b809713e502d6003840303e6102c0fa8ce109de25944c18d5b03fa08d411b8d1d127a279c0f0847880eb376403a80071abe14940fa80b48a4b3394003804b082a07dc20181f303f207d417b809d05ae09ce045809304e6009c4bb8959046a24ba139c1f303ea25d44ab8235125905e617b86fc816b0ab404b8df50167129c72240759b22001c0fc81f500ea041418080b30d7a018413e8839055a22446fa84a7214102ce35e806119ca012c04e827d1dd220ca03acd9119ca001c025841503ee100c20581f90652340c1838909120e009c02182f7013a0b5c52d400782f2001c65c8dd900aa00c40258ce5016601d42fc85ef0a2a02d48c98d91052a3d4404e40b582f2012c05980750112128459f40078112012c059817900ea1a842fc8415080617bc00384e5016a00c428a91af05ee220c14a84ef19c2464c66d40b5800e13bc64d40078112012c059817900ea17e42f38273193632d427f89a7235e0b4425180370a4a226444d80070ff602d259fc6a1218109ce044804b016605e403a86a104e612842578b3f218237a259fc5f90bde4492139c27319c201540188a9f80ee1fc483c91a7092109ce025802b1176012c0bc80b300ea02242fc8415080617bc2f385f504e60bdc6b98ea71b0227c686591ae84e700ac0258179016601d413982951b1a014c03b87f310e61492139c02b00aa435c02a802b00ee1fc483c8a9e815f0a546c640758bf207dc0f985e703f2339c65f8df51bc200ac257805509de01d416b8d7b04aa13fc2698b3f13e227cc05780270092348c139848f8fe201da139d0790fbe04dc247407599ce32fc6fa8de109de0154257802b0bf207dc0f985e703f243946bd825509fe134c59f8bb313e6009c02482731a462fe409d814300ea438424750e580aa12bc0158f51a34e3e4a45dc4bb117533be7228cd6973f01dc872858e900b014c402858e9177317c8388e8a82f302cc45d8ce702f238046f086b5197e00ac92848bb82f2012c044841503ee100c20581f90d4222ec17b8255173e326c6628f51196a09ac14a802719520cac18488030fba26cc6778c9c9ea309ac18f4b9f9ea22e7a67bccdb1b3a36343ee8cf69ea3100c20a88bb05ee02243508f51094209ac876c31f0da93d46201841511760bdc0bc840b03ea3d447228cef052a0caa7a8c1791ab600c402a90d71ad2356c35a91aa917705e404488bb0a561a8420a840b1ea2229419550538952356a7a8c17911764954793c5f90bde147a68aca6d150e2e761998a64917707e40fb80890d421bf43418685004e00a445d8179009610542058b9d0942131c5cf8cef06020cac14a829f1a2a3c9c7a84fa78d6a44027a8c07700f601540e58ddc9e4f1fcc42691749dd3424462f4d1599be37146b780550d3e3e4a677c1f903ea14cc0824b9f8bde05e42fc851e973b022447ac6a10dfa19e436a48bb8096)) (q (ReplayFast.packedGroup 6 0x33ac18d910305a200fc66184bb009e0cde34f803d21c6431a139c03919d609cc6db81090a420cdc0358d9b1bca14841398db7007233ac084833700c6330c25780891d8635fa19bc5f90bde07e40fa8105063a1452139c0891afe00e46758521082a100c19882f90636041c6618d6704da07dc0fc81f51bca12bc72282731b36095c0358027008a134c693869f15f20a7c6e84273807233ac29084150112100c19882f904e60c6e2fc81f30bce13f406d4273811235fc01c8ceb020e330c01784af232509b60f985e703f2004c91580dc811300e467585210bf2179c02380891b3609b427e91031bca09cc083919519850226044826d89463792044c5210bf217bc28b803919d6011c29085e70bf213f488181f5020e359c722829509a500e605683371a120c6c1b680391b3601ac147808880730c6c1368cc3066e342429080ad095a37fc01c82a7011100e6029827700d20aac01c44ad84da330c015805316ba01da18dc26d198600ac19b8c9703da35fc18d8dff098a1a542568d9b00a63c9403b8ecd108d12b61368cc3063637fc26283371a1202b403580891ace0a5c6e881c516ba01ea18dc31b1afd0db613684bb19850c6e1368cc3005612ec45d8e8b1b6e222414d87f71b36014c03b426d866e3424056806304da022418e831b1c1a366c1b686b70972157a1b6c2b31bfd0cde07082738a422a0a136c1f903ea018c88c808884d712bc468409183e607d404881f303ea220a130ca57046a2912092c4a719fd046e6aa86531b5902d62d081751a8102460488a33047e2912048c245046e295a01ccd9b1a8e37946e88df70d7a12bc8734033800e32b40198c9d00d6100c20a803905fa01346618c9b05b602442878c9b19860b6c2fc85e71972140c2788bba812332a465680911989012e00d80190db2002c20185e70df609d491487ac807300e40038033193a32d40358ca90d7a01a46508c9b195a01342f7840b082217d405a82d7194e0aac65883bd0726046c0258cbb0b1615dc616411b995232b4662830908e2213a05ac007006632740348ca100d632a465a8cad009a17bc2fa8091198a012c65d858b0aee03cc550404b80722cfc25084c700950246184886b0b1d012e65c8007196a326c02688988073001c0198c9d196a01ac65486bd193632fc01c8cb9095a157a01cc007006632740358ca9195a326c01c83090a1e331201ccc9d00d632b465f82bf01e632740358ca9009a32d435e827d106a213401c8cc3106642447cc8ca70d5201a4650800b03e6012c168827507e20dec64f8ca503fa06a450d404b993a01ac654804d196a1af44cd4033806632d201cc2db066d00ce07085f90bde145c0198cad00960c2c66280391976326c04f809105220a54658878b197d0246363800700da328464d8cad009a002c2fc84150806179c20882f7194e0b5c01a8091193e02d465882c1098e08a459f8cc9070e330c282836d09e62e8205ac1f703e6079414f8167197e15443278ebe812300d416b8251024a1f644138f9904c232fc14f8cb08097001c0198283009501d63278cbe8097001c019806d194203840fa811b194a086c527403981c2001c08d8ca5007201b4019c033195100e62c985ef0bea07d4650858b043615dc52a4033800e32b435e8c9b013e01342614007800e00e404c80970122012c20a81f7080607cc0fc81f50066009c12a88ff11f623dc17b8235016a240a019c033000e00e42648099012e12840258415080607cc0fa88f911fa240411a8cd71ab6358403a82f712ba02c4482407583e623f40fa8901046a0a4c1548d5111ba355a01cc089000e00cc20a8403081600e403a82f704da09ac13486ef04aa0ab4154831f0cb61a2c23c85dd04e6231a2eec1f703f207d47228913138227946ab809307ae24ea03ac0390112001c019804b03ee07e403a82550d52010c14982ad04ea009c0fb81f90bba1f9446389128fcb1054205810f19e60ca44638d51060e2f722eec40b206209ce29781f303ea23f44808237122101d601c80070066012c20181f3081607d403a85dd04e60b5c29787fd0082023c68981fd1466286c11d87e48ffb07d4722804b05ae25943fe800692cb001c019804b082a102c921850f0656245c15089768ffb07d472285f90bde179c2fa8cf50ffa35e42528d728ffb07cc0fa91c507be344c69881fd043628ca139c1f703e607e40fa827303ee07cc0fc81f51206293451a8905004e08d40478a1e8bbb012c0038033007201d44b284e5082a102c01b8d4f05ae317c41587fd0d1e17724b2c4e512bb353c3fdc03d0d3e259462f45dd99e6490c287832b0542231a03accd703ea39142ee8075006614bc01c45dd800e105420587fb0bba0caa3fdc00700661054205850f0652177615085dc80eb001c019804b0806102c9218cd100ea0c1c66d829d06d711e468a407583ee07cc0fc81f5121228dc5278907046a009c0478a208073022400380330096105420181f303ea00e402180410116023c17b836b00fa01d44ae92430ff633b4668830b144228dc11a8a4e8ff707cc0fa898305ae29343fd8a1e930707cc6c08cf51a260c2c0fe8a3692bb07d403a8e450112100c20a80070072010c17b836b00fa022c025840b06560a8414e85dd08f2257416b891712ef129c6bd495d83e607d452f8a4d046e28d203ac0330112) (ReplayFast.packedGroup 6 0x3a435e830e81d303ac2758d9700a603a401880710072131403b8d7b0fe21aa417a827520f20afc1bd837d1a46471c70244eb81d603a4038803903e607e40fa8de109d635ec17a804701ba13e42698bae89d7015426280451a461a7c02a8031007207d403b8af90fe21fbc6e690792122433424991c7229609942a88e051bf20d9435387490e3a38248a38d4303be235a262c69f006207cc0fc8077066e1fc41689079091f3ca406e43ab866e35b20f6d1c71b0236146c186d90e3a1a9c87440eb81d203ac01883ab03da492401c81f303f2376427c82510216037467f82d105ea013c6b88077105222721d5c1ed091e1fc403b807b00aa014c027805119fe363469e8eed1ab60eac0e28dc4891f00e42fc81f30bde179c2fa81f920f2424485f84e501ba0b4417a84c483db00e436c800b09d607b427280c5091e41e42bb44eb808e002c2fc85ef0bce17d416880c3091e4244262c89d249235ca247c48f06db07e40fa805500a6013c6c68cff064a04120f6c047008a07d40f687f100ee01ec02a805300a2069c68e8d711b1a34f43498af911ae37120f6d0790072492468e91c71bda1a9c37e40eb81d207dc0f981f501d600c49248de9159e1a4c46088c520f20f14249807700f615440268051034e34f40cd83ab1b8a06fc8b08d1c81d703ac35981ed04d746146d441ed81d61acc074826b1bd207b4187c029220107b61358c9900a602b401c81ed03e607e41b684f904a2037408582f51a163604017830f00ed0db6135807103ea35a42698e4484d71acc02983090cd2163a075c0e900e200e46c68d9d00aa29a46b586a905ea011c15f827506fa367c3488ef081d3001c074806b01d613ac1358cdb1b1a3a9c6ce426b800e03a403580eb09d609ac01886b3000e013403b87ef207a35d41b68309220236a21b6c6b3220237a2135c007009a36cc6738d971c0200ac5cf40eb81d2143c00380e900d609ac0758de119ce365c015919281d709ac003804d22e209ac55880e904d600e436c800700d201ac0268019003617e42f785e70bea36a46708d8d1a7a3b3489b8d731be21aa436280eb0d1509ae1358df5096a3762075cde119c2363469e8dd90056131403b87ef207a44dc6f8877d0e3a37b2074c007009a006c01c84f10d520db46f08da919fe338404f84c11e621fbc81e880115be36340368d3d01d203ac180830b1bd21b6436390e9050a1b6402685f90bde17d42c185170c9a154c37c85910a5e14ac8e1464d8db2006400d85dd8806179c281c16f0bde102c3df436d800e013428184b50d62177403686e30d6212d466890f706d9177625a8007009a492c0158cdd19a240ac66d45a189ca15de34984908a07001c0268db319ce341401584a900ee1fbc81e85031a8601b46cb86bd1165140e01c8db31a0a339c00384a90fba380436c804d005601dc3f78801219a027c27886a90032006c03884030bce05c48a3806f1c121b1c8748503060205bc2a9c6d90bf217bc38b86f90a2e14ac3ad87590a5e470c07445038952013401580770fde200488744f1800e01345dc84eb00ee1fc484884f11bc236a448b889d1ae113c65dc84eb2492001c0268bb909d601dc3f890911b6635ec62f8ce689d712a42608de0863333d418c8d8089cf1adc2c7827d062233ea1b6c07b1e620db2261c52b0a2d12be67b8d86895b2664652436d99ae06bc66a421d843a37d2139c27306370c6c11b823f12d50c6e4b1823913d509ce0f981f504bf25fc4aa82451309094627c9102821b041c08680068497043428b421d894637820edc6a10df903b620185e70dfe1bf435387ac811317e42f790c280af17e42f790c3000d00e602b80391bee092c6618de5099637fc35884c91bfa12840fb81f50112220486680ed0eee351c708878f00ca37441d781db0335022602b80391bee092c66184cb1bfe13246fe821d1afe1a7c01e84a103ee07cc249914b0aa2349c020816703c20222125c21d1afe00f402b84a1007237dc6f2824b098e49246ff424b843a35fc34f803d00ae128412587f120f2124c2a887ef219a42446f280711bfa13548bb90b31c1e3844351871d04be1d22125cde500aa08746bf803d00ae128403b421d80ae128401c8df7043a37fc26584c7198637f46f2803100aa0aac6e88295039601e46be8d9a843b015c01c8df7043a330c2648dfd0552022210ecde50d62015c250918481131e3c6e8405783ea20c402b86d71985015e044800b00c6019c0328d091b36379435e84a7094a37fc6fe82ad1a8e00e46fb8d9b082a100c0f981f900ae33ac08a80d505660be202bcd7f1ace086c0fb840303e6104404f80571a4e078c0b381650aca0e1c15880e71b6d015e10d80391bee07cc0fa805703fa36dc08c8a32811337940448dff03ea129c41841398952126a050c1f303f2035429780dc811337940fa8831011212a46614089807237dc20a840303e607e415682b3000e0be408a803f01a900e60448d7f0d3e00f429085e70bf213f41398d0904a200e46758c9703da07cc0fc831b06da330c25d804f00ee0cdc3f887f305a241e4848882501ba3acc2498265008a13ac27384251a4e154c1b3813f028604e43ef80a1023e359c1988ac705c2087441e824b0c9a21c21b6c415080607cc0fc803f02260be406e431b8a42179c2fc84fd04e634240448d7f0072))) (q (q (ReplayFast.packedGroup 6 0x7cc01884a91b1a014c2c788051066069c84890530372071468e8dc511aa05941558ded06ca1a746b8404f812204d401880a10236013c003804d00ee1fbc81e80af00d636342c7850f1bd102be2f780a10bce17e42fa803901d2024409a804f19c2046c0188007009a01dc3f8909118be35cc3f7903d04e637a427380ae809f00e40f981f909f2094408580dd19fe0bd4027827c826b0284074813506320a546b8811b0122095c03881f70806102c0fc81f50d3e13140268051004e34f414f8d5b08f23714722846f038a2be4268893903b2347218cc11b014204d4048803901d21a8420181f3081607e46c680530632095417a82ab01ba00c46e284e500ee1fc43f79079207a12442c790fd0d3637a46f88ded0db21afc38e84710d1611ec4f74319814236340298135012209f62628d70826b046c05080072196013400c801b007203a43508ce1005601dc3f7903d150601ac6c6858f1bd21b6435f86f9095e04d2139c37b167d02860188055012200e40f981f904fa028413984f904a2042c06e82d105ea01dc3f790cd066e0c62139c9a7014300e407486a10db2028437c84e504e50c960fc81f5064a01ac082427380aa2a7a050c09104fa00e407486bf098613ac02a80770fe2424483c836d0d4217e40f985ef03f2464c88086670d72028428b91ff091e00e436c840303e6102c16882f5218e35ac6c28d4f21d23bb41d6847b04e5028601c81f5014113ae02a80770fe2424401c86d90bf217bc0fa871701f2440428b86670143028429982d105ea39148638d4e898707cc0fc80d70dee03521d5c01b21e90db635f86d90d0e1a2432d84af167e04d4299825084fb00e407480070036006413e836d0db21afc1bd806b075612bc5d38134895f1b642ee43ab807203a413e836d06f61a8436c86f90a1e432a1bdc0070d421afc36c85f9082a17bc205837b06521c5c28b852b0c9a1be21bdc5f90bde0a5487584c3235d0db602a80770fde433481e811b01d20db41bd91010cce1ad46768f93052a0c621b6c00700d60db213ec03901d22cfc0fa8e4500aa01dc3f7903d02361a8413e88a506f712bc6868f9a84fb015403b87ef207a001c035827c86db464c334427d9ad2163c6a841358bf217bc13e87168237046c09a4263807207cc0fc80d701aa139416882f51ada1a7c135411b9b5212a4074803102361b041bd411b86da03a401882631b5212a42fc85ef0756046c28a8019003600e435084030bce1b64345816f0e3a1be437d8dbb09ca0b4417a869b1ada09ae2489071218d046e1d5803104c602446d484a900aa17e42f7865b00ee1fbc81e90cd11e2361c28b81f903ee024412b80271b5212a413180e9023636e435a826a8237100c0f9840b0bce07e40fa8325053e041481d847b1aaa046c18d8984875736a4254803106f746046e0436d81d200c41318dad007236a425480550d4217e420a84030bce001c66e84ff0036006403b86e909de1fc43f78db920f240f436c86bf235e124434582f70d360aac14a8dbb1b4a361c38e90fd1b8109f6080851684c700e40488da90952015407481f303f204d4263826309f2037416882f50755098e6d780311b5201542f785f5000e01dc33587ef0aea370481e90cd0d8223c46c3828500da162c3b541359b5212a413140c38d42200a048c091026a02446d4800b000e01140488d19008e35b4014803901d201541bd8da5053e361c06186bf01a207b618086e28187361c6dc84eb11be33ea048c00b000e011c022802901d200e413e80c303da024414f836d00aa1adc35d81bf00f20dec3f790cd06311aee0058007008a00a47d38d2a8d6f3e9c6e9437b861e06fc8a2882c86db34746b8837b1b8902460f9800b000e0114061803901d209f40f6836d0d6e17e42f781f50a2a13e406d82d1008e00a4201840b0d763914298847f01211aee6b08d111d1a353a35bc5f90bde042c28a436d807203a413e80c30bf217bc1b685148a3b091411f8aae89e308e4559436d8d8614720f6c6c31196147427840c381d209f4361800b000e00e42fc85ef01a20c9428b851d119600e4074827d0d8617bc2fc800b000e034419280130d42145c27c807d01860db41688705008e011401481ed066e35c20f6c03900ee44043f886670d7241e484890c703da344a13ec27d0016001c0238029007203a420a81f3081635ac6c6805509521adc35f80d1065203e403b83370fe20b4483c8eb501b51ade6c684a9005219a67d38d9c84fb002c074803904ee014c33488cb0d6e1aec2758d0d0dde1fbc81e858f04fa1af46f446ef805201da36bc5ef08161f0235dc00b000e1b6435f8ba70e2a034235bc669119600e407486a100e21adc26890c08cd3014c13b800b000e00a401c80e90cd21adc35f80d106021b5c3718df10d76219a371c6bd1ce11b5e01c80e904ee19a435b86bf00221a8400986d90d16002c003804500521c74029807723261fc468e92451bd91ade014805300ee1fbc81e90cd0b1e42846f44553801617e42f785528cd3002c2fc85ef09e2154e28e86bf0a0713ac28f44f1895212ec6ec44eb882a102c195800703f207d44d3810b0209034600880130d42100c2f386d90e2e140c37c80d10df50dee34f8af8861f1a7c46940eb81d6288c09e8a3881d7050c09f8a1a81d303a42608a7301d303ac2758d971bc2) (ReplayFast.packedGroup 6 0x1a5465882a3194d02261768c9b194e00d444e40878066000c01c84d30a5603b416882ed0235013e0198cbf00061e2c14b8cb0809700cc65f864f159100ce01c86a1009e1afc40180030072013c1538ca70db232d40258ca9214200cc446404f809632d400185f90bde147c02782b1199a32a435e806103ee102c20881f519620efc87e88391122127c2b98579194201a40d2404f8bf217bc28f80030a2a04440258ca9196a00e435081f903ea1b04027810500d2328436a84a105624724658404f8d8232d40258ca900c200e4350830110061b8a025c29b000500ce01e907921223acc07484e505a2076a001c003010e2a0a001c04f000632d40278003006632fc0258cbb03ea12c426a8a628067021c20a840b00660ca40278003009632ec14f8af28067021c025804f000632ec019803903ea023404486c31e4e034465a8251094a12b2044c0871e4e013c0018cbf011a0224019803909f2012c65d85ef08161b64363871721121e0c66486a700fa0bd416083ad0f7d02360278003009632ec0438c9d1952016465a8cad094a40aa044c04f0006012c65d8089094a32d2044c003009e00cc01c800b04a232940fa8998810f013c00180330072021c005808902160942044c04f0006021c65a804b197601a4650806b19521af42f785f50b1601346568cb909562e0476288b1198a224c666883b0d8a43cc1c8908f0efe3322043c04b009e000c65d803303ea021c88a8301011232e40468ca9196a12ac126408d8112021c19289a68113021c025804f000632ec019803903e613e412880db005201140238cb505a2327c65384a51d19021e025804f000632ec01981f5021632e465284b709a23912033c3f3056d000e001806700c60432033c003012200e42fc85ef0102001c13985168007024401c8067000e09cc00182a10165000e04881f903e6019c00380d505a200e488184e50632000c25081f5010e445418080af04c5021e0338007012200e418c8003094207040fc841503ee102c19480870a4a241c4848026810f000c250809100ce02340034067810e000e02585ef0bea000c00380650b1602240338da91a6e36bc0bc8a9080cf012c00180070816019c20a80630652028404485ef0bea01942c581f502f202d40428a52816b34cc1838cf0814317bc2fa80650b1607d45338a6b149e021405a8a208113000c0038039167e0282001c091009600e42f785f504e60c64044831f00c601942c58003011a05e435f8f26811b07e40f980d505a2440c27280ae811300e40488273011a0224059d103007207e40f980d505a2139418c804b02f209ac6bd80af8d3e0832044c091007209cc044408d8122440c01c81f903e6035437a86d480bb017402f8d8c80af032c37c404b809e07d402b80af0096193c531404b815e0244025808d01ce02cc00380390bf217bc28b80f9063209aa073c1f50bf217bc0fc8517021a0412059c4b911350236044804b812202bc02b804b007210542058273000e019c0318329024a02cc6d484a7011902ce0328067016636346708d5b1a7a1acc073412580c607d40928e4519e502ce03380b3118e3544183808114cd02ce0fa80b2815f012c02780391b6632fc6f08091015e09cc6b1800719ce019c03180651b2e34146a186bd01cf027c10d80e6815f012c02b81f5043a2eba02bc04b0bf217bc25080af0992024402b8db31bc209f40f68d970a2e17e42f7810d064a14520f6c27d03f207d403091ad1a0a04340f6810484fb019c0318d97235a3412048c00b007e001a02bc27d0122015a18cc1f303f20c62048c0830122001a02bc03903e607e402b831985ea035213ec057094217e42f78091218609ae0f981f901ae139406a82d103ee09ac48e802684d707d412b8a83222a0c0413186950419098e2fc85ef0bce17d46b98d6b049b0184371420d807a09aa0e0cd6d007a098a09ac06111bd02462fc85ef012102be025804f196a32fc26986b1009e00cc2508533015d030e8e383711de502be349803909f207cc12880db008e0b44653824d01d1024608385168097013c05784cd196a32b426384a100721a840618ca901221b6402582ab194e00f41718827110203a45b68eb280971afc01c86d9009e1334656803309421a840fb840303e6102c0fc81f51962083409a825505ea011c0258027194a11e4237897f12c60c6c11a85c30381083601986a1056e095417a804704ea1bec10692288187013c05784cd098e00cc25080390d4217e42f78295053e030c09a85150e3a1b64874820d996232b4201840b08f611c44f741359962329c01e869f083217e40fb84030bde10442fa838719923ae441688870926471c2a8820d193d030e14f84cd009e33343ba8cb0815f00e435088a500722cfc027841508160cac05780c30016013409a80631a1a09f418c8081082a100c52d82ad05ed0c66201840b05a2020415a836a84fb00e4061800b009e02bc0268135134e09ce08a8250826b013c01c81f303f200cc6628ca90b1e024441984f92122037416882f50237329c074c03d0d3e431a061c04f007202bc00380c3007e154c04840c380721a8487640af8bf217bc6568503014317e42f780630a3d024665a8cb9198a32a42518b80809f00e402780e901221b0c0614091807203a402784a1167e013c4658091009e26ac08d80e903ee)) (q (ReplayFast.packedGroup 6 0x41bc1ba48198c2210bc40c80d09333007c00880d6932f121c2b34995887a20a423e498f8ea61d546444985961a1a34648498388420b7a025c04b0719127e387849e92ef0654050496b8042004c06a4965887a1cfc30e87b0922f416c232847f063a037a2c0c581122d2576250832492b3117c49dc4310d870f8423e45818b021b0a48bc581182d244e22c91e89223111c23b49098d4a1a8c1c5466b8c7e19aa482c17702e62e3a478c6810cf21daa475c6c90ed523a627081b691bf1e7c8c448dd832a0644013426f808a09ba46cc64f1895235e22e9030815302a474448d38b5231f2468c62503e646cc40286d901bd232e310905d0dd620120aec6230876057245dc71d20c21d0a459c5450add22962a685fa862740cc421821f062605c413b83bc862b09dc18a489b8d520e1a273c81f04e720340e6400d854610ec0f986231d0e09cc00684e707490e261c286ab0711226621682e111d21e921fcc35907f1224e40681cd026647f23edc6330b321f6a441cf9d190d21fe22d91e890e3219c62546e989ba15d2314c647030d0c5e22990331086089418b86290dd121ae3aa85410b2e05ec2bd481990321e22433c7cd19212196324904e8e431afc39048478eaa20ee2a081b38c6606ca3f2c70d0fc9202e40581d29043182c4104831a22a002c8824829a3fa0dfc90a4185830a3efa412c60b0846208609e82048317062c89148058f3203b406f86490d8a196a401c3ed22b1200609e90c88ffb004c01281668fe719143e087bf0e1a123a3f2c71124511f7e21c873d0de61eaa3eec42f20911f6e2a081b28fb3129c72b479786b20ef23c4c8ed0f491e0e117806920711dde7ac8ead06223d9a393c0ff04551c8e032819a8e431b043e1471b8c7e1452381c6c10ecd1bd62a785fa8ddf2174407417f8c8e08bc0bf90388dd31c143e046e38d8a160c3b346c387aa2bb235dc6bf0e2d1ade1a490308d5f0a1c1df469d8b32412a348c173074112ae30f84aa8d1b18d4858466ba322162a035c64908d201aa334c1710445199e6bb820082ff05fc07f42898c8a1c4414487c30d820af21ccc3990bb2089232dd04f02dd09be13783848c9f1f4c647464d8e9a233a0efc1df045d17d647580d085931e7c164841a873307c48198843073221b2080c18522a903fe07f912681fb040407e415d82ba48822f5d20d108220522eec6450f8116863a183888b2b053c0ae80268b030f741e98ae28aeb186c27e406b91b201ac2c044d5881e100420a84d48abf2c240bd8ac28aa7103c20083868a4b2b8c615817516e1140e1ae872689d7282c506868a87330c4c1cc821e891f1d7c24744e7829e009a266d02f099a085226ad0591042106a266c04501b1131e13482ba898b19cc337876a8987121428a44b1a06a11da257c7230d1512b605482ce8957058410b449f8e261a2a247c75b0d15106638784de87f3118420d42a388760a8a1e1c17b0c66088a18ac70506290e9621d902e874718fc28d43838d620f0a006c00d0e050dee22d915c821b18ac086413980aa04e21bcc08524210dbe1219232844318cc110436d884e3f3213cc12d04f1016602c916e86d71e5c38d42638856098a0f6c63903d90cde31c81c081a310bc0684325807a3aca18fc43723c90c660328e1285db10b48dc42c1887e3aaa151c61f1f890a5e30b911e84fb116c8b6427383e621fa109c435042502463548090810f0de4043426b886e2892132c45b2445098e307923884a3183c6bb9238846718f410ec5bf0cbd086e10a923101b10836304813d085e0812105c63b1e9507b626e852d0a35076e21f9112838318548f641b3a152088a094c40907fa0d2c17c41258c6605d4111411b8c8e044607b9038821b1654825410b88be3a7a076c64908d21efa073c40f07fe09a417c40d18c22081a061c52d0cc102d6311821481671bdc82e40a188d208ca048c04705ea09d2046c3a507f20e8a044c0450416467c7d0408782521c8203ad07921220dba02ec03d0d3e124a027c61b09ba06da026c065024e07540d04049846a08f45224033806632fc001808d006632fc027864f0092013466286c50fb5013e024831f005219e433786ad006632fc01c807500ba013c46086fd20f2168202eccbf00ea0512024c03300ea0122025c2a3071101260258cc500ba32e40438049199101360268ef1196901260198cbf0d5e1a4436788c310e6230483c804f03e607e4048855f194e326c0248ec0810f00cc65f8cc50d5e32e4027855f028a326c4609079212202240438ca6811307cc0fc8383008e327c06e803b09ca42fa043c033197e1a4c01c86a7007a42fc24981b304c9013e0198cbf0006013c01c405d806632fc0258cc50d5e000c01c805d009f0bb40278959194d01760258cc500ba224446280b280bb030c01c804b198a02840198cbf016a41e404386fd0d021abc2f7840b03ea1f043c587731962333443287650ece32842b983ad00ba127465a40498052012404440c3997600cc3c48cbe816b2304059c033159e32fa050c033197e1abc01c868d0d521a9c6538cc9012223040a24091807a030c64f81f320f242442aa84931d72099465d85510bd632c2044d1c7193d021e27284f90aee00dc64d404f806632fc001803905a20bc4044404b996a012c250804f1952428401c86d9111a4244043408d8f16) (q (ReplayFast.packedGroup 6 0x33fe1178e4499f718f467bc45b045d33d60b990b1079a139a46dc69f11b506c60d8918299e31af48784cef894a3fda676cbbd0dce31ba675ca950a462a6a673cb01159602c455d48db91b61252672c4331f8d33861018cdf9172195266ec4370f55336e30985b1206d33663ee918b0445335e1b6918b0249335629890ba82b70d641f2815a99a7119c3de4a4b8f96292a26fc6eb09bd3346378873b0f6121ae319886a997308ec65c4227889e089a20cc4352235105616684188467184c119437b88660dea1b7c42706dd0bf620a80030dca100c17e4ccd8c2e478a664c03d1ddd158e034856284a310ac1284cc581ee047a661ccc312aa090c4954cc3847208f44934b9397260372137c4e304dd32ee25c8e68972700740b34183802a002c06e414b8296060a316c62d0c5e18ac5c94cb98896049265ac63f0b1516862f485a0996316b42d58afe995b129c7254ca989523fea615cc97185639a2653c43d0f61329620383fd070d32862798e7a991309546444c9f8c4a1ec264ec5ed0bee145264cc43121f512ae21d84aa8093192c0244547848623f21aec35d0a8d0fe60fa83f88b2b16548174207815a108c1034c97898212a48084c8984b20be2618c4c11857129c72c41838a9a060a10dc62520d6028c10d4c178d461a941c34a338eaa3d0250ec13d039901260248a1d048628ca024c0490472286a603c43d24521ec23bdc62109f91a5e27686970ef52c5631184fc84df09bc06e40c5818a009a55ec35908c60ef239cc6770d0a1c020c1c35b030515863a083868a8f1ce42a3455d8ac2157228ed253007113c628e84f10a3a2af41218b148a3b091c28e44f1847a13c2534c4630eb629a2581c5ad16052f9e0ac82229607166c581459f8f360d642cf4a3da45e28f41218a26972f05d478f4b57a06642c2185c30b060e3d7205ac0c901692c3e0ac822495d716b45754a51961e08f41238a5095d716945754b0f943a08fc51345a18be2147a1c4c3890b412c0e2d28b0295b31a1c33e876a956703dc9124a6388a607c460b42278c6605ec1134a5d8d0e19d43a448cb88d2232a52bc461023527ce07b905a931f11744c749f188a604924c7c43322b9261690a917b2365054630e90af0f590206040845d15460d3c8408151079212020a8cc11154604441a78f3f0102191422e87bf210605421cec73114c505463a68150861b1a441aa8ac910bd0b0e2d1817509ce04920a8cb55172a2c345f28453046a054461783550d22217c408885314ba10dc6154151961a08d47ce9015190e10dc092918b14b902066088c07192e0f9c1f98aa302220b0c18681f320ea10d423f840d14ae189490a91b323fa41ac83986a7156602dc37e8769033e149484c86810d061a143a48151010203cc08f85331c8a30bc4c78e2f097e3d02186cb95161a08d45aa42c3980e325c1e483e707e62a8c0888985172e30c41aa82c316ae07cc21a847f081a295c3129215236641cc5598c89131e26ca161cc3106aa2b640f88b0f02e6109c4f88437193240cc42e90b1043e0e742ec886d05860c345f3845913e5261664b83c907ce0fcc55181111309326e2288aec8223191c22d81109933203c4288c2a992f301c2404c2b884e04ec1b683750bfa479a60bd03310ba21b410f830d0739301e1a78aa297f30d54564455f83e62fe2292c55f0a492fe6312865a95e7113c5794bbb88ba2dc25dcc6ab0e892abe7fe878120310d8e1f383ed06c50eae55783ab0d152416096841a8abf24142af435f803a0d7c7a148d188d207cc3cd844320b22342529c0cd02a6083a1dac3af07e904b61da812c9447294c5114bb3803a005c08244afa09e12bc2fd43ab875600840824baf827a301a15cc2b9056e026436a48cb83ea1e6c82c88ca825b04b43928362974f0d544d9c44f13652e861f9847c973f109c3058fae971f0fcc8ac4b4d8c46054c5a64b7187da474a036c06d210d299e09d8a6695671a9c31f8ab30e921a0485c84dd0df92db620f837496bb0b541b94b4d819e084259fc2f106a12b0e7e58ac286070c0c1ce418581fe06140134af9827e4322576caed0d192bce40f88610d212bb640f886115c71d4c3484ad9889e11546184ac9858a10943f04ac7886a4442348c355079a1a42561c4290f4926166088b95185e2c344c2835508aa1d4c0b990d8956706dc02784e10df920fe1e6837486d3115c1f3847c85bf20fc3f0836905bd04be09785fa94c7109c53189b4955f007c00c8104953f118c3228a6b0e1a1f0a402c4690f3607d482c880520f51996219866495230f341d048058dda201252dc45d14b52a36837836c94d71914345848f0e221f0a534c361077d29762138c8f14ba2c32059c4410165299e09f8b4c94c7050c4cd4a6182d204f476d4a5f807e035a52ec13b2091296e219847e93e32c3c09d8427192627c4837904894af42946474a5582ea0732529c3d907b62bb2527c0df063a416a526c71d0ecd291630e87ac947f11648de4a3982862896398837494472fcc1ee8ad894170f6423b49f3889e2174819839d043e09dc070832884e709cc4094321863a0d42054c321015127c66188b0f06aa1cbc09d837493cf0d7c20d42fb8d4a0bea189c453062527060a191f2936b109c305814304090f0e22783c2936705ec31983a121aa088a4d5c015059d269e35187449337) (ReplayFast.packedGroup 6 0x10c1538413081a0ef4000800501de34642608001036232da077ce270f3a1e6c0778767199d03be129814701dd094e3ce879b0ece35320a3c1b5028e22bc1298de2828f20e41e28fb081df1e743cd80ee800b00047138043054e104c20683bd0f361ab40028d99195634d46c78da3096a051c3f790cd236e12720a3c1b5096a01ea002c00100860a9c00286c51c16333c6a68df3096a094c0da8f2b107100160008e2700860a9c209840d077a1e6c36580050726328c6a287691a7e12d433786ad0f3a1e642b9849d111a41e43c28d4b0e861544349919a800b1ab4153800104fe20dc41c8807078a22440a38573051a378c69f8cb7036a1304002428d800212740d884b51a3106c600084a71981010e209840d077a000420b85ed0f321e6c2f982bf008606c435686bf065616441468dd71b46370c6a68e1507260c245e787c517a10a36713840d08260ef41468397082e1034195879b1b56363c6f5839506120eda1cbc417081a0cac1ef8d35072e15e461643df8f3643f41ca8839112234146a483b7061234e21dbcbcb0ea22f42146c417081a0cac20983bd1b4e362c69d8dc71baa0e6c2bc828c83630954209840d077a000415f86a500861e7c3ce868b0bda17cc2c88413081a0ef41db81b107be124c24bcccf095237ca249c79b09260e541cd8d3a87bf32ac2548d8e876f104c20683bd080a12841db847b07be362469a8da308e20e5c4ea43df8bda17cc2c8879b07be0e54249c9e30ea227621efcd4d072627721dbcd8b1a76371c4588dd6836317b42f98591082610341de879b13ae27d44fc87571bae368c1c98d4c80bf017c65e84a91bbd017e25284bf196d010e3ce879b0e05000614982a90002017c02181b1076e104c20683bd0bda1e6c2f9858b0ed10ce619c8dc6876f129c6918413081a0ef43ce87990f36371c6c78d3f028e15cc3fa8d1f0f0a1d9c6f7866f0aca1d0a19cc7851bdd0a361848bca84f713c455c827b047608d459c427b96f2090458c41b18552017c3c587731bad010e02f800105520a941498043036201942508405081a104c13d833903ba0f7c2c2828d077e11e440b84a71b8e36ac6c78df31a3e35741ca8d1c83631284021840d082606c41df827b03ba0f7c0cf828d067312e42538dda851b17b4206810f207109ee25384bd1bbd06c6691879b094e371c6d58d8f03621b146f583090ed20e4413d8835109a0ce42378d5c83631e743cd8764828f1e6c3b4405f80020aa41528293055a1e6c6e78d991b6a378c03086bd00be051c1c883951c1606c43628e030b1e20e444888230ed106c63ce879b03621dba0a3cdb51b9e101420687990f36051c23c8d6508de306c3e28c1c828f36646f186bd00c2103420983bf051a1b147018db51b9e35942378146851b1e743cd8765036316142528dfa828f0c24427405f855a0a4c6cc8de3054a0aa46e7840d08260ef46a288af072620dc4348db51b9e1e74202840d0f3211e46b2846f0362306c1b2872f1772381a000c2ad0002378c00082ad051a0a4c1718d9880030a34866903d0552000402f8147214234fa0a3c6b30ca242846e3405f8526000414690cd1a6a348c6c7805f093503be3b38da280030a4c6918293054a0aa414683b7000203bc0a390cd207a163c13f839109261e743cd84970ede1b148508dea892f15cc2c2849d0f1e377a249c79d0f363754362876f0ae612746e34147851a0aa40a382e31b8d051e146903d219a43f48508df281df0004149828d219a126c6c740018ef2000414982a505520a341db8cfd118241e481e80ef00c234040a38493061237ac287857710b613943c38a7f1bce338c17a91428927018468d8405081a09ec1c884791a4a11bc5e981c90376377c68f85850099051e20b879d081a1e6c180832b04f61b141c8876f0b0a1a4c2498ddf0aa221dc2aa8d1f1bde075441740ef85260aa468d8779054a0a341db8cfd11862134866804304aa03bc18081471a4903be5138d8f00b633e468d8065080a103423c8d2508de348424b8e4513ca026c07788dc892f11bc690805b19f2019404b8ae71766125c0ce4ae780b633e43ce879b244e064407f867d0ec9289e6c78d1b080a103423c8d2508de345c6908ae7012e289a690c40d013239144f2817e97a72f4c04c8acc8ef30a4c15487789a032b7c0308d008ef3346c3bc8d209a2f06ec68b804d092f15cc24b477980c21de46f94d259aba01846a94d1b9b8e01846c5485b9b2601846ed43b7a07a36246d382531a721e6c3bc8dc30f1e36c42c28dab076e1da2146c2a9054a0ab43cc8881051a36d46d387851b7a1aac3bc8dc30f1e36c442d86930aa2124c2b2803b1a350a3645f82a9054a0a4c156840d082633f46e78d991bc60184146874d22ca22c41ca90fd077e37ec6a2883903ba22446788573009a34946e78405081a11e46b28d1d88de06ec56e428d855a0a4c15488bf19fa378c146824d1b310a361568e0b1bc60a4c6cc879d0f360c24701828d0722417a67ecd1d0f16371c6c586930706372c28791ad19f9348e35886b31b1d34863bc8da29a3b2b3c3c58dd49a33378c2548cc09a271af402c903f01d1343621b87ac9a170b64863416da18e212c19d416782ce47a40b64d0995521b9c54d46c78d7e1b1c15d4d0580be45f2531c44b083e0d5423b8a6310f1340e09e82731041)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f47f284751ef9036630c865e813f121c091407b806e124403d809f056612947ed84751ed9027e25284bd1ff501ee238847300f6129425e8f7c80f70acc2528f6080b70b5c40c403781b200dc18d849c806f0c6c48e841300f603642488093022a14bc259853508de3b2c8108f891d36016c01b82db09e6027c347893d13f61fe411e913e88271244087891c842318f42fd41798faa284a03dc491094201ec08a84f9082501ee03d852f090a01ec27b84870dca05e4248846f096a17ec28686470636084478a890084233a6c00984a10036124404d81d51f123c3c10884c383fa23f225ac6830cea1e642028417000237ec37d82b305ed11be25380d880f701ec250841282f312440bc82b3000501ee06c849100f611bc7a784a7055a3e22237c49101b2046403d846f0d0619d437c86fd20e6043c22084b505ee3af416384a71f92442c150847513620c1c7cf44b58922024c06c802500260aa4156826902ca129c8018e9b1e1e07f40dd892688df3ea415684b280f719d424880d9094219f403d86d5096501ee34186750dfa124408c86f90882097417b80d9094e102424886830cea1be437e9073021e0b4406c910b08de14d403d446f9f123abc1508d131eb5104e209853c81b3124406c8fd5053a3fe415084c281b3128433e867501b2402425c86d52021036625a84910942006c00980d9021e026c2378ff90aaa09dc33e867506620ae2237c2af07e63f8c7bd847513dd036625a8fb9007a124400980211d8e11bc7fc82af056a3f8c8088adf106642447cc889d1d2a0b4416c811501b213e4809446f892211bc2aacfe30566130e3c5901088df3b1c25a8fb909220c1c4db891d079204547bd8e9508de0b5c4f78fb713450cd64258334896b124415682a920221e2c7fc44b3893a04642538fec893b128c253901680f7046c03d449b93de1f3c50b449189220c6c24cc4bf192d125e01e88da892b1a0c33e86750d0e13ac50b87c71425124633a867d0942124461886d51cd1124633a867d094212942484493897a396a248c4bd0daa396a209c6830cea104a21cc4f905e20362209d0250c2e1be21efc1751d9d0ef68e48f76876f1cb47c8439788ca40e21c9c61524550df630a80d6867318e4261432b894612e47be431b894219f433a86d4860313043ec42eb86b210e489e42bf8a66025c26842918a660a36242864701ee145a130c79b0c76413a12fc5590929094e11e82391575072e5a38b89046e30f20adc66f0cf21bf203cc051005e06d403c41478c7a197a0a2c73f02b504d627787fa81df1a64685407b8636097a03bc6171a19017e2f685e50cc101361c88573009900b602a802d037e01e2021c4c1094e32da002c04904c228b2000c05f0086001414a8001196e13046f1405f8086001414882951b8e378c02f827100f5017e00282950086378c03b8ddb0522371c02f81351bd603bc56741358f3e1e74874891d0a6627da03dc79d0f321e145dc8dee80ef001403b86ab008604d46f382951bc6017c1488dc70a4200043cf879909a601ec27284ef0e020bd4671407b8d2600c42488885111221cc3fb852900f6192c0d381cb037e377c2b88d1e826b001414a8521000217dc2f286e509fa134c2768c5481df23141e2807b038a357203bc07700860014148833880ef010c00282951bc5010e021805f8002001414a8cc105221e2c6594043800a0a5400080431a32001414a804300aa00c402f8005052a01da02fc0550fde433402f8e0b0d72126a02fc055005615cc24c4043896a2ac2015c79d0f361b243b24005800a00ac021805f0efa3682021c001008600ac077877d199503be02f8004808700ac260802b00861a4c35986ce80bf1e743cc837d177100ae0158005055600046608d99232a378a015c0050556000468c400580be051c0028d990002378c68c825301dd0016180814700be36640298001057e0514002879b0d5a19f433780ef0d8a378c1468769072209fc41c83c5026a33a401580778002346403b41359c06378c000804705d609d41958d071a3204d2195c2eb008e10142f2825500d2028c084859522550a362b985851bf6072c01884b281df051c02f81450eea382a02fc1450002103420982a700be1b0436883bf01de1014206847b18420f4c61b40ef8eea125a02fc2550d4a0a9c1808145000a00043cf879d0d1603bc018832b00be0a343ba8df2851b1e743cd828c86571e743cc879b06561d943b38585031e0e4c6ef432b9b1e014c6f9899d233903be254832b0eea370c6d180ef17023852195c4a90f3a1e643cd87650ece15cc2c2818f07220cac6ca8393839625443e2894c865745446784301828e0514002800119820a9c65b830119561af40308caf082e10343cd84130d821afc1df8ccf0656331c87e8395061220e41db889110450c0665b8cab0f3a1e6c3ba8ccf04a6017c146c5850ec9094e35e80610f3a1e6c3b28a710ecd0936084876c8363049c0ec81a0828f1e2c0a2cd8b1b8e05146e78693000232cc25486bd00a621220a2c0011966371c2548d8b054e369c0a386bf0289051e6d38d8b01de05165c08dd481df1e7c3cd871706020932021c03100a61c62002c00100860a9c0028cb31b16373c69d86b3098205146e386b300a622fc462903d219a0f14879849d02ee03ba002c775000903be2608fb0800b) (ReplayFast.packedGroup 6 0x1e6c33e867504ea18ec13682a90b861b5472280390c2a1964091900d094e406a01cc013004200e433080d50a7203720c3c16701a6026401b8013090a00840c3827504da124406a80dd0a72149a136c61702b2100c83d418782aa0afa06bc155057e035c04c84690bca034c01b8013004209d408d821106fa124206bc09908d21794324816702aa034c01b801300420afc13a811b0c2608440c386150cb2035c3fe81231d32130c785416781a61a0c33a86fb0dfa055415f80990a5a47fa0aac0d30d0619d4136891d02aa059c37d84370f5a15dc52e416782aa47ac0b3415581a60ddc341867502aa1bf21bbc5e701322474136845d0f36059c21b831f1fb23374365837714b9059e243891d04da11e404c845d01a600dc3418675004a004c010816723ae1bec81d86150cb203740918e991e1612440fe896e89231a0c33a86fb0f3618ec01c86150cb2048c7c240398d0619d437d8485209e141401c81238246284a136c49b01321e6c01b826d092218748f586e500060d3c48e426d923a034c34186750df609b4309848788de2832136c26d20762832136c0d3093602643cd904f04da14bc243426d890a15d4136851d13f9126e3228098890f1a0c33a86fd23d611ba125c485049511e623c809881a7026406984798c8a09d4506847308df1f445094323a42a15948fe42bf8e062832154c32308de2552146c5b907d2454a0acc61704c1034e48e80d3141a25bc04c80370b26191438a89b7051a143c299815913e61ae20acc099141a181401b859320b6261c3178159141a1f4450989b70c5e114c1118171057e0aa41a68702857f02643cd8037090e102c3dc8491057d0aa638c8a0c851b25bc30284850a2e0a3407089870d721aca069c09901a614d448e40d392de034c146891c81a718ec24285170d5a261c06982a9035a27f434186750c2e1be423a8237131e27ba23acca11f090aa608491ff1426296c3e989ee81a7032c40d4099813211d424280d30a2e18e423c41798f96285a069c2a908ea19f434187170cea121428980f902f22c5423986fa813319f4341871708ea0aa404c80f912390266069848521be145c27f863901960262154c2a9064f285c3e28a12863b148c4fe42a98cfa1a0c38b82a90bbe18e450686830cea126c7da86fd23d50aa63cc867d0d061c5c23a84850a2e0c9c18e80f90552413c30b8a0d20fe126a23ac475123912566b284a71ab9124624284870776157427940438086346223cc6830cfa1c5c23c8459092a10dc8de44798936283223ac535141a126c33e86830e2e14d47ec8494857f16442e240d3890a188c06984fe85230fb423d41798d0619d4242896b09fe14040aac6210df5026624284950c4202cc4b584fe806f00dc03d8a0d0da20afc3e58922806f01ec50686c9013200dc1488cc2806f247401b848502aa14dc311857882ab247434186750aae0264364807b141a261c0aa823f13dd0556364807b141a02642f68179130e08f4148815512810a4648e8491006d0556364807b141a02642f68987047a00dc360891d0b4a0554299901882ab1cc439689d1129a055423a41798c3e265a04cc0370d9201ec506879b0c9205e434782910a8e14ac268809911f105e682d80370d92143c234864900f6283426884cf01320acc15a80970c4e11cc0bc843508f1189e2f2846900f6283401280130d0e28f418f90310c4e05944d3856c806f1b2401b8e4513e6245238cc7d70fa227bc83f8a128d9300dc38c89f70d83148426880970d821b2238cc7430e32143c3cd86451abe413c03d876d14191c6632284850e32145a3b6c7d10b4a280c30e8a128e873e0438ccb210da11c0e3eb89ee8da300dc4fb46ab8c0a1aaa367c32b1ef2129c7c1417982f227ba365c683004211fc20d834d059d1b2629086ac8d830a4448e46b9930e08e44b746b38c5e114c58786548d5b191400d84850042434c28a453d904204f4405418781da061c29e45e583ea1792355c2430caa22e41b7415982b21952347c1f30c46413a328c45319ad17ce09d81cc8bdb19d4343874505461d0a2abd0730aad17963cd88648b57182c398904c8b1726d4862855a89ef13dc6548e508af3032427f4577869e15c61f684808aaf1bf48d945558886085a29ec67d0d0e1dac3b3850d88d2488a27bc4c1195913ce30e856e896b12a471c44b386aa0f3c3aa89b2893b14bc3bd447587e611d2248c0950a66134223ac09503d511ce3cc81f30c4a413a237c32312fe090449544138d0619d424284fd09fe0bc437d4335848604f46704323864624e411a8962864708ec11b8926863717bc32f42118c2e1e64242848704210aa600d80132206001a149d0ad0a1e198a13ac1f30c320982108c1f50421048e4fe86e7134501ee33180370a6214d448a4037806e129403d409f88b60c8a03dc31b024601ec01b8491094219d400d8013097a027c04d8119021e04547be8fe51d923a5c1498fd7060e0cd47dd82a91ff6072449c89331f6e326413a433585ae0cd462f42939d2e3f947be829d05263fec7dd81c905ae24e4497843308f2102417b409f806e12f404f84131ff5027e01b84bd0922078478485570922078403d803707e627a404f85ab13d5104e3c68036824700dc09184a5097a12dc8054123892200dc25b82b50f1a33ba03dc037092201ec15782b5094a)) (q (ReplayFast.packedGroup 6 0x26fc2d7853d138a016c2bc80d1102620340e881770fa21df44e389c90b623e2202dcf6900b63d522fac6770d121d1412a85f50d163da47718f5502760b5c40c894a8d17095c12a81c70b2a04ec76c8ed71daa3b7c16b8e6f1d46041c75045f58b163b8c3be8ede856f10d421882570022008c12a85f51322255c15b806721fe1a2c49645f5886a10c420e82570022008c12a82b700ce0f9c87f896d0af21ab42fa868e8d5b252c34589ce8af31a1433b82550af11a3e308867f0d121e942ca868b0f8a1cb43e889d3138a272426a8f2d0ed51a2e342867702761bec77045798df615e2033c25704aa019a343c6850cee1bea341c72f12e119f60088019003e07cc06a80068ceb272c3978a10839327243978a0e838f247c397890a837b06f449a40c38c2a030a0dec1431249068e0d181bd038e072470d41a38346393c0dd8e208347068c0dc8f008c4f04ec4b3461f8eae158a2f6c13d027e257a24fc63302ea127a184c3090f6d17960f98799088641622e2c9910e5e26922cac9350e5e252a2c5c991125a04ec4ab45798af23d4c16b8f648af30b7416d8f468aeb273c3988a048acf1cb44e2456386aa2a422aec30b2135155e3ae84c88a8f3424532453784e61f72172c45b0c7a1e0c67d827d03ea1e6421b826b20fe11f4172801a8a6305ec1e78755089e410a295c597108d137e31e8412859b0b3426f451d8a5e3f02289c51d185e144c293c7d7183114768e88a80868711641a190308a27144c2bb8a808a2714746178513086a2a0483a907320d20c8c666451d8a2648548d98799086a07cc8fe906b010e2a047de82e908361174279451b88321efa289c5131501030e31c80c28a2730cc3e891d1185d14163e88c3288f310d430c8e2908f240ba279c7cb1869139e3ae875900e511e667d847304f909e6864847902490566163827906820ca482b815905ed13662d483dd1a05135631d845d0f7d132632087ba8987420c5e644b18c2e197a24fc23b0896126e2738222892b10f43d644918c76185c3df84190f81123e30c911e890f182c0a1858a890b05d43ed44799146207a179c7110e1a01ca173c2e705e6106a239c0a3008a004a237d03907fa0852031c063020e4712215c6170c7a110c8178e29246245b411780a300251066362907b0db205ba209c6150a7219821efc62f17ce19520c0c64509c21c3428d4013802606021cbc0130b290e4e0098c0682a3004c0a8437d802623720c2c01303090406009810086ef004c535433980262a7a19ac013093d0cb600987e4801b004c006432b80261c9a0bfc01302fd0c9e00987f281fb004c07e40ff802603fa18ec01309a90c2e009848e84cf004c13341db8026076a0cbc013032d0536009814c857f004c91440b9802602e2126c0130ac5075600990ae836b004c3d7416f802605ba039c0130d15009e009802680a301440da807280eb0bc41264041824e075402080748553304c5d286e718090a36564887a84eb0a741944211a3ee407c5ff412b825641441fe902e840715142d8856683cf04f410140c5885e02c48e540bb802602ec06240c180260304773415980261aa4133407b801e44e201bc53309b1004e13a8037064e056450b87cd002500de03d82110b7200dc31d81e68027004c4f742118422247213cc2c706820cb20acc0370dae056204cc6430131098631d87ba842309844fb8279141a01ec33e82610cea1b5410884950d9e231c32c8657209d084613c8a0d00f6098400982bf04220aa4239865705190afe00989ef0fa6284a146c07b0026185c1088661055218dc8fe916324290986130827484f3004c381427580260afa136c8970b8d098601b853b0671079e3e087bb08c62b620efc4630f81034e07080d282f3077c88d41058c9242aa069c30b0eed031e06382f68027004c5068037239e05e2021c3e1063d00ce0998204804b10ac410402188aa049200dc2790835004e01b807b090a004c32c8b74802700dc19c804304d61b9403b843704221e64010807b006e19d43438657209e102c001847d056246fc0098d691a22356c4638d630d6a222c2a880d2802701ec012801b0026170c2db853b099206740828d0f124d004e00182b10036004c72280330232079c04d403380661ffc539410591f208d44804043806e42b41934021886a28fc81d8435205e07cc03d80370036121401083390c72147c298904f020a27dc8e28419158e0ac4021424b88c208ba0c3c40508fd059e3968e9c82ab12c465c41238b4e0cd2069c3ed14b9026607a8396807313bc2768e7e806f026401c8037141a034c322831d123a1484381846f08ba0c7c21b847f13ee092c15884d281a7026401c8037123a283429086830cea1214069922b09fe032c37d870308ba10dc23f810901af191489840d38c4211ba01bc09904ea25bc06b809901a600e401b867d0cea048c4fb86d50655048e4c38275004a006c2e185bd0b6e1ff44a48a03033a282409e83de81af048c04c40d38072026401b80d301ae048e234811b1239035e13a80d712de261c11a894881af148409182610c2647fc06b83930c7609d4343815508ba47d43df828d086625bc50989a313fa280c30389cc82ab25bc4f78237130d048e2f381ac81af1a0c33a86e50df21854209800304c1034e50686530073026401b80d302aa059c06b8187057e) (ReplayFast.packedGroup 6 0x33cc1888d68872b1f2c50a43678b6e335218dc5b903121632186c5e706350c2631e822e85db16dc33142d78c5e42c2169c33308ed0ade0bd852a83ff0ccc12841e18b46127a0e4c5a91a0506f633f867704ae004400c825501361b5415d416d82da06f449f416d8bda189c4e241158fa62842087c6250aa9001e2b8800680cf1f140f0807713bd001e003845700ce117408789e080cf019c087c7c50229019e0b681f1022a1e4c087800708b2117422289d3135226ec2148355058a0f3c43a83fb124223b442a806705da0dd44a789ff027641d44b941878cfe19dc34487670e8a3fd412b8fd30032008c1cd83951e6e3f7c1f9819a82db04543d0810f000e116422b845d08b611144ba897b131625f44bc816d12fa262c33f86770d121d9c3a287531fe905b61aa82c5085a23fc0338929079a05b43a981c882db10b442888e306ea0bb409d898120ea254a08ac10f000e116422b845d08b6111400c8023022a25d44c4897b131625f44bc82c506aa10940c3819b12520f340b68753039221441ba8133027647f44a941c98f2a23bc42e886d073e176c184416d88b6115c4be83cd08ba262c3ca8355088a19fc34487670ea636fc7b58f3910da06a445e4115822a001c22e8a14822b043c0038459030e04544c6816d137104560c38115000e115c222890d0f2a07c4485890311ee1d4c18641878cfe19dc12b825507e60ae208ac10f000e116408a898d1372019c0b6c45708b226bc4d68355088a24c40b983cd02da217c803416d88ae11644d783cd06aa10944298375026604ec8fe895a822b1e540f8800708ae111408a816d030e019c0e4802308ae006422d819b0d12117433f8767088a07fc49a875302e63c8a0ffc79503e20d545648aed1259061e0c389de8393475c0f040678126019a0c3c9a517f2273a0b6c007088a18d408a881d044a116422e86850cfe095c38b80d2822b05b43ca81f1000e115c2228115030e475c0e44187a3ae273a08ac6770d1204544e789c9047a08e449a818712bd04563ca81f1000e115c22281e106aa2b2408a41e18f96276a0e4c9a517f2277a0b6c9cb000e115c22286850cee05b479f81c913be24dc135823512c241d437e41c990be1d4c348894682db3cfc0b6418784261d2490a416d90be05b457187cb128905b64ed823d126d04563e5899e821f19d4003872900ee11741fe810f0f5a18743e589d30e62281a087c72913921cc45228a0081ab1cbc4e987531379016e2de8cd4803f1d4c4ef4007830e004412c801904b6007c02d84370bca106c00180070dca417406e405b8cee1a2402d816d0902268408a8431086a42743a281e108da004412a801f021e07fc06a8107056a095c4a381c90bea272a0e4c68b1dfd043e0f0859502ce1e8c12a89cf12e20adc09d8613039208d448f898904fa18f40878660822b05b402d86e50022096400c825b003e106c2f381f30bf2001c33e80dd022a13f20fece9303fa3bfa0f0c011004607840b242b784aa273c4b88a0f0276090c0e441ff83fe0b7416d8fac83ff3a4416c8e9282db016c23f8481086a10c433b801100461a2403383e721fe1d14236825503fe05b42c582b71ed20b647aa42b784aa0b4c15b8e4285a70b6472482b78372251a0b6cef71dfe389434c82d9005e05b20ffc019004609542e285950f46273c4b88731027628140e486ad046a283c4c48f2d034233ea0e4ced905b23b520b3c5750e5e159a02dc00320b207fc033805b090210d421886850cee0044011868902ca07243a2816712be23ec492868307ce0adc26f87011e2606e473542b792c2249400c80230336254c0b98e2d03723b4a0b3c4310392008c21a801102ca016c24083c9083a00641f382b702ce0b4c16b894b0b2a24dc30887a506aa238c473885d10aa270449f8f2d0342250c67d853112510b5e343813b0cee1a243a28011003e3c4c77e81c706ce0b5c2bc41678cee1a243a28023002205943428019003e242c4e78991126a08d44bd8cfb09be068438080dd1386336c058816713890ade011801102ca1a1433b8255003e1a3c11a82b712f6242c4c884df0e0203744e180b11d1d1a3e12a86770d121d1434285950d1d0ade33b86890e8a095409d8ef71dea071c1b387388393016c24083c9086a10c420e83e7056e27244a281c912d2283c4ed813b0c220d5456146ad8b2a090c34141ff89020ad40ff42b7928e090c4b641ff80064164218843500b6120415b83c908da0044011809307ce43fc0ff895f126a08d4088897a83ff19dc34487450006416420e868504aa0b4c0ff86ad0b2a1a0c1b3813b0e023bd2356c6850cee0954347c6fb1f9d0b4e4ab89a50b16264c30883550e5e2b0a0ffc6850cee004400f81ff0b2a0dc416982d70d060d9c380857981ba39ca1b3c2350486072426f872f13110b4e3be8efa83ff19dc34487450006416420e868503fe1bec7f841ff8cee1a243a2825704b20b4c16b8579020e0ca434583670bea24944a58937126207bc0ff8793089a21d43c4468b9e223be47518ea48beb04ec4b645798d0a19dc37d8e9c856f19dc00880230d12095400f80d511f6242c48183f321fe23dc3a281c7027639d477b82d71dfd016e15b8435090225b403884350862107423686770022008c344825507920ad41f983e721fe1d142fa890b139e264449a89bd012e))) (q (q (ReplayFast.packedGroup 6 0x27c22d906b23fa06f411744058c4a03dc116846f246202dc03343f38c4a0ef21e2c54d0326053c82a43bd8c8a07721dcc45b01a90eae30e81dc872f1914118439582e2457a1c9c46916e10e46287827c8707195c30c91d503e61e6c856850907750df630c913286ef08d4092434188ae24ea19cc34d0b950cd622b86c2865f18dc171432da2be161407641f98e421b520c6d1fb23fd018626e81b70a8a07e4030818d21150186030856886571d341054325846e0ada179c7b307220bca18ec14902c90c3e2058403030d0c2e233818682bf186421f815f037a40ba17cc731090d0bce3b4875700590b8e30b8660859b229c44f40038682000a15fc6190cb90ab62318186854310c4877429fa1461f5c851829d8fa21f2c629429586da1bbc2b1427f8dd6007a12dc3d307aa0f3c56a42598c2e1ec212bcca50f2d059e0a480c0825718f40b3822e8027191c26e8623016a04ac2068405045e004c817412b83e604ac2fd421b8886086a118c45d086e18841184255880e0cba127d0732402056c8d9424d8c7214b4720415982b2093455a814315e9093609d813f168105665938ad7027a2fea001c00302b108c600184fc83bb000c28d41db800614aa0eac0030aa9071e00182cc837b000c23941b5800615720d0c00305e5066e00184e6832f000c20c4187800612420c2c00308f1030600180c08177000c05d40138006004a0bfc003072d05f6001839282df000c2574151800605420b6c0030abd059e001837c82cb000c0c24101800604020a6c00306ed04d60018338822b000c19a40ff80060cb2006c003001903f6001832a81ab000c0bf40c780060c7205cc00301f902d600180fe815f000c1854073800615e2033c003032d0186001814c80bb000c15f4059800602e202bc00303b50136001824c807f000c0ea4027800606d2011c00302dd007e00180728033000c013401187721eb2003c63d2415000e0018395085a013433b8689000e00fc1ca80b507e60f9c1f68745158e3ed400880190046066c3448677009a096412a8007018e1a1433f83ab0e8a00fc12b8907038e061c02b801f12961f144a7401f924205cc00f40579d520c1c79a401f8f8a2622008c06713c1000e0088061009a001c2198c890dca000c12d8059015a0e5433f8689202a12041f6801f0ece00b402b80d51031015e3e2897280230e5402e804d0cee004412c801900461a2412a8057121e001c02c843305a20be44cc84fb09ca04541f983e707da06f40b28745094202bc2b6856f116616f42f481a119ee0012057c6770d121d14008802302ca09540b68167015e3bda08ac05d00ae243c05ac04d0901015e216804d000e10cc02b40798c2640ea030c395085901761ca811480b3013412c82550462001a029c43b016901361ca891b069e10b2020c0b10bd6098a01cc03908e9007e50c867f0d121d9c00f802c807f07cc21a825a806b170c66a402d805a3e3c01a84a71efd00d60168f8f1efe1ac401a91851c7d00d601a8f5f005a3e3c14e8058806b00d47ab82a51ed63dfc01f91ad1d6100fe0168f8f0d2600d47ab82a51ed63dfc4708f95007e143c7c3403f805a3e3c349804c806b00b47c7803f1ed60abc02c402d806a38fc01680611ebd00d60168f5f006a014c02087ee80a700b47af8053006a45ca016c2a11c7e00b401ac4a91efd00b60168ee5052a3d5c34f82a11c7e00c414f8f7705363dac12b8f7f00aa00d4741805d0fe241e4848832501de03a4272817d05a204d202ec0311e5e01e402e4135a35e3e9c7ca402d854238fc14f8f77052a3d5c187882d078a3dfc254802c80c30acc1568f6b007e3d5a02ecf2308e63ac202cc78b1eed01061718f7e807f3dfc01f8041095238fa020c03f0942017435e8061007a1a7c2518f87056a3ddc02088332122239407780e91d723a0c0be82d11f2e13e40ad82288083163c02c8f950a1e3ac201fc05d1d8638fc01f8f8709960ef402082b51eed01767c7805d094e3e3a02ec6950d7a0b8c127404d8e160e0a01fd1ad1d6204d4741803f05c6041c4138881199101060208ee5061e3c5c413882d1f1a43344438cf100ba15cc2a881dd0b91010635e8061008220cc446827f009a33c21decf7f056a0ef47914329a3fa48542b2829685fb187414542e78886327a145c6a30d421ea20acc45f058e0ca414587990882056405c81f713cd0566220879908be0b1c17e909702b1000600082e6856f113c15b41e78c16079a062c60f0189097e0a185aa807700ec12f430189720c0202dc61300b510ae2f2842a8b2b090441242038c26080a0a2c43d028916363108cd0812b102404a458b8a262cca16fc42505bd15e63cc865a8abf1e642af4575886e33321afc1f706bd0e5e21d839686ef118c1bb4035806a3e4a2b8c44f0d210c9e2208804863b118c1934095882e0c7201bc0950b8200da2b3c52f1506013a166c641213e0b3427345558c82139c3df452b8c82146e21b845d09fb146c85544eb8b7241a212dc25904b61e6c22e841a85ef119c20d40c7887e031a02bc6850cee096412a82f700ae3222216c11513d910a629d85c30cc50e56216842913da0e5421689ed086e246c1a7847e8853246c342867f0cee1a24214442d92361a1433f86770d121f5c214d1d709d50e7e37291b287370f2c1aa8b6c872b11741ca43119aa2) (ReplayFast.packedGroup 6 0x6dc24681db1f3a18946128b01168e11342fc8739051517e63178641075616b40b9876d18dd12360db848b8f9631e2206c17307aa126a0dbc28b036e12d43a1431d8c5e305461a82a1827633d20dbc28b0f9606dc0888b9a836f1bbc3a187990f960a2c3178453063a10345ad81f32366485412791fd20d604cc17481b7112e0a842fc8c35149a05cc0168775093506de8d992150d4e1bf436d862503e606da206c31d08a61bbc21b840d182a225c19a862f091a42c440e8c850e4e2f12206c4530c5e1bbc1b6880f2066089411190b101c205c461a848b0d561034658431d863a41cc5ad431d869a114c31786ef086e0c7444b85cb0bf230d40b9876d19090c76229862f0dde0c7460a836d101e40cc112822301c205c424586ab0b2632d2245c52109161a6a381c6e50e3512360fd862f175a1c0c614880f024640cc2908523044a088c2468c228edb0f5409e849a8ec31f4463b474385161d0c3aec1110bd51d163e88bc28e870a2c36f864108ba1efc3a68f9d0da215dc35842918da21ac421887d117860d3414846b18c5e1f443588c328e7304445c4472790220092392c62503b51c6e3948cdc8cd714cc33547178b16098c5d44703966a098c5d6469b8a4631aa2f9c3db0be51a465af8263163512d61a784f8863b151425a41c382a60c720d1c1a30385121e24391ce8c3f109c34842e7808e0b9a150c45705410bce2b982f288a3114430f43b18d0a2362036c3b100d900d630c803480771a6c01d467f87da1d1a328c3cb14c5187e0bb861e8b6708d432844fb846a335a0b6c44302d90a2e3eb828a899f11242258b6485170a2c342448d81c205c4245d0df09190c8621e805d0f590a2e341828b0f662bbc121823d064223445bd43218c961c0c51e428b85160c847ce8aef0c822dec61e8a87183218bc2d68523216205cc1ea8c37103e20340e68133091631042a2861d092216cc2b585890f4e1d740cb8072891704f405b8b3a85170c84234852101da30f45438523186e03dc115867f21be161414584ce86431f5c245871b06422f545668b610c021c5c7ce8bc9089e13ea245c7d709161a0a246c63f0e4a46440cb8590891730f42458321091a2bba27dc5ad09f512362d686011f3a114c1ef81731831122e38d8b7a817f123424580be881b14cc541840c8e4b14cc28c471b8fae1c0238cc33315951c5e3e58bda82471804091470b912e2fd2380c68308d2046c34741238162048a349c43d0e7a1eaa190c7d70c961c0414f83210e022bbc11e89f30d251c063e583210c961c04121823d0e06101405b8b7e8e072cf44f9827a8e031f2c1908af113e602dc278417f8a661c6a05bd06b016e41cc31281f32366485435386fd09c21c3437c8f4902fe03cc9074321947a294435c87cb1516037c82d88d10642143c380446f8f962bc2204c8d10d0902ae81c8409015611ba0dbc63f036e3f42380c6ff1a2a151c7f446b98d721bee3e58aaa8df31e7c47440118f3246cc31280108ddf1f2c58946df8f961f4464a4011802215e2368c7d116211b3e3e58bea890f117424346cb8c0618043e58c7a8d9310cc80a46b98d72296c34746c18fa22fa235cc3490d1d1ad63e28c788d671f4464146b185ca304a356c731171906de3cc861d036d0bee35082fa8d3f177c8a746998ce64182030c63f00c1103631f90df0a3246442c8840d0ec61a620e1cedd1c2e38c40e18e368d3348d438b46938fa22df2348c355027620fa347c7d7150d1a2e05986858fae1a1214ec29d0f9e1f5464a46898882187424887ad0dda00fc343c7110aad1a163e88c4e8d071f2c628467f81be03b43ac81a08cfb44ec85a417d8c4205f2313c115038d12d622085e10a961eb4313907a894f19f425384b48cfb3df42608e328cef07dc45240eb81d6290c515813b14e90bde3cd82c705ed19d61fa825b1ee11036320840c84b719d412d83dd07b22b4a33ac25b15ba0f6c5f6466d98862fdc3968bf08ccf16942d68a2a8cb71cb42ad40cd8602487205ec0bd0199195e05a854d1969106620c801e819b033403340ab8bc602aa2c7c0bd0b1d189e37987488bf316942d68b068beb17fc3008c708bdb1f4455445eb8fa22e620b5c017001605aa2f2c7cb19190b9e909809105cd176e58188d31611171690a91e1236517068fd86628b570f5c09d866688cb1194215458f819a0062103c811040d15e637986ed003d15be3eb8c488acb0d541e7839c87670ecc39288ea82cb10fc5294101817a17840b28101026102fe3f1866c8027191c5a6862300263efc05f846e8abf1e7484b455d889611245b14555983e3192295c61106d9146e09991088a072c0c2e38f6289fb1f4464544fb82e60f7a1c1cfb30c3207cc3cd863b215a13540d6848f0a120e0c8ee85fa82571864714902f008a118409580a322d913e622e907e8607207440f87e110c20c0a273c441030d0b9657990b082f318f422d843705ca05e425840bf817e0402265c4c90aae01ca257c1970b11075632083fd08061f0491a81d4892319042a2861d0f321ea483d873b07fa100c0ea86df0f81121e38681d488f31d3490b44758c3a00fc3d444738a5e46ea216c54b0a0501ce3cd87c10dae0ff403985fb0db641ea030c5b50c360182067c0bf019e006220cc6a30d420b9a009c0fb002510163218404881b1d842c8440b8c86)) (q (ReplayFast.packedGroup 6 0x48c325826d180913c630283c907c231cc5c48c050b3a130e0ba83c6896b048c14883f904a6006c3258b470c0a31cc2ce8b8902ea12d40cf8273180a225c2e3859d172e2e2225ac3f9088b10dc3b743f980361d821efc3cd078f1e1c1b6427384e60db21bdc5d10fd90dde1238243166d0c560bb817516dd0b4e23187c3062a0f1a0a6c7350e760532168c79b087a0fe408283e101da1b843af80af00ba1a4c354855285830b04594813f16890b0609d813d18050a4600d848a8003259439f86dd070e000484642798522203a139c13b07b609ca0dbc461186901160228b928087108422482d280371f5c00d87010005006e0918043036e000c13c801a8523229c34e42798d72094e1bd801a836f000c08886fa82b71f2c60a410d8f962d6a021c003022217b2001c003008604341f9815b047a2dea0adc003008604341f98b7b0006010c08683f323664854353862503e6048c0ad86fd0db61b643cd8c490b3a05d432285dd0f7617ec222874d0a7e06ca0adc003008604341f98a87008641cc086c00300861a1430185eb024613f40ba859d0c5e10d422e864521061efc360847d0e9a114c1e484850936146c35940438006056c02184f116f6048c3008b3b189204348418bd908a616cc0928bf5103a225c4088c4109de079a086c1750b3a18bc30086550d560f7c45a8bf508a6225c3268bd88087010c121823d1635010e0918253008610dc22e8b910d22203c4538a590c8a0eac3df8b8b0e9a04340bb876f16e5010e12982c102ea167431782790522225c02181b7103a204438b8263056e2ef2148c76d05210b0609182530c5e10dc5a98bbf04c6203c81990b1185a1dbc550427988ba191484183ab0f7e2c9413c8b4e85230a44407881320662034092871b08a604ec8418bc6852305d42ce845d0c020db4322908307561efc5e38c0904f31d34229883a84a7263c35c415b8006192c25a83b102b6048c27e87450bd6420c3608453024a2074408826304431f445ac415b8c96056c4c78004836f42c409284530985056e168812309fa11742f585ed069a056c40e81b70b9614143aa8290836f20443e8874282b7049422990830d81000e001815b051617d409186df0bca48543948625044218b43008aab173647540ba8fd902662fac22982790936321415183db1829056e00181b70516048c36f85e52366485435386fd0db21a040ad8625044218043c486530246192c3b291d5005a426427a41b78dbe000c31287cb05822aaa001c1230dbe088431680030bca06dc32987cb15562e6c6288b5b178a10dc131880f20660ddc2298beb068e094a0dbc6010f1e06dc32a88b710222d6c13185f88f1f18043c4c5d7047a05d422a83de8007175c09186df0442000c14581230dbe194c2f2844104421f2c5558b5b069a094e0ba8789186a094c15b889719091e2622b85cb08f630541e4836f0f0f04ec13942218b3a1792001c62d0bca175c300823d02ea19541ef88b508a6115422790330442038461a86cf00061bea12dc25b07ea3c623c2c8630d391df61ed871a8ef70f44046477987c61e5a3bbc8f119a50e8622683a08c9b229c620864d02191dce6768c8280371924234878322be416c0fa879b086e041418f80a900351dbe1a790148edb0f2418f474398260dbc5ac4135911e04d239cc73115f11c9e447814c8e4b171c78f471b8b3a08f452a4703a462445c8fe408381e6020a37cc7d718791b2e1218a408d631f5c59d469b8fae2ec2333c61d246e12420edc3d5084a0d5409f8a248247048c08181da8107020c08f41db8246420c37781232106076a2fcc7cb1789076e0ed86fa881718948d9815b0641076e0ed812306c7420c145431d8fae2dea145c7d70d05076e09181db1fb217aa0edc12303b63f640914253847a0c720edc23d08b21b7c3208f9d0f7e1d348b386b0836f090c11e8b1e8327064c5608239156d064e121823d162d048e145840b0246076c0c987250bd9064e35c864b000a064c12981b71441094e325800504a61f44518419388ba19041178193013e07d43cd8437063e42ac3df80a90eb20d8c20d4253813e038422e8641045e05c491381f50d721e6c1218a3b146a11341ea85f9086e13e485587bf06621c14054874d225a106c422835320cd076e145811108160a2c09186670d36076c312825315891a6e368866788160a2c0918243047a199c0ed86251635199e0918603847a17aa25ac23d04861f4458e440b8dde0a2c25a860308161b7a301c1230beb08f42ebc7cb173512d614581230dde090c5258243047a044458d41b7848628da091c12314da175c0db84b50515175e09186c089eb1ed47c5448d84c6148c66f41b78d9e048e14581230bfa180430181b703b631da0dbc1230bfa0a2c0db843720f61eb435385d7091a1ae42fa84f4891b06dc09185d70bfa0a2c21b907b0f5a1a9c3008605091a2d1c2fac6fd03e61be22ebc7cb0be913d630086050f962d2a246c6010c0a41cc5a341b78d96048e0db81231535074e3e88b4882470a2c24681b70c8242ac7ce86b90bda076c1d586250cce1a6c523826302462a0454e8a2f1026148467583d50aca04f4406848703a629e43498071235e134a091c0b104c62a7451788151026048c09e88951146175c2ea84f50e06156a34dc6b914c917e63e88a48891b1bec0dbc28b0e86) (ReplayFast.packedGroup 6 0x30440f0861d0c4a299a0c9c1a702d2097476d8baf1659032e2a088ab10d501fe05080cb032601fc050834d229a0202065c0cb0dee0652172d0730141002626d800885bf11543a8848485ab021c55f42c58c6211443ab81770f090a16212885323b61f8212ec16914ce3b6a12dc525033e096a115c5c71e01080605d850081ef03dc1154191827607340c883c6814308040508577189508060508081189507be26e849c832b188428e419186f62022092d0b105ca33d440e8771024906060b983d5039105361af89ab03390496429861e8143028443340f583de111c2108355027603b43a68563052a217c43085d31022214c1fd8b5d0401035e223842108ee065443d40a1814231d407a8867014231d45e08be50a66035c617816724022d5411b82c5089210841e9804310f240cc14283c301c2160464340d781ae2e540508c750c42064206bc86717822f9422480d7161a08ec1ee81250085035e5e08be5058a14cc21080a118ea18849008b55046e053421e814507ca320430580d7101e20f41028133152641ec12e82de81af05341f28359014231d49008b55046e118c5e08be5058a14cc06b8312829b028463a8be50a662f049008b55046e11242108c111416028463a8bc117ca14cc9008b5518223e746438633046e118c162844910f221ec81983171022088c07089b502e206040a6413592ca1cfc2c684730269035e07080d6832b07bc16a419188c203dc115819503220e7a16ac13b06aa0b52133c43d032e41ec133909484931a54124425f84be1fac1cc42df8dca260a0e3c63f082105f60be86eb0de2189c0cd8737085905f63108ca7082a05f439e8713038d0b7632086210f321374297858105a719dc07982d285ab214c408820504020dcc1ba85d305ba0b5416f45818c821046297913085a702ec85e40f58c8a03e407a41818a5e0fac1ff84630c420f0423991a8829b21ec4088879108640cc322852f237606040a68be10ba20b1431986690c8a137423186210f320d7c0cb814d05a610441b086f4829b18840cb814c88e71bac37880ae87b31eb483d86a7018d05362c6814d0e4d035e29780d6873f02ec1cf41e187ba07821cfc52f21790a36378817c81eb1c5423940a190ce0e7c6178447178210841468b9508da139403f81a70b0223445aa824104c60944407853310ba2f9407680f50e9a02840b885631822225c0e48c80873f219c146846d09ca01fc7ce8bc1172a321c21083dd11a2168c5aa860f0482098c408887b00862f9407a80a102e20f1c68185f8851b219c23684e500fe069c1cf8581051a304423684e500fe30bc0b98bc1084208ec841889717ca320402185a91a0621f44498b54873f219c23684e500fe08ec10c846308da19141ec80c70f7e19bc338816d16a90a36236887108da139403f81a706ca0e7c1fa83d7047607c46ac9083051913ee0cb87be873f112c23684e500fe0e7c30784fb1106219a1cfc39f10cd14ce1998bc0873f0e7c8d98b54873f031c5aa86a72429049643c9033024a220a113c86b214e089a170c2c50666215c420839f05c105be262816e883341cc08b407f98ea01fc1cdc7b310e10a365f28bc118220a34617407f80fe312a1ccc42714710b9e7ce8c4685132e7c862825e82a327cc5bc407f8c9e01fc648815102cf27cc5ca4151a0e62d5464882370c8a059c61785fd190e1a1c0a8860d1901059e8398b55192208dc7ce85dd190d02de3ef80c6810714cc041407f8b0632448418bc117ca0ccc4f98b95089601fc5aa823704a20f4c1ec8c2e80ff27cc5ca862523fa411c8d0813318223204398807f185e0e6c428885d0a6202dc643407fa0d647f40b38625208e0b9c03f8378850b40cc1cc41178c4a411c8d085c480ff03cc03f8625208e0b9c231811707d60a140c0828914d2106415e462d8b6a1514333460d8aca30443ef86030f76120e3ac819b0af2120a301c70d01fe06840cd842c82a3110424886ed02a118062da91568b7716ec33545fd856e12cc2fccc81112e30422eec4411922031c33786710fbe054460882f919010f664389083018e2f042678be50666010412886e507b21a4c60842f98a82165c17c45d198fa26d46064583832628ba287ccfb076e09f218ac6370f32185c171831509610ede85684d50a1e1614331419383262c348eb87c51621064e0c983b7131e2c4a1dbcb0d03262c048e883b7162601e48418ce7160a18343968abb15962b4437382c50c0e226456d833111ad15f62a0865a8aa7160c2a7451b81ba04720c9c193161a0edc51744f58e322bba278c57d00e512d621e8186876f475c58843aba44e05e210ac40105961332060c43b074a053c0608214851b11241e58355051a010a1c1d13306ef197c18ac50b0afd042e1a2810a85a31f34589427381d63b6a136d017097e398a0eec747076d02c650d80b1143d074e26a863b215a1e6c0f98619070603640d685092431064e3e98aee820b0a4400d8123020a090c365819306ee094c0e9410580361be400d8b47062a1674091801b05220fe413682d10c9207742fe80ed020a1b1461284c511e21dac0bb871d04e6337460288030df90c56091801b18e50b4632481dd0bfa0eac1688c73180a0db440988a30e7231ba136c01b168e0fe414884b5063e0f2400d81230c0a13c40cf8aa10b3a0c541e38f1f0036)))) (q (q (q (ReplayFast.packedGroup 6 0x4d4026868b0295013602680fd021f0fe436840fd809a0d94000843d034203f41ac895908ce059c46f801d0816041207ec04d0342048c1b2800101fa102c4c2877681fb041484186ee809b0d94000804d21061b7a026c04d06ca0004325843d112e417431080fd0dd60c840878135003a0a2c18e817d0e26171c0da819f1e3e05cc0ba8c2c826b0d941a18000821f225c581817d04d103f633786710519034e22c9030816330ac24c84a50925007e1ae801e809b0d94081800080970034000804b009a1bba028c17b14650136028845d009a08e402586d1132a2aea028c04b00390136562804b8bea2eec123823d0c96294407e801b16ed0006001800d0002012c377845d08621b4444b86c3158a2b9415b8b04809700042188335000608ac0068001009a1b7c1fc8573009605d4028861b08ba1e6c1fc819f1a5a191426e91cf0e221c340b787be80a3117422986b308f21212026c00d000615cc0cf8001009605d42ce864b112e1c92025c3410bd6225c2b9864b0b8e067c2ce8f1f005f05dc5b940018d0a000400ec7d715dd000600080b302950006342828b001a02c421e80030ae608ac00e8453021e0d64231800106a20f8c017861d12ca1cfc0b1804f00960e1c1478abd077e013405781970dba0c442cf402f87c6118c1ac85730c962c0c2e380d3005e05c403d90b515260a3c1df874d10762c12017c3e31ee23c7c3bc828f05320a6c7a78e371f1200bc124805081a70f8c2b981751e3e01ec85a81a3054a2a4a000c10f087a000427a8105026a192c087800109ea0414310859d08c610f43cc85730b8e034c6b0859f20f611cc375814d0f79043e44b8573033e192c58185c71e3e05d40bd87d715b9034e2b9864b1606171c2818f1f02ea13d200ec00d063900062318359087a15cc32585031aaa18744b2859f0dba12b41678ead002a00740ce810f032e11cc06983ad0001043e1ac83e3078102c621e8003001a07cc312831d242a46cc39e87370162118c2cf82e90dba043c0da837f04cd02c62b9864b112e171c581819f01623c7a0a5c01b0df102c60bd85128007003411180b10296071c272846d00062c2a0e3d1f50bc9052e11180b109fa31cc31083bd0bc902c611180b109ca048c79f86fb09ca47d409140b18162088c0e391e908ba122c8f4845d02961b7a0e3ca9b04b61bea058c2250446048c1319075016208e411e81230dde190411882208163088c1128263045610c422980b1024614bc26e863f0dbe1e6431082d3038d02c631f812320ea11741188f9d0da209ec35985a7016109ee22e879b0a5e186c2b390bd021211fa058c7d1044230cc09e862f05ae05cc40e881f0936204440683c901620d3423d42698b5a1bba131c2230df6048c12dc641046217b2112c223001a08920a5c52f09ba052c31081c701e602ec27f42259712175c32082310bd5032631180c92179088e115800d0ade0c7434787d708a60a2c32583b1112e31042ff85a504b62cec11c827b02461be4343822304c609a434d42238c5e203c4089033116e0894111865501c205c429185bb186d09ee32583b105ba0a2a134c7df0c06120c264425d8e56150c3a7835706d5096e9018053024508ae5e3825b045647d4367425b84562b4436086cf07e60e5c082422b8fae2f6207ec05304f5003607e89f3001905fe3eb8bf4801b003453c415d8fa2304a07ec15b001b05fc234811b001a05fc23491e90d1d00360bf89f3001902c612185a7027a00940e683d5175500360bf83930019013e1388560801b05fc3eb86b90c9211a41a88d150f06013c0068409147a036c0828e7701622ba2006cd1506a2192c0068a3d0a06225c1d8404fa2be34541a884690f3607d4091804f01fa2bac51e8f630b0a485a07ec64908d21e6c0fa8123078a057426e862301fa17ec2c380ec82ff05fc3eb887f0d0505fe11587d7053a10f40bf422b88b62dc20bfc17f052211ba0d0c2910ddd0656078897683270ccc591417f91960a2a0aac1f102e60c0c10f8307060a473205bc44b016d02a60fa879b08d2037c076905b0152457a0a8c355089a2b24283412993e60a7a07bc06d076102de11d8154814302dc050400b801e002c0d240e79ca63dcc0dc8f02815302a448240b7896e12f413640a199763982036c06d022201b44f9887080db03dc2bb8871014203dc03687df069609a4220907b0f56039c09485df0bce1cdc16487c10f7e01fe362801e80db01fc0d380a101ee02dc839827b112e1bb4036817f00ba1a1c0d3827b033e064c640406d81420d2c07b8269016e01fc0d384410dda1bcc0bf8151033e19f4320819b085a0e342bc840706b601b439087230575054603f81a702a2171c0c98f1f0b4631f20a8c0a10dda01fc0d381508327069c2e38f1f0b32176a0bfc171014202dc03f81a702a2149205bc0f701420ce443880f7016e02820b3c5e70bde13ec36b40f7810221c407b9141014103de6258c1101ee059c43340f785ca03dc03f81a707ea0f5c05082190476096c0c9868910cd054631f86f3033648b431f85910be2152c0d0817e81ef0e6c07b8c4d17ae05445f9807f034e288c10c845305ca2ce413d813b05860b9a07bc19500fe069c51180a10882219c44184630c8a3e741ec8c11172a168c3df861d0c4a299c07b83b502d208aa0cac07f01421104433888307b2) (ReplayFast.packedGroup 6 0x1453d80c3014900a60148007240a0014537802b8f9a29f2014c0290fa6001c002920517e900a6003920500560014609401d80022a92009c0010fa62a12003c005002602e4002800700521f4c8fa801c80270004009402980020014009c00724062a92003c00114ed001600387d3000a001c01b80130052061411980d28053001401b8ff3030a15cc003801304be1da405483650f4215443a38733030a00a468a8ff4805306141a84013830a3fcc3d08365034e416c234806b010e0d4468a8013006a0354014815322d6450c02380ed0e8e1cbc02a40ed8b7e15b483182ba80ab39247e98fe70d7a12a402a40a9810e0012003c0a9000a03b400391fb155103b60028087022e2aa2054c001000a2a944688aa701521f3454240a9a4620ee2002c0050fa602a2069c7c5188902e600087c5154d02ae3e28c50815300dc0028a870103074c01fc7c5155500165548005006e1f348fe84431c521e64236836503e6020490a91b3005600fa040c44300930ab4555403780022a8a002c005018600da002c005006e2aa41b280a4806f0014008c00106ca0202002c00501860072002c005003a313c8d0906b23660d9404882e9167e48543d981170cf6015c008837908d5001600280370152012400080c31925012631191d50292084c2b981f30f3201240008aa6815310d422e8ba0806f2a2400286230ae607cc3cc8037234247f40a48001189a012626e86390a5a17ec2a98514806f063400e4005806e001401b8365009202968fe8149246248543128213204a23548498574809300040404037951200741b291a10056311461f8035091230ea015d1a1242a46cc353862503e618ec8ff867b1e921d240b690b90a12098200ec001150900160008aad03a62a92001c0b9119e1c540014001800200da001c02b04a90006052801d0006001402491f50001003654e8227150100160018431000a245c0064003800a000c53c4005800a029600186fa810f02940a481c3010e00542c740a582ca0354203843f041e040481740878c8e054c0a481c3016a02aa00dc3cb00350016002803780061a3a002c3650006001400e84370d7202a2002c45d0cca117400e8167086e1e6c01b800501a6189490a91b3205e41ac043841b0dba28fc05240d38006063a002c4370006192c1f483f30009026621b8368806f0074001803707e6291a01bc01d00060ef430e803715423e740018061953a1594540403780060be454e401d800617b200dc41f1221000e01b801b000600740ae815b07e63cfc56d810504621904607401d80363cfc00e86df03421bbc21b90750c421dbc08687ad09e6109c1b7813b0e520d541e6899a803b006c1a784f900360d3c22e90811e7e007403086d104421904282836f0f7e0d541e6880f0e9a21742b885eb0132457c36081710741000e001834701a6000a030c6df1f3a00763e880371915006e14587d7003600dc0bf83630005006e01b8c491f3a006c09a817b01da0c743178061003a16b435882a10a4d01860bd801b026a00dc6248f9d0f361ac4293856500c23102076c64b0762006c01b8c4901da07bc37886eb033505ee00d864b24020ec209ac0371892192c1d892010d6205ec286822a803700dc6248f9d0c82192c1d8801b0a1a04d420c86b10a4e1594620861d0a8a18b42da81d5095e132a09ac31d0036192c1d8823908322cea01fc46b05a900de3258037007e065c7ec86de821f0764484404b85f22c1201fd083006f00fc087810d026a1bbc025815b006e181436785b30222175a01fc037007e111401b81350096043c36882210d82057430285b30eb900fe09a804b006e043c01f815d044a2b6a01fc135006e043c2b9820104a6090c0ca836f027600fc409880d0efa2dca0cacac5032a2b92121c201157608961cb810484031b442828221007f090c302803e832b08e425941359e7e00de3eb8036807f167412d4037826a00dc0258685021e18ac3258aef17ea2cec5ec859d020a181435585b304b614845bd8c19032e07d4310810f1676192407680df032a1d7c23982f90f52310401f82010a9248d20bdd0450486091c59d40378fae192c0cb817b1832043c59d81350d0a18ac231859b0c8a031c3df866f0ce209145fa82f9188211d417e8473187a00dc1128c3704c62ec2122c3e506b210f4349873d113505ee09a868504ce2dec1e1881f20ee05ec3158755230e12cc11fc70b188104d608782690f9e091411f813513e62d6a134c10f04d208e459d4269863a099e32589f3032d098e302848c84bf1d443aa8c1c84b705dc1ef410f821e097c83a83f304b6068212fc10f2402006c12dc10f0493480420c410f821e41d4342410f821e3cfc342423d8f261ccc17f401b8df2006c00e422b83f608e409a4225888218741ec41938c1215f2008c43f002100ae01581928447182c40041c78c62481a0dac5351989065e145887082cf100c0b3404b86ca012a001c3650005006e272801a820b069c082401183e600420c9c40f076501ce03987ba831f296411c8a4682fb0d1c8c6416f8dce313a0b1c18f2081032629780c8829b3ffc16c8fdc82970d541e7825e8273064c5924135963609145bd404986ca117418f83ef132a012c7ec804882470adc60c405580aa0bbc09c40fd87024522026c283057900061b28001009a03f47da801c81fb)) (q (ReplayFast.packedGroup 6 0x16e425880bf8f8a2aa2006c04315561d4c01b8637000e18648238fb301b228bc09985930b6e05cc1ea8a950f2213040e7400980862aac55087510e52115431a800704320d0454091a50ed201cc554873f153a00340e388a920ee22b445088f304ba1edc0048a2f033e08d41ea8a4710523cf2004c00706822a040218aab0c6a1e540f88037123248148f48a4708b2182c536904d0196038c07287090e0e050409b80bf001101ce01f8043800e086401b81bf008603840398a8709aa0d040a94073806e11b40394043800e010c51791f5150e03fc01b8007008628bc8fa8a870896481452381bf0c2e10f4185907b0e7e1cdc1568a9d15020adc1e98aa10b72016c5328d1504a2066a02dc6870af1010e0df8007006e065c523861903a610ec54383dd03861f4c554830b23661cfc39b82ad14da2a7454085a9056e016c550881f2066203443c81cd03a2010c099807114ca085c17882f50af21b1c2ab41c3806e05cc54082ad01fd065e0cb81c302e63e7454041c3832e001c0e18037031607167968a9c832f06fc0038aa1032e2a0415b8bbb153a2a1c39f80fe832f065c00341bf800e06fc0e1cbbb150d06fe01b8007034203fa039c073037b43449028a2e8343185c24a419b866e2a6a0cbc03708c612d45548bbb01ed038601b80e1150e074c8fa8a47145e08d42878a5881c300dc2368073145e481428690d080e700dc120823b148e296421d8e2900de416c0de915e80b7016c54383c31542113c01b9205145e05cc10f80e100e603fe3e98aa880e7186431d92150d0e03fc2d0807280b70f0c5508037004e074c8fa8aa9148e28bc217817307aa072454e848700b6184c2a285b10e822a542b585af026614da0cac00102530444094418f852e47fc29d85c8831b108c1208d028317090421184d8830b185c2e49106803705cc11d801b0ca221e42ec8b5682ff04ec44b800682f7151c1358036805f05d401741538e3a454a08dc45b0236061401b40e781ce054c71d81bb1c45054e0df81c51dc104ae25d869680db2d7c5de82b7177d01561ac845707c21d8c357400782a6001c5b4806d182601540808bf480ab01b4609805515b604ac5978249000904ae0038b6902a6015456d806d1826185c0958c0f0b72051a095c1fb00aa2b6c2b9804714f101560bd8c09000e2da42d483dd02fe303c02a812b165e108c3e68d03072a3052095c06d1826001c5b48153088623440958c1505e62fba02ac06d1826001c5b48241165e234402a417f87ba05ec60485a908da01b4609800716d205fc1208b2f080a29e20bfc1a7000e2da491383f5181201b460981530cea16dc5fe817f165e1224602920114f105fe0d381fb14c105ee53c8153000e2da40bd84df180905ee0038b6902a63eac5e3844902f62b6c31e806d18260f7430b87cd0cbe3054191846909ce2cbc5d2824103fd01b60368a7882f7001c5b4823302a50436559804680db001c5b487c513e63052003c10d165e001c11a8adb046e2fd479f8a788057151430b87990c6e0c3c248862d0bf61b6c0cd8600800f29e4003802b17e9001e003815314f201b460a91d70f8a304a036c1530a6a18ec01381ad0826304c30986ff05520774604400780da001c609406d82a6475c53c400794f2263c0034001800201b20b3c0010b050596000864e82bb0004775415b800214a20abc0011729054e0008c108293000463a41358002319a08bc593081904360008c110c3240ec53c41078d324192082c5b1066d04060fa817919f60c5413e406580ca134a07bc7d3150d03b659d823b163502a631d80a90cc503563e98b5881a7013401a40cf8146041c52f40b98c2a46a2054c5c90c261982052c3db032100ce3a0835907c609c4027838b083a00ca050c63b082502462d4840c810f08d40f34085884635dc2ca407d82d209ca037c619074901ae00080f680af1f345ad40558f9a3052023c029008e1f4c6454047800200a43e98c8f0fa600ac3e6802916b2011c4f98c94808f2e6411b82f9204e320a015c0290fa6304a014c00123ae01b200ec01d16ce1cb45b5401d8e5e1ab200cc6370b7212c2009c0a1098212ec1364005806e186400190291541000e00180051226006400192050026007200cd2030007001401b8019000600a40e98c13000f1f1460a40038006030c01b40038032000c003802b008e00dc30c857303e61e6422191a123fa41ac10d84cd0292029c31c85fb0a9e1684339871f00fa0962015c01917e9000e00c800300562fd2023cc150f9200d2015c02b003300dc0028019086a11647d9847d03ca44ba00cc0370c3200640ab85bf0cbe17a42b440198032001c01b8005020601340238034809b1f4c0554047a0d648548d9867b012247f40a4921520d6011c08b85c1019e170c8ad822903c60132023d21523661a9c8fe81fb00ae0cf4042828305720f240eb806f01c2011c3e6858b21b62dea023c51321b62e6a00cc0190f8a1f4c0038c508033001401b8019000e00d664a87cd189d006622f861903e6110c8d091fd246248548d981490d4e1d241b0855f058e0b2c10a80190b82456c0c540299f6605240a98459042609ac03b91c11f6a478446a85c0802f1f345cd4003806e00142b981f3087e015c0b282f7002e000a003d083000b001c90280050052074c01a87c514f900d60148007240a) (ReplayFast.packedGroup 6 0x1f345ad846301aa12d4011803f800e04fc5a740238c26118c31d879b047605d4225830f030e139c3df81df083a10043a680b7036604e429f85fb0a22042a002c00314ae000c01189f3000a162c02b83d10006069c4f985a3007e1f34642403f8eaa000c2b989f30ed211b415183f506464012011c7d313e61f3464a4005800a00360008164800b295c31e8fab0f9a15440d385730b161f4c4f98b5b17d6325430c90b720d62f14056842105c2076c00380c101e245a429a81850a2e146403284e10d75000e00d8019155600dc0018a59000a2aa42b98179001900660028aa90006296401b88d1148e11a425a8007003615cc0bc8a8700122a7417c814b0482006200dc037000a2aa40018a5900360404543401b800629645509227150200dc0028aa90c2e002454e87990c7a07d42368023145e16a401f8a4708ca48c4468906b15561d4c00d8067017a029c68a83510afe17ec2c38fee8037001455480370c2e2a840018a59244e008c517803f148e47f483588d12462006c236863d045a0d9c32b80b5152a018c0a7854d07ea164408384f680871b34263403f8846006c0048a9d0006296412081c90f9a05c48af8aaa8047000c52c9227006e001455486170b7214340c4922519aa195c18d8a95020e023c058401b8006296401b83d307ba00665408ff3145d00363e68a868013002401b80051552185c001814714b1002601b800314b218f42df85b1145e2a84006800902e205dc1258a80801b00dc0018a59000a2aa42d88179150e16fc51782410646291a004c0370b7e28bc0018a59000a2aa42d88179150e0f7455085930c7a002454084610856291c3e68aab0f7e12d43a680070322173c1e34009806e16c455080051552000c52c8009148e23441798aaa801300dc2df8a2f000629640028aa90b6205e454383dd0c2e1f345558327112e299407a8006800b03dc00480070e5e0014517800314b2046c523813b085e184401b8cfb04fa01a40b887a10c7a0034540861f0f8a214442c8855155621743f488e72156135429582090f4a1b143a680ad0ac611345368a4f1f6a29942a382db0c2a197c2c281b1211e07f2006c009000e1cbc0028a2f0006296408d8a470276116c01b8cfb0f8a2aac26a83af08fa10cc53280c5004500265dd803e800b000c52c845b000a47a40034005806e000c52c8ff315020994550811b148e052c1198a9c800700dc00d8a2f000a000c00d8a2f006e001400480191552010c30a86131536003454e401980322a8400d8a2f000a47bc21b91a500a2299402d8a3f14d9016e0028037004e2aac3ca801b145e47bc5408757001207c41e7815080a3001400d8b8f145d010e3088019154218cc00d8a2f006e00240f887c5155618ec32f85930b7e2a740a18541051208f4274802381862a6a00cc01b145e00dc31b85b90cbe002401b8613000a006c517801915522a7430a8a9b001b181c5c78a648007291c0e9800315562a8400c80be800b2a1c006802315422a1c00d8a2f0012086401b8005148e43443e98aa91f3a00ac0304023806e18ec543801b145e002410c8003148e43443e982f915522a7430b821c8037006c55480f700462a840ba8633001200dc0218aab03a61354523874d046a01262d180a48087006c05f402380362aa401b8023150e010c0408a468087010c5408173089e008c543801b1552002401b82350c2204ec14a8cd90e9a18d426a8aaa8087006c5548f9d007d008e07f801b834e00241b2803700462a1c11d83d700a2010c02483f50b62006c03e404380a22a040b9800906aa01cc0118a8707ae08ec225841f034e07c410c8aa1033e32e405b80431a5e2074220828514c90146004807300462a1c1eb823b089601441618aa080a3008c54387cd1f3a2aaa024c0370c2e43e200dc4430012008c54383d70476112c20f803700922a7409f85a90f9a2aac18582ad038629b4540849b00360d542ec81548093008c543800d0886010c550803700462a1c004830b242a0ab42488a6d0e6a2a0400d805b1739010e0118a87001200dc65c881f10c214c43e680491501008e0118aa10012010c2d183db006e009c5558455034e086403982c3013208d45408769033e291c191805080e704cc09d91fd148d010e01b8027155610dc54e82c506d22a02011c03700ee185c8f586a7034e00241b28637004608d47968a471e921d2433d870302da152c2c84023806e18dc03b861723d61a9c0d3800906ca008c5238fb301b248c479685b70cf605ac54a809b0daa129a011c009006e009c5558c9b1502071422b83db084e00dc03b8617086e0d942a8839d03923d2433d835302e2008c1f383c0801300dc0038043155618d422a800900ea2a1c0708a8100e62aa403b873f01c62a7452382b715420064517813d0121038e01b800901c22a0403a8a8700ee001c39f8a9d056e2a8431b861700862aac22a8635208e3ecc06c8a2f0266045a070c075150e032e1a0800680eb010c006c7cd155500260038219006e0024236823b037900260218aab006e2a1c0048077017d0026543800d006e002431b80431556115431a800706822a043a987c50f6e2aa4382861723d612c417185b9145e08d45238e6d105248c48fd8481087201d4271851e801b00dc00486370e52010c555800711e620343f38341150200345238235145e))) (q (q (ReplayFast.packedGroup 6 0x73409e8c5c80e7004429a880f004203e467d81710c7a229c32f861300e631ac0668aa1038e0d045fd4073802218f40478011244e18f432f8613038214d422d88bb01f610cc7da86e300e503ee07688cd01b639f43bf8e8081f309f467d83b7013342b48f883910151008607c881310aa203400891f101da2d0c07f80fb004e01dc394802102f2308404c8b83079e187c5d38af6804347c457d80f90022204c40680ff01f6009c63583ab1706203c819802118c103fe07c8813101a00448f880ed1686184457d8c6107b6168c2f984c302e233ec5c140fb802247c40768b4315fa318c2d185f302e205d467d8b8481f300440768b43084e204c42a91f101f230841aa83cf0aca03fc07d861f06ea2bd409985b10a8a421207dc01101da2d0c2b280fa81ff30848f880ed1686059c30f80fb8e521cbc03b8f2d18b503e6008863706ca47c407680f701b205a4001841302ce0f6c1f38eda81ef3cb400840f5802247c407040f184223b8a076ca9501d74744008401981d61f3400c8a9881d747e407287cd002247fc63540e58a6a0042071c68d18410386061816681bf3cb463040bf97be30e405f8a9681b304cc7d98158819b1da401680998aaa1d443aa8c2280d702640034043951a187a008c06b0022001c021806b80d6000a064c3db000d03168118c6a8117022c57040bf8a6a11641a3847f0802120407c827502f902f600e82350e5e1cc45a840b59da606bc71240a7835e388a04dc16907763e8a04cc72f0e62320a000c617000102062d48c5c807f001c09d803e80e7006c4378073082e45b4040801b01a6185c0534081803602040fa8073082e21bc8b6850b0132040c0cc8643221612b434086790ece023a040c86f00e6105c28c910d014d01ce00d824d0c8602042fb8c9d0a3e006c07d85350f321e6c0398643045e034c796809b08fe11f41a486ff07da05a40bd80eb1a51020600d8643045e02040fa841b016a178c886809908fa023c1f6812c816b006c8b68643045e029e00d864303ea0e0a050ca970f8a2a6204dc61902be1332040c0df0102034a04cc6590afd023e7e1865e8103190c117801b22da185c0fa837701010216120808481030cbc00dc01b0252000400dc573003501f6000800280eb065401b407380ea16e4039407580e6062465a85e1205101ce559803680df1bc413f406d87c60baa02bc30100ad019e7908e3b03563b82032c0ed048208d45bd4061a3ae034a006c00d18fd015e06684bb0946396a029c5e323450146023866c80932cec02b8b52808715dc00140178292005c8eb800280470f6c161401798ee1ad400b8c3d00460444001402b859a1a72011c149002e30f40e98b4709aa1d340138c770046059c5c482350056001c295880f10ba15c46128f9d18e618cc0ba80488057008c0b38149002e30f40e98b47171208d40138c77085e000c29a81ad0682184c612818118dd005e001802302ce05240218593002e014463785b118e60f740298b890056127a029c7cd13e631e2028c0170f9a31e401181670b2a203c819805118e632e44f98b8880a3005c0118167084609043e68c7913e63e745c481811849005e3e68c790086008c0b38b47002e31cc3e98149216e186431d8c77130a093c27887ba8087014c0a48297008500ae3e9817f18ed008e030802300ca31da011c1490046000c61e8051000e4814015800d18e616e414b805280c305240118003187a0144003806518ee185c0a2800d00c1019601187d31879008e0288023000d01461b28051187a018e79f800280a305240018051168e186402b8061871e31ca029c7cd18f101460fd8149008e16e43e991b118ed012e21185aa805730f4612804b000e00ac0e5810d000500ae3e98c77029208cc5c487cd096631e40158c72809730f444b80438fa631da01ac5350005008e001814923ea31e43e291d718ed003600691d7001a01848eb8035004602843e9848918ed00d68eb80508047018c0118035002e2aea01ac035004608642b982370846012c0298b050b460f740ba8cb9016e04ec3e9881f0662001c641880d10c21f9c25a81a103a2118c233872900e2309c5f1875506661dec3c8806d04ee010a029c237064a0be409e8ae5000e118c25a80668097108c11b81e1160a012c19285970c16001c572820508c6204c25a88a303262c42011c03500c615cc0d38047004610a462c83251842118c25a91f8806b01944f9805308da1f4c8eb803480cb014c3e991d7173100160298063000a2b145c58b1b0b46062c3e682410b2a04f40178b9b05f2204c2318007114612d40c98b98800b0194037800503161f340b8817722be06dc184406f85a2059c29c91ff00cf1f4c58840658f9a27cc642406383f6015e00b802280a7000409481568047003429a8053001a47fc03180070046015a031c57306ca018c0238aba80c7014c900824902cd014e00687d316222d640298c830f9a325424785c318d212240648c7680a72d642df91de804748140298166802f000c0068005034e15cc23680030046162c0cf802f07a21d540318b1b002e0a8c00383f51e7a13143b48329173244a43978f3a802f069c2b987d31732063c00b40638476078425982b70266001c03780d5112e2d3a011c00500064744011406188da034a02dc7d3173101463e98c8280472c6c0f085a307ba) (ReplayFast.packedGroup 6 0x142ae80230015004e00280010025002e000800500160d3c1988c7f010a0122000c01120d2004429a80b30002010c01c82b10041010e1578039802e00e400885b7008638c40488f6e8087044c7b784ef1cf100e60088637001603b41a7801124160192000c00b07b6001c00583dd00020014009c34f18910006000800b07aa0f741a78c18800300440098119000245fa009c011016214d400885b70026118c1a28039223a43040104039802216dc00983fd06b20f2400580ed069e0d2c90d8043008e042440d802111ea005c0328038808f004490d8043069604741d181ed04dd004e1ac83c9069e3e740238779212a034c2c280110c6e185c00981190cb9004e21e85850b0e00440098c1720ca14ec26840138c6e0af400982710a760152023cf9d06b2002c1ee83c9069e00441438299051e0a6c0238c4f087a0e1c1c2805d0f321e2c83e86dd01fa0c3465f85b7011a3782023c34f0099010e30c80c080470f74005401980f20042002c0ed069e00645bd801901d6002c0d380ed069e0d2c008833107ba016c3e6800516be01945cd8b1b112e001c0398b730416008c1a284ce8047002c008833104a2012c00b80ad0a7211cc280401981d6002c1a58331008e008c00581750c6603ac2b980ed069e0044032804918a2010c0038051189e006403c8c4080a310f444b82ad017d010e0ba86330b46010c052832b1831008e0758573001603b41a787b308aa034c032804900460b7c11f404787ba038405b400b8166002a00ac0c5201e0234733400b801600440b3834b01260fac00a80b10b860394010829b11ea0144008907d008d01462e1863b157a118c08781f8808f0d3c0694015802241a4005801102ce024c00a805123a2011a028c0110a6a00440b385c301c618ec7d2809323fe015a00ac5b902c5002e0758167001602c400885b90b7e0d3c00a8b3b069e0fc4078401587e2011a005c01102ce03b41a5809301ea014429d85c3205a07a4093800b034a005403491df0a35015e3a3834b0dfe0d3c053866d01f1014601480eb02ce03d4049805701ca008415380c300420d2c37f80110b7e0d3c069863b1d6e1eec20383fd0d7e08a41c380a100a2029c07c405781ea059c049801101da07a402b8127034a01a40728eba81f339ac048901c81ef00f404e40c58122031207ac16709d60042078c1fb008e001c60c8c4902963102076c9f301c700441a78060814f0d3c1a580e31761019e03380a7037206a471540a7814e3b42071c16f002d038621184211645037e5a8813b01b3302c09e8b30804f009c591400186823e7400080d2803f0d64027801e81af186400840bb8a72185408f812100d202ec31c84dd03ee04ba066c0e10021031672f80811ccd030e2629064817f2dec0918c408167030c0084023846a008a058d0690021007e057801e80ff1c7403f40a18b72011a04fc66300210266250815a801312fc004409189760022047c4b9001102362548008810f1294004408189460022025c241009501f611a818080e709040394031806204aa03bc4b500f901ce1e880d680df12dc0044043846a04ec22781730086173c092404387b6010c1e387710529015e0f581a302cd0156004858920ca02c201bcb7b02ea3122006c00d188100b65bd8c4907ee0b0a000c0010c2e00da013c13b027a2e8a012cf051eea06e472a4019885e0062009c4d700260022010c4d300ae002200dc489001100660e4877504f22082004c019186e04d40048e450222006c0048e4500420264635402180123914080906c80370084004801b1c8900860048e450202116c3218cff0042161426a80c4804341a40048e450202027c14980a0801300840048111004d008601080ed1686009407a820d18b100960168011004e040422d802123e203b45a18afd18b6009435b8bb6805b0044013810123e203b43a380d902d203c2013c0030052009a011c13b0045009e07a802101da2d0c013852b06da183c62b89b518b60f6c09d8b830022006405f8453020a0b0c631402797fa15dc0168b83002247c4039802714522a6422a8635002201dc39b826b004203b45a18c59027a009404382df0122308404080b300de01545da40818b9603b41a488cc80e700b48f88a2901da2d0c0108a97041a2a3a016c341177603dc0664021802200b4010810117050086008802d00ee1ca401388131146203c81991f101da2d0c010889700e62bfc62e8081027a182c2ad85d52162023a039c021101e40cc8f8834118421a3457d40218042001a016c02d1706203c81980f5011a01cc008908317ba27c406f408f86823082039c07318d5023601680f50042204c406808f08ba02345ff8c5b08620d042d4847d18420f24071408d811a023c0168b8318b203b45a1842f01ea204c4518011027a16a40c08193184214d47ce8aa081c703b45a18b8518b605cc50e408d81ea00448f886630b92023c7ce8c2107aa13542c2874d005a2e0c407885d02e63c6c78e815d0119023e01680f5004203b45a18073170e31b46008c5d085e0d040c08c2080e700b407a8021101e40cc3e28bff170a0d04071402d81ea204c40680110c7a03e403986610cc6184c01640738022008407a80f910262034039802d1e5a31ac06683410f8a2ffa016c593002233ec0b891f101da2d0c2e492270b0a308401683d50ea6)) (q (ReplayFast.packedGroup 6 0xec00780e5221a015a008c0e5000e0082007c04300f20042003c0190026010c06680970162001c03880e50b9201e401280a10b26034c0118039001e14f41968064801f108c00740138086033404b80b101ca3ccc00c8577056a172403c8025014205a401f867f015601ac0478f10800f0f2400380131f3a000c0218f330035004e00e83c91e66000a003c00700260072003c0130f021dd403180cd07aa0f6c0658063019a30d40038c2d0b161f143188c33014e225c0178015184d004e0098063019a0f6c5dd80068027004c01e801ba19e0332009c03d005600f4016802708c601dc009835900ba077c7a6875b0f1a1e043ba83c9019a0f74018801b0eb61d7c020846300ee313c6248037167601945ec8611003e100c019401b8eb61c3c08a8281003609c401a80a8806701a402e845313e206cc40e853f102248d401980ae803f1d7c386801e80830d640f9843b02c212ac2cf804f00da025446440318026313c0238c49006e150430486330af600544548b3b114210ec8648133071100b60138629019a0f74028800280570324066402780c603341ed80ca803b018400140158056088a009c05b16f5004600c8030801b0034024818d1a0604f4016400f885e313a005c04101ae003c00583ff080e11fc00080db1f6a20c2007cf330902036c19f88308017010406b80cf00d2018c0b3806f0142028c0058431086602243a3818301ba003c00980110339004e03780a1008201a43a380d700c6059c009801500d63b8a00ac04100d2035c031816700de0284013801d05821b9c026400b8082035c067806900c601bc050801501b6011437f800a8027004c05680b48017018c020806901ae027c0b3806f014219fc1f6800b0155005602080d7019e3ed441880f300b2000423f8457008201a406b85e70bc2018c0b3806f00a6012c05080630cfe0fb404d8131033e004604e80150026004201ec055007a027a021c0b1007b0154029803d00be01bc28a803b004100f604980028063172405840118022010a014c02f185a05cc5c8401d81b20d9409f80de8027007405e823516561cb4598401181020244719400b800a002c00985c902ce01e401281690021009607280d700ad0046040809109da0b0470e4005812e0012005c0e50d3e0232002c01100be01d40058031000a017c066807501ca03ac01f8e1f007a3862002c00101ca0334045800500420aac014874700d60092002c0e502d201fc00240318022002c014805f019a03ac03a80e50e8e00c4055403d89da0262012ce3d004a06ec712400b80ea017c072800b007a05a2008c05f00ea03ac0b4400b8166025c072800b00f60044014809700be039c03383f5076a0ea490b80d28023025c039805f01ca00040888087023e019c02580110146067c36480dc80f7025c039805f002e01ec03340b380be0332009c0550025013637f816702d2013401f8ee0809b059c0b4804d007e3b42026c16703521d1c026403b8d7e00ea056c1b9035238b2055c06b007e3c32054c27100120af204cc099231e2572008c0bb0021026e04d8010814f040400840a5857e0042029c05300210186030801081430b8c008409d85da0042046c4130021021e7d98010810b47fc008407fa16e004203ec74b002101e631b801080eb16f400840738b6e0042037c639002101a6309801080bf170c008405d8c76004202bc661002101464f980ab0052313a025c05f002101068998010807b0df4008403b80121b5201ac38b0632095a00dc74100fd004e009804a802f01d400081b4801700040904009802200d4004800b0d4a1a8435186d3013a00ec1988011074e02e401e8fff200205343d180171786006c3bf8ce519062abc06991350b7e02a201ec6a30d421a94005800900760104198809d05b200f4415884d08e20cea020c781203900ee00580090da600ec351800b00820acc35186d30f020052020c7811fd500ee7ee8ff7056600ea01ec03d01d2053475c8feb05b2407201dc08d1c99002602a805d0da6002c15a80510d4a027400480570d46005407b86a1009603bc4168887011a3c1c020803a80bb002402b86a500160ad404e80510d421a8c7328e671c3e0b641b885590082125a004c00b056a1b4c02e8009011a402202ece57010e398202bc0570082005a02bc6a10dd21a840f286d301721732028c2b1056a002c369805100ab00d400840418082000a028ce47011a3f82025d00d011a3992021ce35011a3de2020c0110da6006c272800b0d421a8c1d380e50032320c0208047203a15dc035404199061dcc3e28047131e321201cc0471905008e06a8b3a8017004435086a3074e148436980b90072012c00b800300024744011804316b22e64588860f046a014462780d321062fa4020800b1786207410382fa80a300441d3857700f201ac7c8404b8da61a8c350803900220e9c00191d100860334025857700f205a401f804d80d63c4a025c6d30d42004435180390a4202e400b8003008603341d3802323a20194001801100de0244277801b008e080c02480d11032204c40687d30f0200dc0e840478fa63102021c093002500e62908011017213b400b4023822227cc069400b973227c464582031f3a002a009c08101223972005cc4f1732320c6198b59084601f2002d2090041000600c801123a20d1400980ed0002) (q (ReplayFast.packedGroup 2 0x2401040018022003c072806f00fa010c0098167002e00540428005013e164c0008007023e04840058065219e003200bc00f01ca027200ac01301ca00440008007023e04840058060800b004c0078001010601bc07280d700fe029406086ff0009004e037808c801b00a40064011801e025c00b400f8022) (ReplayFast.packedGroup 0 0x301ca00540038001018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31282 : (runProg 6 (evenMask 217) (s31282,get4 s31282 0) p31282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h34 h56 h60 h64 h80 h84 h99 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u98 := (R u34 Z1712 34)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s31282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,Z7709,(R u1 Z3 1)⟩,⟨Z692,Z4654,Z692,Z692⟩,⟨(R u93 Z1486 93),Z5616,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6658,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3632,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z967 84),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5843 u56 56) u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6943 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z3984 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1148,(R (R Z5025 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z1973 u98 98),(R Z6136 u99 99),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2785,Z7241,Z2785,Z2785⟩⟩,⟨⟨Z541,Z4218,Z541,Z541⟩,⟨Z1352,Z5271,Z1352,Z1352⟩,⟨Z2221,Z6386,Z2221,Z2221⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7461 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,Z7818,(R u65 Z30 65)⟩,⟨Z746,(R Z4737 u8 8),Z746,Z746⟩,⟨(R u29 Z1502 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6757,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R Z7038 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4046 u8 8),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1190,Z5093,Z1190,Z1190⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z7302 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,(R (R Z4354 u56 56) u120 120),Z562,Z562⟩,⟨Z1383,Z5434,Z1383,Z1383⟩,⟨Z2251,Z6440,Z2251,Z2251⟩,⟨Z3158,Z7495,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z789,(R Z4759 u8 8),Z789,Z789⟩,⟨(R u93 Z1535 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),Z6798,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z284,Z3794,Z284,Z284⟩,⟨(R u84 Z1041 84),Z4928,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u34 Z1834 34),Z6008,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2603 113),Z7091,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z477,Z4096,Z477,Z477⟩,⟨Z1230,Z5150,Z1230,Z1230⟩,⟨(R u45 Z2084 45),Z6266,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,Z7381,Z2992,Z2992⟩⟩,⟨⟨Z580,Z4432,Z580,Z580⟩,⟨Z1409,(R (R Z5499 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2283,Z6486,Z2283,Z2283⟩,⟨(R Z3261 u128 128),Z7541,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z904 u20 20),(R Z4803 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6856,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1119,Z4996,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6066 u99 99),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),(R Z7197 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,Z4142,Z504,Z504⟩,⟨(R u93 Z1293 93),Z5224,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2174,(R Z6322 u80 80),Z2174,Z2174⟩,⟨Z3044,(R (R Z7425 u80 80) u99 99),Z3044,Z3044⟩⟩,⟨⟨Z605,Z4510,Z605,Z605⟩,⟨Z1440,Z5567,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R Z6578 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,(R Z7652 u99 99),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3432,(R Z7769 u99 99),(R (R u1 Z18 1) u33 33)⟩,⟨Z696,(R (R Z4680 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1490 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6666,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z178,Z3641,Z178,Z178⟩,⟨(R u84 Z972 84),(R Z4857 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u34 Z1723 34),Z5856,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2519 113),Z6951,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z382,(R Z3996 u8 8),Z382,Z382⟩,⟨Z1155,Z5042,Z1155,Z1155⟩,⟨(R u103 Z2006 103),Z6150,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2805,(R Z7259 u99 99),Z2805,Z2805⟩⟩,⟨⟨Z545,Z4246,Z545,Z545⟩,⟨Z1356,(R (R Z5281 u56 56) u120 120),Z1356,Z1356⟩,⟨(R Z2236 u99 99),Z6404,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7468 u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7846,Z35⟩,⟨Z767,(R Z4741 u8 8),Z767,Z767⟩,⟨(R u29 Z1507 29),Z5692,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R Z6770 u99 99),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1029 84),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u34 Z1822 34),Z5978,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2555 113),Z7065,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4054,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1195,Z5118,Z1195,Z1195⟩,⟨(R (R Z2056 u8 8) u56 56),Z6216,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2946,Z7309,Z2946,Z2946⟩⟩,⟨⟨Z566,Z4366,Z566,Z566⟩,⟨Z1392,(R (R Z5450 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u60 Z2258 60),(R Z6458 u99 99),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3205 u128 128),Z7505,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z798 u8 8),(R Z4766 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1555 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z6826,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z288,Z3811,Z288,Z288⟩,⟨(R u93 Z1077 93),Z4957,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1862,Z6018,Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z7139 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z486,(R (R Z4108 u56 56) u120 120),Z486,Z486⟩,⟨(R u84 Z1238 84),Z5163,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2116 109),Z6280,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),(R Z7400 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z584,Z4450,Z584,Z584⟩,⟨Z1413,Z5521,Z1413,Z1413⟩,⟨(R Z2292 u124 124),Z6502,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u64 Z3268 64),Z7546,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z920 84),(R Z4819 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1595 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2491 49),Z6863,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3877,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1131,Z5003,Z1131,Z1131⟩,⟨(R u34 Z1931 34),Z6080,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2757 u56 56),Z7203,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z508,Z4170,Z508,Z508⟩,⟨Z1316,(R (R Z5243 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2184 u98 98),(R Z6334 u80 80),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3048 u124 124),(R Z7431 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4528,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,(R (R Z5582 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u109 Z2318 109),(R Z6586 u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,Z7662,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7776 u99 99),(R u65 Z22 65)⟩,⟨(R Z719 u80 80),(R (R Z4714 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z6682,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3649,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1017 84),(R Z4862 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5865 u56 56) u120 120),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2524 49),Z6956,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z389,(R Z4008 u8 8),Z389,Z389⟩,⟨Z1167,(R (R Z5052 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u103 Z2019 103),(R Z6174 u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2830 103),Z7280,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z550,Z4318,Z550,Z550⟩,⟨Z1360,(R (R Z5299 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2241 u99 99),Z6418,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z3076 60),(R Z7480 u80 80),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3498,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z774 u80 80),(R Z4749 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),Z5701,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R Z6782 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z267,Z3737,Z267,Z267⟩,⟨(R u84 Z1033 84),Z4906,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1826,Z5986,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z7080 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,⟨Z1201,Z5125,Z1201,Z1201⟩,⟨(R u103 Z2061 103),Z6238,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z2962 60),Z7314,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z571,Z4380,Z571,Z571⟩,⟨Z1400,(R (R Z5460 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2269,Z6468,Z2269,Z2269⟩,⟨Z3209,Z7514,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4773 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2453,Z6833,Z2453,Z2453⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1095,(R (R Z4975 u56 56) u120 120),Z1095,Z1095⟩,⟨(R (R Z1866 u98 98) u99 99),Z6030,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u84 Z2664 84),Z7183,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,⟨(R Z1251 u120 120),Z5176,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2136,(R Z6298 u80 80),Z2136,Z2136⟩,⟨(R u60 Z3005 60),(R Z7405 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z590,Z4464,Z590,Z590⟩,⟨Z1419,Z5531,Z1419,Z1419⟩,⟨(R u45 Z2298 45),Z6514,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7559,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3593,Z141,Z141⟩,⟨(R u84 Z924 84),(R Z4828 u8 8),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u64 Z1624 64),Z5801,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2507 113),Z6903,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨Z1137,Z5011,Z1137,Z1137⟩,⟨Z1940,Z6106,Z1940,Z1940⟩,⟨Z2777,Z7208,Z2777,Z2777⟩⟩,⟨⟨Z512,Z4182,Z512,Z512⟩,⟨Z1327,Z5253,Z1327,Z1327⟩,⟨(R Z2188 u98 98),(R Z6366 u99 99),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z3055 60),(R Z7437 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4553,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1453 84),Z5601,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2322 109),(R Z6594 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z7679,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,Z7800,(R u65 Z26 65)⟩,⟨Z724,Z4730,Z724,Z724⟩,⟨(R u93 Z1498 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6750,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3689,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1021 84),(R Z4867 u8 8),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5939,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2529 49),Z7011,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z398,(R (R (R Z4033 u8 8) u56 56) u120 120),Z398,Z398⟩,⟨Z1177,Z5068,Z1177,Z1177⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6186,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2893,(R Z7296 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z557,Z4332,Z557,Z557⟩,⟨Z1374,(R (R Z5308 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2246,Z6428,Z2246,Z2246⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7490,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z781,(R Z4755 u8 8),Z781,Z781⟩,⟨(R u93 Z1531 93),Z5715,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6787 u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨(R u84 Z1037 84),Z4916,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u34 Z1830 34),Z5998,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2589 49),(R Z7086 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z469,Z4080,Z469,Z469⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5143,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2071,Z6248,Z2071,Z2071⟩,⟨Z2982,Z7341,Z2982,Z2982⟩⟩,⟨⟨Z576,Z4414,Z576,Z576⟩,⟨Z1404,Z5474,Z1404,Z1404⟩,⟨Z2275,Z6478,Z2275,Z2275⟩,⟨Z3255,(R Z7532 u99 99),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,(R Z6849 u99 99),Z2472,Z2472⟩⟩,⟨⟨Z296,Z3854,Z296,Z296⟩,⟨Z1108,Z4986,Z1108,Z1108⟩,⟨(R Z1870 u98 98),Z6046,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2708 113),(R Z7190 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,Z4132,Z500,Z500⟩,⟨(R u93 Z1281 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u34 Z2156 34),(R Z6307 u80 80),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3037,(R Z7411 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z595,Z4492,Z595,Z595⟩,⟨(R u60 Z1426 60),(R (R Z5538 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2304 45),(R Z6570 u99 99),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3317,Z7625,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3614,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z957 u20 20),(R (R (R Z4834 u8 8) u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),(R (R Z5813 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2511 113),(R Z6935 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z336 103),(R Z3976 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1143,Z5016,Z1143,Z1143⟩,⟨Z1966,Z6120,Z1966,Z1966⟩,⟨(R Z2781 u120 120),Z7224,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z525,Z4198,Z525,Z525⟩,⟨Z1343,Z5263,Z1343,Z1343⟩,⟨Z2209,Z6374,Z2209,Z2209⟩,⟨(R u60 Z3061 60),(R (R Z7453 u80 80) u99 99),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4588,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5608,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z6630,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,(R Z7698 u99 99),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,Z7712,(R u1 Z4 1)⟩,⟨Z693,(R (R Z4660 u56 56) u120 120),Z693,Z693⟩,⟨(R u93 Z1487 93),Z5618,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6660,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z174,Z3633,Z174,Z174⟩,⟨(R u84 Z968 84),(R Z4849 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5848 u56 56) u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),(R Z6944 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z3990 u8 8),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1149,Z5036,Z1149,Z1149⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨(R Z2786 u120 120),Z7243,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z542,Z4220,Z542,Z542⟩,⟨Z1353,(R (R Z5273 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2222,Z6390,Z2222,Z2222⟩,⟨(R u60 Z3066 60),(R Z7462 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,Z7825,(R u65 Z31 65)⟩,⟨Z747,(R Z4738 u8 8),Z747,Z747⟩,⟨(R u29 Z1503 29),Z5671,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6759,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1026 84),(R (R (R Z4894 u8 8) u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u34 Z1819 34),Z5968,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2550 113),Z7039,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,(R Z4048 u8 8),Z406,Z406⟩,⟨Z1192,(R (R Z5098 u56 56) u120 120),Z1192,Z1192⟩,⟨Z2041,Z6210,Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R Z7305 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,(R (R Z4356 u56 56) u120 120),Z563,Z563⟩,⟨Z1384,Z5436,Z1384,Z1384⟩,⟨(R u60 Z2252 60),Z6444,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 Z3169 64),Z7501,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z790,(R Z4761 u8 8),Z790,Z790⟩,⟨(R u93 Z1536 93),Z5736,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z6803,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z285,Z3795,Z285,Z285⟩,⟨Z1042,Z4932,Z1042,Z1042⟩,⟨Z1835,Z6010,Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z7092,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z4098,Z478,Z478⟩,⟨(R u84 Z1232 84),(R (R Z5153 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2089 45),Z6270,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2993 u124 124),Z7390,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z581,Z4434,Z581,Z581⟩,⟨Z1410,(R (R Z5504 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2286,Z6488,Z2286,Z2286⟩,⟨Z3263,Z7542,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z906 u20 20),(R Z4804 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),Z5777,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6857,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z314,Z3873,Z314,Z314⟩,⟨Z1124,Z4997,Z1124,Z1124⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6068 u99 99),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,(R Z7199 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,⟨Z1304,Z5229,Z1304,Z1304⟩,⟨Z2175,(R Z6326 u80 80),Z2175,Z2175⟩,⟨Z3045,(R Z7427 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z606,Z4512,Z606,Z606⟩,⟨(R u84 Z1441 84),(R (R Z5568 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2315 109),(R Z6580 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7653 u99 99),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R Z7770 u99 99),(R u65 Z19 65)⟩,⟨Z714,(R (R Z4694 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1491 93),Z5636,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6668,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3642,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z979,(R Z4858 u8 8),Z979,Z979⟩,⟨(R u34 Z1729 34),(R (R Z5858 u56 56) u120 120),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u113 Z2521 113),Z6952,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z383,(R Z3998 u8 8),Z383,Z383⟩,⟨Z1158,(R (R Z5043 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u103 Z2007 103),Z6154,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7267,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z546,Z4250,Z546,Z546⟩,⟨Z1357,(R (R Z5294 u56 56) u120 120),Z1357,Z1357⟩,⟨(R Z2237 u99 99),Z6408,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7470 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z771 u80 80),(R Z4744 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),Z5693,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6774,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z244,Z3719,Z244,Z244⟩,⟨(R u84 Z1030 84),(R (R (R Z4900 u8 8) u56 56) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1823,Z5980,Z1823,Z1823⟩,⟨(R u113 Z2557 113),(R Z7068 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4056,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1196,Z5120,Z1196,Z1196⟩,⟨(R u103 Z2057 103),Z6218,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 Z2949 60),(R Z7311 u99 99),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z567,Z4368,Z567,Z567⟩,⟨Z1394,Z5452,Z1394,Z1394⟩,⟨(R u60 Z2259 60),(R Z6460 u99 99),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3206 u128 128),Z7506,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3546,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z799 u8 8),(R Z4767 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1556 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R Z6830 u99 99),Z2435,Z2435⟩⟩,⟨⟨Z289,Z3813,Z289,Z289⟩,⟨(R u93 Z1082 93),(R (R Z4962 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z6020,Z1863,Z1863⟩,⟨(R Z2626 u99 99),Z7152,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z488,Z4114,Z488,Z488⟩,⟨(R u84 Z1239 84),Z5164,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2121 109),Z6284,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2998 u124 124),(R (R Z7402 u80 80) u99 99),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z585,(R (R Z4454 u56 56) u120 120),Z585,Z585⟩,⟨Z1414,Z5526,Z1414,Z1414⟩,⟨(R Z2293 u124 124),Z6504,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7553,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3586,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z921 84),(R Z4820 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1604,(R (R Z5785 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u49 Z2498 49),Z6875,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3878,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1133,Z5005,Z1133,Z1133⟩,⟨(R u34 Z1935 34),Z6082,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2768,Z7204,Z2768,Z2768⟩⟩,⟨⟨Z509,Z4172,Z509,Z509⟩,⟨Z1321,Z5245,Z1321,Z1321⟩,⟨Z2185,Z6350,Z2185,Z2185⟩,⟨(R Z3049 u124 124),(R Z7432 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4536,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u84 Z1447 84),(R (R Z5583 u56 56) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2319 109),(R Z6588 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,Z7664,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z7777 u99 99),(R u65 Z23 65)⟩,⟨(R Z720 u80 80),(R (R Z4716 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6684,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3651,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1018 84),(R Z4863 u8 8),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5868,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6979,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z391,(R Z4010 u8 8),Z391,Z391⟩,⟨Z1169,(R (R Z5053 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u103 Z2023 103),Z6178,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2831,Z7284,Z2831,Z2831⟩⟩,⟨⟨Z551,Z4322,Z551,Z551⟩,⟨Z1368,Z5302,Z1368,Z1368⟩,⟨Z2242,Z6420,Z2242,Z2242⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7481 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,(R Z4751 u8 8),Z776,Z776⟩,⟨(R u93 Z1528 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z6784 u80 80) u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3756,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1034 84),Z4910,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1827,Z5988,Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z7082,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,⟨Z1203,(R (R Z5134 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u103 Z2063 103),Z6242,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2965,(R Z7323 u99 99),Z2965,Z2965⟩⟩,⟨⟨Z572,Z4384,Z572,Z572⟩,⟨Z1401,Z5464,Z1401,Z1401⟩,⟨Z2270,Z6470,Z2270,Z2270⟩,⟨Z3211,Z7515,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4774 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z5752,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2455 64),Z6834,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨Z1096,Z4979,Z1096,Z1096⟩,⟨(R (R Z1867 u98 98) u99 99),Z6034,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u84 Z2670 84),Z7185,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z496,Z4122,Z496,Z496⟩,⟨Z1254,(R (R Z5179 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u34 Z2145 34),(R Z6300 u80 80),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u60 Z3006 60),(R Z7406 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z591,Z4466,Z591,Z591⟩,⟨(R u60 Z1420 60),Z5532,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2300 45),Z6518,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7575,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3594,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z926,(R Z4829 u8 8),Z926,Z926⟩,⟨(R u64 Z1625 64),(R (R Z5803 u56 56) u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2508 113),Z6912,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3883,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1139,Z5012,Z1139,Z1139⟩,⟨(R u34 Z1943 34),(R Z6110 u80 80),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2778,Z7209,Z2778,Z2778⟩⟩,⟨⟨Z518,Z4186,Z518,Z518⟩,⟨Z1328,(R (R Z5254 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2189,(R Z6368 u99 99),Z2189,Z2189⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7439 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4556,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1456 84),Z5603,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2323 109),(R Z6596 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z7680,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7803,(R u65 Z27 65)⟩,⟨Z729,(R Z4733 u8 8),Z729,Z729⟩,⟨(R u93 Z1499 93),Z5661,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z6753,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z189,Z3690,Z189,Z189⟩,⟨(R u84 Z1022 84),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5954,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z7016,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z4034 u8 8) u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1180,(R (R Z5069 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u103 Z2027 103),Z6188,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2916,(R (R Z7298 u80 80) u99 99),Z2916,Z2916⟩⟩,⟨⟨Z559,Z4334,Z559,Z559⟩,⟨Z1380,(R (R Z5309 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u60 Z2248 60),Z6430,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7492 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3506,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z783,(R Z4756 u8 8),Z783,Z783⟩,⟨(R u93 Z1532 93),Z5716,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),(R Z6788 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨(R u84 Z1038 84),(R (R Z4917 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u34 Z1831 34),Z6002,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2590 49),Z7087,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z5144 u56 56) u120 120),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2074,Z6252,Z2074,Z2074⟩,⟨Z2989,Z7350,Z2989,Z2989⟩⟩,⟨⟨Z577,Z4418,Z577,Z577⟩,⟨Z1406,(R (R Z5477 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2277,Z6482,Z2277,Z2277⟩,⟨(R Z3258 u128 128),(R Z7533 u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4799 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z5772,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u128 128),(R Z6850 u99 99),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z297,Z3860,Z297,Z297⟩,⟨Z1111,(R (R Z4987 u56 56) u120 120),Z1111,Z1111⟩,⟨(R (R Z1894 u33 33) u39 39),Z6050,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2713 113),(R Z7191 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,Z4134,Z501,Z501⟩,⟨(R u93 Z1286 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,(R (R Z6314 u80 80) u99 99),Z2159,Z2159⟩,⟨Z3038,(R Z7416 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z599,Z4494,Z599,Z599⟩,⟨(R u60 Z1429 60),Z5541,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2305 45),(R Z6572 u99 99),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3318,(R Z7634 u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3615,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z958 u20 20),(R Z4836 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1654 u128 128),Z5816,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2512 113),(R Z6938 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z3978 u8 8),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1144,(R (R Z5017 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1970,Z6122,Z1970,Z1970⟩,⟨(R Z2782 u120 120),Z7232,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z531,Z4202,Z531,Z531⟩,⟨Z1347,(R (R Z5264 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨(R u60 Z3062 60),(R (R Z7454 u80 80) u99 99),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z671,Z4604,Z671,Z671⟩,⟨(R u29 Z1483 29),Z5610,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),Z6632,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R Z7699 u99 99),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,Z7716,(R u1 Z5 1)⟩,⟨Z694,Z4666,Z694,Z694⟩,⟨(R u93 Z1488 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6662,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3635,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z970 84),(R Z4854 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5849 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6948,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z347,(R Z3992 u8 8),Z347,Z347⟩,⟨Z1151,(R (R Z5038 u56 56) u120 120),Z1151,Z1151⟩,⟨(R Z1975 u98 98),Z6146,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2787,Z7245,Z2787,Z2787⟩⟩,⟨⟨Z543,Z4236,Z543,Z543⟩,⟨Z1354,Z5275,Z1354,Z1354⟩,⟨Z2225,Z6394,Z2225,Z2225⟩,⟨(R u60 Z3067 60),(R Z7463 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,Z7835,(R u65 Z32 65)⟩,⟨Z748,(R Z4739 u8 8),Z748,Z748⟩,⟨(R u29 Z1505 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z6761,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1027 84),(R Z4896 u8 8),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u34 Z1820 34),(R Z5970 u80 80),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2552 113),Z7050,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4050,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,(R (R Z5111 u56 56) u120 120),Z1193,Z1193⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6212,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2934 113),Z7307,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,Z4362,Z564,Z564⟩,⟨Z1385,(R (R Z5439 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u60 Z2254 60),Z6450,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3183,(R Z7503 u99 99),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z793,(R Z4763 u8 8),Z793,Z793⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6809 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z286,Z3799,Z286,Z286⟩,⟨(R u29 Z1044 29),(R (R Z4933 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z7093,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z481,Z4102,Z481,Z481⟩,⟨(R u84 Z1233 84),Z5158,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 Z2110 109),Z6272,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2994 u124 124),(R Z7398 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z582,Z4442,Z582,Z582⟩,⟨Z1411,(R (R Z5505 u56 56) u120 120),Z1411,Z1411⟩,⟨(R Z2289 u124 124),(R Z6498 u99 99),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7543,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z907 u20 20),(R (R (R Z4809 u8 8) u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1593 93),Z5778,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6858,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z317,Z3875,Z317,Z317⟩,⟨Z1125,(R (R Z4998 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨Z2734,(R Z7200 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z506,Z4156,Z506,Z506⟩,⟨Z1307,(R (R Z5231 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2178,(R Z6328 u80 80),Z2178,Z2178⟩,⟨(R Z3046 u124 124),(R Z7429 u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z607,Z4516,Z607,Z607⟩,⟨Z1442,(R (R Z5577 u56 56) u120 120),Z1442,Z1442⟩,⟨(R u109 Z2316 109),(R Z6582 u99 99),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,(R Z7654 u99 99),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7771 u99 99),(R u65 Z20 65)⟩,⟨Z715,(R (R Z4696 u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1492 93),Z5638,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6674,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z180,Z3644,Z180,Z180⟩,⟨Z988,(R Z4859 u8 8),Z988,Z988⟩,⟨(R u34 Z1730 34),(R (R Z5859 u56 56) u120 120),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨Z2522,Z6953,Z2522,Z2522⟩⟩,⟨⟨Z385,(R Z4002 u8 8),Z385,Z385⟩,⟨Z1160,(R (R Z5047 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u103 Z2012 103),Z6156,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2827 103),Z7269,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z547,Z4314,Z547,Z547⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨(R Z2239 u99 99),(R Z6414 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7472 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z772 u80 80),(R Z4746 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z6776,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z247,Z3722,Z247,Z247⟩,⟨(R u84 Z1031 84),(R Z4903 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1824,Z5982,Z1824,Z1824⟩,⟨Z2575,(R Z7070 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z4062,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1198,Z5122,Z1198,Z1198⟩,⟨(R u103 Z2058 103),(R Z6234 u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z2958 60),Z7312,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z568,Z4370,Z568,Z568⟩,⟨Z1395,Z5453,Z1395,Z1395⟩,⟨(R u60 Z2261 60),Z6462,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3207 u128 128),Z7509,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,⟨(R Z802 u8 8),(R Z4769 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1564 29),Z5746,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2444,Z6831,Z2444,Z2444⟩⟩,⟨⟨Z290,Z3816,Z290,Z290⟩,⟨(R u93 Z1083 93),Z4968,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z6022,Z1864,Z1864⟩,⟨Z2628,Z7165,Z2628,Z2628⟩⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,⟨Z1241,Z5173,Z1241,Z1241⟩,⟨(R u109 Z2122 109),Z6288,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z7403 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z588,(R (R Z4456 u56 56) u120 120),Z588,Z588⟩,⟨Z1416,(R (R Z5528 u56 56) u120 120),Z1416,Z1416⟩,⟨(R Z2294 u124 124),Z6510,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7555,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z922 84),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,Z5788,Z1606,Z1606⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6876,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3879,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1134,Z5007,Z1134,Z1134⟩,⟨(R u34 Z1936 34),Z6086,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2769,(R Z7206 u99 99),Z2769,Z2769⟩⟩,⟨⟨Z510,(R (R Z4174 u56 56) u120 120),Z510,Z510⟩,⟨Z1322,Z5248,Z1322,Z1322⟩,⟨(R Z2186 u98 98),Z6354,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3050 u124 124),(R (R Z7435 u80 80) u99 99),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z618,(R (R Z4538 u56 56) u120 120),Z618,Z618⟩,⟨(R u84 Z1450 84),Z5587,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2320 109),(R Z6590 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3341,Z7667,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R Z7789 u99 99),(R u65 Z24 65)⟩,⟨(R Z721 u80 80),(R (R Z4718 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6696,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z185,Z3665,Z185,Z185⟩,⟨(R u84 Z1019 84),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5871 u56 56) u120 120),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2526 49),(R Z7002 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z392,(R Z4012 u8 8),Z392,Z392⟩,⟨Z1170,Z5062,Z1170,Z1170⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6182,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u103 Z2833 103),Z7285,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z555,Z4328,Z555,Z555⟩,⟨Z1369,(R (R Z5303 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2243,Z6424,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7484 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z778,(R Z4753 u8 8),Z778,Z778⟩,⟨(R u93 Z1529 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),(R Z6785 u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3758,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1035 84),Z4911,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1828,(R Z5994 u99 99),Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z7083,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z462,Z4070,Z462,Z462⟩,⟨(R (R Z1222 u8 8) u20 20),Z5137,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2065 103),Z6244,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2978,Z7329,Z2978,Z2978⟩⟩,⟨⟨Z573,Z4388,Z573,Z573⟩,⟨Z1402,Z5467,Z1402,Z1402⟩,⟨Z2272,Z6472,Z2272,Z2272⟩,⟨(R u64 Z3216 64),Z7516,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4778 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2457,Z6836,Z2457,Z2457⟩⟩,⟨⟨Z294,Z3830,Z294,Z294⟩,⟨Z1101,Z4980,Z1101,Z1101⟩,⟨(R (R Z1868 u98 98) u99 99),Z6038,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7188 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,⟨(R u29 Z1255 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u34 Z2150 34),(R Z6302 u80 80),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u60 Z3009 60),(R Z7408 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z593,Z4472,Z593,Z593⟩,⟨(R u60 Z1423 60),Z5533,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2302 45),Z6520,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3280 64),(R Z7598 u99 99),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3596,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z934,(R Z4831 u8 8),Z934,Z934⟩,⟨(R u64 Z1626 64),(R (R Z5807 u56 56) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2509 113),Z6914,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z334,Z3922,Z334,Z334⟩,⟨Z1140,Z5014,Z1140,Z1140⟩,⟨Z1948,Z6114,Z1948,Z1948⟩,⟨Z2779,Z7210,Z2779,Z2779⟩⟩,⟨⟨Z519,Z4194,Z519,Z519⟩,⟨Z1330,Z5258,Z1330,Z1330⟩,⟨Z2197,Z6370,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7441 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4568,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z5604 u56 56) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),Z6606,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,Z7685,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,Z7809,(R u65 Z28 65)⟩,⟨Z732,(R Z4734 u8 8),Z732,Z732⟩,⟨Z1500,Z5662,Z1500,Z1500⟩,⟨(R u109 Z2361 109),(R Z6755 u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z194,Z3691,Z194,Z194⟩,⟨(R u84 Z1023 84),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1789 u33 33),Z5958,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2531 49),Z7028,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4036 u8 8) u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1184,Z5071,Z1184,Z1184⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z6198 u99 99),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u113 Z2921 113),(R Z7299 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,Z4336,Z560,Z560⟩,⟨Z1381,Z5422,Z1381,Z1381⟩,⟨Z2249,Z6434,Z2249,Z2249⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7493,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3527,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z784,(R Z4757 u8 8),Z784,Z784⟩,⟨(R u93 Z1533 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),(R Z6790 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z281,Z3773,Z281,Z281⟩,⟨(R u84 Z1039 84),Z4926,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u34 Z1832 34),Z6004,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2591 49),Z7088,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,⟨(R u84 Z1228 84),Z5147,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2082 u120 120),(R Z6258 u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2990,Z7351,Z2990,Z2990⟩⟩,⟨⟨Z578,Z4422,Z578,Z578⟩,⟨Z1407,(R (R Z5490 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2279,Z6484,Z2279,Z2279⟩,⟨(R Z3259 u128 128),Z7539,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,(R Z4800 u8 8),Z883,Z883⟩,⟨(R u93 Z1583 93),Z5773,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2483 u80 80),(R Z6851 u99 99),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z298,Z3861,Z298,Z298⟩,⟨Z1114,Z4991,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6054,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),(R Z7195 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z4136,Z502,Z502⟩,⟨(R u93 Z1287 93),Z5213,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2165,(R (R Z6316 u80 80) u99 99),Z2165,Z2165⟩,⟨Z3042,(R Z7419 u80 80),Z3042,Z3042⟩⟩,⟨⟨Z600,(R (R Z4500 u56 56) u120 120),Z600,Z600⟩,⟨(R u60 Z1432 60),(R (R Z5547 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2312 45),(R Z6574 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3319,Z7635,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3616,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z959 u20 20),(R Z4837 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5838,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),(R Z6939 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z3980 u8 8),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1145,Z5019,Z1145,Z1145⟩,⟨(R Z1971 u98 98),Z6128,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2783 u120 120),Z7233,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z536,Z4206,Z536,Z536⟩,⟨Z1348,Z5266,Z1348,Z1348⟩,⟨Z2218,Z6380,Z2218,Z2218⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7455 u80 80) u99 99),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z682,(R (R Z4608 u56 56) u120 120),Z682,Z682⟩,⟨(R u93 Z1484 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6634,Z2329,Z2329⟩,⟨Z3375,Z7705,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,Z7725,(R u1 Z8 1)⟩,⟨Z695,Z4670,Z695,Z695⟩,⟨(R u93 Z1489 93),Z5633,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6664,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3639,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z971 84),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5853 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6950 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z380,(R Z3994 u8 8),Z380,Z380⟩,⟨Z1154,Z5041,Z1154,Z1154⟩,⟨(R Z1976 u98 98),Z6148,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2802,(R Z7257 u99 99),Z2802,Z2802⟩⟩,⟨⟨Z544,(R (R Z4240 u56 56) u120 120),Z544,Z544⟩,⟨Z1355,Z5276,Z1355,Z1355⟩,⟨Z2231,Z6402,Z2231,Z2231⟩,⟨(R u60 Z3068 60),(R Z7466 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7844,(R u65 Z34 65)⟩,⟨Z750,(R Z4740 u8 8),Z750,Z750⟩,⟨(R u29 Z1506 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2381,Z6766,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1028 84),(R Z4897 u8 8),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u34 Z1821 34),Z5974,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2553 113),Z7054,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4052,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1194,Z5117,Z1194,Z1194⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6214,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2942,Z7308,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4364,Z565,Z565⟩,⟨Z1389,Z5445,Z1389,Z1389⟩,⟨Z2255,Z6452,Z2255,Z2255⟩,⟨Z3202,Z7504,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z796,(R (R (R Z4764 u8 8) u56 56) u120 120),Z796,Z796⟩,⟨(R u29 Z1554 29),Z5738,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6821,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z287,Z3800,Z287,Z287⟩,⟨(R u93 Z1070 93),Z4956,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,Z6016,Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R Z7138 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z483,(R (R Z4106 u56 56) u120 120),Z483,Z483⟩,⟨Z1235,(R (R Z5161 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u109 Z2115 109),Z6274,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2995 u124 124),(R Z7399 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z583,Z4446,Z583,Z583⟩,⟨Z1412,(R (R Z5517 u56 56) u120 120),Z1412,Z1412⟩,⟨(R Z2291 u124 124),(R Z6500 u99 99),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 Z3267 64),Z7544,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z908,(R Z4816 u8 8),Z908,Z908⟩,⟨(R u93 Z1594 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6860,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3876,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1128,Z5002,Z1128,Z1128⟩,⟨(R u34 Z1925 34),Z6078,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2754,Z7202,Z2754,Z2754⟩⟩,⟨⟨Z507,Z4162,Z507,Z507⟩,⟨Z1315,Z5240,Z1315,Z1315⟩,⟨(R Z2183 u98 98),(R Z6330 u80 80),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3047 u124 124),(R Z7430 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z611,Z4520,Z611,Z611⟩,⟨(R u84 Z1444 84),Z5580,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2317 109),(R Z6584 u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,(R Z7657 u99 99),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7773 u99 99),(R u65 Z21 65)⟩,⟨(R Z718 u80 80),Z4702,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6678,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3645,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1016 84),(R Z4861 u8 8),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5864 u56 56) u120 120),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2523 49),Z6954,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z386,(R Z4006 u8 8),Z386,Z386⟩,⟨Z1165,Z5050,Z1165,Z1165⟩,⟨(R u103 Z2013 103),Z6170,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2828,Z7272,Z2828,Z2828⟩⟩,⟨⟨Z548,Z4316,Z548,Z548⟩,⟨Z1359,Z5298,Z1359,Z1359⟩,⟨(R Z2240 u99 99),(R Z6416 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u60 Z3072 60),(R Z7477 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z773 u80 80),(R (R (R Z4747 u8 8) u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6777,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z255,Z3733,Z255,Z255⟩,⟨(R u84 Z1032 84),Z4904,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1825,Z5984,Z1825,Z1825⟩,⟨(R u49 Z2576 49),(R Z7075 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4064,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1200,(R (R Z5123 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u103 Z2060 103),(R Z6235 u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u60 Z2959 60),Z7313,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z570,Z4374,Z570,Z570⟩,⟨Z1396,Z5455,Z1396,Z1396⟩,⟨(R u60 Z2262 60),Z6466,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3208 u128 128),(R Z7513 u99 99),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3550,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z803 u8 8),(R Z4770 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1565 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 Z2452 64),Z6832,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z291,Z3821,Z291,Z291⟩,⟨Z1091,Z4969,Z1091,Z1091⟩,⟨(R (R Z1865 u98 98) u99 99),Z6024,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7173 u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z491,Z4118,Z491,Z491⟩,⟨(R u84 Z1244 84),(R (R Z5174 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2133,(R Z6294 u80 80),Z2133,Z2133⟩,⟨(R u60 Z3003 60),(R Z7404 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z589,Z4462,Z589,Z589⟩,⟨(R u60 Z1417 60),Z5530,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2297 45),Z6512,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3274 64),Z7558,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3591,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z923 84),(R Z4827 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1623,(R (R Z5798 u56 56) u120 120),Z1623,Z1623⟩,⟨(R u113 Z2506 113),(R Z6902 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z328,Z3880,Z328,Z328⟩,⟨Z1135,(R (R Z5008 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u34 Z1937 34),Z6090,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2770,Z7207,Z2770,Z2770⟩⟩,⟨⟨Z511,(R (R Z4176 u56 56) u120 120),Z511,Z511⟩,⟨Z1323,Z5249,Z1323,Z1323⟩,⟨(R Z2187 u98 98),Z6358,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3051,(R Z7436 u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4540 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1451,(R (R Z5594 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R Z6592 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,Z7671,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,Z7797,(R u65 Z25 65)⟩,⟨Z722,(R (R Z4720 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1497 93),Z5658,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),(R Z6749 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3675,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1020 84),(R Z4866 u8 8),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5935,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z7003 u99 99),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z395,(R Z4016 u8 8),Z395,Z395⟩,⟨Z1172,Z5064,Z1172,Z1172⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6184,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R Z2835 u120 120),(R Z7293 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z556,Z4330,Z556,Z556⟩,⟨Z1370,Z5306,Z1370,Z1370⟩,⟨(R u60 Z2245 60),Z6426,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7486 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3503,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z780,(R Z4754 u8 8),Z780,Z780⟩,⟨(R u93 Z1530 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R Z6786 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z275,Z3759,Z275,Z275⟩,⟨(R u84 Z1036 84),Z4912,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u34 Z1829 34),(R Z5996 u99 99),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2588 49),Z7084,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z466,Z4074,Z466,Z466⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5139,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2069,Z6246,Z2069,Z2069⟩,⟨Z2979,Z7340,Z2979,Z2979⟩⟩,⟨⟨Z575,(R (R Z4408 u56 56) u120 120),Z575,Z575⟩,⟨Z1403,Z5471,Z1403,Z1403⟩,⟨Z2273,Z6474,Z2273,Z2273⟩,⟨Z3237,(R Z7531 u99 99),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3568,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4779 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5759,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2466,(R Z6848 u99 99),Z2466,Z2466⟩⟩,⟨⟨Z295,Z3840,Z295,Z295⟩,⟨Z1107,Z4981,Z1107,Z1107⟩,⟨(R Z1869 u99 99),(R Z6042 u80 80),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u49 Z2682 49),(R Z7189 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,⟨(R u29 Z1267 29),Z5186,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u34 Z2151 34),(R Z6306 u80 80),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3018,(R Z7409 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z594,Z4476,Z594,Z594⟩,⟨Z1425,Z5537,Z1425,Z1425⟩,⟨(R u45 Z2303 45),Z6528,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7599 u99 99),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3613,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z936,(R Z4833 u8 8),Z936,Z936⟩,⟨Z1627,(R (R Z5812 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u113 Z2510 113),(R Z6934 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z3974 u8 8),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1142,Z5015,Z1142,Z1142⟩,⟨Z1964,Z6118,Z1964,Z1964⟩,⟨Z2780,Z7212,Z2780,Z2780⟩⟩,⟨⟨Z522,Z4196,Z522,Z522⟩,⟨Z1337,Z5259,Z1337,Z1337⟩,⟨Z2198,Z6372,Z2198,Z2198⟩,⟨(R u60 Z3060 60),(R Z7442 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4576 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5606,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6610,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R Z7697 u99 99),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,Z7810,(R u65 Z29 65)⟩,⟨Z745,(R Z4736 u8 8),Z745,Z745⟩,⟨(R u29 Z1501 29),Z5666,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6756,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1024 84),(R Z4889 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5962,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z7029,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4042 u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1187,Z5072,Z1187,Z1187⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6200 u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u113 Z2927 113),(R Z7300 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z561,Z4350,Z561,Z561⟩,⟨Z1382,(R (R Z5427 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u60 Z2250 60),Z6438,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7494,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z787,(R Z4758 u8 8),Z787,Z787⟩,⟨(R u93 Z1534 93),Z5724,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6791 u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z282,Z3793,Z282,Z282⟩,⟨(R u84 Z1040 84),Z4927,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u34 Z1833 34),Z6006,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2602 113),Z7089,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z475,Z4094,Z475,Z475⟩,⟨Z1229,Z5148,Z1229,Z1229⟩,⟨Z2083,(R Z6260 u99 99),Z2083,Z2083⟩,⟨Z2991,Z7377,Z2991,Z2991⟩⟩,⟨⟨Z579,Z4430,Z579,Z579⟩,⟨Z1408,(R (R Z5495 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2281,Z6485,Z2281,Z2281⟩,⟨(R Z3260 u128 128),Z7540,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z901,(R Z4802 u8 8),Z901,Z901⟩,⟨(R u93 Z1590 93),Z5774,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6853 u99 99),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z299,Z3866,Z299,Z299⟩,⟨Z1117,Z4992,Z1117,Z1117⟩,⟨(R u109 Z1905 109),Z6058,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z7196 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,⟨(R u93 Z1292 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2166,(R Z6318 u80 80),Z2166,Z2166⟩,⟨Z3043,(R Z7421 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z601,Z4506,Z601,Z601⟩,⟨(R Z1434 u20 20),Z5549,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2313 109),(R Z6576 u99 99),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,Z7640,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z172,Z3620,Z172,Z172⟩,⟨(R Z960 u20 20),(R Z4839 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5839 u56 56) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),(R Z6941 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z3982 u8 8),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1147,Z5020,Z1147,Z1147⟩,⟨(R Z1972 u98 98),(R Z6134 u99 99),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2784 u120 120),Z7235,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z539,Z4212,Z539,Z539⟩,⟨Z1349,Z5267,Z1349,Z1349⟩,⟨Z2219,Z6382,Z2219,Z2219⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R Z7459 u80 80) u99 99),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z684,Z4618,Z684,Z684⟩,⟨(R u93 Z1485 93),Z5615,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6654,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3378,Z7707,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31282 ok31282)
