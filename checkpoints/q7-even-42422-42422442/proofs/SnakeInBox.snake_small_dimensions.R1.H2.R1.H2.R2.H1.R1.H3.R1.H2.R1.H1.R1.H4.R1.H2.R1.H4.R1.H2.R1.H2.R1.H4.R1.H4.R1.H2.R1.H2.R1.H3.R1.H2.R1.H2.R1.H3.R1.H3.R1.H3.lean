import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s16093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 936838887815544840) (lf 57349) (lf 57349)) (lf 1080969475363537064) (lf 7986864231) (lf 3260741)) (node (node (lf 3020005381) (lf 1108015258624950292) (lf 3020005381) (lf 3020005381)) (lf 1564851) (lf 132507192090799) (lf 1835203)) (node (node (lf 1843345) (lf 936857579513495608) (lf 1843345) (lf 1843345)) (lf 57729796874311) (lf 140204444672231) (lf 1008911881190506540)) (node (lf 3154485291) (lf 1745097) (lf 3260675) (lf 131956429389936))) (node (node (node (lf 1335435) (lf 1062957271447273480) (lf 1335435) (lf 1335435)) (lf 29140480991253) (lf 1908841) (lf 3260777)) (node (node (lf 6420178585566483398790) (lf 936856480001851414) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 16980091053) (lf 1657386792527921232) (lf 9150404794865009737744)) (node (node (lf 88255274378863047984037892) (lf 8560226106682844512324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15638077641) (lf 13872496543863466164280) (lf 1117015864568119342)) (node (lf 11068532857727317475340) (lf 14967038111) (lf 3457297) (lf 1117015867252473942))) (node (node (node (lf 107763146522757) (lf 1108013059601661960) (lf 107763146522757) (lf 107763146522757)) (lf 31339772698647) (lf 8855486620552901755048) (lf 3277175)) (node (node (lf 9731956877) (lf 1153012775078117412) (lf 9731956877) (lf 9731956877)) (lf 565315) (lf 7986913395) (lf 1008911880250982430)) (node (node (lf 88859811084653856798556166) (lf 1153049061244076102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1712209) (lf 141304224719085) (lf 9150485880549023481910)) (node (lf 61026049777679) (lf 1925351) (lf 3260709) (lf 91269867290646))) (node (node (node (lf 40134926016521) (lf 9002947933666353479692) (lf 40134926016521) (lf 40134926016521)) (lf 35737953558569) (lf 139104396091621) (lf 11544059948)) (node (node (lf 10256777044238822162438) (lf 936839987327336486) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 8412634141899923931268) (lf 9298276040563618513076) (lf 918844286421237800)) (node (node (lf 57727112241189) (lf 1153055660595642472) (lf 57727112241189) (lf 57727112241189)) (lf 65426780905495) (lf 141304359002361) (lf 15033958464)) (node (lf 12953444525) (lf 7852564517) (lf 3424567) (lf 140754334384208)))) (node (node (node (node (lf 548871) (lf 1062940778772611080) (lf 548871) (lf 548871)) (lf 1080969475229286544) (lf 7986798631) (lf 3227975)) (node (node (lf 774698310208405636) (lf 882796790993436694) (lf 774698310208405636) (lf 774698310208405636)) (lf 9224227824150015983770) (lf 140203773485231) (lf 17046986878)) (node (node (lf 319523) (lf 1071971067906097208) (lf 319523) (lf 319523)) (lf 44535120437257) (lf 140204310323383) (lf 123159530799148)) (node (lf 11745468587) (lf 2040009) (lf 3482023) (lf 1835220))) (node (node (node (lf 872488965) (lf 936857579513495560) (lf 872488965) (lf 872488965)) (lf 64325255864341) (lf 66527500509225) (lf 3244397)) (node (node (lf 783713206245908614) (lf 1062958370958917654) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819292319) (lf 132507192074449) (lf 117657408552976)) (node (node (lf 99517413499013) (lf 1153035866970128452) (lf 99517413499013) (lf 99517413499013)) (lf 1053954476615417994) (lf 16712130805) (lf 9150404814656219037748)) (node (lf 11611234445) (lf 1843409) (lf 3326229) (lf 1117024664016584816))) (node (node (node (lf 2617319431) (lf 1108015258624950280) (lf 2617319431) (lf 2617319431)) (lf 65424633159703) (lf 7449976939) (lf 3539321)) (node (node (lf 14026940557) (lf 7674728330355460833316) (lf 14026940557) (lf 14026940557)) (lf 1663171) (lf 2007157) (lf 1008923974879068190)) (node (node (lf 127005338443943) (lf 1153056757825585222) (lf 127005338443943) (lf 127005338443943)) (lf 132506252353741) (lf 1153060609606910140) (lf 136351656640566)) (node (lf 1360147563759845390) (lf 1990891) (lf 3227943) (lf 140748495478820))) (node (node (node (lf 9740205152082650513412) (lf 747675606019391502) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 66524816023605) (lf 139104127590605) (lf 123158389964846)) (node (node (lf 4093812749) (lf 7674737338654227218470) (lf 4093812749) (lf 4093812749)) (lf 12027664485213765386246) (lf 2023543) (lf 13691584552)) (node (node (lf 31338833158153) (lf 1153056760375722092) (lf 31338833158153) (lf 31338833158153)) (lf 16577716439) (lf 141304358904033) (lf 1008923977160769600)) (node (lf 16174669993) (lf 15638241477) (lf 3309881) (lf 1130538762238869612)))) (node (node (node (node (lf 1204357) (lf 114354578456584) (lf 1204357) (lf 1204357)) (lf 3691405331) (lf 15638257863) (lf 3318163)) (node (node (lf 1171471) (lf 1062940778772611094) (lf 1171471) (lf 1171471)) (lf 532541) (lf 1144046262788374702) (lf 16913268771)) (node (node (lf 1368227) (lf 140753058463800) (lf 1368227) (lf 1368227)) (lf 13490512069) (lf 9372063017957968232630) (lf 138553498894380)) (node (lf 8633859947400709554314) (lf 1826971) (lf 3260681) (lf 16644833400))) (node (node (node (lf 2483134469) (lf 140750776483848) (lf 2483134469) (lf 2483134469)) (lf 93091568025198314593222676) (lf 136905372803303) (lf 3285391)) (node (node (lf 44531361898509) (lf 140750776483862) (lf 44531361898509) (lf 44531361898509)) (lf 17114325151) (lf 141303419347177) (lf 139647641436176)) (node (node (lf 8412526037914533249156) (lf 9076861041537218084932) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 114912724033677) (lf 141303956283625) (lf 123158993993780)) (node (lf 15906218149) (lf 827459) (lf 3326231) (lf 139654889996414))) (node (node (node (lf 4764852231) (lf 140753998102536) (lf 4764852231) (lf 4764852231)) (lf 104465887019174) (lf 9224444023324234301610) (lf 3359103)) (node (node (lf 115460667555987) (lf 8707800041680603316260) (lf 115460667555987) (lf 115460667555987)) (lf 11953940559313576148996) (lf 139104664576181) (lf 7379472340983537303592)) (node (node (lf 127005875364007) (lf 9076861048134287851600) (lf 127005875364007) (lf 127005875364007)) (lf 1080987069898621072) (lf 25636626550) (lf 1117015865104990262)) (node (lf 11745419407) (lf 7315726437) (lf 3457321) (lf 1062957274601717828))) (node (node (node (lf 9597722763) (lf 7674584203072756809742) (lf 9597722763) (lf 9597722763)) (lf 11511308765289750364200) (lf 1957999) (lf 13423370312)) (node (node (lf 19193389070) (lf 9002947947960004640806) (lf 19193389070) (lf 19193389070)) (lf 963880284776317062) (lf 69827109511223) (lf 9150548923247225389096)) (node (lf 10920724715757726105608) (lf 1761493) (lf 141304224686273) (lf 15034024008)) (node (lf 12953428137) (lf 16443547845) (lf 3375425) (lf 140746883694600)))) (node (node (node (node (lf 1204359) (lf 17180327944) (lf 1204359) (lf 1204359)) (lf 12282388627) (lf 16040911015) (lf 3309923)) (node (node (lf 9961376916589078724614) (lf 108856349229078) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 12953559221) (lf 62129856946257) (lf 9150341744470226436112)) (node (node (lf 29140078370853) (lf 7674737355146901635140) (lf 29140078370853) (lf 29140078370853)) (lf 15638012103) (lf 66528440393833) (lf 123158993944622)) (node (lf 33538124849165) (lf 1126021966727823514) (lf 3162383) (lf 131956429455472))) (node (node (node (lf 4630814725) (lf 1098992666072973320) (lf 4630814725) (lf 4630814725)) (lf 134152566751396) (lf 136904835899561) (lf 3482023)) (node (node (lf 1225023080250851340) (lf 140753058463766) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 175926223011896) (lf 16175145169) (lf 92369580261406)) (node (node (lf 30239724199943) (lf 9002947965552190685254) (lf 30239724199943) (lf 30239724199943)) (lf 936861435992506508) (lf 2072827) (lf 1117015864970772532)) (node (lf 8707709974640019669132) (lf 106994141370981130044981282) (lf 3440927) (lf 1062934733606715404))) (node (node (node (lf 13355835527) (lf 1153012773467504652) (lf 13355835527) (lf 13355835527)) (lf 1107989974220161190) (lf 139104396091627) (lf 3539327)) (node (node (lf 47830836371475) (lf 1153035864822644772) (lf 47830836371475) (lf 47830836371475)) (lf 125908377247941) (lf 139104664461525) (lf 7379517376979811090472)) (node (node (lf 8486322021408760414342) (lf 1153055658985029712) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14295916691) (lf 9445881521099734106302) (lf 9372026953419035902006)) (node (lf 96218744414351) (lf 7852630117) (lf 3408175) (lf 140750777180230))) (node (node (node (lf 1140957195) (lf 8781587005880947834894) (lf 1140957195) (lf 1140957195)) (lf 172627352502314) (lf 110621361578709332567834670) (lf 1736771)) (node (node (lf 1302673) (lf 9076861025044543668262) (lf 1302673) (lf 1302673)) (lf 1646665) (lf 113038991888536552793096246) (lf 1144037461929738280)) (node (lf 15637749927) (lf 2040023) (lf 3162371) (lf 1835212)) (node (lf 16174653585) (lf 7449944167) (lf 3522881) (lf 107756703105032))))) (node (node (node (node (node (lf 90117) (lf 1062939679260966920) (lf 90117) (lf 90117)) (lf 1080959579624636560) (lf 7449927751) (lf 3342661)) (node (node (lf 9887652990688889487364) (lf 891802890870751254) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1466539) (lf 140203907735783) (lf 16107462768)) (node (node (lf 1843393) (lf 1107994367903711288) (lf 1843393) (lf 1843393)) (lf 44535120453641) (lf 140204444672183) (lf 109962706092076)) (node (lf 3020251147) (lf 2040021) (lf 3285391) (lf 136354475901048))) (node (node (node (lf 1597579) (lf 1098986069003108360) (lf 1597579) (lf 1597579)) (lf 64324987412501) (lf 66528037642313) (lf 3309929)) (node (node (lf 711647915559436422) (lf 1044942872669356054) (lf 711647915559436422) (lf 711647915559436422)) (lf 12953575607) (lf 132507192107241) (lf 9371765723749927010320)) (node (node (lf 88255274414891845003001860) (lf 8707800059272789360708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1044949476249747652) (lf 1693419988264583224) (lf 138553498910766)) (node (lf 11068532865973856059404) (lf 17114587295) (lf 3522833) (lf 1144037465016746070))) (node (node (node (lf 1105927) (lf 140753058463752) (lf 1105927) (lf 1105927)) (lf 65424767508519) (lf 9150634525732254580904) (lf 3342711)) (node (node (lf 1187983) (lf 936838887815708708) (lf 1187983) (lf 1187983)) (lf 581699) (lf 16577896691) (lf 123158993813534)) (node (node (lf 88859811120682653817520134) (lf 9076861042636729712710) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 62127843385361) (lf 1153060609606975724) (lf 123158994010166)) (node (lf 1360112928808026126) (lf 1990887) (lf 3309861) (lf 137999849668630))) (node (node (node (lf 9740061023700435124228) (lf 1153035863212032012) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 66524816023607) (lf 139104396091597) (lf 123156846370860)) (node (node (lf 1302683) (lf 1107976775717552166) (lf 1302683) (lf 1302683)) (lf 8412670170696942895236) (lf 9298276040563618382004) (lf 109962437656616)) (node (node (lf 31338833174537) (lf 1153056760107286632) (lf 31338833174537) (lf 31338833174537)) (lf 14430134471) (lf 141304359002353) (lf 139650862661696)) (node (lf 16174669997) (lf 6778560549) (lf 3178809) (lf 1062977065811017832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 140748628738056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1466419) (lf 6912794663) (lf 3260743)) (node (node (lf 918813498284261508) (lf 891803990382395414) (lf 918813498284261508) (lf 918813498284261508)) (lf 1548349) (lf 140203773452463) (lf 15034122275)) (node (node (lf 352291) (lf 1098992666072973368) (lf 352291) (lf 352291)) (lf 57729259970569) (lf 140204310192311) (lf 1008923975818592300)) (node (lf 11611234443) (lf 1117015867253227720) (lf 3547567) (lf 16644735096))) (node (node (node (lf 1409359877) (lf 1044943972181000200) (lf 1409359877) (lf 1409359877)) (lf 64324987297813) (lf 108807456308923179341512744) (lf 3260781)) (node (node (lf 783713206178758790) (lf 1071965570347876374) (lf 783713206178758790) (lf 783713206178758790)) (lf 17114325175) (lf 16175194345) (lf 15033565200)) (node (node (lf 6641602578041397330052) (lf 8707908145663846449220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912724082885) (lf 141303956300009) (lf 9371765743541136310324)) (node (lf 15906218155) (lf 2105569) (lf 3162391) (lf 138554573062256))) (node (node (node (lf 4764803079) (lf 140753326931976) (lf 4764803079) (lf 4764803079)) (lf 11437233557518980268054) (lf 16040960235) (lf 3187075)) (node (node (lf 1712273) (lf 7674737337554715590692) (lf 1712273) (lf 1712273)) (lf 1728707) (lf 66528306044981) (lf 1117015863494377502)) (node (node (lf 100616656707719) (lf 9076843033735778336848) (lf 100616656707719) (lf 100616656707719)) (lf 132505178579089) (lf 1139548161054703804) (lf 123159530881078)) (node (lf 11745452199) (lf 1925283) (lf 3260711) (lf 1062940781927301158))) (node (node (node (lf 9740205152083120300038) (lf 882783596853772302) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 66524279119913) (lf 139104127590573) (lf 12080930868)) (node (node (lf 156134677839884) (lf 1153030367398641702) (lf 156134677839884) (lf 156134677839884)) (lf 12027736542807803314182) (lf 66528440377431) (lf 123158993895464)) (node (node (lf 57728185999397) (lf 1153056760912593012) (lf 57728185999397) (lf 57728185999397)) (lf 16577650887) (lf 141304224751857) (lf 1117015865776078912)) (node (lf 12953444497) (lf 15638241445) (lf 3359035) (lf 140753327317100)))) (node (node (node (node (lf 1335429) (lf 127550328602632) (lf 1335429) (lf 1335429)) (lf 12282405043) (lf 15638257831) (lf 3514795)) (node (node (lf 25840603766799) (lf 1071947978161569814) (lf 25840603766799) (lf 25840603766799)) (lf 4094074925) (lf 1144046262788341934) (lf 16913268803)) (node (node (lf 1400995) (lf 1108015258624950328) (lf 1400995) (lf 1400995)) (lf 128106595147973) (lf 9150697582724241866934) (lf 1144037462198173740)) (node (lf 1417261) (lf 1728715) (lf 3293449) (lf 2064608))) (node (node (node (lf 4630618117) (lf 1044949469739221000) (lf 4630618117) (lf 4630618117)) (lf 134702322573477) (lf 132506789404841) (lf 3309935)) (node (node (lf 44531361898505) (lf 1044949469739221014) (lf 44531361898505) (lf 44531361898505)) (lf 1581121) (lf 16175177961) (lf 138552693358608)) (node (node (lf 8412526040113556504708) (lf 8560226107782356140102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 130306155323533) (lf 17249018101) (lf 15033860148)) (node (lf 12684992653) (lf 827427) (lf 3391773) (lf 9372063014101892137072))) (node (node (node (lf 2617434119) (lf 639588116658765836) (lf 2617434119) (lf 2617434119)) (lf 135252682399922) (lf 1941613) (lf 3383707)) (node (node (lf 3556941843) (lf 8781587017975575740452) (lf 3556941843) (lf 3556941843)) (lf 11953940559313576148996) (lf 139104933028069) (lf 1008900885805629480)) (node (node (lf 6715398561535624495238) (lf 1153051260938453072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8855446076609772716176) (lf 25636626542) (lf 138553498976310)) (node (lf 16040452263) (lf 7852597349) (lf 3375405) (lf 140750642962500))) (node (node (node (lf 11476787339) (lf 936826793187803150) (lf 11476787339) (lf 11476787339)) (lf 11511308769138242404392) (lf 62129856929839) (lf 1671331)) (node (node (lf 12819095695) (lf 9076734924254977064998) (lf 12819095695) (lf 12819095695)) (lf 1035937878814244998) (lf 66528440148023) (lf 1080987067146436648)) (node (lf 10920940896786378440740) (lf 16711950551) (lf 141304224555201) (lf 123159531028552)) (node (lf 11611218065) (lf 16443547813) (lf 3408193) (lf 78069083783176)))) (node (node (node (node (lf 1335431) (lf 891820483057057800) (lf 1335431) (lf 1335431)) (lf 16308953267) (lf 16577781959) (lf 3342691)) (node (node (lf 9961448974183116652550) (lf 114354578456598) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 16980123837) (lf 62129856913489) (lf 9371702673355143708688)) (node (node (lf 29140078338053) (lf 8560181070686570725444) (lf 29140078338053) (lf 29140078338053)) (lf 14027399365) (lf 66528440393785) (lf 15033810990)) (node (lf 59926403915789) (lf 15101321431) (lf 3211535) (lf 136354475966584))) (node (node (node (lf 11074117765) (lf 1107999865461932040) (lf 11074117765) (lf 11074117765)) (lf 134153036538020) (lf 128108474212521) (lf 3539313)) (node (node (lf 1225023080250851336) (lf 1108015258624950294) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 21475369020) (lf 17248952529) (lf 1008898686111252510)) (node (node (lf 56628540203047) (lf 9076734941847163109446) (lf 56628540203047) (lf 56628540203047)) (lf 1062963875027697804) (lf 2089211) (lf 138553498959924)) (node (lf 1433647) (lf 1892581) (lf 3490079) (lf 140747891376140))) (node (node (node (lf 13356032135) (lf 936825693676175372) (lf 13356032135) (lf 13356032135)) (lf 35737953558581) (lf 132507057873101) (lf 10939924496)) (node (node (lf 47832447049751) (lf 8707908128071660404772) (lf 47832447049751) (lf 47832447049751)) (lf 117111747289221) (lf 139104664461493) (lf 1008906383363850280)) (node (node (lf 8486322024707295297670) (lf 1153056758496673872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16443416773) (lf 9445881521099733975230) (lf 1144052856032051254)) (node (lf 131403384938639) (lf 7315693637) (lf 3506479) (lf 140754334302278))) (node (node (node (lf 3020005387) (lf 1153035863346249742) (lf 3020005387) (lf 3020005387)) (lf 1564861) (lf 13503521126143666995246) (lf 1835043)) (node (node (lf 1581215) (lf 936856480001851448) (lf 1581215) (lf 1581215)) (lf 44535120453701) (lf 113039213249465437307715638) (lf 1008901985585709100)) (node (lf 15637749925) (lf 15101239497) (lf 3187075) (lf 15034122444)) (node (lf 16174817449) (lf 7986815079) (lf 3547567) (lf 114354578178056))))) (node (node (node (node (node (lf 155653) (lf 140748494503944) (lf 155653) (lf 155653)) (lf 1080969475363537040) (lf 7449927719) (lf 3162439)) (node (node (lf 112709673787531) (lf 936838887815544854) (lf 112709673787531) (lf 112709673787531)) (lf 1466523) (lf 132507192058031) (lf 16644333688)) (node (node (lf 123158188507280) (lf 1044949469739221048) (lf 123158188507280) (lf 123158188507280)) (lf 57729259986953) (lf 136905775440055) (lf 123158993928236)) (node (lf 3154468875) (lf 1843401) (lf 3293443) (lf 139653010784382))) (node (node (node (lf 7158066364012550996100) (lf 1107993268392067080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 31339638464533) (lf 66528037642281) (lf 3342697)) (node (node (lf 783705509597364358) (lf 936857579513495574) (lf 783705509597364358) (lf 783705509597364358)) (lf 12953575599) (lf 16175194349) (lf 918844284810625040)) (node (node (lf 99517413531813) (lf 9002947964452679057476) (lf 99517413531813) (lf 99517413531813)) (lf 15772262603) (lf 1693419988264484920) (lf 1144037462332391470)) (node (lf 11068532865973856010252) (lf 1843423) (lf 3195157) (lf 9150666042126304673878))) (node (node (node (lf 1006706695) (lf 1071986461069115400) (lf 1006706695) (lf 1006706695)) (lf 65424767508503) (lf 9150666052579047833768) (lf 3424633)) (node (node (lf 14026940559) (lf 1107975676205924388) (lf 14026940559) (lf 14026940559)) (lf 1614019) (lf 16443662515) (lf 15033679902)) (node (node (lf 88859811120685952352403462) (lf 1153051260267364422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 123709085556937) (lf 9445872513900345131196) (lf 1144026467752984630)) (node (lf 1360147563759878182) (lf 1892547) (lf 3162407) (lf 129752774836246))) (node (node (node (lf 9740205138888510980100) (lf 1153049057351761932) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 66524279136297) (lf 139104396091565) (lf 123158389948460)) (node (node (lf 1269907) (lf 140748628885542) (lf 1269907) (lf 1269907)) (lf 8412670172895966150788) (lf 9150688575524852891828) (lf 7896107275837910876200)) (node (node (lf 57728185999399) (lf 9076870070726705397868) (lf 57728185999399) (lf 57728185999399)) (lf 16577650899) (lf 141304359002337) (lf 123159530963008)) (node (lf 12953444521) (lf 15906709733) (lf 3211577) (lf 1071986464089030764)))) (node (node (node (node (lf 1106053) (lf 107756703383560) (lf 1106053) (lf 1106053)) (lf 3691421747) (lf 16040927463) (lf 3293511)) (node (node (lf 918828891648401546) (lf 936839987327189014) (lf 918828891648401546) (lf 918828891648401546)) (lf 4362575925) (lf 1144046262788374758) (lf 15034122307)) (node (node (lf 417827) (lf 1107999865461932088) (lf 417827) (lf 417827)) (lf 57729796874249) (lf 9372063017957968363734) (lf 1080987067414872108)) (node (lf 15772000427) (lf 1827027) (lf 3178761) (lf 15034138710))) (node (node (node (lf 2483101701) (lf 1098987168514752520) (lf 2483101701) (lf 2483101701)) (lf 93089501971846011145191444) (lf 108807751456828358694338600) (lf 3162479)) (node (node (lf 1187857) (lf 1098987168514752534) (lf 1187857) (lf 1187857)) (lf 12819226783) (lf 17248952559) (lf 136349106503696)) (node (node (lf 8412526040113757855906) (lf 9076843027138708570180) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 112713566560397) (lf 17249018103) (lf 1008911881727377460)) (node (lf 12684992677) (lf 843877) (lf 3277079) (lf 138555109933176))) (node (node (node (lf 1543626759) (lf 140753461166088) (lf 1543626759) (lf 1543626759)) (lf 11437512781245968695334) (lf 16040943819) (lf 3219847)) (node (node (lf 1204243) (lf 1153030367264423972) (lf 1204243) (lf 1204243)) (lf 1613893) (lf 139104933028083) (lf 138553498779678)) (node (node (lf 127005875314855) (lf 1153049061915164752) (lf 127005875314855) (lf 127005875314855)) (lf 1008921229187940496) (lf 2089087) (lf 1008923976489680950)) (node (lf 11745452175) (lf 8929278100447367282850) (lf 3309863) (lf 129752774836280))) (node (node (node (lf 9740205152083120300036) (lf 891790796242731022) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 66524816023593) (lf 139104127393965) (lf 12215148598)) (node (node (lf 1302559) (lf 8707800042780114944038) (lf 1302559) (lf 1302559)) (lf 98531217821732469624815622) (lf 66528440377399) (lf 15033761832)) (node (lf 57727112224777) (lf 15101255893) (lf 141304224751809) (lf 138553499058240)) (node (lf 16174817455) (lf 16443613413) (lf 3391803) (lf 76969572139016)))) (node (node (node (node (lf 1597573) (lf 130849266139144) (lf 1597573) (lf 1597573)) (lf 12148170899) (lf 16577847527) (lf 3162467)) (node (node (lf 25840603750411) (lf 1098969576328445974) (lf 25840603750411) (lf 25840603750411)) (lf 499765) (lf 1974385) (lf 7379454313390888255504)) (node (node (lf 1466531) (lf 140753863868472) (lf 1466531) (lf 1466531)) (lf 14027399367) (lf 9372063017957162926262) (lf 1008905284254859310)) (node (lf 24741897609229) (lf 1728667) (lf 3326217) (lf 17047486590))) (node (node (node (lf 2483200005) (lf 1062963868517138440) (lf 2483200005) (lf 2483200005)) (lf 103366241173668) (lf 132506789388489) (lf 3342703)) (node (node (lf 44531361882121) (lf 1107999865461932054) (lf 44531361882121) (lf 44531361882121)) (lf 175926223011896) (lf 16175177937) (lf 138553498664976)) (node (node (lf 1368103) (lf 8707800060372300988486) (lf 1368103) (lf 1368103)) (lf 130305886822541) (lf 16712114409) (lf 139650057355316)) (node (lf 15906218125) (lf 843843) (lf 3359007) (lf 129752774836232))) (node (node (node (lf 4765048839) (lf 7674584201973245181964) (lf 4765048839) (lf 4765048839)) (lf 135252212596902) (lf 1639371844329750628) (lf 3441023)) (node (node (lf 3556941829) (lf 9002947946860493013028) (lf 3556941829) (lf 3556941829)) (lf 1459221259480481796) (lf 139104933028053) (lf 95668786282536)) (node (node (lf 8486322024707362447522) (lf 9076870055333542608976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 14430150867) (lf 141304358953199) (lf 1144037462869262390)) (node (lf 12819226767) (lf 7047258181) (lf 3391789) (lf 140754334285892))) (node (node (node (lf 13624270987) (lf 140747018272782) (lf 13624270987) (lf 13624270987)) (lf 499755) (lf 69826572574767) (lf 15034056899)) (node (node (lf 14966579343) (lf 1153035864956862502) (lf 14966579343) (lf 14966579343)) (lf 8486466154191170060422) (lf 69826975260727) (lf 1117015864165466152)) (node (lf 11342766245) (lf 1843415) (lf 9482770504547611443392) (lf 1080987069293920328)) (node (lf 16174653609) (lf 15369543845) (lf 3440961) (lf 1062927584632881160)))) (node (node (node (node (lf 1597575) (lf 936856480001851400) (lf 1597575) (lf 1597575)) (lf 8929043885775664726162) (lf 16577781927) (lf 3178857)) (node (node (lf 96217938911371) (lf 17180327958) (lf 96217938911371) (lf 96217938911371)) (lf 12685058221) (lf 1657386792662171728) (lf 94567664025616)) (node (node (lf 55528894341157) (lf 9002902928456405270596) (lf 55528894341157) (lf 55528894341157)) (lf 128107132035269) (lf 66528440295481) (lf 136351119769646)) (node (lf 11068316684945203691532) (lf 17114603743) (lf 3244303) (lf 16913268948))) (node (node (node (lf 13221601413) (lf 140751447654408) (lf 13221601413) (lf 13221601413)) (lf 1499191) (lf 9150666052579048063176) (lf 3162487)) (node (node (lf 1225023080250834952) (lf 7674593222366639472676) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 21475369016) (lf 9445818464107210014928) (lf 1008900885134540830)) (node (node (lf 88858040197222780681601030) (lf 1153035867104346182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1062962225558880396) (lf 2056435) (lf 1144037462735044660)) (node (lf 25841409253391) (lf 1925349) (lf 3178789) (lf 1062934733740933134))) (node (node (node (lf 22541129293831) (lf 140746884055052) (lf 22541129293831) (lf 22541129293831)) (lf 31339772813353) (lf 139104127639757) (lf 10940039198)) (node (node (lf 10256632915856606773254) (lf 1153049058962374692) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8412670172896167502018) (lf 139104664330421) (lf 9150404808059149271080)) (node (node (lf 1384489) (lf 9076861061328427384936) (lf 1384489) (lf 1384489)) (lf 134154714497220) (lf 9445881521099197104318) (lf 123158994092096)) (node (lf 8781505959233624260750) (lf 7315693605) (lf 3391797) (lf 1062963871671484496))) (node (node (node (lf 1140957189) (lf 9076861011850404134926) (lf 1140957189) (lf 1140957189)) (lf 1548467) (lf 13503584176538450182190) (lf 1835171)) (node (node (lf 1843359) (lf 1044942872669356088) (lf 1843359) (lf 1843359)) (lf 57729259987013) (lf 140204444672243) (lf 1008905284120641580)) (node (lf 127554691580068) (lf 16711950549) (lf 3195139) (lf 123159665279062)) (node (lf 16174817425) (lf 7047274567) (lf 3195205) (lf 127550328324104))))) (node (node (node (node (node (lf 286727) (lf 936839987327189000) (lf 286727) (lf 286727)) (lf 1080969475363504272) (lf 7986798663) (lf 3211591)) (node (node (lf 112709673787525) (lf 91263223513110) (lf 112709673787525) (lf 112709673787525)) (lf 1400987) (lf 140203907735727) (lf 2064547)) (node (node (lf 303139) (lf 1062963868517138488) (lf 303139) (lf 303139)) (lf 57729796874309) (lf 140204310421687) (lf 15033794604)) (node (lf 7181033515) (lf 2040033) (lf 3449251) (lf 14363033686))) (node (node (node (lf 1089541) (lf 140750642249736) (lf 1089541) (lf 1089541)) (lf 64325255864357) (lf 62129453998121) (lf 3195245)) (node (node (lf 783713206245908618) (lf 1044943972181000214) (lf 783713206245908618) (lf 783713206245908618)) (lf 12819292335) (lf 141303419363561) (lf 14228258832)) (node (node (lf 99517145063557) (lf 9076734940747651481668) (lf 99517145063557) (lf 99517145063557)) (lf 13758980235) (lf 1693419988130267192) (lf 1008906384169156660)) (node (lf 11611234469) (lf 17248821457) (lf 3277077) (lf 9372026971011221946454))) (node (node (node (lf 1543577607) (lf 1099008059235991560) (lf 1543577607) (lf 1543577607)) (lf 65424633258023) (lf 9150666052578913616040) (lf 3449251)) (node (node (lf 1187981) (lf 140748494667812) (lf 1187981) (lf 1187981)) (lf 1630403) (lf 9224480056519836713138) (lf 123159530684446)) (node (node (lf 100617059377319) (lf 1153052359779008582) (lf 100617059377319) (lf 100617059377319)) (lf 132505178579145) (lf 1153060609606975676) (lf 15033876534)) (node (lf 1360147563759878158) (lf 1892515) (lf 3211559) (lf 1062939682415673380))) (node (node (node (lf 79791760605864921497911300) (lf 9076861010750892507148) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737953542185) (lf 132507057627309) (lf 11678277678)) (node (node (lf 1269899) (lf 7674728331454972461094) (lf 1269899) (lf 1269899)) (lf 56630687899719) (lf 9298276040562678857908) (lf 1008916278968647720)) (node (node (lf 57727112241161) (lf 9076897092324469669996) (lf 57727112241161) (lf 57727112241161)) (lf 14967038151) (lf 141304359002305) (lf 138552693751872)) (node (lf 11745435793) (lf 16443580645) (lf 3277113) (lf 1108015261108060268)))) (node (node (node (node (lf 1138821) (lf 108856349229064) (lf 1138821) (lf 1138821)) (lf 3557187603) (lf 16577798375) (lf 3342663)) (node (node (lf 918828891648401540) (lf 1044926379994693654) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362575917) (lf 1080995317913796782) (lf 15034122435)) (node (node (lf 1351843) (lf 140751447654456) (lf 1351843) (lf 1351843)) (lf 114912455614661) (lf 9372063017957968363702) (lf 1117015864433901612)) (node (lf 15772016811) (lf 1827019) (lf 3211529) (lf 16107962480))) (node (node (node (lf 4630585349) (lf 1107994367903711240) (lf 4630585349) (lf 4630585349)) (lf 93091568025198314593337364) (lf 108807751488355205487591464) (lf 3211631)) (node (node (lf 9346855575561) (lf 1107994367903711254) (lf 9346855575561) (lf 9346855575561)) (lf 17114325167) (lf 16175194321) (lf 16912613392)) (node (node (lf 8412490009117514285188) (lf 1153049061109858372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 130306155323589) (lf 16712130793) (lf 7896107282434980642868)) (node (lf 11611185293) (lf 942181) (lf 3293463) (lf 1144050659827368056))) (node (node (node (lf 2617368583) (lf 140753863868424) (lf 2617368583) (lf 2617368583)) (lf 11437512781245968695318) (lf 16040943787) (lf 3416479)) (node (node (lf 1543675923) (lf 8560226089090658467876) (lf 1543675923) (lf 1543675923)) (lf 1459205866317692932) (lf 139104664576213) (lf 1144037461258649630)) (node (node (lf 100617059360903) (lf 9003074071839315427408) (lf 100617059360903) (lf 100617059360903)) (lf 1080978823225868432) (lf 210015244697710) (lf 8855401025763917086774)) (node (lf 12819226791) (lf 1876069) (lf 3326247) (lf 17181925432))) (node (node (node (lf 1006739467) (lf 936826793187524622) (lf 1006739467) (lf 1006739467)) (lf 11511056563710617616424) (lf 8855504637150434525356) (lf 12886237248)) (node (node (lf 19193389078) (lf 8781587019075087368230) (lf 19193389078) (lf 19193389078)) (lf 1035945575462789314) (lf 69827109511255) (lf 123159530766376)) (node (lf 57728185999369) (lf 16711868629) (lf 141304224686305) (lf 14228717640)) (node (lf 16174669969) (lf 15906676901) (lf 3350935) (lf 1062926485121237000)))) (node (node (node (node (lf 1138823) (lf 135247849521160) (lf 1138823) (lf 1138823)) (lf 16308936883) (lf 16040911047) (lf 3195235)) (node (node (lf 25840603750407) (lf 1107976775717404694) (lf 25840603750407) (lf 25840603750407)) (lf 499757) (lf 62129856946281) (lf 918826692624318480)) (node (node (lf 1351717) (lf 140753998102584) (lf 1351717) (lf 1351717)) (lf 128107132035271) (lf 2039929) (lf 1008911881324724270)) (node (lf 59926403964965) (lf 1663131) (lf 3195149) (lf 139654620758136))) (node (node (node (lf 4630683653) (lf 1071971067906097160) (lf 4630683653) (lf 4630683653)) (lf 134153036538034) (lf 132506789388457) (lf 3457393)) (node (node (lf 1224988445433233416) (lf 140751447654422) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 175926223011896) (lf 17248952553) (lf 9372062961325334003728)) (node (node (lf 30239724216359) (lf 8781587036667273412678) (lf 30239724216359) (lf 30239724216359)) (lf 1062963875027697860) (lf 17249018089) (lf 1080987067951743028)) (node (lf 130303739076749) (lf 843811) (lf 3408159) (lf 138004547862536))) (node (node (node (lf 11208351879) (lf 1153011673955860492) (lf 11208351879) (lf 11208351879)) (lf 135252682399910) (lf 13429734148749317144620) (lf 3506559)) (node (node (lf 1243022085866012676) (lf 9076734923155465437220) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 125907840344261) (lf 139104933028021) (lf 1008905283852206120)) (node (node (lf 8486285992611741450374) (lf 1153052360450097232) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16309199059) (lf 9445881521099734106334) (lf 9150666024534118629430)) (node (lf 16040452239) (lf 7047258149) (lf 3359023) (lf 1062958374113345606))) (node (node (node (lf 1155085) (lf 8707800029585975410702) (lf 1155085) (lf 1155085)) (lf 417835) (lf 13503584177088541573222) (lf 1736867)) (node (node (lf 999903581552459918) (lf 8707908129171172032550) (lf 999903581552459918) (lf 999903581552459918)) (lf 1035945575395639430) (lf 69826975031351) (lf 138553498861608)) (node (lf 128104447402149) (lf 1761481) (lf 9482761497348356702400) (lf 1117015866312949832)) (node (lf 16174817453) (lf 1892455) (lf 3473729) (lf 3758260232)))) (node (node (node (node (lf 1204363) (lf 1044942872669356040) (lf 1204363) (lf 1204363)) (lf 1482805) (lf 15503777959) (lf 3211625)) (node (node (lf 96217938911367) (lf 891820483057057814) (lf 96217938911367) (lf 96217938911367)) (lf 16980091061) (lf 1657386792662138960) (lf 7084360451406527102992)) (node (node (lf 88253503491431971867082756) (lf 1153030369411907652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15638012101) (lf 66528306077753) (lf 123159530815534)) (node (lf 11068532865973856059428) (lf 17114587351) (lf 3375377) (lf 139653010849918))) (node (node (node (lf 13221798021) (lf 1062977062656868360) (lf 13221798021) (lf 13221798021)) (lf 31339772796967) (lf 9150666052579048063144) (lf 3252619)) (node (node (lf 9731956877) (lf 8707610890496253411364) (lf 9731956877) (lf 9731956877)) (lf 2105537) (lf 1990771) (lf 1008905283181117470)) (node (node (lf 88859811120685952419553314) (lf 9076843028238220197958) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1062963875027648652) (lf 2056427) (lf 1008911881861595190)) (node (lf 61026049810471) (lf 1990885) (lf 3195173) (lf 129752774836244))) (node (node (node (lf 40133315338247) (lf 1153030365653811212) (lf 40133315338247) (lf 40133315338247)) (lf 66524279136309) (lf 139104127639725) (lf 1080956280485314600)) (node (node (lf 10256777031044682629126) (lf 9076861023945032040484) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7822338331541218279556) (lf 9298276040563618513108) (lf 1008911880922071080)) (node (node (lf 22542605918217) (lf 1153052362060709992) (lf 22542605918217) (lf 22542605918217)) (lf 1761367) (lf 9408965512754617893054) (lf 14228652096)) (node (lf 11745468585) (lf 7852564549) (lf 3359031) (lf 140751448268880))) (node (node (node (lf 3020038157) (lf 936838887815544852) (lf 3020038157) (lf 3020038157)) (lf 1548459) (lf 140203907735787) (lf 1835075)) (node (node (lf 1581201) (lf 140750642249784) (lf 1581201) (lf 1581201)) (lf 40136939708425) (lf 136905775538359) (lf 1008906383632285740)) (node (lf 1400875) (lf 1843413) (lf 3219847) (lf 1144031966787518550)) (node (lf 864786797510852752) (lf 7047274535) (lf 3227973) (lf 129749620015112))))))
set_option maxRecDepth 524288 in
private def p16093 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x95e308859284ab09541408256931f0f9c29a84428bcb041c2f2498989be085c27148ab821222aa458c5c9115f18fc2ce48ad8212058c0a0874100d122ae1ff8053028522a616382ee914f04240678241028603842e5889f8c6216b211dc05905e508e611d827d0471226630980ee8c53016c314489786d60bba44ac31d07d210f2273c50301e504ae087803b0255138e27383bf09c5224e1fe842c91231814434488f87ea04ca445c0710111222615382508a2b17bc3124121820e00c40cd81208a2314441e185148c8f02940c580710371178632385e0910f0d5c263488380e2028a370c04b0dc121b6121814290d7006c1e6486988161f0e16182ea8f83044420c83cc8e83124c2c646e380ce16fe2df864d0b1d1b8616182eb00ce1b46302864b0b19191618f843c8c43103421f437b86f615da2c3c5870c890b4616082d08c3f192c302461d820e04822ffc40d0879179e16083d5060e0b422f2c22507ae00d409145e384e2171432585e28b0713742a3457f874203da2a4c3a305621572046c08d001e023a267c4d9099e0f3225ac5390a8e152426183ed07990e362c782f1801615fc2be41d58a7613f42ad838d098d02a61f482dc80bf0fac0bb844080130f5c0904007816a011c024804b008a010c05488a510da222c0e883af114e0024455861d1132001c28e805e800f011c054804b00860124445804510da07441d788a702220024455841902ae02d4452861d000e0fec02fc8af0aaa22c2004c0470152012c05a88a500be02b4004889903aa22c41d487c083ab145c023804b00860124445804510da07441d788a70a3e22b445883a906360afc25d8577113e15044548449092e17fa004c0470152012c02180491116011443681d1075e229c1fc80b5114a02b40038009116103ce155855880130afc25d8206800f011c054804b00860124445804510da07441d788a7016a2294004805d00be02b4003800102ea220c44c83d7085a187c310857f0b0616fc2f3812104e6064c0cd82b3040a12d445440a9816a011c0248043058e02a4446841f05ee0ddc19c40a9809217940238043008a21a405682f103aa02a407986d083ab0bc402485e5008e011443481d50da3145c024804700861b4444788870dc6147c28e8895112e0dac20d86e085e301242f280470086011443480ad0e8202a407982f08f8312ec1a8474180921794023804510d20754178c2f10dc7010c163825708360dac17b42f18086002402f82c7062a0bc41bc87408c5b123c22581b88c3b12bc24845e5808615ee20f83150671157e25c8317088913d61b582f4875f0444209817902ad0d3e27c83af08590cbe4ce85e4859b064c102415b8a76157a0a9c2b3020903d631885e6801308f405a805d00be011c024804b008a010c0038001059a0024452886d113e222c0e8811102b6054c1dd83c107ee10742098175115e229c441889907ae1474216861f0afe16fc090819303360cbc4544009847a011c02480450086002444686e313210026163823d015a011c0248045008613d444487c110d21f0c18782f106720eec20b841b1126225c1a78891001202a405280f5001e01d42bd40098092011c02186d1111e017402f81bb0012147444344f5808e0114021841f132213d44354615858a043c01f80248af70b8c1aa8398865f0cbc25a846e869f0cbc25a834e89eb0c3c19c447987ea00fc17040098802002400383d1092e1124216861d0af6185431683b909ea11e2166c2cd047a02d402380490096010c4c488a5132222324c4c2cd047a017402f80470092012c0218989111604440ad841d0832104c45788ab114e263c44c4989847a0b3402e805f008e012402182c713221b444478315110e0bc419c836b07ee225c28e8988933b19342df498f8a3a263a370c4c30a251b4618b834588220ce20e5c1cf03960a22166c2cd016a011c02480450dc50b36166805d00be02b41a2834f03d21b82166c0b5008e012402282cd0da21b8a381c2c705e11b8e43781d111191b4607e805d00be02b41a2835103d2078c03f86d0868b011c024804b008a0d1418a888a868b074418a886c859b01fc1664339858e0bca166c0b500ee2674166805d00be02b4023804500860d1419c8327014621ba1a2c3450e06077c371499d933a267e056810493330b1c4cc499d80ba01fc08181e103ca1b4a435c1d110d5266e29d815b083210742af4999883e0bca4cbc11102b5265616382f693270b1c20f82f69323044420f815a8d7b03ec35e498f87f226222d3c5a701ad1eae31885a68bff002400083db05a217fc22a4467931e1eac2338710931f118c236870c931b14e42a4498b8c9a17f2314c41f02b117fe314863f0bfd175632785d48ab314ec2ac4989801200041ea82d1085a261e2fe864d0c3d261607180e70145260e207843c888f0eec2874445888a0eec223463787760ef424645898b1218da4c0c259050607724bfc113022a0a224bec539054211b42a545b38c9e16ca2eec64f0bb925ee16482cb073125e6109897783120a74144497587e20b8a32cc5bd0927192c2e2449189220f0424940a7814e005c05445f98cb20adc2c5c58b0bf125ce2bd86150771175e32985d692e317c42dac6530b69195e07886138cae16ee30985ba8ca3194c328496f857625b632886530be10a1e22882870731) (q (ReplayFast.packedGroup 6 0xbc1af88c906260bba25fc8bd1186058c4428241097e102420288d711a612ac29788c9005e01a42c986110b9a274446c452f882226da25fc1630482042420884bf028602b405785c510aa192c2c68069005e23241f489c9062610f40fa808885a7017416988ce86f3130c28642d39002232c44283791186010c0d9831f07120ddc1c088c90a5e06cc46182c30086104c43f80cf05a6235c1b082450c150b4e43f88c305a616ac30088d50c6208a42d342d38b5623541ef82d28b570f9c26184e509be144c109829f04690de64428801119616ac461804303660de4297c8bd02c601a43a084e086f3230c209898f11aa21fc11c82290c1214bc1bc88d706c21cba2d5c15d110a20044618043036601a42c986110b9a13840bc88bc89c309044e3405d80ba2002258c1110c510f6e27c89d30b9d0f6616282e2877b0ef424743b38c9616aa02ec8cf09c2230c4e283d900ba0ecc0b183da8767221402e83d910da011c03485930c2217341d983db917a10441e7817906f627241ed43b387660eb4203c24102850f6625888cb00ba0f3c0d9853511aa230c1ec83df11a2232418f863310aa101c45e8163112118ce162803d13990f6e1ed88d0896318cc25889c287b70f6c46444b1919618cc02584b08c67232c31988c29123012c03485950b1a17bc325860f1376224445e46338366012c02e83b3075a01a43198595138222f2319c04b00d2164c30885cd0c66050a02ec9c500b901ae084806a8c0b1814325858d00962762319c2411109023e03c800a80bb023c4e1808f00ba057425883190c1112c64da88d3082604440ae81570376232c25889bb080618cc46849a1808e2212436c411058e26e2203c0af079221c2047c08f137e232a1e4c1d1075d023e05683c910da009c01789a111920cd40da808e878b0f141e380248793012c1e488d711a2101c45e89a9110921b61e4804b10da01a24d4c2c3049226444e3860d93521832436c04b058621b446b44078792235c203804b075e26d40dd89bb11a618ce30684490c2218cc23e847b0a9a125446c82bf075615d21e4c9db081e0f241f2837b117a01244eb81b3009201a24ebc5950bde183c43449cd866a0b821e4c3c913b50cb61968398936f0fa44db49b9805e27321e4c1b313ae22f402488d100d2164c1e48611047a26e24ebc9d713b7232c27ac2c7081e0c6427a49d78096275c4ecc1b300d1275e0258595138317bc30789bb936a17f6469859d88061f0a270c8cf0bfa271427089c309c205741e784130886230c18c859c89fb13f41e644e1937e26ea1bdc179096610fa137c54109c20dec10f82b304dd26ee46583ad138121b62ca85ef0c1e26ea2fec8cf10da17f24eac3130881274e2f786428c2f193430b83b886f715041bd84de89630f940ae84b082b304440ac463d8c9618f24e4c41106260fa4221486d937e21b24e1c8bd02c6230a436c59d1185182630484448c7f01c406080a48c1312dc46c459d9196012c161815d02c622f4088841302ae26d40e881bb11a621c420182eb0c0a1824325863f0b1a167404d800300c917f646789bf0bf901b6084804900d71024436400180d6000403649b7862610f22fec5fd136e22f24dec44b091d26e62e689c6936f230c465840b009612fc44245fd919e271446188cf082604444dc85fd047a26da2fec8cb009606cc03385930c2217a42ca85ef0c1e163c32685fd13860b0c4de81b307ca09c410f89c911aa08a443f49c9898627224e1c9c3119512c6258843e9387012c0d980670b2a17bc30789c310d222f24e1c04b0366019c2c7864d0bfa104c0d9851705860f942588645138512c625888d89373233c4df89b88a57102429588d693a304240a1813d080a06ec46984a70aaa12424e7c18f05112736464831305e5272e08484090492050a4dfc411058e0c6417949b991a2232c467804b0366019c2c986110b9a26fc11e89c7117a104c4dc85170b2a17bc30782c3110a264446b89c10806234c46c8555094e12440a38637087d2726272835b1385271e084840b028526fe4dc8517009606cc03385950bde183c16188851322235c4df83c91179271629b88d893870b4c46449b99372235c02581b300ce16542f7860f058626ea4dcc9b9117a012c0d980670b2618442f4852f137e08f446182730566270420188d311b20eac2aa84a70ae927060d986e0937f104c08889b69373012c0d980670b2a17bc30782c3137226f646b89bb932222124dcc40b0212012c297806b0b260f24308823d0b9a050a25fc1090482050c4dc85c48793103c20581090586163c2ca8593079219342f786110956185c30785cd11a626ec22484bf077126ee16181090816050c176823d06be144a1e4c40b02120b0c2c785950b2619342f786110c2e183c2e682ed02820d7c0dd83c90a2526e6325858d00d50f261e484bf091e0ee422488d2936f05e40ac49b583a60eba295c52b11b126ce10f8270936305bc46149af8482147c11485e3115526b6006801d07e20d6c17149ab8b1a01a20d9c02b10fd06a60d981a9051126a630885cc87a30f4421649a78452035a4d2c3fb02de13e413884bf043e13924ccc05b1331182e4c8860b01c125d61628974800b011c070800500d1268e17c8311085a0f5446449a1805a00a442a460b913e182a4c8c40706c20bb2140c62300d2) (ReplayFast.packedGroup 6 0x183642482f906060bfc3064631808a18c2319c91302ba21240b7895d0c3306bc30c463180a21b44032462985a2261c2154037806e0894091462780a609040a145378a6e25a2312c213054e094a30dc3bb067118661f5812e8c230f54498460d92a224c41f483888c17104c1f5815902ae04c417b812e8c130fd40974605857e25a2300c4ad12d1023e04788ba8bff1eac2e0435386620d4a2fec1d70c7d0c4617c8311062a24c44a8849b0b5d17ee1ff81670281076e0ed8419132d169e0ed85a68bdf187c3e140dd819e03722f6c4cd079917ae10982348bd3086c29e44a3881a0f94251843e8bcf036417840338066179a2f2c27d04a1178e29b85e28a8b09042a245e3896e11122efc3a301ed174615389808b9f0eb43e145c593160b422d8c3fd0f8516be1ea842a85eb105c17a45458a8a18342a445a98b521512263c4c7079916b631b85fe8b57026c45881408b53183c0b281408b4f10640ab45a3883e0bd22d0c41105e9167604a82f08b33012445645978222266a143c53f050d0e26162838886f70f941bd44e180aa1382004c1070011160e29c8582859f0fa4322411f820e047a091c10702450b0616082ce85ab0b0416a41458212051209ec109027905060848140827f042409f42e985860ba22cac5fb0b45164e2f785948aaf18442ab45858c7217422c0c6390b4109e632782788aff194c2ef457d8c6219022bcc64d0b2d156e325855a8773186c1dc455d8c320ee213cc5ed04f1002e2c0800a8ab715e400545578b0a002a2a5c41711510146028859c8a9301544e3423b858e08ea2a3c10f111d14f629e888682430f74090454580aa21a22a1c0e30afd05ae0b585e481530b14054405f8826017a068c0e501a1131e29e84c68323044c0c845298a76155a28ac53b0ab5125e29d855c82af04440ab415582220552194c2c9065104ce08781328263043c098412d821e04b2097c10f025d0b7e16282de85cb0b1417244518a7e114223dc5390a8d11e629c8544885f14e42a142f5858e0bd210ec115043903de07180f6880f14e42a542e1858a0b8216ec2c505b90f2602b83c887f714ec2a443d1858a11e21c4c33105c10d3e20b833885ef0a9c4bc41658bde173a02ec16505ed001602e8801136220044d0800485df106c44b42eb80b60ce2002c8c3100221fc015800505f2017418588c9060a232c1758885019e0d3c1af836b11ae0fec12282ef01c216c42d785ef0c22190c2f484f9098223541f888d90a6626921a7c00505f2017440083051196230c43f830b1192221423d82c508420bd420d841f11ae09540be82450a2a0e1c36d42eb858a017428f851d11aa235c4d6836b08360bd2137c02f00d10016400805d05d609bc1af836b11ae2214461851d048a00141fd834e85db04240e0814084df09bc4d0880084df230c13789d9100109be40089a104dd050e084814284df164c30885cd0b2a17bc31282eb058e0174442826f05ee22f402d841f05da0bd446b83fb13450bde08483ff080d0bb617b82ea84df164c30885e90b9a16542f78625058e017428b851f0a3a235446b88d90836130c2be85a7047a234c45583f9117a016c17a831111920f542158495092e23441f6826e85d7232c46182ed117a2214400804b00ba0ff416184e10b9e17bc30782ea85db2004025805d07fa0b0c17688850a52230c02e83d111ae14741b086f107121b921e8c8c31002012c1e885ef0b2a27621e8c41d00ba0ff430786250b32167446985a707a210bc46884951379169e02e85170a3e235446c84c30aaa1432294c801009601741fe82c30a520bb61af860505d9169605780668a532004025852913b116660e985fc8afb017428b851f0a26130c46a45299002230c442805d084205f402582c30b2a164c2f786110c1e18942f4899111ae10742be8893079e0f4c1ea88d5119214a4261835b0a26139411e89b28afb0174210817d1002012c16188850b2a17bc307899111ae107446185170a3e235446c84c30a1a15544698801009616542f7860f0b390d3e3128643069d00162f785950b620012295c02b00d10bde20d82c705ed145646182c700ba221423d82f50836107c46b82550a3a091436e447b80ba016c4d688bd135e235217bc05b05ed0bce02d899285c7165428a842a84531d04031406b858e01aa047c053114d017646789c500b901ae17c82f280bb08a445e88c31002012446782e307ce235402e88d700d621fa02ec05d119e023c20882c705f2225a171c8c31002023c1718885045222f4120805910e2058c0248109119e104402e82f9087a125425584b311a6234420281c10892050c2e785ef0c6a11ea171c08f00ba0be41a288ce8453233c0478411058e017417c805b05e501ae114851b00d50b4e3268626811f023c4e288ce80d7058c12185e300d506ce3258598811f2004465852b117a2214467805d05fe23241f482c51186058c0d9805502120b0c17c84e10b8e1714326864b0afa16942c682d300c60b8c01e887f10aa033c047452b919e104c02e82f902f2110c1f488c905fe200225fc6530bd609e2177c24506b60b4c46a85a90982146c2f7864309f10b4e1ad887f11aa033c4d3405d919e0174169805b117a01644388801110a010c006801d002e230c25f852b0482058c0848411028617142e5864b0c6216342d68069000a))) (q (q (ReplayFast.packedGroup 6 0x107c06288f9075e21f2066c8bb00e2219c17c800312ba21241868951060a250c1858931017e00a4008804700c62124001895d061624c41828943061a254417c87e90fce163424980df01da0334195833907760f04170800f0651037e001895d12ca212402d805901bd03b6424800312ba0c144a182f90e05037e47c831910f903361b38363073102fe42487e90fce02b4057887d00b20ea4381834d06ce0d8c195839880e3000c4ae8011109201c417c830d060a0c2c4a8894312620cc418783d1079e0fc446f8967005a220445d822b019e17fc0914071909201c4022887d009223e402181d10c7d01c6001895d00e2237c1eb83e100222124034858f133a048c4898225110101c61f08011109201c443e804500d201c41fb887c80e300ec08783e10712250c163800312ba0044424807100b2009406680bf110603b429580690b1a124c1d984b906be037c45d452b9092011c45d44b980b2212405289950376107c25c43f79092011401d800312ba25942c682570926188c1fb88f9063307042fd430f861e0c621c4c965000625741fc801110920e2405683df0dc10e261c4803d007624c446f888100222124025853104ae14aa298c00312ba0f5400885c3006e244a25cc5fb11f10e26424804b12ca00441c4887d00a2183c2c983e100d10fde4b2800312ba0fe400881af02ea04bc1e783f3122610b428f896687c321241efc02b11010e264248389005a237c0d7888a8713000c4ae8849009625941fc801100d217bc2c643219092219c0148062863300f41c44229839e24c2047c2270641009e1f385310879000e0088965109218e400188670052009c0bc891311f2101418c808f10fa02bc0e082290281023e17c83df128601642d0835f011e22021efc2f910920c0c4a884b9018a172218cc9650632009a1d7c405005202bc2f1432187c2048a013c027075d0c7625c80cb0b91009e01388df063a0be4424800310ce00a431c801112ca02d4033858f1316073c30c8930839f0f8c16840279092000c4338011039e009c1fb841112860d144a88321075d009e1f5802712a212e42208027063b0c844a84027863a24c40e7802707d621240018867005218e40088341016a0cfc03386970b1e07e44c5843f05a20f7c4b4853112cd0c760e7802707d6000c433801112ca21242af831d12a202d42e686198626250c20183448b9b11040fc8694863b12e418e84408abf073c0018867002221241fb84110826250c47c834512a20c7431a4345805202d437041cf85f20eba0acc32508a1009e1f5812f025a003401388f90826055c0ac81cf00bf084c129402787d604bc01f8965080a24c400188670c72004442480270b1a124c0a081bb038221f402f8951067e02d418bc0c30d2d017e25c80c50405009e424802900d2018c17c82ff015e250c1a2887c800721243198003004e00b430c88de8007000c31984b9019218e400889651092017c47c8405062e163403482f90c1a250c208823b088221f41f581c111be17340a0431792ca101448980110c89017e48980030c6612e431c801112ca212420983c910fa1904034858d0b22187c07a805112860c5c2af84b100be110428b823d11be0f9c138822712cd190620982f90c1a111402f84411286145c46f83cf07ce12c44b3823d044e048c197c32f04e118e64248049008a23e41e4887c8bff17fc06b463392ca05e447c8405109201240bd88df1226000c25c80c9002219042e6c849005a173412b861580d20be42e4460d9092183417f803d126117261d48350800700444b28849000605ec0bc88df122623e40168405110222ec06782250c4e035c3d585ca863305e447c8405109201240bd88df005a244c008864a859b0b3408f400392a2212400188f9079221f405985c910920f2443e8045082600444b28615126200bc033858d0c3e01444a18319075d185601e83e9063e0f641c184428b93212417c8309060624c44a1803d07d20f644e4805b0c29000e008896510920124202863310fa02cc0e081410b92173445782570136000c031463392ca101442480491226004431986350c72250c1898931005e192e034858d0c8b124c320c627117518e60088545117516a60dd85a8868b01641a24635826a244c45d825504821b62319c84905f20c241818931128600f41f483d90c96016430ac36f0b41182e1f489308bc70704033874102810ebe2f1896880232124305863312ba00441d78867007618e2008c00d0022003c424861512620c2431a84b912a1185642486150c7118d617c815d10920bfc4a184110882244c1f5816911bd0ebe319895d004e0034424864510920f241d7887d0376011403780af00ca16340d9809a8c67193c424460b92ca212431988670c82194c31a88df05f2057442487e90fce244c0b188f90c16017c02d84b912860c0c4a846358c6a2122325c8491392157c498830912a1190642480290c82250c325887d008a02bc032858f0b1a15e40d98653109202bc03780450dba237c0af88f900b60ebc0dd809a8dbb2124014815d07d604bc0c980828da30c4c170464b90921b44325895c8da301640ae884902ce23e40e8864d883e055a320c8490c8221f4326865392ba193e0b789128c9b2124325c3c90c8b23e4321c1631225190601480af0c6118ce42486330c73237c31ac1691225) (ReplayFast.packedGroup 6 0x163430f85b0809706f40348848800f25740de80830122000c2388849005a03144a1804b060a001c02b88f900d200261eb802d0b1e16344ce84930012048c2fd8293030203d2003c95d018a250c0988867109206f4182802d1226001c2c7899d017d04c604185fd00050316041800300b20a040018417010601640358849005a06f406285c304ae001a062c0c512b9001e003806881eb0ffc02485fb04de050a008c1bd0106024400184711092089447c804901ea237c016813104e2016400880670b1e16344ce8493059a18fc433822912ba0ffc1eb80090bf6050c0918199032a09be106826e8453000c04182710262212411288f9009206f407a88df005a0044033858f131606b41898228859b000c0eb80828023000c04181d70006020c13882cd12a20bac0568059082e2654053849107420ac40088514859b020c02c8003109202d4140c5fd10cd09c6098884901ea237c01680030106089447c8049037a26ac4a180030106089447c840b037a1914489426f84f217640e3423f873a1452098c0830006212417c81ad12860c14098895c835b01641a74131800610344248303050209ba07ac003109203d409882f9069e250c182830312ba254420683eb09521102098c0f5000604c44a18417069e0ddc4ca40f5810601644a1884901ea257418281318006020c11288f9117606f42a2891281eb000c041822511f201644a188bb001a06f41f58131043e244c27082410b9603d41388517035a18820dec0830006057411281bd11f1089602b85a6837b190c42440cd815a1722041c0cd11f2212443e8045110200ac4898163010602b403180dd117503a601d812e81bb16341d984930b1e04243138241019e0ed409e859d01b9020e30288811092244c06688f902c600ac43e804505a20eb407489510166018c2c7858d133a124c0a081bb021e08140c98083044a237a087c6010005020e42488810056033447c891302c621f402280b300c6163c2bc8193035e219c037808281d30b441d883ad1102212448980cd11f2058c015810910fa0114175810f00d216642c7858d037606f44ce8493040e08140a18193047e089446f81af024a219c03780af05e203a406984bf0d3e17c415d4225844a047a087c88105d60b441e788491226033447c8163005621f400182f9021e2574206830f0882163c2c6817b133a124c46f82e9044a06ec166410f85f20f3c1ea83d707a624c446f810f12cd0b4644088491226033447c8163005621f402282e312a20bac172895d0622018c03480af0616219c49883a905a10c4606688f905ca2574424891310fa01142c6849300bb017445d42e585c6254444082eb1092244c06688f902c600ac43e830f0b1e16344ce849305ca06ec174430f9092011430a42e9819a23e4424816310fa011417442eb895e000a171c8811092244c06688f902c600ac43e8045000602cc03182570c460b8c24a84ab12ba0ffc186842a85c70b8c4ae8849110200ac06688f91226058c43e80450166018c2c684930b1e267417281bb05d304f412088ba85cb081c102817b0326187446f42e39092220401580cd11f2244c0b1887d008a02cc03182570c461634249858f133a0ffc0b5830d0bf6050c46f842d0376081c102825f04c6049434f42d186360d4a06fc3f501bd0a06254895084e7131410e4027804e25a2115c3f5007e0b920d6c4a712d103360018849019a06b42558652835b000c0e98419077a000c0e9841902ba055c006815502ba212400187e90fce244c0b488df025e04c40d681a704260a24155849081331f0c1748099076e179a066c00303a6106443e80cd12ba26d40bc84ab001a016c0aa894304de08ac2c7858d0b22267430f80f50502188428b84910556244c11e8849008a094c1398213056604c410088df032600b42e7861c8503000c25583bc84df212417c82ff0c161102066c003083221f442480cd04560be418282eb128508ae424804500e2219c11588df005a01a2115c84902ea06bc01d812f07ea09bc49840cd8006074c20c884910fa01142c6861f019a237c0ba815700b6250c18285b0819b163c4ce80c5922602fe0b588808007000c45d4071805201142d2401181860afc1034007800e0002001c0cd109201c443380290022011c03480bf11be212402380cd00e2219c4b2800312ba0fe4008858f04ae262c31180c512a20d14076803312860f3c1e9893112ce00fc188835b07b1031612b8623017e237c1158495018908ae0668965000625741fc8011085616bc1e783d31262259c18d810f86b6037e01f83d8818b163430f84931092011c066807110ce00444b280c510fa01441d7894311f2037c2bd40c58b1e262c06283a9000625741a8810f06361842087c0cd109201c44338029050102fe4248047019a01c4433802912ca000c4ae83f900220f5c0768951017e250c087842b092a25a4115858f0b1a262c30f805110fa03141d3828186a20c6c168893084570044066884900e2219c023802900d1043e0238029050103b601483f9016a126c1718066817f000c4ae83d7019a21240388867005225941fc8011062a03b405680bf12620ea41a884950c5103b618a800312ba0f5c4248047019a01c4433802912ca0fe400880670b1a095c249862301be10ac24a8969074e0334038886700222594424833906a2)) (q (ReplayFast.packedGroup 6 0xb0e07a827703850b0613186da8373121c0dc42878b2e015c03740f787760ef2062c0c501ed04fe249813e813b0274012428583660412115c6630cca0f32112c33d06360cea0c8c28903220e620d6c5090359064619283270321074e1b88768839f024c07841b7836e1c6a0dcc3fb020906de04986c4836b01cc0c841b387460ac40ad41b189160f320d6c507079906860c681588157140c0558503059905ee244815882d7036c0774143850606e2099c117034103260e385d70be101762408485079900ce064803280ab015402e40ed858e0bba073c41306f5019e1f78066807f00fc304405b80b6168a072c03f0a8d037614f84dd046d033e0a38888818f0e4c1ae40c3851e0ad2060c21712ed02ae1d182b102b606b403740a187460ac428a409b8552094204cc46d131901c628084fc80df0ac42ef4067807606dc099406587da0c52028c44b082e1232022c4d508f5007600e886a805300ec0144033836a0ccc046402987de06dc0974011882a123a004c1b10449000600087dd01c6032c1d48105057e1faa000c7cd00020b1400487b9007a019401987cb0f6a014400887bd008a02cc01487c7005a1f143df80dd00c501963e687b50fae0c0c00887bd016600a43e3802d01c605a437083fd0806102c3f187e50f9605e40e986b90daa0254032403381ca039c088805b0049000601487c70fa20f8c01980ad0f6a0c2402887bf00021f32028c02900ce1f1a019c3410fa200443de80290f8e00243dc803303261ed40598309008a0144033c1690f9901461f180390dc61872008c0290f8e00243dc834101ce038c06080330326014402c801101421f440dd81d703a200e41f187e50f9610143da815f00920c8430e405180121ee406080290f8e26143da80570f96057c3eb840b00aa00243dc80c10f6a0c0c07185a9014d004600487b9007a0b141a080c1006600a43e380e501ce038c02c80a1004a0c440eb81d103c6077c3f287cb00221f8c0b0849b0cbd00ce1cb80e7011a022401e8336805300243dc803b01ce06bc0638088801301443de8009005201c43e5400980121ed41a0839700ee0cec17c830907a21f42014c7b505ea00243da80b500a21ef41a0839700ee0cec01487e302f60c5a014c7b5016a00a402480670b1e262c0048341072e01dc19d80330fa20f441c0822a80131ed401480b500a21f1c03787e3061a05b41eb80990f960124076800900cd026602887bd00e30744055406f8f8e01bc3e8807107d20b143da8341072e01dc19d8391050a0e5417c830302860b8405487d7050e0034009841109ea0d6c26340718f6a02d402887bd06820e5c03b833b063e030c352406f8f6a00a405a80510f7a0c240e786030792164c3e5804902be019a028c7b5019e00a402280b100de0d041cb807706761f3403887e50132014404d816b02de1f8c0d987d106120b020d9c3d105f20c4c31887d682d70d041cb807706761ba204dc7c702d21ba204cc17502f21f1c19887e280e31f340678029016201bc03b814300ca05740ba817900e21f1c3f1858f133a05ac3df406583a601141a287d70f8a0b0c032858f0b1a187c0d9809880a3181c2cd8045013606ec1a287d706060142067c7cb019e0bd60b187cc819f1f2c02280b100de01dc1a787e5028601c43a080ce82870d041cb833b05f20c0c18683090fae1f8c3e883e90da202a400682f509560dbc29740cf80de01143e587c5021200a4038858f06a2050c1da82f1019e1efa1a8c2410f990d3e0e084050b550d361c28375115102ae07380e300ae02aa1a2c05b0c990cc618683d702da03b2197c0e302090cae2b0847a8583262c16043218cb2050218cc58f00c50c5622587c08623039407383c4861f0a7c2c1424b84960ae4175c5e10be90ba629f844d07310b96230845907990b8e26884db079909d61e183bb09c90696231833c8343069413a81a085a3248441982ff1265059e40188db02ce22fa166c14704a90a062b4848704e30abc24b426f856e095e4b6855084630a6c4c641c5826e0712114c293023209ac118422587de04ba10cc219038d04b61f7812c843316ec2ed41db8302068a0dec5570ab906b61128254833311d42a94195842608da0bbc5e10b7100de2788551006e1482068c21906b20342098c58b0c91043e277855081eb04dc12640cd89e2109429040bf88ca2632041c6570aa101ae20d88a8809713c427b87a4806f161c32a402f89ee1542015c4f10aa1009e1f9812c80230fa44ea4007811e089c1974001806e16fc0004003922600bc00883e1000600ac2958007081a06f442480690b1e26740478967021e009a017c01107c2000c041802b035a250c2958007081a06f4424860d05fe0c0c49889510952225429a891312ce023c2e18257019a0c82008c003010600ac0d68943000e1034424801105fe0c0c4988951095214dc44a4011800e004446f89130006020c01581ad128605dc47c83e10a5606f4025858d092600ba015c007063e00aa02ec40b028100be27088ba8057001c00882f9109224c4017817b11be0f8c01585c50b1d00ae295804a800f0044424800711be00ac02480f48057001c46f80bf128625740018417010601640358849110200ac025858d092600440ba891300ba23e205fc84907be02fa07ac17511f1031602b81da817f21244ae83050096) (ReplayFast.packedGroup 6 0xa4415d85f303120aec2f985d50be219440cc818a807700240088793013e00ec01fc2910576049c2f9403b85220a7c06b8463080e15ac26e82bb0be2194400e8213019e0a7c10982bb046a0a9c231840709b614e4097803f007606941cb828902fe04cc383409f80120a443c982bb0be6049c004829100220aec3c9829f01ae118c203856b09ba134404f80c5042617cc2ea85f10b6a0a7c29c854d0316073c363809b05520534129850d06ca0da40718190818b0a7c231840709ba132406b856b05220aec2fa85870be617542f8874b0316031413184f10a45027e00480ad03fd00263c9800909ae25f43bc4079853e065200ec79b0aa213c43a540098f2614e400482f70f260a7c0048213046a049411b84db09a214e4056801c801301e40ef80790f260a7c29c80110a9a02b4160832f057a17d42c381e30aea026408282ad12ee002411c84c90f021d0c3c180cd0dd5002614f8129001208cc23c40798f2600442a6807903ea15d414f8125046a02643a1820b013e098c3c1409f8e320af42f882910afe19443c184bf09e2027c2a7407980f21e4c00880ad040e05ec3a1897d09ba1d2a0bdc2c1057a17c4328817b00561c820bdc2c1057a17c42bf8651053e06a40bd82350472082c26e80f5035f13c43cd417b822e0b0415e85f10ca217dc2c281a9026e05c40bd80b3035e217425d885a835300ac37a40798f2600440568207058201dc23280790e8e1c6c15e81170bee16140bd80af0dda04dc0b8417b8be21bb419981be8287116c0ac413380fe17c42f984bf0baa082c0994079853a050c11a401180221e4c03c84d700e61c4c06e81578be6047e14782ba81bb01fc14f85d5023d01e6008879300e601e2060c29f046d01e626b897d0f0901ce2b0805789ae0a7c23d403587061e72008c1b500f2084c008879301ba1e7c109829f015a041415380e301360a240ec806e802301e41098035036a030406e879f015a015c109829f020a0aac07183fb01420a24227801080af02b42ba81050556084c14f80ad01c6026c144806f00e6015a060c079042606d405687b10e460aac148832f038a0aec14e85f1051216d42eb817f02ad01e60da803500f2030404e817b061e1e7c04e82af053e267c1fd80a10916075c2a18513042e134411b417b815a1ec4157810502930c6c1fd409d85c20272099c2ef033902762bb82bd0be6049c14f8575015a08240a4809d0a8208da093c5d5053e1dec0998704813b0a7c15780ad065e25fc0a4854108ba11a411c8215042e0a0c197812702ea041415783a312f60f3404e848b03b9052614f82af015a0cbc0a48289039a01bc0824149853e101c1978283046605ec082829f055e25fc1d1897b05c6122c0a481b3081e05f20c4c5d5053e1c343cc813380fe04ca060c29d036a00d403c8189018202643c280ad065e0abc4bb8217020a0c5c1fd40c1836a00d403c80ad0f620abc082832f018209c20c4c575055e15dc14e80ad03be0b04197897f0352062426e82f50472002420341898f360af42fa8587015a1dec0c4897d08da13240bd86ef0d1e10941718521091613a414241a98f0225f426e879880f300d403c80ad040903163878181018a1e6a0c5c29f0df601fc38f813389ba047e203823908a604ca062c4bf0416037203ec2b107460a1a03cc035036a0a7403c87b10aea02643c24079815a04140c5812502ba06e414e8079061e02643bd407981c60ac41fd80a1082a0e8c06282910ea61a4434987ad0e46098c15b85f111ca01e442e81a9042e1e74008851306aa0ba203cc139118e0a740c9821f00ee01e403e811f0b7a156c10884bf02fe18b20c3c18708e6071a0dcc5770ef225f426e8788831702b41034035836a02b401a8213068a062c0dc87b1053e041407181cb013506d629d85390f61062e1a280350426062c1a78539053e03743cf80ad020a0aac07183fb051201bc23f81b4869f062c01a8213052207120c5c345006a084c056829d031614e4232847903ea134426d801c83170a7401a8213015a062c3d84345806a084c1a2879285ef02b417b434581ba158c3cf41c58f621c8c3888181057617c42da85d702af073c366809b00de04d404881c2803b0414071809b05520a24129841d031a00740ab4035806a07143c9829f01ae1e140dcc0ad037107161a2835281af118c4c6403581ae00d43a987550ac60c3c3a540d78f5e1eb42b1830f0f3500d60568263069e0af42f885f30b66175401a810506a60fec2528793053e263201ac5d7092a087c14883530ac61c8c388818100fe067407581a307ba12fc01a821101ae1eac31585c108aa048c22481c486a71ec43c2829f08c61e7c1a8c4dd080d0d3e13180ad069e0cbc082829d03ea0d4405f87b086a31f3c15883a307f625fc23f8483018a1294472835108f21a0417143518dee04dc391434f8f2a0d162b18792866f11c427481b2866713c43c84331833a045c11c4321890e0fea18dc1d70bbd09c61d182af0aee09c418bc0a10916075c2a1851285ef0cbc17b43158a7e0634144431386e21e8a188c4ad01410b0e06d82b512e203ba0dfc57f0bae04dc13082c2813f09dc0df824c813b027c04e42f5825208e2177c1170469062e08282ab0a76038c04d828900de062c02bc05701490b863c882630e8d0b0617082c10de90b8613682610ea1)))) (q (q (q (ReplayFast.packedGroup 6 0x117c23581ac819b13240a340a580de0244066401f80de024401f82950746038c29d897d099225ec15d811d0be217d42eb85870f3609a40a380cc803309cc00f80190149051e2748522825304543b0411d80de25f42368099056214ec071897f09b2047412a814b02ea191a08ec555034206b2066c1b3019a095208ac01103e21bb2066c13508e20722023c0cd0e5a011c39340cd819a011c08e40cd8ed6097c39f405180a204a205cc3c707961232034c0690dd902de14882ba80d301a400880ad03e20412034c6ed01ce03ec034857503ea0042034c01100cf1e4c150814c80230044383404988c610ba008c6ed031602b40088104808f096c13187388023045403380110f260024066815b01061584399814900fe051c14b82bd0be616cc07580d301aa1d1c10681570216060c0378091017202dc0d182f90cfe01a402480470495056e033818b0022039c0f48574823b09a43a84115831602b4082801103d200443c980cd022a00fc08e4147852e16042fb82ba823b01fc00487330f2209a415e85f70b021e24037809101720e040d14115852e1e5415d85f10ca2154427482cc819b062c3b040678dda062c05681050022019c07380cd03161e443ca8761052e0aec2f8865102b61542033c0670ef1026e134879080cf062c05681050022062c0a3807f0f260024340873300ce026c166811504fa06c43c8811b84d21d82033c733028e06ec11e885d11ca026c44e827d00a6263409e8067066a171c46388ff1316047408d82d48363141404941a988a61324203418b8022079437640118e0e062c0568011020905be23484d3085d0076155801c8127263423d845d08d217b2008c793053600442b880d703161c6c0048731030205bc2db81cf03f61aea008c07f052e1e4c14d818b001206c435f87370e2a024c0c080110e7a159c0d481b50ba6076a0d8c71b031606dc0c0816f0b6e03c4362418b8e0e062c38d419f84fa094a0c5c00903161cca0cac4d5085d062e0c5818102af05bc0ab418b81f61d8201fc561007d05be03f816e82ef130c13a850e82df0a5c2d985d504f203ac0b4c2210339054e0568152829309a412d875082770d641ab821c826709ac3c8412f89560fea073c3830f11036e06d824f02ee03ba067c0090e6503361568148813f027c39382670e7d027e12e82610e59022e01080130115020e2b1832080af015c094875480af01443d784f30f45014627884f70f4100de42d8811015e21ca014c28f033d008e24481b08013033400487930ace1e4c1878788801300240f28028802b008c00a8088805304bc0048793053e0a940148057042606e4028823709a2136c2a0809f08ba00dc03f8082806f00241528793053e04bc10982370a8214e402b87bb006d027e09d846f0f76062a041c22b02a2031202bc213013d01463c982bf046100de0e580c480530afc0144033853e0d42014c7950f260a7c02b877908f613244c6812f006e01fc3c980fb00ae0a7c028898d019e217400480330052243c46380b310ea065404140cf8f26015c14f8051131a0c3c06786ef02de058c43280e710b1033e02b8793053e06e40288779131a11a401486ed02de058c0b480cf02662372028c79500ae1e4c14f812f037a263423d84c9006e01fc3f8812f01f606e43c9830f00ae06fc04881bd053e2634229846900120a940198335013e0a0c0e181dd08e201442518323034602f42ca863b093a1e620e1c4b102660c8c0d1883c837f02dc2cf85b501e21b1a01bc4670dfe1b4c387842504ca00da0dec793061e1dea02bc7930ada015a0dcc1ed0011031e063833c83471e3c1a18770832b057c0e888e4832317e42a9418b8a7e273a041c0830db504ee03f870481d302440e1824704f1027e01d80e9046900ee11a83f3046d00460498011039d002601d8191013e002414f813b03450026004809f80760a7c0c8871b013e04ee14b807f0302062c11b820b097d027e09d809f0e3604bc386803b0ace1c4c04e86bc827700ec14f819108f5027e01d829f0ae20c3c0ca403b813e00ea09cc13b027206f20d2c181033900ee3b682990e4603ec01d418b852e174c198403b8322062c11b820b03020a5c13c85b7007500260048716834704bc00487008323033407d879303221c6c0d286c50ace060414c80930352174c14b807f034606d6229898c835316d407841a58e36137414c81a50d8e1e6404e879e834b15c40cac0d70ef50646097870680d30e34034418b825e1c420c4c4830ab1050e23f814282f702d43f94125881a0492097c0cd03c204ba0adc4f10e8d04be07d812f0f26159c14e814d81321de2097c2bf0f260a7404c86c30f260a7404c81f7025e1e1404e8793053a02643c04133882610fa097c793053a026438c408381061aea094c75109de1d32093c2fd10510496207815a81071bd437c84f10105037601780db1131033e472880b02d22302066c09f0ec103161098250813f0acc004409d88ea073c3098552807f140c050403b839e1b3200ec50b02b5004623a8218801300243c9803f00120a44008879300760aec04f829f0a721534056801d04260a9c11b84d709a2136c2ba898d065e1174144817f026608ac0a88888803b00241488793057617cc00e84d701ba1c1a00ec01100120a4401d8793057617c4328809f0a720274187801c813f) (ReplayFast.packedGroup 6 0x74404940cb812a1c6a049c819006a05b40b2881705e60d844074035902a032c408849b0e36149c111803480530ad42f985dd0baa16cc05680eb005201ec040810b03a21fda011c2af0ac205bc074809304fa04c4011818f010904c62b084cd03a903a61e0848b01d100a601481a9045102de2f885b50f1a05ac3a34027804e04c439c406585561584281832b016e139c032898c83b31174234816683330a3c0cc879483af03e436241cb851e1b2c03386c882c302742b181b5025e11840e58160804f009c13486f483a306dc18c41cd84c6068a0e5c1670bd104c613686d68213109409840138776120c0094029851a046401482770459014e029810882cb0eac0b2410988120422094c3dd025100761cf801c838f0efc223418d85ae0c8a0a1c18d028504ee25d813a838b15ac00c41c3862206ca0a3c2d10146051c48c40af907a21ec057886282d31e341bf8786829f053c2e840e980e203a2070c5d5051a06040b480348017038444f800a837f1e9c025874e8317127c19b85208213062c084400b8316002a0dec18b0c2d06e60c58972836f062c17840c98302032406140f5841a03d20ccc96f033102fe2b180be80b3106c02c41b5825e10ba032c06504a901664ca805900dd06c62e88259035b086c01141ab823205ca0d3c47b085e09f4234845d02ce004c29e802283470a44161409d88fe02720d0c577002105b62aa816c8317062c33f41958562150a0c5c37f0cf1061e01e8974830715a4454806b0305061616f82dd001a186a0c1c483029905f6157827d04fe09642aa81dc81e7002435a4013802603ca0b6c01302f901d600980748127004c04940238026008a0b3c013030d01c6009807080bb004c02e416180260612097c013030502160098084804b004c01241278a36062a089c0531395044625b812e8173059c05c88f702be20fa05cc16d02c22022009c67d0202004c343401b855e006a009c0130cb502de27f821b04a5028e1838126813b158c0ca402b8ac6035a009c67d0206004c337401b873a125a009c0130036006433940138026006c1878676802702b400d8013070e1a14330866b04d201fc42e401b8ae619bc2b786830aca03f42b783870cba1a14344809d016e199c2f8802b0035022e1ce82808043095c043401b815a0444089801b004202e405181dd054e19b2044c25b0579004e009802101120064045419588b2065424b838f131a09fc228419584f62632079c18701e5063e0c780cc8317023c26085bd0c7a13e20bec415131a112c0be412d80b21c0a049c12d0125008e0968022830f04b40d64071825a01c2032c12d00c90176096805c830b04b41724183825a133a0bec12d0969021609683cc804b04b40124075825a021403a41758eba1e14398877d019e1e0a0b2c2550aaa14b42ba412d825a1a020b1c26d0579056e00c853312f904b61c2812d0ce105662b580d682af15d400c414d873a14a2015c65100550436180810c8297052c0a689630a3624420a6c5190a3e245a0a5c91512d614744b0414984b60a341614147860a207205fc2a1017d04c60988526828b15d400840db841a097c27980da827712bc1fd413984c20ad2099c4050c4d04b609982c705920b2c09683ab074a0bec3ec87db073104ce16283ab074a1f543e9897a824f0c2c093410d861a206a085c10b021a09e2096c3a907560e943ef87e112f504ae09586f50f52109c3bb412b82561bcc21186e682571094214877480db058c03641098212130412483b902ca0512031c15d00c504a624c84490336115a092c23d0a9104760028959044e243a071c46301c504562318563085d043e14d857101ad03a6157855881cb104445440e38ad60652067c28d04d2019a066c45d02b1031e23484d9080d00b60168004814b09ec129409f87d2027a00bc017001a022204fc03d07b102661f88988811b0fa41ec408785220ae203ac087004901a61e183bb09bd019e2fc810e808b027c36d86d704b61b7a007c00f001a028a013c26704d61daa008c06700210056013812d025603940634011819e005403480ad041201a43838011001204643c9829b00ea04cc463401580d202b4104870700d2004400481190f260a6c0228075002a231c12e874a802b004408c8009053601d4056820300fe005203ac027025a11e200ac29b054614e43e4885712fe023400a829b0362024c0a8825480d30574008403f851a0a3c37e403583020a4c13c401985420262008c6ed0022077c00c86ec803f00d42bb401980220064150879280330454056810500121ccc03487930022045400482950252007c00c803f008e1d0c3c182b50bea161c3bd80a505620e8c037853b01c6148c26484070356117c144813b073201d419440a589e601f61b8877c807f1584022877a80330044034811503ea1e4c094801f052a002404c897d0ac2132415d80470be217cc2fa85d70bba161c00c871f0f321d2c106822f01a603540378091030e0ac4346868b0f361324071853b0a4613a427680e9036605fc0c28471051207242628139079e139200cc129002201a43c9801f0012038c1d1853b12f625f403e82b112fe02b4037801905120c540d384cf024a05f200fc0ad003e19a438c811d0e3d007e01f8295056214ec071897f015a007c3c1867504d20ad42f885f50bae161c05280cd080e)) (q (ReplayFast.packedGroup 6 0xba04cc301005d025e17f802e810f0bec017408585ce00ba03bc30d005d0196211802e809b0c7c026404f809e0272022c045001501862b4814c80bb0044355404d86fe02a201bc037009a05ec429405784ea0ce2005c00b00f9009e01386a8809b02cc05887ec808b0a7c01fc56f01ad00d61918097005f1dc41bf876e8053037c11a402187061e7a00ac29505221cb2004c7790f1e02943c980650012043c4cf400988c6043c0568009008a026c00a80290ad607140ac816f0042012413d827f099a1e7c0ff805d031e021421884bd06820d1c377803f056a17dc2c285810be215fc3a5877300c202ec05e80910a8607740b48135083a13dc0b88003049a066c10686fc805300bc04180bf005100be004810f002a026c022802f03c625f4377817704ea1d2c0aa871f026e021c471402f808a00fc15a85f10ca21e7c0438550802b026c0878009008a118c071804d06e205a402b8511000600bc01f8381002a0ad446285f10e0e1dc40cb84bf006a018440b402f821e01140f182bd0be219443a3802f0e7a1c9404c86f880cb1e4c052878f0ef2019403b4087810e1d2a032c1e900c9026e0878760807f00fc14a872c80cb039c0fa8029821e02b404080090052158c03283fb014204543b2827508e2130c289819501221c7c0648708805302b4040876100120af401f85f301361cf439280290e25026e004803f0e8e026c3c84077814a02b43c7879300ee1de2060c0f30e7502de07d86cc814b1e4c00586aa81470a34014c07f0051012e3d9804b0ead00962778024813b1014176409b89e209ba04cc28d02720bac07a4097812e051c051810c812f051c04b830905f620aa04bc81f0606246a04ac0ed0a960532049c71b03da022438d81eb0d55022615f8010810f06bc3cf408180fa1e443b082690e6501f600486aa80f70abc11f407982020062015c1010015009e013802a80ef043c082407588260952015c02b0d6d01ce21a8347031901c613e80a480cb118c02640638a160b3202fc02f12da0222028c96312820d8445c4047916e0d8449e4041837a18bc23e403b89de13dc3944033847201041ad8098805713cc351402789de13dc350402589e61d6a011c77f09e61d1200cc7930017002c0fc800b0032056c3bc401981fe00642a6800b02ae1de200cc0250046002c3bc80190ac21e52011c79100160a843bc8027001625f426481f30f1e1bb40b1826d0211002e011800b0ef2118c0198788804f00ac3ca400b81ce002a012c0ff0ec100862b58463085e133406b827b02de027403881890109002e07f800b0e0a008c1a5870100421c4c013803a8043017c384400b8e6603fc07c87890042002c360873f0ed6036c0e940218016011c3c480210ea21b2c0d183710f4100863c4800b00460094023806300420dc402840638696017c3aa86cf039a0c4a02fc4630ac6027401581b504f6120c2ac840f097900963a187830d86036c03e400b81f2008c005805f0016008c03180650016008c3c4826900e6118c0128371039500961a582690526021c01081910be213a423885b501a203c40128091029e1c6a039c0230f12004c1b8817480cb002c0118789002607bc392400b8f22046c3c487610046004c3ca8181047a0a4c03380c30be217cc2da84bf0216083c362829301e200a40778097012a0204005406383de1c5a02fc1ef0e4101362b1809d01420fec20a81b48027158c04e801302c1009603a802480771bf438780cf0e1500d636b820d0db5008e07f876100461e3a013c3710e11008e383802303ad009619f833b05b60c9c0124023804e00d4011803b023e17c42da8651009a154427486250f1a03743a3404d8f4605ac3aa82a70426189406280c102a2135c1bc403b806a008c399803b0f1a033c073879080771ccc02f82a70566047c2fb85f50b0a161c3cf81e70df2099c1c18575009a00ea02fc7a30e7a05243aa403b8f5e1be42938119099205cc23d81350bc900d601181990e3500a62d980e101d5008e011802786e21e22011c023016e047a011c7790522008c03c84dd053e17ac08b8213007601cc155805f02da07640b38325019a05fc08f85f30baa0e2c0ce80770449008e3bc8029004600d40f382b3004d00d60148291056a17c42da80f10bea161c2fb8585006a1ccc048877900c609fc0f3827d00460aac37a81190f3601340b9813502fa09640ee81a70a1212240974063812209f43bc82ab00c6109408c852702e6132409a817d04b20764217406383ce1bb201ac291056a17c42da80f101221ccc14882b50bea161c2fb85850ef200a401a81e700460aac37a81190f36031c0268173026a06c40b6818f02cd00d60f382ab006a1bb421281190a4e05cc2648135080e174412c8469035901361c0812a806b14240b681d9031e101c264812f0a4e1094377402980520aac01a809b0e6500a61558029006b140c0cf806480531ccc14882b50be216d40778291056a17c42da879101e20acc14882b5005201342f9878904fa17d42c385f70b0a018c06a80d3019619ec155825104a60e0409a80350dda04ac0d54035809a02b40ae81d1006a155440c40638be616cc075807b0102042c3c680d9036e163c05687f700c60802014c2b305220ad42f985f50b0e17c42da878d0f2203c4077804d01b200a406a867b0196080402680ad02ba) (ReplayFast.packedGroup 6 0x200c1eb87ff06d6000c1b1805900ea0d7c3db842100020cb43f789990062202405c81130b8e2674091821f00c6211c4d6805680c71464047405f80b62024006805f06b6211c09687f501da152c3ff8003108a092428c81c10e92018c38e40938126025e02e8061001b01ec38183bb001902560308184812701dc0088922803f007c4178077127502464a080771061023e26080aa8117103400240898ff61fe405087fc802b1e5c3b182690e69002600a8008810f021c004404d809a002201fc03f0011020e04a800881030534004407f8306002203ec08b001101ee1a6800880eb0e6c004406d86da0022030c37f0011017e1be800880bb0dd4004405986e6002202ac3850011014e2b78008809f15a4004404b82060022021c0fd001100e61a48008805b0e1c0044021804200b441d80a1108100b601780b112950086496882500ee249a00fc099013a20ea009c3ab001100461d48008800b1114002843c80130024052400b9096254c04d89448013002c03f800b092a267c0098008801702243b080110566007c3c780ad05660044005856101020af42fa858702a6004c3a387910f120dc40b484f307020302005c2b3002215d4010800b0566054c00980110aea1ccc3a3805f02d20dbc3c4401b888a001400c80750879006622280051305005e02c8092802b20c41c3837506fe0ea449e807700b2250406f808d020200f442f80b5119a01dc4a083e90d52005400b844303ea1a740cd84b31289005e03b894107d210cc207840d01762524030869909de1a6a00ac3e9059e260c2068949029a1ab427786b08027004c07d8018802703ec07c86ab01ce020403e8015028a1e241b8801302d1001e4b78550800b05e400d83eb010602f400283e907ca0f9c21b843b0776057400389071246253c4768039011e16f42498017047620d443b806d009e02dc0014017810602f41f2800707d210ec0484007803602f404183eb07d20f9c21b843b00a618dc07b85550376001c02a807b02ba012c05f85bd0486102409f4007886e014c07b81bb0c6e153400d855507d6020c05e800507d20f9c21d83bb079e05740728339005a0d7c021807903be001c02e85c70b9626742be81210246005c485889b121a1024260824909f5001e47088f1111a23cc28d8245000d017609e81410812243412088b480a70fac04180bd000a0fa41f3843b07760f3c0ae805d0476039419c802d06be01e40298097009e21cc43c813310dd025e47088f111de223407688f308020914093404f809e20dc484806d01da2552029c5c7133a18740c981230242005c48588e1121221cc44d84490382014c076890c802f089c00b886080bb0fac04183e907ce10ec0ae805d0b8e2674025405d81060fa421d815d00f6015402e8937080a189c452405d89c21fec04b88a0803701e404180bd07d210dc21d805d00362664049c0a31251006e05e8083086e10ec21c815d003501ee049880680970014016804b011e015647d8901012e204200dc3eb000a0fa41f383cf125223d408e8039024616f424980c300f6006c07b81bb00aa03b449e401b80360fec4ab80a7009e21ea061c49307ce25641f2895307d6001408383bb079e16b44ab84050892013c0dc887b098208ec4ad893d024a071a05ec43b063902de2aa86368157102405b40918122248a049c8e7012e23a2048c935012e20d203dc14d00f603da041c43701060eec04983e9086e020c3c7843b0121024e1a6878e81230eac02c408781620eac4254083887602cc052843b016604041f283e70d5e0eac2174073925220f4017894c80df01cc03780b10142204a039c8fb102200bc482406f901a01dc47e4067916602c4451406592ae21344af809b01ca251a031c06b0a96174202cc059010e026c4134059906202c448f404b809624e441c8097124900b6002802d00722072025c04b123a026c411404b8162024a020c04b037d007648688170136240a00cc7790ec201bc00c86ab010201643c782bd0bee16240338083008200740318471093e0ddc095404182d201bc3b080190d5601f402c8081057a019c04181bb0bea161c2fb85890f1e15343c8867b0e6601cc03280c1017a127c20084eb0a4e112426580408107020c3c7406780321aac02c878f00ce020e03980b280cf006402c806f0d560684033897d09921e3c04087610e360af42fa85870bee16242f885b5039e1e44362818b00ca01ce1c0878880cf01bc00c80810ec21aac03e806680b31d8400c86ab00fa01bc040808300b2019e38d870700ce1cca02cc01900de04140398143022204ec0e1850b02ce016401a82d9071501ce0a181c30a16059c02c807281070064041810480df01bc1c1876480df01e40558503020a01bc0d98255012211c409a8291057617c42eb81c907061c7a055c07901560412060c0650a49020e0418792814720f404b893c80cf030c05185f28027125400487610f221e4c03380130f2902fe493893b012e20ea049c82d010e20e2025c04b012613bc3ac40b7822609241ed400d801a0f62049c4f3009501fe05f810f03fa03040fb80bf021e1c4414981fb0dee0464049807f034a174c2da81cf016d02fe0818778817b02cc03284a08177026c4e48443119a104c0af88ea805f0c2c01740b3868600ba058c309005d0286183802e813b0c14017409b8606))) (q (q (ReplayFast.packedGroup 4 0x17403080550022004c0008009000601ac03f80068007000c01a4009809a00c2003c055012a017402d816904aa00842778022800702a400140018002004c03c805500ba0074024800701ca01ac0a540078026004400380550012256404d884e800f010c02a80610022004c0018017011a003c01e80df0472012c28b86b30ece00dc28d80070029009602a805d012e03940358020800f0a44003401d8002007401c851700ba0184034837900aa22a4271801302d2005c06f818712ea00cc0148071004a00ae4a4895b0136214200ec05500c2017400080390a2e043c01f804500a609f413d828b04ea22a41bc802b0086094c00b851704ea0de4454818712ea003c01d801d006e009a01dc1690ebe145c13182690e5600ec00340018072010c03c805500ba013c041801700c2015406f807d014e013c02e808302d2153424a8003084212ac259808d000200f40048065010a11243538477015e18bc04d82d30fe204a4402405181620284421401f803e252c420809b127d011e0098002805f0224033802f00ee2282018c0e5002d000e01880910006026c4214031929a24f404e883c8017014400f804700070264048400180020044009800a8003004c0008011010e254a000c097000224ac208807a8003024c410805f00da061402f806d01be) (ReplayFast.packedGroup 2 0x14003807300b60954016800d005e01bc00580090a3a0144497400b848a003403740098d4202cc3ab4007800a01740b48011002601540054005802201e4009804300aa0004016806100ba006c0018005004e01040598017011a027c00780ae800b0064045808080071044002400180c20004016878a8003)) (q (ReplayFast.packedGroup 1 0x6402340038022004c02a8001005a018402e8005000e000c015400780220084006801e800b017402a8061000e0034000805d00c2015400980790022) (ReplayFast.packedGroup 0 0x22000c274802500aa0044000802d0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16093 : (runProg 6 (evenMask 217) (s16093,get4 s16093 0) p16093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h39 h46 h64 h76 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6798 u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u88 Z1249 88),(R u49 Z2586 49),Z3637⟩,⟨⟨(R u14 Z264 14),(R Z7285 u74 74),(R u14 Z264 14),(R u14 Z264 14)⟩,(R u93 Z1489 93),Z2817,(R (R (R Z4632 u39 39) u48 48) u103 103)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z7697 u92 92),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z1824,Z3030,(R Z5459 u48 48)⟩,⟨(R u29 Z1044 29),(R u108 (R u76 Z2283 76) 108),Z3323,(R (R Z5807 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6843 u68 68),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1315,Z2628,Z3797⟩,⟨⟨Z347,(R Z7354 u75 75),Z347,Z347⟩,(R u93 Z1535 93),(R (R Z2866 u24 24) u64 64),Z4846⟩,⟨⟨Z906,Z7742,Z906,Z906⟩,(R u108 Z1861 108),(R Z3074 u64 64),(R Z5578 u48 48)⟩,⟨(R Z1118 u24 24),(R u109 Z2421 109),Z3395,(R Z5854 u48 48)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z6872 u68 68),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,Z1368,Z2677,Z3855⟩,⟨⟨(R u88 Z382 88),(R Z7500 u64 64),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2895 49),(R Z5263 u48 48)⟩,⟨⟨Z959,(R Z7786 u64 64),Z959,Z959⟩,Z2030,Z3195,Z5669⟩,⟨Z1167,(R u113 Z2511 113),Z3493,(R Z6242 u75 75)⟩⟩,⟨⟨⟨Z160,Z7013,Z160,Z160⟩,Z1418,Z2771,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R Z536 u12 12),(R Z7580 u92 92),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1761,Z2994,(R Z5373 u38 38)⟩,⟨⟨Z993,(R Z7841 u64 64),Z993,Z993⟩,Z2209,Z3291,(R (R (R Z5727 u39 39) u48 48) u103 103)⟩,⟨(R u88 Z1229 88),(R u49 Z2531 49),Z3575,(R Z6628 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6813 u68 68),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u88 Z1253 88),(R u49 Z2590 49),Z3645⟩,⟨⟨(R Z294 u78 78),(R Z7322 u75 75),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u93 Z1499 93),Z2828,(R (R Z4646 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7708 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1831,Z3043,(R (R Z5489 u42 42) u48 48)⟩,⟨(R u93 Z1070 93),(R u108 (R u76 Z2288 76) 108),Z3335,(R (R (R (R Z5818 u39 39) u42 42) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6848 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1323,Z2648,Z3813⟩,⟨⟨(R Z351 u103 103),(R Z7365 u75 75),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u93 Z1591 93),Z2872,(R (R Z4877 u39 39) u103 103)⟩,⟨⟨Z926,(R Z7747 u64 64),Z926,Z926⟩,(R Z1920 u103 103),(R u108 Z3081 108),Z5595⟩,⟨(R u88 Z1124 88),(R u108 (R u80 Z2479 80) 108),Z3420,(R Z5863 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6876 u68 68),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1380,(R u49 Z2682 49),Z3864⟩,⟨⟨(R u88 Z395 88),Z7523,(R u88 Z395 88),(R u88 Z395 88)⟩,(R u113 (R u65 Z1704 65) 113),Z2946,(R Z5298 u48 48)⟩,⟨⟨Z969,(R Z7796 u64 64),Z969,Z969⟩,Z2070,(R Z3208 u110 110),(R (R Z5684 u39 39) u103 103)⟩,⟨(R (R Z1173 u24 24) u31 31),(R u113 Z2515 113),Z3501,(R Z6398 u64 64)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z7055 u75 75),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1426,Z2777,(R Z4404 u48 48)⟩,⟨⟨(R u14 Z688 14),Z7597,(R u14 Z688 14),(R u14 Z688 14)⟩,(R Z1787 u39 39),Z2999,(R (R (R Z5382 u38 38) u39 39) u103 103)⟩,⟨⟨Z1003,(R Z7848 u64 64),Z1003,Z1003⟩,(R u108 Z2221 108),Z3298,(R Z5738 u48 48)⟩,⟨(R u88 Z1234 88),(R u113 Z2551 113),Z3586,Z6684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6831 u68 68) u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1266 29),(R u113 Z2604 113),Z3756⟩,⟨⟨Z300,(R Z7327 u75 75),Z300,Z300⟩,(R u29 (R u14 Z1503 14) 29),(R Z2837 u103 103),(R (R Z4701 u48 48) u62 62)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7722 u64 64) u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u108 Z1846 108),Z3048,(R (R Z5501 u48 48) u62 62)⟩,⟨Z1091,(R u109 Z2321 109),Z3355,(R (R (R Z5829 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6855 u64 64) u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1333,Z2659,Z3823⟩,⟨⟨Z357,(R (R Z7369 u64 64) u75 75),Z357,Z357⟩,(R u93 Z1595 93),Z2877,(R (R Z4882 u39 39) u103 103)⟩,⟨⟨Z933,Z7761,Z933,Z933⟩,Z1963,Z3089,(R (R Z5620 u38 38) u48 48)⟩,⟨(R u88 Z1134 88),(R u49 Z2493 49),Z3430,(R (R Z5868 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6883 u64 64) u68 68),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1407 u75 75) u92 92),Z2731,Z3880⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z7541,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R Z1735 u38 38),Z2979,Z5317⟩,⟨⟨Z980,Z7810,Z980,Z980⟩,(R Z2081 u103 103),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z5699 u48 48)⟩,⟨(R u88 Z1180 88),(R u49 Z2523 49),Z3512,Z6550⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7087,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1437 u12 12),Z2787,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),Z7609,(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47)⟩,(R Z1813 u103 103),Z3006,Z5405⟩,⟨(R Z1010 u24 24),(R u108 (R u76 Z2272 76) 108),Z3305,(R (R (R Z5763 u39 39) u48 48) u103 103)⟩,⟨(R u88 Z1238 88),(R u113 Z2556 113),Z3614,(R (R Z6730 u64 64) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1292 93),(R u113 Z2614 113),Z3773⟩,⟨⟨(R Z322 u39 39),(R (R Z7344 u75 75) u92 92),(R Z322 u39 39),(R Z322 u39 39)⟩,(R u93 Z1527 93),Z2843,Z4796⟩,⟨⟨Z894,Z7733,Z894,Z894⟩,(R u108 Z1852 108),Z3054,(R (R Z5554 u38 38) u48 48)⟩,⟨Z1112,(R (R u109 Z2328 109) u110 110),Z3382,(R (R Z5843 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6860 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1357 u74 74) u92 92),Z2669,Z3830⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z7387 u64 64) u75 75),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u88 Z2885 88),(R (R Z5200 u39 39) u103 103)⟩,⟨⟨Z953,Z7773,Z953,Z953⟩,(R Z1972 u110 110),(R u109 (R u93 Z3141 93) 109),(R Z5644 u48 48)⟩,⟨Z1146,(R u49 Z2505 49),Z3463,Z6082⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6970 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1412 u75 75),Z2762,Z3886⟩,⟨⟨Z525,(R Z7545 u64 64),Z525,Z525⟩,Z1755,Z2989,Z5353⟩,⟨⟨Z986,(R Z7816 u64 64),Z986,Z986⟩,(R u109 Z2116 109),Z3259,Z5704⟩,⟨Z1186,(R u49 Z2527 49),Z3538,(R Z6598 u64 64)⟩⟩,⟨⟨⟨(R u14 Z249 14),Z7148,(R u14 Z249 14),(R u14 Z249 14)⟩,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z2809,(R (R (R Z4623 u39 39) u42 42) u103 103)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z7625,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1818,Z3023,(R Z5411 u48 48)⟩,⟨(R u88 Z1022 88),(R u108 (R u76 Z2278 76) 108),Z3317,(R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103)⟩,⟨(R u88 Z1243 88),(R u49 Z2576 49),Z3619,(R (R Z6769 u68 68) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6801 u68 68),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u88 Z1250 88),(R u49 Z2587 49),Z3641⟩,⟨⟨(R Z270 u38 38),(R Z7311 u75 75),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u93 Z1493 93),Z2818,(R (R Z4634 u39 39) u103 103)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z7703 u92 92),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,Z1825,Z3032,(R (R Z5465 u39 39) u103 103)⟩,⟨(R u29 Z1050 29),(R u108 (R u76 Z2284 76) 108),Z3324,(R (R Z5808 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6845 u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1317,Z2645,Z3799⟩,⟨⟨(R Z348 u103 103),(R Z7356 u75 75),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1580 93),Z2867,Z4848⟩,⟨⟨Z907,Z7743,Z907,Z907⟩,(R Z1867 u68 68),(R (R Z3075 u44 44) u64 64),(R (R Z5579 u48 48) u62 62)⟩,⟨(R Z1119 u24 24),(R u109 Z2424 109),Z3399,(R Z5856 u48 48)⟩⟩,⟨⟨⟨Z88,(R (R Z6873 u64 64) u68 68),Z88,Z88⟩,Z1369,Z2678,Z3857⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R Z7514 u92 92),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2921 113),(R (R Z5280 u38 38) u48 48)⟩,⟨⟨Z960,Z7789,Z960,Z960⟩,Z2049,(R Z3205 u110 110),(R (R Z5675 u38 38) u48 48)⟩,⟨(R (R Z1169 u24 24) u31 31),(R u113 Z2512 113),Z3495,(R Z6244 u75 75)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z7015 u64 64),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1420,Z2774,(R Z4350 u48 48)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z7586 u92 92),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1762,Z2995,(R (R Z5374 u39 39) u103 103)⟩,⟨⟨Z997,(R Z7842 u64 64),Z997,Z997⟩,(R u108 Z2217 108),Z3292,(R (R Z5731 u39 39) u103 103)⟩,⟨(R u88 Z1231 88),(R u49 Z2532 49),Z3581,Z6654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6817 u64 64) u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1254,(R u49 Z2591 49),Z3647⟩,⟨⟨(R Z295 u78 78),(R Z7323 u75 75),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1500,Z2831,(R (R Z4653 u42 42) u48 48)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7709 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1834,Z3044,(R Z5494 u48 48)⟩,⟨(R u93 Z1076 93),(R u108 Z2289 108),Z3339,(R (R (R Z5820 u39 39) u42 42) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6850 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1327,Z2651,Z3814⟩,⟨⟨(R Z352 u103 103),(R Z7366 u75 75),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1592 93),(R u88 Z2873 88),(R (R (R Z4878 u39 39) u48 48) u103 103)⟩,⟨⟨Z930,Z7754,Z930,Z930⟩,Z1951,Z3083,Z5597⟩,⟨(R u88 Z1125 88),(R u108 (R u80 Z2480 80) 108),Z3422,(R (R Z5864 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6877 u64 64) u68 68),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1381 u31 31),(R u113 Z2708 113),Z3866⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z7531,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,(R u113 (R u65 Z1705 65) 113),Z2961,(R Z5304 u48 48)⟩,⟨⟨Z970,Z7806,Z970,Z970⟩,Z2072,(R Z3209 u110 110),(R (R Z5688 u42 42) u48 48)⟩,⟨(R u88 Z1175 88),(R u113 Z2517 113),Z3503,Z6430⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z7058 u75 75),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1428,Z2778,(R (R Z4438 u39 39) u103 103)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z7604 u64 64),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,(R Z1788 u39 39),Z3002,(R (R Z5385 u38 38) u48 48)⟩,⟨⟨Z1004,(R Z7852 u64 64),Z1004,Z1004⟩,(R u108 Z2223 108),Z3301,(R Z5744 u48 48)⟩,⟨(R u88 Z1235 88),(R u113 Z2552 113),Z3589,(R Z6686 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6833 u68 68) u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1281 93),(R u113 Z2605 113),Z3763⟩,⟨⟨Z308,(R Z7328 u75 75),Z308,Z308⟩,(R u29 Z1505 29),(R Z2838 u103 103),(R (R Z4703 u48 48) u62 62)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7725 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1847,Z3049,(R Z5502 u48 48)⟩,⟨Z1095,(R u109 Z2322 109),Z3357,(R (R (R (R Z5830 u39 39) u48 48) u62 62) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6857 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1342,Z2661,Z3824⟩,⟨⟨Z360,(R Z7371 u75 75),Z360,Z360⟩,Z1606,(R u88 Z2879 88),(R (R Z4887 u42 42) u62 62)⟩,⟨⟨Z934,Z7770,Z934,Z934⟩,Z1966,(R u108 Z3090 108),(R (R (R Z5627 u39 39) u48 48) u103 103)⟩,⟨(R u88 Z1135 88),(R u49 Z2494 49),Z3452,Z5870⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6890 u92 92),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1409 u75 75) u92 92),Z2734,Z3881⟩,⟨⟨(R u14 Z465 14),Z7542,(R u14 Z465 14),(R u14 Z465 14)⟩,(R Z1736 u42 42),Z2983,(R Z5322 u48 48)⟩,⟨⟨Z983,(R Z7811 u64 64),Z983,Z983⟩,Z2082,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z5700 u48 48) u62 62)⟩,⟨(R u88 Z1181 88),(R u49 Z2524 49),Z3527,(R Z6566 u64 64)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7120 u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1438 u12 12),Z2791,(R (R (R Z4590 u38 38) u39 39) u103 103)⟩,⟨⟨(R u80 Z758 80),Z7610,(R u80 Z758 80),(R u80 Z758 80)⟩,(R Z1814 u103 103),Z3009,(R Z5408 u48 48)⟩,⟨(R Z1011 u24 24),(R u108 Z2274 108),Z3306,(R (R Z5769 u42 42) u48 48)⟩,⟨(R u88 Z1239 88),(R u113 Z2557 113),Z3615,(R (R Z6737 u68 68) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6839 u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1293 93),(R u113 Z2615 113),Z3774⟩,⟨⟨(R Z323 u39 39),(R (R Z7345 u75 75) u92 92),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1530 93),Z2846,Z4798⟩,⟨⟨Z900,Z7735,Z900,Z900⟩,(R u108 Z1855 108),Z3056,(R (R (R Z5561 u39 39) u48 48) u103 103)⟩,⟨Z1114,(R u109 Z2409 109),Z3384,(R (R Z5844 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6861 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1359 u74 74) u92 92),Z2670,Z3832⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z7390 u75 75),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u88 Z2886 88),(R Z5203 u48 48)⟩,⟨⟨Z954,Z7774,Z954,Z954⟩,(R Z1974 u110 110),(R u109 (R u93 Z3147 93) 109),(R (R Z5645 u48 48) u62 62)⟩,⟨Z1148,(R u113 Z2506 113),Z3465,(R Z6098 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6984 u92 92),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1414,Z2763,(R (R Z4018 u39 39) u103 103)⟩,⟨⟨Z531,Z7552,Z531,Z531⟩,Z1756,Z2990,(R Z5358 u48 48)⟩,⟨⟨Z988,(R Z7817 u64 64),Z988,Z988⟩,(R u108 Z2176 108),Z3260,(R Z5707 u62 62)⟩,⟨Z1193,(R u49 Z2528 49),Z3542,(R Z6600 u64 64)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z7151 u64 64),(R u14 Z255 14),(R u14 Z255 14)⟩,(R u93 Z1484 93),(R Z2810 u39 39),(R (R (R Z4629 u39 39) u48 48) u103 103)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z7689 u92 92),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,Z1819,Z3025,(R Z5426 u48 48)⟩,⟨(R u88 Z1028 88),(R u108 Z2279 108),Z3318,(R (R (R Z5797 u38 38) u42 42) u48 48)⟩,⟨(R u88 Z1245 88),(R u49 Z2577 49),Z3620,(R (R Z6771 u68 68) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6805 u64 64) u68 68),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u88 Z1251 88),(R u49 Z2588 49),Z3642⟩,⟨⟨Z277,(R Z7312 u75 75),Z277,Z277⟩,(R u93 Z1494 93),Z2820,(R (R Z4638 u39 39) u103 103)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z7706 u92 92),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,Z1828,Z3034,(R (R Z5476 u38 38) u48 48)⟩,⟨(R u29 Z1056 29),(R u108 (R u76 Z2286 76) 108),Z3325,(R (R Z5810 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6846 u68 68),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1321,Z2646,Z3800⟩,⟨⟨(R Z349 u103 103),(R Z7362 u75 75),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1581 93),(R u88 Z2870 88),(R Z4859 u38 38)⟩,⟨⟨Z920,Z7745,Z920,Z920⟩,(R u109 Z1905 109),(R (R Z3077 u44 44) u64 64),(R Z5580 u48 48)⟩,⟨(R Z1121 u24 24),(R u108 (R u80 Z2468 80) 108),Z3413,Z5857⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6874 u68 68),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1370,Z2679,Z3860⟩,⟨⟨(R u88 Z389 88),(R Z7520 u92 92),(R u88 Z389 88),(R u88 Z389 88)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2928 113),(R (R (R Z5287 u39 39) u48 48) u103 103)⟩,⟨⟨Z962,(R Z7790 u64 64),Z962,Z962⟩,Z2067,Z3206,(R Z5679 u38 38)⟩,⟨(R (R Z1170 u24 24) u31 31),(R u113 Z2513 113),Z3498,(R Z6274 u75 75)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z7026 u64 64),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1422,Z2775,(R Z4352 u48 48)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7587 u64 64) u92 92),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1763,Z2996,Z5376⟩,⟨⟨Z998,Z7844,Z998,Z998⟩,(R u108 Z2218 108),Z3293,(R (R Z5733 u42 42) u48 48)⟩,⟨(R u88 Z1232 88),(R u113 Z2549 113),Z3582,Z6674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6829 u68 68) u92 92),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1255 29),(R u113 Z2602 113),Z3649⟩,⟨⟨(R Z297 u78 78),(R Z7324 u75 75),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u29 Z1501 29),(R Z2834 u103 103),(R (R Z4655 u42 42) u48 48)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7710 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1837,Z3046,(R Z5499 u48 48)⟩,⟨(R u93 Z1077 93),(R u109 Z2318 109),Z3351,(R (R (R Z5823 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6853 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1328,Z2652,Z3818⟩,⟨⟨Z353,(R Z7367 u75 75),Z353,Z353⟩,(R u93 Z1593 93),(R u88 Z2875 88),(R (R Z4880 u39 39) u103 103)⟩,⟨⟨Z931,Z7757,Z931,Z931⟩,Z1957,(R u108 Z3084 108),(R Z5603 u48 48)⟩,⟨(R u88 Z1132 88),(R u49 Z2490 49),Z3427,(R (R Z5866 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6880 u64 64) u68 68),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1382 u31 31),(R u113 Z2719 113),Z3868⟩,⟨⟨Z406,(R Z7538 u64 64),Z406,Z406⟩,Z1712,Z2973,(R (R Z5305 u48 48) u62 62)⟩,⟨⟨Z971,(R Z7807 u64 64),Z971,Z971⟩,(R Z2078 u103 103),Z3211,(R Z5693 u48 48)⟩,⟨(R u88 Z1177 88),(R u113 Z2521 113),Z3505,(R Z6514 u92 92)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z7059 u75 75),(R Z167 u12 12),(R Z167 u12 12)⟩,Z1431,Z2780,(R (R Z4482 u39 39) u103 103)⟩,⟨⟨Z724,Z7607,Z724,Z724⟩,Z1789,Z3003,(R (R (R Z5392 u39 39) u48 48) u103 103)⟩,⟨Z1005,(R u108 Z2269 108),Z3303,(R (R Z5745 u48 48) u62 62)⟩,⟨(R u88 Z1236 88),(R u113 Z2553 113),Z3591,(R (R Z6720 u68 68) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6835 u68 68) u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1286 93),(R u113 Z2612 113),Z3765⟩,⟨⟨Z314,(R Z7329 u75 75),Z314,Z314⟩,(R u29 (R u14 Z1506 14) 29),Z2840,Z4789⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7731 u64 64) u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u108 Z1849 108),Z3050,(R Z5516 u48 48)⟩,⟨Z1101,(R u109 Z2324 109),Z3359,(R (R (R Z5831 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6858 u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1354 u74 74) u92 92),Z2666,Z3825⟩,⟨⟨Z366,(R Z7375 u75 75),Z366,Z366⟩,(R (R (R Z1627 u16 16) u24 24) u31 31),(R u88 Z2882 88),(R (R Z4896 u48 48) u62 62)⟩,⟨⟨Z936,Z7771,Z936,Z936⟩,Z1969,(R u108 Z3092 108),(R (R Z5631 u39 39) u103 103)⟩,⟨(R u88 Z1137 88),(R u49 Z2497 49),Z3460,(R Z6010 u68 68)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6951,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1410 u75 75) u92 92),(R (R Z2755 u38 38) u62 62),Z3883⟩,⟨⟨(R u14 Z476 14),Z7543,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R Z1737 u38 38) u42 42),Z2984,(R (R Z5332 u39 39) u103 103)⟩,⟨⟨Z984,Z7813,Z984,Z984⟩,(R u109 Z2110 109),Z3242,(R Z5701 u48 48)⟩,⟨(R u88 Z1182 88),(R u49 Z2525 49),Z3528,(R Z6568 u64 64)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7127 u64 64) u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1470 29),Z2796,(R (R Z4604 u38 38) u48 48)⟩,⟨⟨(R u80 Z759 80),(R Z7611 u64 64),(R u80 Z759 80),(R u80 Z759 80)⟩,Z1815,Z3012,(R Z5409 u48 48)⟩,⟨(R u88 Z1016 88),(R u108 (R u76 Z2275 76) 108),Z3315,(R Z5779 u48 48)⟩,⟨(R u88 Z1240 88),(R u113 Z2558 113),Z3616,(R Z6743 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6840 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1304,(R u113 Z2616 113),Z3793⟩,⟨⟨Z340,(R (R (R Z7352 u64 64) u75 75) u92 92),Z340,Z340⟩,(R u93 Z1531 93),(R (R Z2864 u24 24) u64 64),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z901,Z7738,Z901,Z901⟩,Z1856,Z3061,(R (R Z5563 u39 39) u103 103)⟩,⟨(R Z1116 u24 24),(R u109 Z2411 109),Z3385,(R (R (R Z5845 u42 42) u48 48) u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6862 u64 64) u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1360,Z2675,Z3850⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z7493,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2887,(R Z5217 u48 48)⟩,⟨⟨Z957,(R Z7775 u64 64),Z957,Z957⟩,(R Z1975 u110 110),(R u109 (R u93 Z3150 93) 109),(R Z5646 u48 48)⟩,⟨Z1160,(R u113 Z2507 113),Z3488,Z6150⟩⟩,⟨⟨⟨Z147,(R (R Z6991 u64 64) u92 92),Z147,Z147⟩,Z1415,Z2768,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R Z533 u12 12),(R Z7556 u64 64),(R Z533 u12 12),(R Z533 u12 12)⟩,Z1759,Z2991,Z5360⟩,⟨⟨Z989,Z7835,Z989,Z989⟩,(R (R Z2187 u74 74) u110 110),Z3261,(R (R Z5720 u38 38) u48 48)⟩,⟨Z1200,(R u49 Z2529 49),Z3564,Z6610⟩⟩,⟨⟨⟨(R u14 Z258 14),Z7165,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u93 Z1485 93),(R Z2813 u39 39),(R (R (R Z4630 u39 39) u48 48) u103 103)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z7691 u92 92),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1821,Z3026,(R Z5438 u48 48)⟩,⟨(R (R Z1039 u68 68) u92 92),(R u108 Z2280 108),Z3319,(R (R Z5802 u38 38) u48 48)⟩,⟨(R u88 Z1247 88),(R u49 Z2578 49),Z3633,(R (R Z6773 u68 68) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6810 u68 68),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u88 Z1252 88),(R u49 Z2589 49),Z3644⟩,⟨⟨Z286,(R (R Z7321 u75 75) u92 92),Z286,Z286⟩,(R u93 Z1496 93),Z2822,(R (R (R Z4642 u39 39) u62 62) u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7707 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1830,Z3038,(R (R (R Z5483 u39 39) u48 48) u103 103)⟩,⟨(R u29 Z1057 29),(R u108 (R u76 Z2287 76) 108),Z3333,(R (R (R Z5817 u39 39) u42 42) u103 103)⟩⟩,⟨⟨⟨Z35,(R (R Z6847 u64 64) u68 68),Z35,Z35⟩,Z1322,Z2647,Z3811⟩,⟨⟨(R Z350 u103 103),(R Z7364 u75 75),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u93 Z1590 93),Z2871,(R (R (R Z4876 u39 39) u42 42) u103 103)⟩,⟨⟨Z923,Z7746,Z923,Z923⟩,(R u109 Z1906 109),(R (R Z3078 u44 44) u64 64),(R Z5593 u48 48)⟩,⟨(R u88 Z1122 88),(R u108 Z2478 108),Z3417,Z5859⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6875 u68 68),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1375,Z2680,Z3861⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R Z7521 u64 64) u92 92),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,(R u113 (R u65 Z1701 65) 113),Z2942,(R (R Z5293 u42 42) u48 48)⟩,⟨⟨Z967,(R Z7793 u64 64),Z967,Z967⟩,Z2068,(R Z3207 u110 110),(R (R (R Z5682 u39 39) u48 48) u103 103)⟩,⟨(R (R Z1172 u24 24) u31 31),(R u113 Z2514 113),Z3500,Z6382⟩⟩,⟨⟨⟨Z164,Z7029,Z164,Z164⟩,Z1424,Z2776,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7589,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1773,Z2998,(R Z5377 u48 48)⟩,⟨⟨Z999,Z7846,Z999,Z999⟩,(R u108 Z2220 108),Z3294,(R (R Z5736 u42 42) u62 62)⟩,⟨(R u88 Z1233 88),(R u113 Z2550 113),Z3585,Z6682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6830 u68 68) u92 92),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u29 Z1260 29),(R u113 Z2603 113),Z3651⟩,⟨⟨(R Z299 u78 78),(R Z7326 u75 75),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u29 Z1502 29),(R Z2836 u103 103),(R (R Z4656 u42 42) u48 48)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7711 u64 64) u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1845,Z3047,(R Z5500 u48 48)⟩,⟨(R u93 Z1083 93),(R u109 Z2319 109),Z3352,(R (R (R Z5828 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6854 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1330,Z2653,Z3820⟩,⟨⟨Z354,(R Z7368 u75 75),Z354,Z354⟩,(R u93 Z1594 93),(R u88 Z2876 88),(R (R (R Z4881 u39 39) u62 62) u103 103)⟩,⟨⟨Z932,(R Z7758 u64 64),Z932,Z932⟩,Z1962,(R u108 Z3086 108),Z5611⟩,⟨(R u88 Z1133 88),(R u49 Z2492 49),Z3428,(R Z5867 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6882 u64 64) u68 68),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1383 u31 31),(R u113 Z2720 113),Z3875⟩,⟨⟨(R u1 Z408 1),Z7540,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1734 u38 38) u42 42),Z2978,(R Z5306 u48 48)⟩,⟨⟨Z979,Z7809,Z979,Z979⟩,(R Z2079 u103 103),(R (R (R Z3233 u31 31) u61 61) u64 64),Z5694⟩,⟨(R u88 Z1179 88),Z2522,Z3506,(R (R Z6532 u64 64) u92 92)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7060 u75 75),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1434 u12 12),Z2783,(R (R Z4522 u39 39) u103 103)⟩,⟨⟨(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),Z7608,(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47)⟩,(R Z1812 u103 103),Z3005,(R (R Z5398 u42 42) u48 48)⟩,⟨Z1009,(R u108 Z2271 108),Z3304,(R (R (R Z5761 u39 39) u42 42) u103 103)⟩,⟨(R u88 Z1237 88),(R u113 Z2555 113),Z3613,(R Z6726 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6837 u68 68) u92 92),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1287 93),(R u113 Z2613 113),Z3767⟩,⟨⟨Z317,(R Z7330 u75 75),Z317,Z317⟩,(R u29 (R u14 Z1508 14) 29),Z2841,(R Z4790 u38 38)⟩,⟨⟨Z883,(R (R Z7732 u64 64) u92 92),Z883,Z883⟩,Z1850,Z3052,(R Z5537 u48 48)⟩,⟨Z1102,(R u109 Z2326 109),Z3373,(R (R Z5836 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6859 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1356 u74 74) u92 92),Z2667,Z3829⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z7376 u64 64) u75 75),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u88 Z2884 88),Z4902⟩,⟨⟨Z941,Z7772,Z941,Z941⟩,(R Z1971 u110 110),(R u108 Z3095 108),(R Z5643 u48 48)⟩,⟨Z1140,(R u49 Z2498 49),Z3462,(R Z6012 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6958 u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1411 u75 75) u92 92),(R Z2757 u38 38),Z3885⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z7544,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,Z1750,Z2985,(R Z5347 u48 48)⟩,⟨⟨Z985,(R Z7814 u64 64),Z985,Z985⟩,(R u109 Z2115 109),Z3258,Z5702⟩,⟨(R u88 Z1184 88),(R u49 Z2526 49),Z3536,Z6582⟩⟩,⟨⟨⟨Z247,Z7147,Z247,Z247⟩,(R u29 Z1477 29),(R Z2808 u39 39),(R (R (R Z4622 u39 39) u42 42) u103 103)⟩,⟨⟨(R Z776 u75 75),Z7618,(R Z776 u75 75),(R Z776 u75 75)⟩,(R Z1817 u103 103),Z3018,(R (R Z5410 u48 48) u62 62)⟩,⟨Z1019,(R u108 (R u76 Z2277 76) 108),Z3316,(R Z5780 u48 48)⟩,⟨(R u88 Z1242 88),Z2575,Z3617,(R (R (R Z6753 u68 68) u74 74) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6842 u68 68),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1307,(R u113 Z2617 113),Z3794⟩,⟨⟨Z343,(R Z7353 u75 75),Z343,Z343⟩,(R u93 Z1533 93),(R (R Z2865 u24 24) u64 64),Z4827⟩,⟨⟨Z904,(R Z7740 u64 64),Z904,Z904⟩,(R u108 Z1858 108),Z3067,(R (R Z5567 u42 42) u48 48)⟩,⟨(R Z1117 u24 24),(R u109 Z2420 109),Z3392,(R (R Z5846 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6869 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1362,Z2676,Z3854⟩,⟨⟨(R u80 Z381 80),Z7496,(R u80 Z381 80),(R u80 Z381 80)⟩,(R u88 (R u80 Z1652 80) 88),Z2893,(R Z5242 u48 48)⟩,⟨⟨Z958,Z7785,Z958,Z958⟩,(R Z1976 u110 110),(R u109 (R u93 Z3151 93) 109),(R Z5658 u48 48)⟩,⟨Z1161,(R u113 Z2508 113),Z3489,(R Z6214 u74 74)⟩⟩,⟨⟨⟨Z148,(R Z7008 u64 64),Z148,Z148⟩,Z1417,Z2769,Z4298⟩,⟨⟨(R Z534 u12 12),Z7559,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1760,Z2993,(R Z5368 u48 48)⟩,⟨⟨Z992,(R Z7839 u64 64),Z992,Z992⟩,Z2189,Z3263,(R (R (R Z5725 u39 39) u42 42) u103 103)⟩,⟨(R u88 Z1228 88),(R u49 Z2530 49),Z3572,(R Z6626 u64 64)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z7207 u74 74),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u93 Z1486 93),Z2815,(R (R (R Z4631 u39 39) u48 48) u103 103)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z7696 u64 64) u92 92),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,Z1822,Z3029,(R Z5449 u48 48)⟩,⟨Z1042,(R u108 (R u76 Z2281 76) 108),Z3320,(R Z5806 u38 38)⟩,⟨(R u88 Z1248 88),(R u49 Z2579 49),Z3635,(R (R Z6774 u68 68) u75 75)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16093 ok16093)
