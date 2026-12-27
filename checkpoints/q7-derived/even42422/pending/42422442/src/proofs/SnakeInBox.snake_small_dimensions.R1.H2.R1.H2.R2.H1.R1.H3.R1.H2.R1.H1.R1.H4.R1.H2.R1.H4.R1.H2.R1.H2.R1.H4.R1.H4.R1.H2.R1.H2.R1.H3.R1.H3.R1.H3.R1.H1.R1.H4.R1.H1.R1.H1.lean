import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s33168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 9076536755975767752724) (lf 57349)) (node (lf 7046897701) (lf 1116978477548142608) (lf 7046897701) (lf 7046897701)) (node (lf 40136939708425) (lf 954863182198456374) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1130512369932877872) (lf 7047274567) (lf 7047274567))) (node (node (lf 4899086345) (lf 3449251) (lf 9076897045045469675542) (lf 4899086345)) (node (lf 1071961176731410574) (lf 86871887822876) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8707854109071898083468) (lf 9298113888429124780108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 1071986464089030764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035244958226898321416) (lf 89620801388574) (lf 1107994367903711270) (lf 10035244958226898321416)) (node (lf 135802102669463) (lf 86866653610014) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1130533257969762312) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121131065) (lf 8560081958509419560968) (lf 8121131065) (lf 8121131065))) (node (node (lf 237595) (lf 1597504) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 11677466670) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1062934734143586324) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 8560181039900245147660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3457359) (lf 8560117993903508357140) (lf 1335443)) (node (lf 24741897609229) (lf 900815587817930768) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 112155421147200) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032777) (lf 1130512370469748792) (lf 8121032777) (lf 8121032777))) (node (node (lf 42332338626571) (lf 94562496643088) (lf 9002803831672416895012) (lf 42332338626571)) (node (lf 1450156) (lf 963856087936139292) (lf 1450156) (lf 1450156)) (node (lf 53331750412305) (lf 1144052852273938510) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028021) (lf 7305541231908302716936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004465171) (lf 918828892922937388) (lf 7305793455477668479024) (lf 29139004465171)) (node (lf 66524816023605) (lf 116558836432926) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120885333) (lf 1130504670935449612) (lf 8120885333) (lf 8120885333)) (node (lf 1007723) (lf 8560181037701221892104) (lf 1007723) (lf 1007723))) (node (node (lf 8117414155484147122316) (lf 954875276826345539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 1135002771931119662) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 1130531059885998102) (lf 6375989279) (lf 6375989279)) (node (lf 3277077) (lf 6789140487533087719438) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 7674584207470803320854) (lf 11074084997)) (node (lf 130304007577765) (lf 100059853537296) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 15033172032) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1130517868833275972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 116553870237712) (lf 9002902910864219226148) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 10469621788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 136354475212896) (lf 14295916691) (lf 14295916691)) (node (lf 140204444672243) (lf 8559955857719852957704) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117110136348821) (lf 95662746656814) (lf 9076680890955053170744) (lf 117110136348821)) (node (lf 1548467) (lf 954857684640202796) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 738668412469018638) (lf 778315) (lf 778315)) (node (lf 140204310388959) (lf 6493893502061884063756) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 303139) (lf 963886879429279828) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 12080119860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095056) (lf 1130512369127571492) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490079) (lf 8781442890692871716878) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 7231952421693516349462) (lf 4764852231)) (node (lf 61026049777679) (lf 954875276826345488) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 116561655005256) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438094895) (lf 1130537660177088582) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 783713206178758790) (lf 85766403784732) (lf 1062946276330831910) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 783713200876404766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1130493675550572552) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372063017957968363734) (lf 8707601867903835865096) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 8707800059272789360708) (lf 14429642887)) (node (lf 4362575925) (lf 9371954890327439704108) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1071941932995690510) (lf 2056395) (lf 2056395)) (node (lf 8389402689) (lf 882782497342275596) (lf 8389402689) (lf 8389402689))) (node (node (lf 56628540203047) (lf 15033172035) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 139650057355316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 138002668584998) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 8707908115977032499214) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 891794094777745428) (lf 1106053)) (node (lf 7046832137) (lf 10603446288) (lf 7046832137) (lf 7046832137)) (node (lf 4899528713) (lf 116560447045686) (lf 4899528713) (lf 4899528713)) (node (lf 7986798663) (lf 1130531061630828592) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960357789828) (lf 3391869) (lf 891802890870767652) (lf 109960357789828)) (node (lf 35737416622125) (lf 774704903049543708) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232104501263) (lf 9371954907919625748556) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528305913909) (lf 1108015261108060268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035389090457605734408) (lf 10940039198) (lf 1062977062656868390) (lf 10035389090457605734408)) (node (lf 9076653869361651925142) (lf 1144001175226941470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 1130537656016338952) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 7231952413996934955016) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302683) (lf 139646432993344) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 900815588220796974) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 1130537656821645332) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 9076861010750892507148) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3293521) (lf 8560172037099036901396) (lf 872488965)) (node (lf 59926403915789) (lf 11677319184) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 1117004865827602496) (lf 128107132035269) (lf 128107132035269)) (node (lf 16644907238) (lf 1130531062167699512) (lf 16644907238) (lf 16644907238))) (node (node (lf 42334217707533) (lf 100066497314832) (lf 7674674287159932289060) (lf 42334217707533)) (node (lf 12148170899) (lf 1134992876326354972) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502292552) (lf 9371909876321398472788) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1135043461982863540) (lf 6051171642093026263048) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10182981059645553156114) (lf 107213927071788) (lf 8560181059691454447664) (lf 10182981059645553156114)) (node (lf 16711622839) (lf 138549069316126) (lf 16711622839) (lf 16711622839)) (node (lf 6510256201) (lf 1130512367516958732) (lf 6510256201) (lf 6510256201)) (node (lf 2056427) (lf 8560226073697495678984) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 13691805772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 1130537656955863062) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 8560027918612425900046) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 792716001010827286) (lf 13221601413)) (node (lf 130303739076749) (lf 12214255632) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 17046683712) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590572) (lf 1130533261996294212) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 17043571204107) (lf 123158389325840) (lf 8781587017975575740452) (lf 17043571204107)) (node (lf 99517816152213) (lf 117658213859356) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 9372081019704308629600) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672215) (lf 675614713446580232) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447049751) (lf 13087653934) (lf 8560226100085774745656) (lf 47832447049751)) (node (lf 1564851) (lf 7527172396562072010796) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 792711607997562894) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678910) (lf 6789068428839538032652) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 9150503893848021368884) (lf 117111747289221) (lf 117111747289221)) (node (lf 827459) (lf 1130533259848810532) (lf 827459) (lf 827459)) (node (lf 3326245) (lf 7674674275065304383502) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3309935) (lf 7305793441184017317910) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 117653516173328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 9371909869724328706120) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663206) (lf 1062963871671484496) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 95668115988614) (lf 918841536836894748) (lf 891813885987192870) (lf 95668115988614)) (node (lf 1499191) (lf 8264925058224903012382) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 1130500272620437512) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372063017957162926262) (lf 828737101985267720) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7896026205551422750854) (lf 1144014371850010678) (lf 8560226107782356140102) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 7379508373079091216430) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 85222083575828) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 6789194529629104635916) (lf 3187075) (lf 3187075))) (node (node (lf 2617548809) (lf 16644333688) (lf 2617548809) (lf 2617548809)) (node (lf 118210990497927) (lf 1008906378532094006) (lf 118210990497927) (lf 118210990497927)) (node (lf 1089999768120737954) (lf 138004547862566) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3359035) (lf 675621310516346900) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 6789194534027151147028) (lf 1597573)) (node (lf 11611234443) (lf 94562295316496) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 9150593966940080570422) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 1130534360165761072) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 3359103) (lf 1098968476816818212) (lf 5033287691)) (node (lf 35737416622097) (lf 95667980976156) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364581849158054887438) (lf 9372081008709192351820) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 112434528969722038816768052) (lf 1108016360619688046) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10134659219) (lf 1134993975838007326) (lf 1108015258624950310) (lf 10134659219)) (node (lf 1515577) (lf 112160789856286) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 698139315498287116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708437736) (lf 8707691939896383438856) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 51129237020685) (lf 109964249645128) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228243487) (lf 9371846805035894243374) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 792718756635082774) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 6789068429939049660430) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 8707908119275567382548) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 819754091852234768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249747652) (lf 639040) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 1130534360702631992) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093899) (lf 109962102112272) (lf 9076626836764408348708) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 7896107269240841109532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034097868) (lf 138552693194836) (lf 15034097868) (lf 15034097868)) (node (lf 2023543) (lf 7231763262812585050120) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 11543273516) (lf 8707908134668730171440) (lf 12147925139)) (node (lf 499763) (lf 783720898397323308) (lf 499763) (lf 499763)) (node (lf 1549291054145634376) (lf 1130531059214909452) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1139548161054703836) (lf 8781695088973470040072) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12819095695) (lf 116553870327875) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 136351119769646) (lf 1614019) (lf 1614019)) (node (lf 1144037465621446814) (lf 792723704772952100) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3440925) (lf 882783596853903374) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 1044917583901671446) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 136347495432208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 7822338331533634011208) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1130538759554515012) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789811215) (lf 138546787147792) (lf 9003056033251550101540) (lf 43432789811215)) (node (lf 134702859493557) (lf 136349911810076) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852433477) (lf 698134917183275016) (lf 7852433477) (lf 7852433477)) (node (lf 136905775308983) (lf 8559964864919107715080) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777044239291965446) (lf 12080144436) (lf 9003074058645175894072) (lf 10256777044239291965446)) (node (lf 1466539) (lf 7822338316140471222316) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 1130504671069667342) (lf 1810587) (lf 1810587)) (node (lf 8523849849) (lf 9076473701182937939980) (lf 8523849849) (lf 8523849849))) (node (node (lf 55528894341157) (lf 1135023667417153620) (lf 55528894341157) (lf 55528894341157)) (node (lf 954873085387358340) (lf 116560312827956) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 843811) (lf 138000520839206) (lf 843811) (lf 843811)) (node (lf 3309863) (lf 7674728318260832927758) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 7674737329858134196246) (lf 13355835527)) (node (lf 131404458762415) (lf 139646433083408) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 138551887888456) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 1130537660848177232) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898509) (lf 10940022812) (lf 1107986671322202150) (lf 44531361898509)) (node (lf 65424767508519) (lf 9371729702649489375262) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1130511267736879112) (lf 1761367) (lf 1761367)) (node (lf 8121147509) (lf 1044909887320277000) (lf 8121147509) (lf 8121147509))) (node (node (lf 1237129) (lf 5235040320) (lf 9003074066341757288518) (lf 1237129)) (node (lf 8389107741) (lf 7896026214343152943150) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 828747553519894548) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 7231952416195958210572) (lf 3285391) (lf 3285391))) (node (node (lf 7046832167) (lf 16912449603) (lf 7046832167) (lf 7046832167)) (node (lf 963880284776317062) (lf 900819986267308086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852630117) (lf 138005084799014) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 8707538824106122330132) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 8560081965106489327636) (lf 1597575)) (node (lf 15771984011) (lf 11543085072) (lf 15771984011) (lf 15771984011)) (node (lf 5436416009) (lf 138550679928886) (lf 5436416009) (lf 5436416009)) (node (lf 16577781959) (lf 1130538758212337712) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3211649) (lf 7305703376888051138596) (lf 13624270987)) (node (lf 4362477585) (lf 7527091322972686172188) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412365) (lf 15033172046) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641320629) (lf 6051162634893771505672) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 8560118009296671146032) (lf 14161207443)) (node (lf 4362543159) (lf 10603839518) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553853078) (lf 137998104838156) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905574121656) (lf 8707745983091911983112) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 85837127663780156267462668) (lf 13422362691) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 963865983540903982) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1130511268676403222) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 8781325797102559870990) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 6493992586751244533782) (lf 4630683653)) (node (lf 95119232770189) (lf 954862082686615568) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249747592) (lf 14227767360) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 891820488761327684) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 112163272884240) (lf 8781532974780047196196) (lf 112711552835717)) (node (lf 64325255864341) (lf 7822338307344378200092) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718232147) (lf 136353804124246) (lf 7718232147) (lf 7718232147)) (node (lf 66528440148023) (lf 8707502788712033533960) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295474325) (lf 95662008434734) (lf 7305793459875714990136) (lf 14295474325)) (node (lf 1007679) (lf 98967589650476) (lf 1007679) (lf 1007679)) (node (lf 1549304248956256328) (lf 1130538755796418572) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9335178535360133824700) (lf 9003074032256896827400) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100797085) (lf 1597518) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 794717) (lf 828752499644497956) (lf 794717) (lf 794717)) (node (lf 3359007) (lf 1071934784022036494) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 7305703369191469744150) (lf 2617319431)) (node (lf 26941189349415) (lf 963880277192015888) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 13422411848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833036972) (lf 1130531063107223622) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 43433863667727) (lf 774708756574732316) (lf 882802288551657510) (lf 43433863667727)) (node (lf 103915996881045) (lf 7379472335485979164702) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 698139315229851656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310323415) (lf 6789140484234552836104) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546503) (lf 107214598160438) (lf 8707755023276515573828) (lf 10671546503)) (node (lf 2056363) (lf 11543363628) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1130517865209397262) (lf 1826971) (lf 1826971)) (node (lf 8523817025) (lf 7231862344203410636812) (lf 8523817025) (lf 8523817025))) (node (node (lf 98967590576290) (lf 14362894422) (lf 98967590576290) (lf 98967590576290)) (node (lf 56630687948871) (lf 9298167918430513791028) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990887) (lf 138001863180326) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 8560181040999756775438) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1140924423) (lf 3252619) (lf 9076734915458884042774) (lf 1140924423)) (node (lf 855780697969082510) (lf 15033171984) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8117504253868195217548) (lf 13690847308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 1130534363923857512) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 1144000075715338268) (lf 1071964470836232230) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 7896026205547059920926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667591) (lf 1130517864806744072) (lf 7986667591) (lf 7986667591)) (node (lf 8121147449) (lf 6789194527430081380360) (lf 8121147449) (lf 8121147449))) (node (node (lf 1515669) (lf 123156241842240) (lf 8781713156148537688168) (lf 1515669)) (node (lf 12684992669) (lf 95662746632238) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1130512368053829652) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 7305793435686459179020) (lf 3350935) (lf 3350935))) (node (node (lf 3825606693) (lf 17047249022) (lf 3825606693) (lf 3825606693)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1130504673351368752) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 7231862348601457147924) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 792714901499199508) (lf 155653)) (node (lf 7046733833) (lf 900806791724777488) (lf 7046733833) (lf 7046733833)) (node (lf 5436416071) (lf 1008906378532208694) (lf 5436416071) (lf 5436416071)) (node (lf 7047274535) (lf 936845489918836784) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205138888510980100) (lf 3187075) (lf 792723697592221732) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 9371657643955939688476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806791) (lf 9371900864724097204300) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 1130534364192292972) (lf 2007157) (lf 2007157))) (node (node (lf 10035389073414974177288) (lf 89620801503262) (lf 1044949469739221030) (lf 10035389073414974177288)) (node (lf 135801968418967) (lf 963857187447767070) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 1071941932593037320) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 991337) (lf 8707655911099364409352) (lf 991337) (lf 991337))) (node (node (lf 253979) (lf 136347495456832) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 1116988373153087534) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1130533258775068692) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 9076689873965052117004) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3539279) (lf 8707691946493453205524) (lf 1597587)) (node (lf 26941055082509) (lf 918829986595848208) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 954875276826345536) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 936849887965347896) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 24740957888523) (lf 95668450738192) (lf 9076590807967389319204) (lf 24740957888523)) (node (lf 1466419) (lf 1008892084880932892) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 117661971955796) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641074869) (lf 7674476113383164837896) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190509587) (lf 918841537910636588) (lf 7674728336952530599984) (lf 46731190509587)) (node (lf 8120705081) (lf 117658348077086) (lf 8120705081) (lf 8120705081)) (node (lf 6510272585) (lf 882790748511567884) (lf 6510272585) (lf 6510272585)) (node (lf 2072827) (lf 8707754990291166740488) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 1144019320927797406) (lf 1144009971320078382) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523603999) (lf 1062934734277804054) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 7231862345302922264590) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 8560027923010472411158) (lf 13221568645)) (node (lf 103915728511117) (lf 900819985864507408) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 1135030259721961536) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1044942876092203076) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 117653516083216) (lf 9076689887159191650340) (lf 918828892453707914)) (node (lf 93091568025196665124454420) (lf 1144000075715428380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309215443) (lf 138553498501216) (lf 16309215443) (lf 16309215443)) (node (lf 136905775538391) (lf 8707529810309797806088) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7822230220957683957892) (lf 107214061289518) (lf 8560181064089500958776) (lf 7822230220957683957892)) (node (lf 1548459) (lf 963864884029161516) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 85221680922638) (lf 680011) (lf 680011)) (node (lf 140204310388927) (lf 6789041407241773760524) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 319523) (lf 963886874261880899) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 7527172400960118521908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1044925283906158628) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 9076590795872761413646) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3342701) (lf 7305739397988488773654) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 13690830864) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082829) (lf 9298113886230101524552) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 1130538759688732742) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 86871016292486) (lf 900809546141335580) (lf 1098975073886666790) (lf 86871016292486)) (node (lf 9002839869819446395028) (lf 7379481342685233922078) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 85221278269448) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372063017957968363702) (lf 9002749773083725561864) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429905047) (lf 12215148598) (lf 9076734940747651481668) (lf 14429905047)) (node (lf 4362575917) (lf 136350985551916) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 1130534357884059662) (lf 1663131) (lf 1663131)) (node (lf 8120967233) (lf 936825693676027916) (lf 8120967233) (lf 8120967233))) (node (node (lf 88859811120685952352403462) (lf 15033983072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 9298276004821570879540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 127553751547942) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 9076842997451894620174) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 936830091722539028) (lf 1138821)) (node (lf 7046897673) (lf 1116979577059786768) (lf 7046897673) (lf 7046897673)) (node (lf 5436416069) (lf 9150539923744552026166) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 1062946279485440048) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3416479) (lf 936838887815561252) (lf 1138699)) (node (lf 26941189365777) (lf 8264916049926136627228) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028197523471) (lf 136353133035596) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 1130538762238869612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 10603749406) (lf 1099005860212703270) (lf 1204243)) (node (lf 1107986675685277846) (lf 7822320294045380313118) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135804653068487) (lf 1107970729612066824) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554745) (lf 7305739390291907379208) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269907) (lf 918844280247222307) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 7822320302841473335342) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 738675561106538518) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 6051198666989325418510) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 8560181044298291658772) (lf 1409359877)) (node (lf 90671650296583557193433100) (lf 1116988373152940048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455598217) (lf 1144026463994478656) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638249672) (lf 1062950677531951160) (lf 15638249672) (lf 15638249672))) (node (node (lf 42334217805837) (lf 10939269136) (lf 8560118002699601379364) (lf 42334217805837)) (node (lf 16308936883) (lf 1144000075715313692) (lf 16308936883) (lf 16308936883)) (node (lf 12396576851988690042896) (lf 123159530176596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1117027414004367540) (lf 639585916427550728) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10182981059645083369476) (lf 954857689941966892) (lf 9076689893756261417008) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 139648580960286) (lf 16711622837) (lf 16711622837)) (node (lf 8120967253) (lf 936833944040112140) (lf 8120967253) (lf 8120967253)) (node (lf 2072701) (lf 8707800026287440527368) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 1135019264605519939) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 1130538756467507222) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 8781388847497343172622) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 828744798566662166) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1116992771199516688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 1135043453861691456) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429720636300764741676) (lf 1071964473856475204) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25839664226315) (lf 1335312) (lf 9002947946860493013028) (lf 25839664226315)) (node (lf 134702322573477) (lf 123155772080156) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 138555109113976) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 6493929528659879837704) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256632915856606773254) (lf 1135014320159031342) (lf 8707800052675719594040) (lf 10256632915856606773254)) (node (lf 1564843) (lf 7822320301741961707564) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1130500273023090702) (lf 1810643) (lf 1810643)) (node (lf 1148555360443547838) (lf 6051207673089068548108) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 954875284611965122) (lf 963869282075787316) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 827427) (lf 1071946881670430756) (lf 827427) (lf 827427)) (node (lf 3162407) (lf 8781478919489890746382) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 8560172038198548529174) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 123151745400848) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 123158724870216) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1130533262801600592) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 89620667285532) (lf 936849882931986470) (lf 783713206178758790)) (node (lf 31339772796967) (lf 95668115193886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 828747552714588168) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372058511608756486326) (lf 882780298319020040) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237141) (lf 112161125400640) (lf 8707800060372300988486) (lf 1237141)) (node (lf 4094074909) (lf 98967723868206) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 137998641709076) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 7305703363693911605260) (lf 3195139) (lf 3195139))) (node (node (lf 7046750245) (lf 16643981379) (lf 7046750245) (lf 7046750245)) (node (lf 127007083520135) (lf 12214337590) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315726437) (lf 130852286480422) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 6493929535256949604372) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 7231916391796985692180) (lf 1138823)) (node (lf 15772000427) (lf 900814488306286608) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 9298167919530025418806) (lf 4899512329) (lf 4899512329)) (node (lf 15638257863) (lf 1098975076504469552) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3383707) (lf 1107975676205776932) (lf 9597722763)) (node (lf 4362477613) (lf 7822230220953321111580) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465358) (lf 14227767374) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187076642734132) (lf 1130538762373087342) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013707411) (lf 1144001175226966046) (lf 7231952435987167510576) (lf 12013707411)) (node (lf 35737953558581) (lf 9371864810638310735902) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 1130484879725854732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708437688) (lf 7305793433487435923464) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10478020865789331144716) (lf 954873077803057187) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341871) (lf 7822338317239982850094) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 1130500273559961622) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 6051207674188580175886) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 9003074038853966594068) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 98960341893136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 936859236700815496) (lf 136347495546944) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 1130537659237564472) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 109964249595920) (lf 7305793448880598712356) (lf 112711552835723)) (node (lf 1482805) (lf 109961632350236) (lf 1482805) (lf 1482805)) (node (lf 15034097864) (lf 139652204838996) (lf 15034097864) (lf 15034097864)) (node (lf 69827109511283) (lf 7305550239107557474312) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14295408787) (lf 13087637548) (lf 9003056039848619868208) (lf 14295408787)) (node (lf 499755) (lf 95669054717996) (lf 499755) (lf 499755)) (node (lf 1549304248956272724) (lf 1062934733606715404) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1139548161054703804) (lf 9003056017858387312648) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14966579343) (lf 117653516173379) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1130500274499485732) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 891790796242862094) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1107967979624382486) (lf 1105927)) (node (lf 8707709974640019669132) (lf 918844280247222288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 7896125307828606435400) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 936857584546742342) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863553039) (lf 139648916504592) (lf 9076843009546522525732) (lf 43433863553039)) (node (lf 101716973625493) (lf 138548935098396) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 1130480481410842632) (lf 5704818709) (lf 5704818709)) (node (lf 140204310421719) (lf 8707538817509052563464) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671546515) (lf 100066497396790) (lf 9076861034940148318264) (lf 10671546515)) (node (lf 1466523) (lf 8265060173910305767468) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 882790748645785614) (lf 1827027) (lf 1827027)) (node (lf 8523849825) (lf 738667307253137420) (lf 8523849825) (lf 8523849825))) (node (node (lf 88255274414894044026257412) (lf 14362001443) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 954875284410613892) (lf 8265105214304626065460) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 942147) (lf 101165472088102) (lf 942147) (lf 942147)) (node (lf 3391789) (lf 8560172033800502018062) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 8560181045397803286550) (lf 13355901063)) (node (lf 131403519221903) (lf 963886874261880848) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 139651399532616) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 1130538760359821392) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175854089) (lf 10469531676) (lf 891820483057057830) (lf 26939175854089)) (node (lf 65424767508503) (lf 7822230222052832739358) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151175) (lf 891797947497889800) (lf 5839151175) (lf 5839151175)) (node (lf 991351) (lf 1062924286098194440) (lf 991351) (lf 991351))) (node (node (lf 1515671) (lf 13086867520) (lf 9076861042636729712710) (lf 1515671)) (node (lf 12685058221) (lf 8264961095818015064110) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1130504671472320532) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 7674674273965792755724) (lf 3293443) (lf 3293443))) (node (node (lf 3825524745) (lf 16913031292) (lf 3825524745) (lf 3825524745)) (node (lf 1035937878814244998) (lf 7822320307239519846454) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 135250333057062) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 738671705299648532) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3539277) (lf 7231952420594004721684) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1116987273641295888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 139650191573046) (lf 7047028745) (lf 7047028745)) (node (lf 1108016365787996358) (lf 882806692436803640) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 7453250302387237781643) (lf 89620666875920) (lf 7674638258362913259556) (lf 7453250302387237781643)) (node (lf 11879694508) (lf 8264961085922410414108) (lf 11879694508) (lf 11879694508)) (node (lf 44535523155985) (lf 16643981390) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664576213) (lf 630578717172793352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161436819) (lf 819749701120606252) (lf 8707691961886615994416) (lf 14161436819)) (node (lf 66524816023607) (lf 1116979577060179998) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 792718755963994124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 8781532959386884407304) (lf 1024123) (lf 1024123))) (node (node (lf 10537312397) (lf 13423370312) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 1008901980485697582) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1130512368188047382) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 9076473702282449567758) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 6789140491931134230550) (lf 4630814725)) (node (lf 130303739125925) (lf 1008905279020367888) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249731208) (lf 1117009263874179136) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 891820486613844036) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 10939383824) (lf 7674737337554715590692) (lf 112711552966797)) (node (lf 64324987297813) (lf 8265060165114212745244) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151123) (lf 138552827412566) (lf 5839151123) (lf 5839151123)) (node (lf 69826975031351) (lf 8781289765007005958152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147925125) (lf 918829992434565166) (lf 8560172056890246201400) (lf 12147925125)) (node (lf 417835) (lf 9150395803058917769260) (lf 417835) (lf 417835)) (node (lf 778333) (lf 698139315632504846) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 9076861008551869251592) (lf 2089087) (lf 2089087))) (node (node (lf 1843359) (lf 136347495546947) (lf 1843359) (lf 1843359)) (node (lf 97926681115943860034904130) (lf 100067638165556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 794705) (lf 1130504672546062372) (lf 794705) (lf 794705)) (node (lf 3408159) (lf 6789194530728616263694) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 7674638250666331865110) (lf 4764803079)) (node (lf 26941189316623) (lf 1008916274136809488) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 1135017065582280776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 1062958374113345606) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81605370723237347941498886) (lf 783715955829489692) (lf 891809487940616230) (lf 81605370723237347941498886)) (node (lf 134702322458773) (lf 8264916051025648255006) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 1130484879457419272) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323383) (lf 7305649318299359805448) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12282224791) (lf 954863187500105782) (lf 8781541999571487998020) (lf 12282224791)) (node (lf 2056347) (lf 116559775957036) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1044920335231418382) (lf 1728715) (lf 1728715)) (node (lf 8523620417) (lf 7305649320498383061004) (lf 8523620417) (lf 8523620417))) (node (node (lf 94569074278532) (lf 1117010363385823299) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834057990151) (lf 9371954894725486215220) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892547) (lf 108862053597222) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 8781541969884674048014) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1140924421) (lf 3277175) (lf 8707908120375079010326) (lf 1140924421)) (node (lf 1071961176731410602) (lf 16643981328) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 8707800064226900869260) (lf 1117004865827618892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880275) (lf 1099005862830047336) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 774708756708950046) (lf 936857579513495590) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 1044920334828765192) (lf 5839052823) (lf 5839052823)) (node (lf 8121131113) (lf 7231916385199915925512) (lf 8121131113) (lf 8121131113))) (node (node (lf 12416360585) (lf 123158389325888) (lf 9076861061328427384936) (lf 12416360585)) (node (lf 16980091053) (lf 954858784151830574) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1130517865612050452) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 7674728317161321299980) (lf 3449251) (lf 3449251))) (node (node (lf 3288637449) (lf 1144052852273938499) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453701) (lf 9150485880549023481910) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 882802294390292528) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 828743699055034388) (lf 155655)) (node (lf 3825606665) (lf 954849988058529808) (lf 3825606665) (lf 3825606665)) (node (lf 44535120453641) (lf 12214452278) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 1130517867491098672) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004103) (lf 3219847) (lf 828752495148056612) (lf 13490004103)) (node (lf 1450033) (lf 6715389547731715719196) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 117661435084876) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867123) (lf 1099008061853302892) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389090457605750796) (lf 954849988058832926) (lf 1062963868517138470) (lf 10035389090457605750796)) (node (lf 855785096552530070) (lf 10603724830) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 135804116164807) (lf 1130534357481406472) (lf 135804116164807) (lf 135804116164807)) (node (lf 991289) (lf 9002803816279254106120) (lf 991289) (lf 991289))) (node (node (lf 221203) (lf 138546787147840) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 1135002771931004974) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1071941933398343700) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 8560226075896518934540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 9076626827968315326484) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 95662746484752) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 963882476215304256) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 1130517868027969592) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740957921293) (lf 95662008287248) (lf 7231952429390097743908) (lf 24740957921293)) (node (lf 3691421747) (lf 10469507100) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 9150548947436481200212) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664330421) (lf 8559919828922833928200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 94568939372588) (lf 8560172052492199690288) (lf 46732801187861)) (node (lf 12416639157) (lf 123155906297886) (lf 12416639157) (lf 12416639157)) (node (lf 8120967255) (lf 1130511268005314572) (lf 8120967255) (lf 8120967255)) (node (lf 2089211) (lf 8781541966586139164680) (lf 2089211) (lf 2089211))) (node (node (lf 10551816850382935736334) (lf 13691543628) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543153) (lf 7896161322331974303790) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 1130533258909286422) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 7305649321597894688782) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 8781388851895389683734) (lf 10000375941)) (node (lf 130304812916909) (lf 954863182198259728) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772246155) (lf 16643981376) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 1130531062973005892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707908) (lf 123156241842192) (lf 8560226089090658467876) (lf 918828892453707908)) (node (lf 101716973740197) (lf 8265096193911231774748) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 139653010145376) (lf 14430134419) (lf 14430134419)) (node (lf 136905775538359) (lf 9002677715489687502856) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237015) (lf 11678277678) (lf 8707755016679445807160) (lf 1237015)) (node (lf 1548443) (lf 1008900880973955116) (lf 1548443) (lf 1548443)) (node (lf 1007699) (lf 137998239055886) (lf 1007699) (lf 1007699)) (node (lf 140204310257855) (lf 7674485122781442850828) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1351843) (lf 963886881576763476) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 109963242962996) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 1130531060825522212) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 7231952417295469838350) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3162479) (lf 8560117995003019984918) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 1117004865827602448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 117661166649416) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 1044949473161969744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95667109314694) (lf 918823944650850332) (lf 1107982273275625510) (lf 95667109314694)) (node (lf 9002857884217955877012) (lf 783713201815928862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 137997836402696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372063017957968232630) (lf 9076536749378697986056) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118208171532435) (lf 12214362166) (lf 8707908145663846449220) (lf 118208171532435)) (node (lf 4362575901) (lf 138550008840236) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 1130485979774369812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1729451534465302624) (lf 1044912086343532556) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 3288653861) (lf 1135030262339436640) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821735768159698950) (lf 9372062981116543303732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 138004279394342) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 9076861011850404134926) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1044916484390043668) (lf 1204357)) (node (lf 3154485291) (lf 1144001175226662928) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 117659958689846) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1130533260654116912) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3441021) (lf 1044925280483065892) (lf 1006739467)) (node (lf 4362477615) (lf 94568469331996) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465414) (lf 138552156323916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434676557187077582389332) (lf 1099009161364930670) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1543675923) (lf 13087522846) (lf 1108013059601661990) (lf 1543675923)) (node (lf 1107989974287310998) (lf 109961766567966) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976533143) (lf 1130538755527983112) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456441) (lf 7674674271766769500168) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 109962840309806) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 85222217793558) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 666610812726706190) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 8707754996888236507156) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 1135002771930857488) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595131529) (lf 116553870327872) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093896) (lf 1130533261190987832) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017446539126980612) (lf 4496818192) (lf 8707691955289546227748) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 7527172387765978988572) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 9371954912317672259668) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135041812513849524) (lf 6493893499862860808200) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10182981059645553156100) (lf 1008900885470511148) (lf 8560226095687728234544) (lf 10182981059645553156100)) (node (lf 136351858475188) (lf 783720897457799212) (lf 136351858475188) (lf 136351858475188)) (node (lf 8120868937) (lf 1130517865075179532) (lf 8120868937) (lf 8120868937)) (node (lf 8389566573) (lf 9076734907762302648328) (lf 8389566573) (lf 8389566573))) (node (node (lf 86441664369572064459407374) (lf 1144026466477916236) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 9298167915131978907694) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 90170355662884) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 9076536752677232869390) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 882787994900414486) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 5235015696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162635) (lf 1144052852273938496) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639757) (lf 1130534361507938372) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25839664226311) (lf 548880) (lf 9076734923155465437220) (lf 25839664226311)) (node (lf 134702322573461) (lf 9298167905236374257692) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704933445) (lf 139654620758136) (lf 5704933445) (lf 5704933445)) (node (lf 136905775440087) (lf 6789077433839769534472) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10256777031044682629126) (lf 918833290969448500) (lf 8707908139066776682552) (lf 10256777031044682629126)) (node (lf 1564827) (lf 109962706092076) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 828747553117241358) (lf 1810635) (lf 1810635)) (node (lf 1148555359906676926) (lf 6493929530858903093260) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3557138469) (lf 1117009263874179139) (lf 3557138469) (lf 3557138469)) (node (lf 7822338331541218279556) (lf 12080234548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 1107975678689460260) (lf 876647) (lf 876647)) (node (lf 3211559) (lf 9076626824669780443150) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 8707745990788493377558) (lf 13355786375)) (node (lf 131403519221931) (lf 638992) (lf 131403519221931) (lf 131403519221931)) (node (lf 121510062301325) (lf 9150593976835685220424) (lf 121510062301325) (lf 121510062301325)) (node (lf 139654017663150) (lf 1071971070926241872) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9346855575561) (lf 85767142006812) (lf 1044936275599491110) (lf 9346855575561)) (node (lf 34638441930775) (lf 9150368773764572102686) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002017000365523092) (lf 1130504670667014152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 891787497707978760) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 112155286855744) (lf 9076734941847163109446) (lf 10134659209)) (node (lf 8389107765) (lf 7379517380278345973806) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 792718756500865044) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 7674638245168773726220) (lf 3219847) (lf 3219847))) (node (node (lf 3825606695) (lf 16644595832) (lf 3825606695) (lf 3825606695)) (node (lf 127008023044231) (lf 1116992771199598646) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 138004682096678) (lf 7852597349) (lf 7852597349)) (node (lf 3506491) (lf 7231799298206673846292) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 7305703368091958116372) (lf 1204359)) (node (lf 11745452171) (lf 918828887084204048) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 9371954895824997842998) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130537658700693552) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3473791) (lf 6789194542823244169252) (lf 13624254603)) (node (lf 3288702993) (lf 98966515908636) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 1144030862041055310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028083) (lf 1130538762775740532) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 7305739412282139934768) (lf 14161191059)) (node (lf 3825655861) (lf 954849988058923038) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951382) (lf 738675560435449868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 7674728314962298044424) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164998020038606868) (lf 963880277192015907) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 112161863598126) (lf 8523341855) (lf 8523341855)) (node (lf 6510338127) (lf 828747553654112278) (lf 6510338127) (lf 6510338127)) (node (lf 3375377) (lf 7305586271203111387150) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 9076861015148939018260) (lf 4630618117)) (node (lf 97318390292645) (lf 900818886352863248) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 139646433083456) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 1107986673805738040) (lf 7449960491) (lf 7449960491))) (node (node (lf 95118293049477) (lf 112161125400592) (lf 7674728330355460833316) (lf 95118293049477)) (node (lf 29140480991253) (lf 9298059818845317169180) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 9298276022413756923988) (lf 123159329734856) (lf 123159329734856)) (node (lf 69827109511255) (lf 7674485120582419595272) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10537312389) (lf 1116987276527599660) (lf 9076843016143592292400) (lf 10537312389)) (node (lf 516147) (lf 9371729710346070769708) (lf 516147) (lf 516147)) (node (lf 1549304248285167688) (lf 1130533258238197772) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1139548161054572732) (lf 9076842994153359736840) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8191210140077751713934) (lf 1335374) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 139649654702126) (lf 1663171) (lf 1663171)) (node (lf 6510338129) (lf 828752495148040219) (lf 6510338129) (lf 6510338129)) (node (lf 3490077) (lf 936826793187655694) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3228009) (lf 6789194535126662774806) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 109956397858832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554371817676) (lf 1130517868967493702) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 25840603750411) (lf 139646432993296) (lf 9076861023945032040484) (lf 25840603750411)) (node (lf 134702591025317) (lf 139648446742556) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433429) (lf 698136016694919176) (lf 7852433429) (lf 7852433429)) (node (lf 140204310421687) (lf 738665108229881864) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282159251) (lf 918834390481076278) (lf 7674737355146901635140) (lf 12282159251)) (node (lf 2056371) (lf 112161729380396) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1130512367651176462) (lf 1827019) (lf 1827019)) (node (lf 8523849793) (lf 6493992581253686394892) (lf 8523849793) (lf 8523849793))) (node (node (lf 99517413499013) (lf 14362632278) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 117659824472116) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 138001057775654) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 9076680867865308987406) (lf 3457325) (lf 3457325)))) (node (node (node (lf 891795199122014343) (lf 3162487) (lf 9002902903167637831702) (lf 891795199122014343)) (node (lf 131403384971407) (lf 14227767312) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 9298276015816687157320) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 1062977065811017832) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 13087506460) (lf 1044942872669356070) (lf 44531361898505)) (node (lf 65424633159703) (lf 98966650126366) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151127) (lf 1130512367248523272) (lf 5839151127) (lf 5839151127)) (node (lf 8121147497) (lf 1098953083654029320) (lf 8121147497) (lf 8121147497))) (node (node (lf 12416376969) (lf 116559171977280) (lf 9076897071433748742214) (lf 12416376969)) (node (lf 12685058205) (lf 100067235512366) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1130511268542185492) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 8707691942095406694412) (lf 3318163) (lf 3318163))) (node (node (lf 7046897703) (lf 17046986878) (lf 7046897703) (lf 7046897703)) (node (lf 8486466154191170060422) (lf 7896107283534492270646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 138005219033126) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 6493992585651732906004) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 7305739396888977145876) (lf 1335435)) (node (lf 1417261) (lf 819750793317302288) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 109956397858880) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1130511270958104632) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 85766403489808) (lf 8560081973902582349860) (lf 1155085)) (node (lf 11879694508) (lf 100066027552796) (lf 11879694508) (lf 11879694508)) (node (lf 53331750412361) (lf 16912449614) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576181) (lf 6493884492663606050824) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 94568939257900) (lf 9002839867066505691184) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 1134993975838097438) (lf 8120639543) (lf 8120639543)) (node (lf 6510272597) (lf 1130500272888872972) (lf 6510272597) (lf 6510272597)) (node (lf 1040507) (lf 9076680864566774104072) (lf 1040507) (lf 1040507))) (node (node (lf 12684861581) (lf 112161125417036) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 11677581358) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1130517865746268182) (lf 6376054815) (lf 6376054815)) (node (lf 3358995) (lf 738668406764765198) (lf 3358995) (lf 3358995)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 7231862349700968775702) (lf 9463472261)) (node (lf 103915728511141) (lf 12080021520) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 14362001472) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1130512371275055172) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907278172292) (lf 5235040272) (lf 8560181053094384680996) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 112160655638556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 139652339056726) (lf 14430150867) (lf 14430150867)) (node (lf 113039213253971786519593046) (lf 6493920521460625080328) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 14295408773) (lf 918841538044854318) (lf 8707746009480191049784) (lf 14295408773)) (node (lf 94905178124558540946620442) (lf 7527091331768779194412) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 738668406630473742) (lf 761931) (lf 761931)) (node (lf 8523800687) (lf 9003083039456151584776) (lf 8523800687) (lf 8523800687))) (node (node (lf 1843357) (lf 138546787237955) (lf 1843357) (lf 1843357)) (node (lf 97926090784102505085681668) (lf 963869282075672628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321425) (lf 882795697320525860) (lf 15101321425) (lf 15101321425)) (node (lf 3440927) (lf 7674638246268285353998) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 8560081966206000955414) (lf 1543626759)) (node (lf 61026184060967) (lf 13422362640) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 1144024264971239496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554371571884) (lf 1130533262130511942) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 96217938911371) (lf 819744752848519196) (lf 936845484885409830) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 94568603549726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 698140414741495816) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 7674584199774221926408) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429708439) (lf 954863182198366262) (lf 9076689904751377694788) (lf 14429708439)) (node (lf 9224227824150015983770) (lf 117659287601196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1130531059349127182) (lf 2056403) (lf 2056403)) (node (lf 8389599329) (lf 7674584201973245181964) (lf 8389599329) (lf 8389599329))) (node (node (lf 98967120789636) (lf 15033172003) (lf 98967120789636) (lf 98967120789636)) (node (lf 98531217821735768226848834) (lf 136351522422836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892515) (lf 138001997414438) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 9076689875064563744782) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133315338245) (lf 3309943) (lf 9003074039953478221846) (lf 40133315338245)) (node (lf 1071953480082866318) (lf 16912449552) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8707854109071898132620) (lf 8265096220299510841420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 1130537662458789992) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 878296495940796446) (lf 1044943972181000230) (lf 44533509398541)) (node (lf 101717107957911) (lf 100066161770526) (lf 101717107957911) (lf 101717107957911)) (node (lf 7986667543) (lf 1130531058946473992) (lf 7986667543) (lf 7986667543)) (node (lf 991349) (lf 7305703361494888349704) (lf 991349) (lf 991349))) (node (node (lf 1515657) (lf 1335360) (lf 9076870070726705397868) (lf 1515657)) (node (lf 16980091037) (lf 963865983540789294) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 1044920335634071572) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 8560172032700990390284) (lf 3482023) (lf 3482023))) (node (node (lf 7046832165) (lf 900805692213133328) (lf 7046832165) (lf 7046832165)) (node (lf 4899528773) (lf 8265060179407863906358) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 1130511270421233712) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7674584206371291693076) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 882786895388786708) (lf 77978150488493595035746308)) (node (lf 7046897713) (lf 963857187447488528) (lf 7046897713) (lf 7046897713)) (node (lf 7047028807) (lf 8265096208204882935862) (lf 7047028807) (lf 7047028807)) (node (lf 7449927719) (lf 1044931880975925296) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 3375485) (lf 882795691481808932) (lf 13490004101)) (node (lf 3288719405) (lf 7527046286976412385308) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806735) (lf 123158993305676) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727597867061) (lf 1130537662727225452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389090457605750792) (lf 963857187447791646) (lf 1071971067906097190) (lf 10035389090457605750792)) (node (lf 1107989974287311026) (lf 1116979577060065310) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 118211661586583) (lf 1098963530357309448) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032761) (lf 9076590792574226530312) (lf 8121032761) (lf 8121032761))) (node (node (lf 1286299) (lf 139648916504640) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 1144009971319963694) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1130534358286712852) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 8707908114877520871436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3211601) (lf 7305793440084505690132) (lf 1089541)) (node (lf 59926672416781) (lf 954858784151683088) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 13690830912) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080093896) (lf 1044936279022436408) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42333143965709) (lf 107214061027344) (lf 7305739405685070168100) (lf 42333143965709)) (node (lf 12282405043) (lf 1116978477548437532) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 9298122900026426048596) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135043461982863572) (lf 8707493781512778776584) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10182981046450943836164) (lf 94563235029036) (lf 7674737344151785357360) (lf 10182981046450943836164)) (node (lf 136901614297269) (lf 136350046027806) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120885321) (lf 891797947766325260) (lf 8120885321) (lf 8120885321)) (node (lf 2056435) (lf 9076689871766028861448) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 13690830915) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806208975238779568176) (lf 116559910174766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114603743) (lf 1130534358420930582) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 7674584203072756809742) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 9076536757075279380502) (lf 11074117765)) (node (lf 130304007577741) (lf 963870381587218448) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 16912449600) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429788191944845590604) (lf 1062957274601717828) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1171471) (lf 123151745310736) (lf 8707800041680603316260) (lf 1171471)) (node (lf 134702591025331) (lf 116558702215196) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 9298276029010826690656) (lf 16309182611) (lf 16309182611)) (node (lf 140204444672231) (lf 6051207670890045292552) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30238650327047) (lf 11677491246) (lf 9076689898154307928120) (lf 30238650327047)) (node (lf 2056381) (lf 11543248940) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 792718756098211854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443678942) (lf 666609713215078412) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 112162266251316) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1062939682415673380) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 7305739393590442262542) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 9076626829067826954262) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 1135019264605519888) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 9150548940839411433544) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 1130531063778312272) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95668115988618) (lf 918820090991370268) (lf 882806686598234150) (lf 95668115988618)) (node (lf 9002857885867424645268) (lf 7822203200455068467230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 792718755695558664) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150697582724241866934) (lf 792708304429432840) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782210711) (lf 1116992771199623222) (lf 9076861041537218084932) (lf 118209782210711)) (node (lf 8389140541) (lf 139649520484396) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 738675560972320788) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 1062926485121449996) (lf 3162371) (lf 3162371))) (node (node (lf 3825524773) (lf 1144037463741677664) (lf 3825524773) (lf 3825524773)) (node (lf 127008023060679) (lf 954863182198341686) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 129752774836262) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 6051207677487115059220) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1062930883167961108) (lf 1335429)) (node (lf 11745468587) (lf 783720896249823248) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1071953478740197424) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3539325) (lf 1062939679260983332) (lf 5033271307)) (node (lf 3288719377) (lf 9150359765465805717532) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 139651667968076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 112434676557187077582258228) (lf 1130537662861443182) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 82814444134824463330082835) (lf 1116979577060089886) (lf 1099008059235991590) (lf 82814444134824463330082835)) (node (lf 1107989974220161174) (lf 9150485867354883948574) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116066455) (lf 698136016963354636) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 8560117987306438590472) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 109962102161480) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 9298059828740921819182) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 137998775926806) (lf 16980353181) (lf 16980353181)) (node (lf 3195149) (lf 6493920524759159963662) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 8560226080294565445652) (lf 4630585349)) (node (lf 90673421184014633310388236) (lf 1144009971319816208) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035209) (lf 117653516173376) (lf 128107132035209) (lf 128107132035209)) (node (lf 16644907208) (lf 1071957876786708536) (lf 16644907208) (lf 16644907208))) (node (node (lf 95118293049483) (lf 109955994902544) (lf 9002839860469435924516) (lf 95118293049483)) (node (lf 16308953267) (lf 7822320292945868685340) (lf 16308953267) (lf 16308953267)) (node (lf 14027423944) (lf 136353669906516) (lf 14027423944) (lf 14027423944)) (node (lf 1135043461982617780) (lf 6789041405042750504968) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10537312403) (lf 11544059948) (lf 9076734929752535203888) (lf 10537312403)) (node (lf 516157) (lf 7527055302971760164908) (lf 516157) (lf 516157)) (node (lf 12691900407449786155080) (lf 1044920335097200652) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 114852565098911132447113276) (lf 8707908112678497615880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671546511) (lf 116559171977294) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 9371954891426951331886) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 137999715450916) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 792711602964316174) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 891795194289373206) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 524304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 918844280381472840) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 1130537660042870852) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 1597456) (lf 8707908128071660404772) (lf 25840603766799)) (node (lf 103916265447589) (lf 9371954881531346681884) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933397) (lf 139654889193596) (lf 5704933397) (lf 5704933397)) (node (lf 136905775440055) (lf 7231799291609604079624) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10256777044238822162438) (lf 12080930868) (lf 9076843020541638803512) (lf 10256777044238822162438)) (node (lf 2056383) (lf 918828887218683948) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 828740405016592398) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 7305586270103599759372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078338053) (lf 1135023662652096579) (lf 29140078338053) (lf 29140078338053)) (node (lf 918844288368394372) (lf 1116991671688085556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843843) (lf 96767425511462) (lf 843843) (lf 843843)) (node (lf 3260711) (lf 7305793436785970806798) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3195253) (lf 9076680872263355498518) (lf 10134610055)) (node (lf 105015240155279) (lf 136347495546896) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 136352864600136) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017630382) (lf 1130534362313244752) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 26939175854093) (lf 954852741669879836) (lf 1062950674377408550) (lf 26939175854093)) (node (lf 31339772698647) (lf 9297942726354516951070) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 882790748243132424) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440393833) (lf 936823494652772360) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416376981) (lf 10939383872) (lf 8707908146763358076998) (lf 12416376981)) (node (lf 4094009373) (lf 819750794927980590) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1130500273425743892) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 8560081960708442816524) (lf 3260675) (lf 3260675))) (node (node (lf 3288653833) (lf 16912769148) (lf 3288653833) (lf 3288653833)) (node (lf 1035945575462789314) (lf 1135007169977516086) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 134150821412902) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 8559964871516177481748) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 7674638249566820237332) (lf 1335431)) (node (lf 15772016811) (lf 94563234840592) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 136351656640566) (lf 7047094345) (lf 7047094345)) (node (lf 16040911047) (lf 1107982275759226928) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3506559) (lf 7231916400593078714404) (lf 11476787339)) (node (lf 35737416605713) (lf 9150395794262824747036) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 14362001486) (lf 1712209) (lf 1712209)) (node (lf 136905641320661) (lf 5239505895649074839560) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 7674674293757002055728) (lf 12013723795)) (node (lf 66524279136309) (lf 1008893184392675358) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108003719927611542) (lf 85221546704908) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905708339384) (lf 8560172030501967134728) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10478164998020038606860) (lf 963880284506996808) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 954858784151945262) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1130504671606538262) (lf 6510338079) (lf 6510338079)) (node (lf 3408145) (lf 7674521152677973508110) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3293529) (lf 738672804811276310) (lf 2483200005)) (node (lf 97318390292621) (lf 98961281417232) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044945627757707400) (lf 963886874261880896) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 1130538758749208632) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 112155286855696) (lf 8560172045895129923620) (lf 112710479093893)) (node (lf 31339638464533) (lf 918820091125661724) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 123159664394326) (lf 5839167571) (lf 5839167571)) (node (lf 69827109511223) (lf 8559928836122088685576) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147990677) (lf 95668450885678) (lf 9076861030542101807152) (lf 12147990677)) (node (lf 516139) (lf 7527082324569524437036) (lf 516139) (lf 516139)) (node (lf 1549304248956272712) (lf 1130537656284774412) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1139548160517701820) (lf 8781713103371979554824) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1302685) (lf 639043) (lf 1302685) (lf 1302685)) (node (lf 1728707) (lf 7822239241346715402292) (lf 1728707) (lf 1728707)) (node (lf 6510321745) (lf 828752501791981604) (lf 6510321745) (lf 6510321745)) (node (lf 3522845) (lf 1044913185855160334) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3260777) (lf 7231916392896497319958) (lf 1543577607)) (node (lf 1433647) (lf 954873077803057168) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 963880277192065096) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371817644) (lf 1044943975603830854) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 43432789794827) (lf 734173611149213724) (lf 828759092217905190) (lf 43432789794827)) (node (lf 134702591025301) (lf 9372080982320913285148) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1130481580922486792) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 6493992579054663139336) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429642899) (lf 100066497511478) (lf 8560181070686570725444) (lf 14429642899)) (node (lf 1400987) (lf 9150503889449974857772) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 936833944174329870) (lf 2056415) (lf 2056415)) (node (lf 8523817057) (lf 6789140486433576091660) (lf 8523817057) (lf 8523817057))) (node (node (lf 810742502000967812) (lf 14362001475) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 123157382692916) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 107762541953062) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 7674737325460087685134) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3211639) (lf 9076689879462610255894) (lf 1122313)) (node (lf 131404458745999) (lf 14362001424) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 9372062992111659581512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398543) (lf 1134992876326379548) (lf 1062957271447273510) (lf 44533509398543)) (node (lf 93694038668630720082395158) (lf 7379517371482252951582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376054855) (lf 936833943771676680) (lf 6376054855) (lf 6376054855)) (node (lf 66528440295481) (lf 1107960283042988040) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220745) (lf 116553870237760) (lf 9076861048134287851600) (lf 1220745)) (node (lf 16980091061) (lf 900815587818078254) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 891797948303196180) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 9002839847275296391180) (lf 3326211) (lf 3326211))) (node (node (lf 7046750217) (lf 17046683715) (lf 7046750217) (lf 7046750217)) (node (lf 1035945575395639430) (lf 8265042165009354391606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 828759098861748272) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 6789140490831622602772) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 7674674278363839266836) (lf 1597579)) (node (lf 26941055131685) (lf 95661806960656) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 13422362688) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 891813891691561016) (lf 7047258185) (lf 7047258185))) (node (node (lf 15944059559947) (lf 94568939094032) (lf 8781442902787499622436) (lf 15944059559947)) (node (lf 1450158) (lf 954848888547180572) (lf 1450158) (lf 1450158)) (node (lf 44535523123217) (lf 17046683726) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104933028053) (lf 6789032397843495747592) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 900814494413422636) (lf 9076626843361478115376) (lf 1220629)) (node (lf 4362543157) (lf 1144001175227056158) (lf 4362543157) (lf 4362543157)) (node (lf 5839167561) (lf 828747552983023628) (lf 5839167561) (lf 5839167561)) (node (lf 1007731) (lf 7674737322161552801800) (lf 1007731) (lf 1007731))) (node (node (lf 14832345229) (lf 112155421147203) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 1116988373153202222) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 1044920335768289302) (lf 8523604047) (lf 8523604047)) (node (lf 3195157) (lf 6493992582353198022670) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 7305649325995941199894) (lf 10000343173)) (node (lf 97318390243469) (lf 1116991671687872528) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 1117010363385823296) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 936856485035114564) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 116559171977232) (lf 8781541981979301953572) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 9150503880653881835548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 9372062999808240975958) (lf 16309199059) (lf 16309199059)) (node (lf 113038991888536552793096246) (lf 7305577260705321746440) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14295670933) (lf 95668451000366) (lf 8781532985775163473976) (lf 14295670933)) (node (lf 1564861) (lf 100067101294636) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 738675560569667598) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 6051171644292049518604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15033680028) (lf 139646433083459) (lf 15033680028) (lf 15033680028)) (node (lf 97926681079912863791333380) (lf 1008905279020466228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 891802896575283236) (lf 15101305041) (lf 15101305041)) (node (lf 3473695) (lf 8560081961807954444302) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3260781) (lf 9076590800270807924758) (lf 2617368583)) (node (lf 61026184060943) (lf 112155421147152) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082885) (lf 7896161336625625464904) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1130534361642156102) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 89620667170844) (lf 1044931877552914470) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 6715398556030482104350) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 738675560167014408) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805189939383) (lf 8560027915313891016712) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282159239) (lf 963870386754863158) (lf 8560226106682844512324) (lf 12282159239)) (node (lf 1548349) (lf 123156845821996) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1062934733740933134) (lf 1728667) (lf 1728667)) (node (lf 8389599297) (lf 792710503452688396) (lf 8389599297) (lf 8389599297))) (node (node (lf 3691372583) (lf 15033720928) (lf 3691372583) (lf 3691372583)) (node (lf 98530627489893313900199942) (lf 138550545711156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 114359611818022) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 8560226076996030562318) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4899020805) (lf 3342711) (lf 9076861016248450646038) (lf 4899020805)) (node (lf 8781505959783715651726) (lf 17046683664) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 116561923440716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 1130538761970434152) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398537) (lf 783715955963707422) (lf 1071965570347876390) (lf 44533509398537)) (node (lf 135802102669491) (lf 9371765731446508404766) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003799) (lf 1062934733338279944) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121131113) (lf 7674638242969750470664) (lf 8121131113) (lf 8121131113))) (node (node (lf 101165137297544) (lf 548928) (lf 9076897092324469669996) (lf 101165137297544)) (node (lf 1135011022027194524) (lf 1008901980485582894) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 15101305037) (lf 1130531059751780372) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 7674737324360576057356) (lf 3514795) (lf 3514795))) (node (node (lf 3825508361) (lf 10469212176) (lf 3825508361) (lf 3825508361)) (node (lf 57729259987013) (lf 112162400469046) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 891809493645049904) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 8560027921910960783380) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p33168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433430580590e1e432c33986ed213749f427c8811108a21f494586bc805b21bc402884b219a01dc85d805b0c1218a42ed908b03e607bc854909b0c5e10cc93e88111012211444187d10f0a4aa41968083004e00ac0168ffd08ea04fc1e952a983860ba40f192a184ae0a7a940c84510f9212e3088628900b431c42583b30c264a8437692a5219a422c0f990a90e1e432c339872d250200bc26892730d1a1dd63ba8804a54f220c43a52a58e1a4a8e94a90a8a54321bc425529f8f0e020a94ec613083e189a94dc02f24e64a26918808290df184c314484ba18e42ec42586ed00b64a54854870d0e1e4334865908b0c1249f427c86730e5a202c4088885108a21bc43e868d0d7e135417a92891ff9212e85d90c7252a42a484586290bb2183c30890c90c66433430681c300b60eac93e880b10122214441884b0f0a17540418673005e00ac86590b51ffa138c16b86aaa533020c015816f1ff94a5e001814ea52b07cc8455229902221144348662a44b184c912841f216a0ea40179228a44b0ecc1fa91e109964892949c6370cb14a4612e8662a51f18dc335528d8c1e19aa945c73b0e7a473c864528982de4102943c1791ff9489626884d5216a48947fe52858f361eea941c21706b94a0685a841f07e548c691887fea4ff00bc939527d8756182427c83e2a4f701340bf4237848608dc1ae5279905e202a93bc8450fa149d62aa8476a4e70ea42fb922989a20f0228cc3b3084248a228bc5170aa61462938c4bd0a2949be0bb8ffca4db134c1e043d187620f427aec0450336492a016c02d00523d72935c3ab07c60534934d265101d499e304850107c51e2e422878a861b186403683f486170c2c1a4830c90f31c3c31646718e9619c23c9c8790f250fbe1d983eea4cb219c3d342e780e20fca171c2e706820b8a931c4290c4d49862a7854907361d2a92fc6cb23e149760e2804703ad1d361a3833f0e99496e256857f09011f5643587d4a4b3083413444dd89ba159292bc0930179495633a86a8a4a70e5c1824abb81522aea928c0930181493e8d1835d0cfa0ac2374c6750d551b9637285d90dd149361d8857d0afe0f4a3f3c8810fcd492e04980bea49306340c380bea48f12fc34052459016490e442886ea3ef024c07151f5a3ea47da920c1c70422009291fc6f11a0d48f600b85e8a47718341f0c3ab07c148e61d5806707c521c64338870a46f0a9c1ae5235868a1592919c25b144948c6442878690532114414522f9012220c3c251ed802a47b2916c20f04f148ae2428a54911b2234416c881105948a602183d0a44f17a4393867b0ac9489602683d0a447183c314522194ee128464b43bf87520efa1eec3ab07b9487e4418808a43b15442b18478a4331c9c90c521b875217bc20683bea43319dc2b252178d4a1cd290ac43f0ad6116a909c15d0b5a06d2062c5af07421d32061c0c300160312908c4a50209483e2c283c508f1483639285ab0dba1d2a905c183072203640d552098e4a1b043a552078d3617a2902c7230b0e1a7c39c520399821d446625201988233143aa8cc28e6f162c39b51ff8e461cd48fec6750bd147ee0e2804105aa07723b6c04d07991dae003876d0ed50fde03983f6a3f31c94360874b0aa61a021fbc3b30a1e18641fb51f7a2321be489a51f58e0e1bd488f51f3873e1d3a8f8c39b0e91137e26d84df0ac947be2d981bea3db006c07151eb855e0d728f4c58508f920d635187148ee31dc441a8534957f286c55f80a9151d1d3e392874ea3cf0ec40e2804f004946d625e856490e7132c29a4001800a00048da479f910a1e7a432c88310c91dd63ba88729ac3358c6b08564a3cb013c1e751e3908a20128dac12b236a14d23e2c833110a1f128f0c4f10a69477e21187c98c26475a3bcc7790f91026e0c6809aa3bb029c0548a8ca3b7219c41a51d98132038a1f8c3b307e1475e1d983f2a3ab123c8e9c77d0f7d4746392874ca39f18dc3344133826604f401251cd8b0a139a8e5c61923930ecc1fb51c78afe12b423c481d912620728e2c8030f43219c3d0485d90f221728e1c6750d4d47062bf8478a37f46dc29851b5a36a1e7a8dec58106ee46ee3918736905f22143ff482190ba21e4400477d8efa20823e9c88b0fa51e0e3c1881d09291dee3bd882ea37314d48dbc7ff236b221441951b38fc622043d851878baa461c3fe47498e4a1d228d8c7ff110a214a8d7c189031a038a8d6c6150cd146ae107827aa353184431351a78bb2177c33451a586a20a0a8d1c1c703920d728d0c20f04a1467e52e8297169946762218564a3371c8c1bd86530e71466603480890016038a8cbc06f01c519be1c1866ea32b1df43cc81048f5f1fcc3cdc88b0f5d1dfe3bf879aa3270dcc12551918fe61f8644587e091670ed41db8564916322cc458802496db0a9c4244ab586ce0d9455a4849841e0dcc1ae47df830215ec0ca47cb870a0e0c5b6466f854a0bea336c8830f9503a633685d70cdd039e073801301d11e063c087de8ed31da442485d48fb721ac3ed47d791261f5a088c1110049463e25e84e89113222c444518d80d2038a8c5c7f10f73224c3dc47c1908e1f02448c893112146261b9824ca30f220c4245185830202940cb8b57820a29963d7888b0f2d286e5328b57014e286a532c0a5015629928c1c44108ed460664584991935) (ReplayFast.packedGroup 6 0x1fec3db47778fde1dda3c6c7ef0f191dce4228772906f211441b4811908a20423d4c8450f51206643588188f3321ac3cc47e391021f8a3b7c88b0edd0cf6445833c902f222c40b479d91261e72087c893021d1f9644987e4907f219c43d478f910a1e3a3b3c8830ecd175642785d4907b21342ea45479086151a41dc83f0a8d1fae42085468f3b20ec2a3476f907a151a19ec7eb0679043e3ce810e800f1dbc00347678ece001a3b9c773000d1dde3bb8006a5931834033848507c14b1e30b83eea5470184951430d87660c32402c40910090b9e1d982e6a48f1c9c923523b80ce48ea3a6c5a70e99484e0c492128e6f1c8c39b520b8b42482a3b6c3b10ed904760c5811c8d031c9c340421b838e086a3a3c7250e8d1d2e392874a888f0ed422341a1830e06820eec1c503b907660e281d883b707140ed43cd87620f321e9c3b107a5190639486408e6b1c8c39a47338e461cca398c7230e610fd61d983f48563072415844c9876e13220ebc1c503ad06d60c481b48e731c8c39c43cf87620f3a1e5c3b1079548361cd920c818b1c9406251e5876247928cdc58b23354b1603080671f394b0e23583cea5830d441a58306a57f12f4288466382a600922e2c5c50cc5095633a86ea849f093c1a182549dbb10848eb402d9dba00b295ed273236e14e2854c1a301c5422e30c91d6805b422c01681f521514ac603691d6a19300e486452798c2e475a5b6d27907c1211e14f884905411fb61cb8b6c8f6b1ed419e88470fd949de221847c9dbb05f476e526d8b5647ca866c76b1015432e95e814e9dbb3b7401681f7211543261d485ef24d943160d181be8f5f1ebc1d350bb87564ac285ad2190aca0464264509b848e0a82270c1150ac9137627084dc87830ea41e050418c2a4a3a7d3c07123911fa63968cca805b43143f48613005a21fe1fc862a8a17142c84d486f8b0a13a23f4c02d07f2431485d83ab0fd2014c85a86ed10fe3b7403580692082422c7d3860d10de42a4386870f219a432c27d82f50ce61afc43d8867101e0f9424590c9244b183c315486fa1761fa443f8edd211618340e180691f4e01ac82080530756431417792250c1e184486490cd04c2122c280886ea44b00b41fc862b218942d601683f90c5e431243fd0bb081200b242dc88510b51fa63f490ba90df078c93b83e48fd300b41fe90b507f210243d38edc8f5717dc26b86908f4f010c044415191261fa419e402da18a00b402987a700e601b4038908b20823b747d381c3244a21bc376870d0e1e433486582f50c1613f433986bf10f621fc43387ef0f9e1e243d581e3029e054400180cf01054896845806d1dba07cc85447a7805a48940be87a6a5730434952c4d3007204aa3d3d0c50f4e00b2136c26d06b93ff626a853490fb19d437047a7a176422c3068edd244a1e9c376870d0e1e4334865880509f219cc408884510fa1afc17a92b88f4f48940b9908b244a014c82090bb0c1a0eac27d83e3101e219c3d381791ffa043495252bb89161e4c9515225a1764894845860d215201ac82082ef0756014c95d52a38c0a122c1f0526f8bbe19aa912d2a31db900b6862802d1dba0fcc91247ff87521ffa912c02d1dba43140be8171215242ec9129041258213ec032842d216a4afc93752c185de422a912d2252152022401f8ffd008642d403284fb21160bbc95fc705257d0fce1d98613084e0fca277c6d1061513ae275854b09dd1ffe26980390a6a20cc41b8885108a1ffc43e83c10b8e1afa95fc10d09a6053c29a92bd8f561fbc41c52bb89f60f8c40788670f4e053c086926ea55f1b4428b480d87c21e4e06d879310194aa62ad85550a214a1e1a88278a50300f4044522582e2410243ac34304f1202621686268f4700e4269810d0782053c3fe807991061e8a016d0c5005a20243098079254621d438790cb0bee4aa485a487590de202643a86ed2176016c951870d0e1e433440490ca90ef0ec4024928090eb422c0f990a92176016c42590cd24fa13e40bc8173101e3ff48208867021a0bd43d3814e80f34abc37692a30e1e432c03c887721761c34866908b2572182c27e82f510e921de38690cd0e1e432c3768809a4fa13e44048883106214d426a928690eb19cc35f887710ea221444187ff1062489295cc17320814ade3ff84d3110a20cc29c52b58c66192a959c6f3197d4ac627d83e2a30f18cc8c352af90de01e485d908b0c1a0eac0f990a902f205cc7fe9041021a13ec1f1880f10ce1e9c952c14f05ea212c8665299821a053a94ac5db0bba009293bd27710214a0623a83cea18f11cc2338564a13714142b2419b8336011405f41b38366038a016d0c5005a170c2e392990dda4a9486692af218e4a54854870f2196422c2fb8059216a426c309860f2176432493e84f90e7a4a0284dc0590c56107c84d90baa55f4a642f890cb0e1e4a8a952d2a5253321bc425908b03e642a485d90cd00b2171c2e1927d09f220444048845110621f43c292af219a016417a929920814abe37986bea55b13e4940c81125021af294dc6c10bd1201602d927c805b4314016929521521c3c865908b00b24a6c85a880521764aae30992a9883e18aa402c02d254a433494a90a92116182c02c870f219619cc376927d09f22014408860f108a432443e928b8e7a1af2402c805005a4a9494a90a92116)) (q (ReplayFast.packedGroup 6 0x16d693e84f90b69129e8d386ea8123023c048843100860fe401684a7211a422424280610c020f84407921f23b62144629908f02e240dc27d8c5701e23d4c23a887307a5315e5349088894f05f42534c1d8b021cc2253c091011e0fe40168c1d215642f4964880f24ca017c0b8817720863ffc27d84a698a717ac3114c1d8122023c0b883f9005a07d4853903b259213ec40791db16db16ec29b4a6989f629a22dac80f23b614da048c091211a023c2109087005a0fe42da81771fe516d62dd8b988123024427acfa903ea05f47d041278c2e4722048c17d011e10845b6802d07f205c404881772156410c1778fff01ab043401c84d3242e0ea402f81c3106620c4417876b00f219b41e0814b0b8603540f14091805a023c1fc842116da05c402f81c303ea05dc81d8db51b720ea47fb810d00721fbc26987fd10061d9c3d091db0122023495c81270a7214d41b5856f032e16d427a8bf18f3a1eb25ccd2b70fdd2db685b81f521492c3e81e82ef214929ae3828fa094ab15f42734a438afe11da4cac0352169240e2fb83c090f713f485145b7867e0c3a26dc043079d0bb62f8872d0d25023e96c808f02e20bb47c98fa509f601940bb817d1f163e847ce82ef0c1a4a6493483e2894f0bbc94c42ed82e2023c96c82ed02fa136c016899505da00b40b8808f25b205f426d8485207640dc912904504c2129c18c8c1c8b6300e493944db805a40fc853908905de489485f8261161e129e5f88b89072e16c21fac4f9208d0bb60be92d9011e05c40bb82ed1f423ea40fa8f9c85db00b4176903b132a429a176c2ed07ea121496f90bc87eb315c1fa84fb21110fd602e82ef03ea42f47ff92c909f6203c932929885db16dc821408f805a0bb4016808f25ae01b41fa90c8811f023c43b803d02e200b40bb92d907a20f3c2c2846709b6129c24f887b09d2154c2e08c9890f700b496c808f007a0f3c1e8858508ce05c443b817d09b6127c01e802d10f60f4448186a30c5d28ee5cc814916dd240e9618bcd063e30c22d8ca430505136e016817d258605dc2d88a5509b628ea3a2c5530b81136e43d84db25964b3443e8b0f0b5e240c3a24a5594aa21ea2d8c02d02fa4b0c0bb85b114770b8c27485530b8229ac24e848514763fec15c90c094d729a42918a6a8b6321ec26d92cb0b62169c43e8a55a44a49aa43ec6110e1221f22d8d2d3034621ec2d892250e8b21ec9358611108a1c2433a87450c821b9c521c351060928de524814914ed264e156811c910b2214855908503e242523d1c5c3077d023e0478171005a0bb43d18f3f1f463e4c22989931f4a13ec62981771f16134c5218c5e932701b41fa8fad1f511e8e016808f05da05c43d192d502ee28dc02e802d132a42cc7ad8ffb075200d40468453021a134c1de87fd0ece262c4c98a438b0a139c2ad8478946f3d2c81f80f124551e8e016808f05da05c43d18a3700ba05f40bb8995216642f47ad8ffb214e0ea401a90b50bde1c1c046810d0ffa20bc3b388530ba2188a51bcf4b208640fc81e8601090a018401a8b6d2169265624284fb18ad220e27d84fd21851e8e016808f05da05c4186817702fa0c2c441805d132a1e8c0788f5703ea3d4a4cad0d3211a0bd497047a3932a42947fb90b1210a0ea42f782f50f4526564ca90871fe6424c1d485ef05e61e8e27e87a2932b0bbc5214883a08640ec2dbc1f5206d0bb6441806d07ea4612047c17114aa3e4c79f8a37005a023c7d492d51f4a13ec62b92251125023e7c98d3d1a82010c7d68fa50756019427d8601132a0f8c405880f24ca476c96d85b50b6e05dc0be8f8b1f42043401892990e0e05343b582ed0a6a023c0d584cf899e1f0c2a352db8a62132c1e84fad9f260c347d68f9d05ea13f437a8bf518ce0ca41854a55946e05c40168a55090a4b6c62b4a55a5ba4b5451b802d1eb603c452a9225161d4b8627e8bf4a5bb05f496c8a3702e200b496e8485217a429c96fc1f521114b7662b92dd25b74b6c27d8f4aa5bb3d6c96dc0f114a92c3e2438485217d138e27183d095ef2bdc18e8b0ea5b301b41f852178b7614e251bc02d242e28dc96a92d788063e9296ac06d07e928de3d3806d242e05c4912802d25aa03c40bb817d146e49ac308870910114b562018f5aa4d749ac20190bf2186121c27e8a68a5a722ec24e88c4a5a316bc0da52cd8c1e4b32967c5a70b8128de96182e308063d6c7fd90bf218203c424382b9146d4b363848626a597100c6e052c38806429a935c403207d485e016921700da21ea933c443013537066df8dc10ac9001e9328006a42f00b41f8887aa42b114c1df51fd8ece1ff28c2c417081642da864c4171f5142d6229921a9f571c6433a8716912712142418faa9117154c2744885910a42740f6908c910b07d410390829107102c20190b291031e84003487b882e100c85e43f58c260fd2435c8b32169219e032926a909f0dbc8c2484d87624b0a422c3b123f9210e1d5926690831c8c90b47fb893248520cac181032906960c181a48357060c0d5472f8e361cba0e9c1c103a5065e0c08196833306040cc41938302064a1ddc3a907750ef61d483bc87870ea41e1466f862619ba0d6c183035906a60c181a8834f060c0d341e38386078a1f1c3ab07c51cfe38e873e87bf0eac1ef43e587560f923f7c41121911f0e3fd87c28f6f) (ReplayFast.packedGroup 6 0xb8290dc4bd0a250be60ef82f8a3a7474c24944a78c2a129a44ac61907dd13fe06c85a10e3a1984249881f10461df43b787c3112a06b427f873ea42f16840a483d723aa06b290ac4bd09c948460c08183150146e61528150a36345f422d518586d215c40558199824a06628bfc781104545f640c87b2a2f718649585177809a0f3a8b3c77d091d454e03983f0a26f02a4067828b03564844888c7990f7d435602b805900b6413a85fc4d30a72476c01c88031fcd42d6269803923720f0281ac04103b53f9621392d4822301bc0884f3b82260ac2745c3a10b5e1d2a481c5a70e9508d60389278815b135c481405fa22208d4056805f1e7607bc89b8273053d08d602f8f3b222208d40f48e8b00964352745c2352222017c79d81e903e6435474591529f131764937402b8056104c7f34789808e076a11ac05f1e7608d48a981f3222108d602f8f3b206a42fc888805f1e7608d40f490d4846b02b4307805f1e7600ac7f28055216a44dc11a92230dda1c3c8bf84d51f12020c3c38789105e476c939853922ce16ec33691769f13017c79d80ed1f1245ce11f82a0a193012c74550c18cf20ac285dc04b05b60772859c04f07a5086e31f821a822b045426450a98bbe1aaa83fc2d503b9411e02783d09f4310747d0504588523e82271c04d09c53e86024884c9d170b4c0ee47a780e61f223c7c5fb242919b6214862a85fb04fc17042e98882190211ec1af00de47da0a5c613083e21e2056d17d00be3cec05690bb22f608d40a58f89008e411a0a5c05f1e76052c8599136829742ec8bd80270012002c02f8f3b222207a430381f321aa454c027804b22ce40d43c79173029644443c791730c0e017c79d8059208a020c7f287870f0a20bc336927322fe1c3c16a80e504ae078c174832c8297017c79d81e921aa012c81a804f22ce07cc8a98059004e0024006800b1d163a240768fe5053e0a8412b826f041e075411e835d0f4e176415882e905fa078c83f87cf021a4994854814a8f4f18a4387917f24e61ff490f8f5302e641fa3c7c05f1e76184c3c780fb01da45dc7f2842305cd1e3e02f8f3b00b2020c3c3882f23be45dc2298db4815b45f402f8f3b0f4e3e2405690bf046b0fe402f8f3b08123e82056c05f1e7600a48609173046a3f9402a80ed01061e1c3c790bf00be3cec076808d208e184c02f8f3b0052076c10e80ad089243248b3845322ee4336211862aa193107c1e750bb80be42ec79d50c180be3cec82282351fc942fe8bd90bb83ee444211ac05f1e763a2c74490b5226e44440f481f321aa454c0ee81db047a08d4162835d04de0a7a85ac05f1e7642ce0f79110a08b00a40769044a127181402d8029090603ec81f83e08f4f017c79d87a7208f43540f49110a08b015482247a780be3cec88881ef0f4e44da822d2a3207f48bc041503b80820772800c5490a293fee1b991a09fe7055c08e4fe789a60f027adc4fb08060f8a7abc34b04a1017e0be805f226e454c0f6911080bf017c8884007821a001c0a747a7847e076a02fc1711eae45ec83f805f22e6120603683f280bf05dc81a87a71eb63f9402f860d1ea613ec407926525320bbc2404fad9ea613ec3b8c771101d3e96086808d0062204e1d590cd1ea51e9e1fc881322f6101c208917322ce01b43d3481387f2204c8b383fd1f4345cc7c9c6130c55220601c83a9021a220495c48139f2645dc1fc8f5b1fca017c0e18177206a010c7c5884d244a18ac036806b1f1245f42fe917320fe023401883ab0916043427d877710260f927c9c3f9082e100c8bd917300da1f227adc0691eb6459c7c5917b02fa3e848a94f5b89023e4c86a8f5b22f63e860fa91109eb701047d083f9084e10bc888917322ee076c306823f1f12114c7ad817720693d6e6da8f5b0ff93e860348089008243540be91531f27079c8884f8b808610b40444f5ba43e3d4c0b8907e9eaf07d4240c17d22a511ee23d854d090136d601c8db487eb13ec1fa44c7898e19f408e4f5380ca42ea7a5c6950bd11ffe37c87fe9e7f13ec81d479380c24a8c12f87929a830a9c16e4b0f842e17a2535c6a307a5220e2eb865487bf220c81f4091a362188a047c091011e05f4535408f8122023c1fc802d1a82109c2168b0f2112421c242806102e240dc27d83df1016203c3cf926502fa05dc8428ff325720c5c94c4db989f640da587cd410122017c04783f9005a36e4964880f24ca476c047842d07f205f40b88177161e1bb40168f3f244214c42698ff70df2212c8004f3f89f6212c1fa4db9811e109c382817d214d219e30683ab00be070c08680390ed603244334d41812205f4381870521550356228921a8123023c1fc8091084e10b406a8f9d1f4a3e8c962860d02e23e4c27d83e3101e476c6a0453589a614d26a0c1770a6a134c7c54b6d8a7246dc1de40d5811e0244216842707f200b406a9089210e12140308171206e13ec1ef880f23b605dc29a84d31fe50356047809107f200b406a8d4102e205dc964880f23b636e427d8b6c9b733f9c26992169b6b134c1de4d41811e0fe401692c9101e499402f842d161f05f40b88177161e40f47fc8d3d89f64a6262bc6110e1218a206ac08f0122109c21690b307f2035401648738afe170206ac171207e05f40bb90a71ff60bbc06a44f587360d72048c09109ea3e72428d1db101d))) (q (q (ReplayFast.packedGroup 6 0xd141ab824b1a36061c2a8855f09a6139c59b8e03243a114c50a8ab9014a298259bc5590abe10bc31586130c2237fc70b851107fa13e462f4a879b622cdc67348fb831a062407688fa844f1a7c2744225844a089c5438dfb1aef010c673804f1a7736c459bc1e91b9d2a1e1138d1b1c1608940138563030e15442af83b90be6115c23f8a87045236c4020804b19ce35b427384130056134c4038ab90f1a029404180591b9d2a1e2a88563077211fc1138d1b1c16115c112834506ae0944543804b1ada0ee499e4a878aa2158c1dc847f044e346c7058457044a0d141ab8251142a01440bc8ce71b6207fc6fb4a159b6200fc6b68a15056e05f46fb4a15868a0d4c59b491781fa114c50a4227844e089448b8cff00822a1c6e34b51a35e357a543c1e51bcd245e11388fd83de379a474c2b32549089e112834506ae09442b185510abe245c99988e9044e38fc0218041007e11fc2738d77150e2cbc47e842f03fa390a543c22708ae2d4450a8a8701de46bc69d4d778abe1544021803f09ce158c23f804111d2089c902845716a22a1c9a092791aed2a1e0c38a87068a0d4c0928b37966e05f416e52058086089c25788fc9c7f0d141ab8251044a245c99988e9044e38fc99d933108ae2cbc677804d267e11242a8855f079648142745331a666245c112834506ae0944474933b24f233cc113934126622cba9a0c5630aa20ee41fe847f16914cee1129333068a0d5c12888e91c7e158c2a893410772115c23f933aa6832cbc6778429267f07f467d533b844a4ccc1a2835704a223a411391af19aa03bc50a4e3f844e0d141ab82510ac615642a8847d19ee11542e085bb16a523f647e8e3f01fa2852474c5630aa233440218041007e11fc4748d1503fa34bc99d88fd1a22348c99ec5510abe139c2698b50a677344469185510abe10bc8ef8d2709ce0ff499cc4d318c14cce9998922a66f07ec6e1533588121064729520588920f2c30783450ab20d349318709240a1d2c5b28b470eaa2d9a999c077265e089c112834506ae09442b1818b0aa2157c0c691e7009611fc102932b264213b40f78dd71ad237bc22b84d716a14cae0f78dd2965f2cbc027804319bd2cbe67780411b79245e1ab834d122e46bc13f4917965e245c9974b2f922e2cbc993cd1503ca345a597c5510ac60894021847f068a0d5c1288917264e23a4021932b1b7a115c597825d1b594cae02181e52656115c6eb532b965e0a3c50a53279b9607946f54d6181d6358248bc5510ac606340c591e708fe0894020834506ae094448b932599a2248e0f78d16922f06340c482271246115c48b8b2e924733bc0f78dd6844b0d141ab825103b6089248bc0eb129523a699393251a65089649188e9068a0d5c128834d04f624a44a58917264e089469953278446089c6e3494b9296097c12d8dea9297158c2ac85510abe350c12e8d60925306340c480ea924723a41a2835704a20d340c681891c16346c7078db1045209ec6e7891704c223ee0758d4691d30d141ab82510ac6062c2a8818d11f6382c68d88e91b62248c23e847f076200946e785dd03d619b470349239b6208a4494845508ae380c6fd8dcf079e10ac0f48ce691d3346c705834506ae09442b1818b030e15440c681c523ce009423f8dfb08ae248c47480a51171089668b8d0f1a2a096c112891691f74c9c0c5818d11f608941138d15038a252c0125323890a4c8a4a5c227031a062c1128d1523ce15442b1847f1a2e0d5c1a691af04f2343c4a5825b0c8a24f24a5cd1706ae0d141a6855104f2343c12d91bb129523ee1a2835704a24c9c99585510ac611fc8d788fa9253062c0c689211246009247ec8fd08aa114469148fd9a56115c71f48fb86ae062c1a6818d031209e448b88fd004a249447d9333124123f60c48929124623f4999c0d91aa6115c687532fa65e4cc60f281fb19c54cbe6d681ef19bd4cb699681fd03e236b2996cdc303ca378a995c18d03160ec401285e30bba0d348d793150cd54ca61ab834d0cd646bc13c5327868a0d5c1288de703b607946e349178316063448b891500494c961128d14a64746bc68748418b0e0ddc420477189f21dc493e532185aa076298fc0ab032d4c761db83b30a254c4624c856b0156065c8be9310a63716b436881670a291fd63f387f4a6331ca498bc63d0ac94c560e38278a6270ec41da8476a62315ac22e530f8d3a17a2986c5d90d554c2e21d84330c264722984c56f260d0cce27183d1016e0682119c55b0aaa1452117c233066608ba983c36f014a065a982c5890d3e4c0e1be8734a5b7163c96d5301826e0b8a97dc36305124bea97fcee1219e07dc84752fd873e0a0636485ab0e9509f6140834b04f94bee1068230a5f312dc3ce52e98dba4ba297bc13909cd4bd62d392f3873e4742978c66104d14bbe40c87bea5db1a2c16052eb8a961452974c16306114b9e3f182bea2ff09a48bf8492a5cb19ec264421f843e0af2971c67d1e7506b606c81aca5c34b7413452df8d961d2a96ec7c10fb94b6e1be91ba88bb10fc22e52d78d421cd296ac7730ba949a62c0837b0b4e0e6c8dd874b23a2193c93452d3854e0b82966c69f256d4b2e2aa847ca587156c23e52b786f64a8e2c08734a4df04fc27441ad871a16740a486b9035a0bec935c7e70f7949a630a91fea45f07a486f522b826e) (ReplayFast.packedGroup 6 0x12ac947894a895724f44a18453090a354a207cd171a1e121412d894287c30ecc0198d271c7203f422988b881d707140208024814734ac01980a301de46bc6ab40a3a35e377c695805700660d5c0c58345069a063413c8d5704b6229c45180250082092c0168223141d015e0198357069a06340c48ab900ae028c67b8e531a764814736827b1bbe03ac12e8d5709162892051c0a300ae103c1f084ab08a64c8c69344ab9aee38e21f0c0a307c2103c019844900ae08942b1835703160d142ac85510abe06348f3824b252612ac0fd8dc08957120c0fd8dca881f00cc55c83e11a7629b21f0c0a3089200cc02b822506ae062c1a2818d19a233cc07e845319de479c1258cdf2526088c49140a3844a00cc43f8ab900ae028c2b1818b0aa206341f08cd10f46337c8f3847919de12ac30781c519c626a42078e16895733cc1fd803501fa06340c48d03090618143c984ab19aa209c41280eb105e219412b85c5077d1e8e1f0834506ae072c1258cd10066088c07e805719e61e8c491cd030906285a3d1c34506ae072c1258cd10066088c112887f1572015c051818b031a183c949921d076218ac1e387a287c32ae402b93350066248c01981fb07c11e8e497802487c300a40198ab91a76015c2b185590aa2157c1f08dc100b640fc4c643e18066015c1f081ef1bb50f8655c8029006634ec02d903f157200cc69d887f00ae028c112820500b606340c591e700524cac5a489a324760f843d18dd6934715641a68483090a2f0c31b860f24461c344d14bc38ac60d5c2ac834d0aa2157c0c6818904f635825a4c05b251112ae24184aa955b392c4c58e2f015a4c84746498d8ac615642a8855f1b8236b49648e0e9317372c71790c91b09028e2b1818b030e15440c68d2f19f6399472b80291a7610141d5805b1b6a2d241118dc3038a479c23c84351c862ab44c5898d014600940258d7d253e20bc3b5812307792d266978cfb1cca395c69d8db500b6101401485630316061c2a8818d03f6370c0e291e708f210d47218aad16922634012804b03aa35f45e18125010648c41de4db5831606342298e4323ce4cda5c9c6950d011e3623c865880af015c6718ab919ee33449948613044a0ecc019856306ae062c1a685510abe06340f6932f19d607148f390c908f233bc66c84e708a6134c207827b1a0609745c9440f86a6157c31b92230bd21c3c386868080af2ae4019818b031a34ec0f78205265e345c6ef8dd323ce00a4864840f1bae35a42298db5100e05cc3c68d8d00ae020a207cddf081e375a866c6950e692e966ef8dd71b5a114c1118b48957321fc95d920500660d5c1a28ab90496498c6688ba5219a33cc6818357069a18ac1fc879319aa09ec4944ba59a0606340c591e706ae0d343098611142a338c13d804b04ba33646858cf319de15642a8855f0a22139c26984f91749498e9318033235e481499d861326614cee9318033235e4814866933183de345c6f58ddb0f26350a931c18d03160d141ab8ab90496479c1fc8f931c252ae6902822524c64cc48d78ab8a6670a2450c4ab980662ae41ab834d04fe252c51452638aa2157c234842922ee0f2c32c865d0bae089c9315331a40a00cc6778d0306ae0d342a8855f265e338c13d825d26624c848648d0719b213b426b8ba6a663338c12e8ceb074a2e02902c2250c6e4814994c87f257700cc67d81ef1bc54a563a592098c1e19a2902c60f265138fe28884f913b1385e0f68cea9c27104c2048e389c1f46bc69f4d77890a46bc6a94d3b81fe03e46954b378512284a55cc0f301f2343a3c9c08d01de122c3c949a38e9619a247dc1fd19bd21fe019820903e2338a019c0331c0e21fc6fb88fb0416339a47dc0331c0e21fc6fb88fb038a268a47dc0331c0e21fc6fb822511f62ae4383818b031a00941d883b31bf637fc2f7817702e235b46c884fb21692ae602089a3840236c247dc41111f6268a530c3b1076610da43fcab90066381c112887f134605cc6c8818b031a05f4530802507620ecc6ff8437132f13ec4cb4a6194c2381a55cc0331c0e21fc0b9818b0ab2063498e802514c307146d881eb1b9d21fe0198e0710fe373a4d1c3f90822105c6fd878f1c0523ee0218dfa90ff07ac0fb8db10082339a3c7c469079d00ce68d8563031615440c688fb006600941d88dfb0f1e380c23c84531c0615642a885c10b76268a3c7cd1b031a062c47d8033004a28543c748098e1a18a23c7c62b0c520ecc6ff842f19ce016c1d88dfb07fa00d40c681891572020c07680e31a8d0fce34f873480672984673803307e637fa019c8fb142a21fc5308ce71a3607146d880331b9e23ec50a8b370ffa079c6fb88091bf61e3c9398e031c2610bc43c4809942a15442af8809085a1c3c1e8817b09d12cde6e780670c1a07146d8818b0312487c7a9927d07c6364470b84f102d20c040f38df694c3071469d4a158316063494a48fb844a346c008800f1aee28545308ce71bf6104c47d4ab988261e1c3c2882f243e49fc4028e130e12385a47dc559069a23ec3158629084637fc8d7805b1a8e02340768ab90c6e19a490485e89573351c70792bb04c2373a47dc357069a183c3098e0f1b9e09ec6ff805911f624a46a3808d04c24aea530cd771bf6346c701921d08a6380c2ac85510b8216ec6434a159aee37ec020803f1ada)) (q (ReplayFast.packedGroup 6 0x2f411f8dc704064a0467f48e9807a011c67f82031b8d22d6024846b24911e462008e7501b639a43c8846b1c8e0ffc70583d5080239d41ab8345030e15642af818d041233fc01e80bd02e209346d18513132e03aa3c8c357068a061c0c680bf0186011c126440181b639a420091df1cb646bc6af848b244a3a02200c0db1cd21e4467f91df1cb6062c0c688b50066382c8228e470802263c4c8802503f6011c6e348b581b639a43c88cff23be396c0c5818d235e12bc45a90451c8e10044c78991004a02e415048b58ac60d5c0c58345069a15440c6847f23ce19b4129860f05370a0c14d47918ac615449408f8b08fe12ba06dc8b511d2357c06d8e5b090a0d5c1a68de70f2239d49128e81050609842018b88916b23f445a842d1cea1e463c88dc703d6379a06dc8b501b634cc02488fd084201b450a91d691fb23f467f493d807a02fa47ec7910f471e8c6e348b5892e15442b184770f22371c06d8d33249200f445a48e98f22371c8d78069116b1e8c67f484384e6039a3c8c0db1a66125c2b1818b0aa2063402387911086396c6f380db1a660d5c1a688b51abe12144748e0b04f203dc91948e9808e061c0c688e8916b036c6998047030e063445a8e0b11d308fc05e48b580d223f467f484380da33fc6f380db1a661e2411f81ef1c151e468f384772491036e45a8de70f2233fc02c802901f6036c6af81f3122e38ac474807100de396c6d1808321261e14740921f0c1e210c314870d1d1123a606d8b50916b1e4420c8cfe8f4707a46f3479181b623a46af40eb8316063407540db892e158c2a8809d08fa062c0c680f101b633fc6f38791090e12147408e5b0766185c03687a323ae391c21384531cea24f445a8024927b010449447a3808610841e7479181b633fc07885590abe1e44036806b1cb6368c2898a688f23036c67f80f1092e158c2a8809d08fa1e44723845314bd1e4604e835703160d140c3818d0f46479c475899d04a602ac49240db80520154078808d092e158c2a8809d08fa379c0e189431b4607cc48b81e91c56371c8648d81127a04344d1876b0f0e1e4449f80db090e3a024d1c3a91c8e15442af804f2166263683f81dd12970b4c27449439bce07cc0b98e2a927f183c31583f9010524f624b83450ab20d342a882611d02488c38691bb0b821d2c2dd9200927701c4071492983d6371a491c5a30355245e6f381f71ce923a603491ae917309ec07348a78ab20d348e848938fe60e9a43fc7d50fed219650d8a00904f061c0c481be904b20946e782091bc520960f781f71c0d17161028dd2881f00cc2078cd500de33740388cf300ae15642af851309f629da207cce3018e339c02b803300120d5c1a685510abe096c13c932f03da33ac86481dd19b20b5468384e909aa289a112c6c90a21015e02b8225081e03bc0798cd0881f089402b9325044a015c07c8cd500ae03e4112803300e233cc671860d00de337402984fb081e05e466c85c505ea342c1128ce300ae07c467d88138e1a212a2e2d2990f521f4414781e2881f015c07c82251c2e338a112c057006601a40be822501de35340f68d42844b347c0f68d1680af00cc1ab8559069a157c68d80571a8e03b4673806b00da364413c8dff0a2613ec0be80a39b9e36441a68353031237dc18282ef15f2033c5b8405780a600240c385590abe01a4038806f19ce37fc6e78d9101f600a40e1860d1c06015c289840909f607cc5588df7013e05e4409810d1ad9015e1fc860d1ea607cc4058df70f3e07dc0f481791c0e36c46b6842903ba04344748dfa8067089402b80a300660fee021842b0f1d00ce1fd80330b8a015c4128041081e00cc10381fd02fa36da412c40f00ae00cc0c5818d004a081c1d985590aa2157c0bb817102fa139c6b885131b2a386c70f84d3101b13ec4e2478d81a2343a207c0570f1a1e8c207478d87f600cc2e2c1c52659103e1fd8e431a5e00cc02b91af1ab603bc2a8855f02ee139c6be84d314e90fee051805700660d5c1a2834d085e18ac3078a1504f60104494824b12960d5c1a6827b16660a5451443e18652058c3688308814746bc1ab83e1006608941a682790146252c11183fb03fa356c12d8de287f736b412d8d3e844718dc94640a38066103c1a6835704f20fec1a283e10496015c0c380a30bba245446d8223015636fc49d8edd2439028e0518033081e03f41a6835704f20fec1a283e10496015c3d1878d07f2171450782231b7a10346e145c58ac615642a8855f0f9217123d1c18b031a0ec402180248f1b00cc207835707f60d141f0824b00ae158c2ac85510abe11e4996878d084e17162e28dda8f1b4cb42b185590aa2157c3e48ba50b8b07946e0440f87c24c9c01943fb814600cc1ab834d235e09e41fd8d171a1e03dc242923287f70d341ab91af04f2158c207834507c2092c0518057006615441fd878d08f217143d18223122d1e8e07e8dad258a34fc3068485011a096c406478d869a0d5c13c80fd031606340218a15004a178c451866b12950fee0c5818d07f617140218a15004a178c335894b122a24fc11188928b8b36f46a98dd70446121412d8b308957294c4fe80ab1425103e2f0834506ae0f8412582250ac615441d8878c87c3028c02b8033044a158c1ab818b069a15440c681c523ce010423c8a15004a0f848d78279081e) (q (ReplayFast.packedGroup 6 0x5cc6c6402b90ce35f473d8e430bee00aa433c1f7083635a46f78dd710ce49fa015c02b10cf471495c484d813e051a406c09f01d703ac67d8ce303ea33aa3c3c78719be338c0f38cea8f4730c464f875919351e466f581e91b951e1601681e91bbd051e3c2814719f51dd63ba87aa8cdb090432b40eb81d619b23c3c78703fe07cc6d647879ba607a46db47858f0a378c0f48dc28f0b07dc1018dac8cdb389c0fb8dd2828f338c0f58cde81d7082c0f98de2814709240ed409f82e205dc075809f02fa051c051842d084e15642af851302fa0d341a983050f0e19b40f682ef03ce1e4427d80850f091e462b185590aa2157c6ff807d1b811e160c5818d12be2584012466d8abe1544273818b031a35a46ed866d1bad028e0be809f028e0d142ac834d06a6157c044830500d201b42898787014635a46a18ddb09f61e1403e922505ba36b46f582b709162f2a3c2c1891b9e07e46d681db0492015c51b8a0681471e1c2ac855f0a2605f41a9834d060a0d5c0f682ef03ce1e4413c87851a8e13ec0518a468f230d5c1a6818900fa48946df8d3f0506036c6e547879b1a07b40f38d9100fa362a3c2cddb03da37fa0a3c785028e374a3c2cd711b2a062c2ac85510abe0634216842709ce386c2898e1f0cdb134c27d89c51382021401241479b2a018c0e18d710ab2157c044806900da35342898e1f09f618340a383fb10ee388c68f84031f49051e6b885510abe139c70d84d307fa317a04fc17d0086027c6ca8d711c36374c03184d3010e3e4c315862f1c3e184437683fd0ee238d204fc55f0aa2010c273803d068a0d4c0be804105ba01dc2b18559069a0c1404f8d8b1ace36b459784d305de021c7c98bf307fa370204fc55f0aa2139c0c381890382079c6c68d691bae345c15b84d3176e28e45498af3028e027c44044ab80ba4a62075c17d01d6389c255807d1b86079c6f144ab82fa389c70381ed1bc503ae0be80eb0956373c0fa8df68957081c0f88dd2882b10c404440eb82fa01f4075820103d6374a075cdb703ea36b206dc261091628ec57240ad89ae2e5a03ec0410051015630a866a805309040ed400781b639a400383f90052391c02a8dc7007617ec03e8cff085e109473a8e5b0c02080471581751b463d4c405882f1fce05ec6c0407d8f46015600380db1cd201540208cff00fa396c211891680fb01540208cff00b600240238d33004e001c1fc807d010603b45a8407d80aa001c02083d5005210dc723804b1b02134c67f805b004e0fe43c38785105e487c05688051d0a3a24075884a80ab01f485d800707f2015473a80db1cd2108c72d842f19fe016c03e8d810052391c26980eb0abe1544273834503ba0b5471584011d1219d48dd86a688031be43b840eb8dda1c243b8805e80fb036c734800700aa39d42178cff0846396c0148e4707f20d141a98e8524fe1ff490f88051d12184403e81dd10120b8203ec00701b639a42178cff219238ac0f98de680ab07140148e47000e036c734818b0ab215442af818d00aa33fc2128e5b00fa3a1427284d101d602140b680251b464c7440640eb81b639a4003805519fe01f40148e47084a396c30085ef07f20d141a98d8100723f9c3fe921f1ea6368c0ee817505c101f602a8cff23f638ac0fa8de680ab187448b403f87aa10da014c0db1cd2001c2158cff0852245a003c03f01d6001c6af807100d21052003c0eb007e001c6d1806b00e61052003c0551c8e00fc00480db1cd2001c03e8cff00522134699407d800e12ac07580551c8e036c734807d116a33fc6998031080112ae01f806d1cb605146f38559069a0d4c2af817d0a2638ac18284fb05de291a003c03f095633fc0368e5b0756379c0e180551c8e014c06d8e69116a34cc046817d02ee38ac6c084fb05de001a255c145007e031c03b807500aa391c9558916882b396c2048cfe81d70154723803f00a6036c73480eb19fe01a4036806b1abe379c72d8da3116a05dc0e1860d1a663e946c040eb80aa391c01f80db1cd215641a683530abe03ac73a904514ba34cc076866d1abe184c308806f1bce396c02f830f0a36368c28082f517e903ae02a8e47007e00242a8855f0406082c6e38e2b03ba41fc4a583d080ab015401f85590abe03ac67f806900da01ac6af8de71cb6368c289860d09f63d4c52c880b10ce10060bb8d8081d7379c0758055077215442af81791b02139c99c40eb83e638aa02ac055082633fa02ac03f00da0ff472d403f880239d44718e4708221e4469984011cea238c72380eb235e357c04685ef006a0ea42a8856308fe0d5c1a28187007e33fc07684ab13fa22bc129804b03aa360451a812502420f0402a91fc807f03ac4718e470aa2158c3c8847f1a660d5c1a281870abe00fc02084e71b02094c2698aaf18a202ac5a540eba35e238c72387911a66100473a835703160d140c68d5f11620ffc20a8e5b19fe0ecc93c802501d6094c46d48b18f2234cc0c5818d116203b40448cfe91c71e4469984011cea0d5c0c58345030e06341d891e704a623a401291af11b649e472d84071162238c052891e91b7357c6f38357030e0d34740828304c2228c46d80a5122923a60c6818b23ce371c2008e750086080c67f4791880239d447484011cea1e4472d83b3031606340128de7038a24a23c8c4011cea061c0c6879111d2) (ReplayFast.packedGroup 6 0x10fc068849b030606ac3dd87bf067a1df431a849281431c6c4f089dd1932321c6078b25196e10fc0688577093605240c181ab116a1eec1ec83db102e22243b7845d08b21cbc25d84b9006a02842fb92d49aef1b249364d719ac24bcc2ac8d709a8712c46818d4307a535c61b9839f0e4a468c10792f30e92155432089e31adb23a46544d69855200926b3c20f06e6061c2c680bb1092094c16481a09ac3278c3328667073e1c944138d5f86e621248d182ab0bd1345e68b8bd69aaf482c1c892e09aa71eb43dc81aa9a9b16340d04c5f827e2cba36dc6db18bd350e68180090086472421c477f8efe1fe2587d1a3161e0d7257dc38707062bea69dc3851a7534fe03884369a770e0c5b94d338eea17a400f80e49a5705cc46d4d2785560d7263ec0cf03552e6e0a481a4958b2b1447e8c7c962f2c5c5cd80d115d12c5e06780d3162d347e8c583a69a3701241e94d1799be3102685c67b0bd1341e23784b09a0710ec218806d239133fe7459041018933ae64380bb1595337e1958ca899bb03442d081aa99b30a5c5af4cd59d1601540624cd1842619aa65fc2c506b932a63af8cc0828305040d04c698cce17a262fc6d50bd12fd6054845d893611725f9c0a902092f2e10982e8978716740d54bb78cca0ba25d2c0d103552e660a4859d03512d462ad8476969704fc2754b498af64c1a598ca3903b6010421d4b2f878a13aa57cc375026e4c0405181a095e72ac41834ae586a2094a55cc24f04a6083c14f41cb839608ba558c6c50d9e17a2557c2690fae1fc2556c38d242d2a4e1c89136944b162c51248b1883622c2543c36f262129a62088b9894bf17fc6294a5985224cca529c39b25d1291e1ba922a880b10148494a3b80ca3d6a0c2c0391fcd043e0c2810e94370dbc50d495f86ee257a4a1c37112850b36209927e82270b340894a39809e076a51bc58f260528d621684da944f1c8c0c3837d0e7219342b284c30bd12896391846908be48d48dd4a1b8af24c7a50bc5790f5e4c7a509d1e510ee092a503c377027e1a941704a018b4e0e6c3a549fd86c60a5c1d343338796163419949c58aea4c1a47ec57911f9270635184e893470a9c1928960932f06ac8888106932310fc2b88546931f15242a9898b8d4649ba4b0c15b07320c124afc6a10e65250e2bd8196927f10f447d49298d921c4a26ec04d09ba0f4248fc58925ed245e3298736922b04e40d048fd814e065a47dc5a10e961d1c1c0865f23a606aa474c6c72535238e5c68c1f0522297246dc3a125a122e619d8383074e0bae175826288e311942388564836306c41cf80e6916b16848ea81a68227044c86048b18bde49fc37f8090915f22bc458820903ee3eba458cfbf03de3eda457ceab1d5a07c475b48819d5607947544867851e20367cf8faf03d23ab23ffc6170cd11e460b885148f1f0e944c04775803248f2305c4290f1d171620e878e85cb10740a5c46923c900ce30b866a8057001c0158033104a00cc04f840f19ce33ec05188fa806700cc04f814b0146103c0b9829a8067052c0518033013e0d5c1a6818905ca184c30788b900e90b960a580a3006600240ee82e50abf0cac31442e58296028c04f840f05370a6c2e28dce853707bc0f98df68147011c051414b813e4cbc543402b800e027c2b18559069a15442af802b0296182c172865f0e9e0a6c3c387750e1e18a430985110f2207a46e087851b991e461a685590cbe1d3c6f98ddb0f0b13e439e92b28eeb052c14d834d0ab2182c172865f0e9e158c2a8855f0eea17f430985110f0a07a46e08dcd081213e439e86f318d2189465f47859bde37cc6ed86730de21cf495688048eeb052c14d809f0f0e0d342ac860b05ca197c3a78345030e15440c4862b0c521cd43ba87850852108c8f786ed0aa20fe42b185590abe05e40b990d50f2237042da8dcc8f2307a46b48def1bae17e485f47758ab2154424b85bb0b82480214dc60b05ca197c120802900120d5c1a691af0535182e04f8611102618a43c387090052012c40642e58ab20d34172863725290b960a58deb0f223a440f481f3005209043d58e2f1316009c0ec8e4b26420acc2098e8d155a19cc37887748297027c0a582e502fe337466c810d19c6018c4098d0b0c160bd427e8301829e1ea43e892a103c50b9604f814b19ba338c2ac834d06a6157c1728787102614541878d0b05ea13f4606414b813e052c0b7878705cb012c014414b813e0d142a883530abe336418087ab0f0e337c0a582e51a0e13a426a82bb17a1052e04f88131a1615642af870f029618bc9118cf30a2210a468184f919ee120c64b47ab809e00a2180c09f19b215442af84e719de134c18087ab10ce1e1c014800918ae33ac671818b069a0d4c0c483071a1605a4178860b09e21ffa433c09f0ab20d342af88130e1e342c31492230c26340c3a78cf30a2213e439e8ca88f570c0404f8cd909a600e41d48ce30386341c2fb92730ffa200c438880d1026342c305923f0ce61eac346876905761cac318866d19bd203604f834506a61e1c170824103b10c0604f83f907fa3e4c679402b800e027c0c58189101a21340e580290482012c9908009004e013c0ec82b300562cbc67d8cd91a0e17bc2088fe709a61bfc40187a123b621c495c87ab19ba19cc685830123c205a2015c02b10ce05cc6cf486783ee))))) (q (q (q (ReplayFast.packedGroup 6 0x33ae7568f4101f63ef2660ccb719da081c67e4cb799d237e41058e08995b1ae488f4ca99d5a3a740788efe991337e46e881f319d13056308874e98231e6c4a14c038c52488c3088748975f01a4044800b01c1299626485648203250c532810095f71ac438942c985920d72574c5fb217d2b96264931884930e7c1244adb8d963a2a083c107180505062c48140820f034c24f810693c7047c4f14a0781a216844cb49e79952330a050c9e71b6e163c56d80a093cf279c6db80a115ca268c56d884112be2d7c5658c870ace190c0528a071b092b960508db70b162b6e1bb92d71345279e6db837713ce1a848cd895f0e6a2b2c64386430ace0d9405388fd140f1ecc40c845d1931279e4d180a093c702740c949a38eb2330225dc6150dd50b7e1b98ae505b9072e03b817e8143072c0508db7198a1a841bb87350a9212ec97942498cce19946af40a183960cac0508249054e268c3508377140e291c17082df023e07144f189e7159e2ebc65683650aea06543d987d512be1cd4321858b1912029c97d8da316c1278e36592610e69268e664839b1b2909260e582491b6e21fe3508a36849334ec0e58db70d420ddc1248c15159e2ebc43f8b61014a257c39a86431a8e1fb243fc291159e0d94350919b191223f4433c79b196d09266db81cb12be33fc0df41cb84920a9c0e58325026e0dd416e80a11986163c0d080a325b509266628db7039604dc0db80a10492278c4338afb164a21fc60889fd16bd21fe57d87f10f72337464c4867873e28dc96d83750b1e06840c3818f1a9a212412384b1058e219c14c8c11222d219e67588278936326231ac0d11b1909265d58c111a76072c09b8db7036e0dd42c781a1013a4b6c321824910fe0a7451b8827019e219c16a863490cf039c7dd42499b6e072c96d8137036e0dd42c781a1048e09245d58635904e2c9431a817d01ce033c433487f95d22b6c4fe887f25f5072e4d181ca9b6b4a1447e41cb8142072c6618dbd1596210414c83111b69370645991fe9b6b0d946078db51b09072e60881ca99b34a1466e41cb814236f46618acb06ca336460781cb0706224a6dfc39f0cce09ea0e5c7d30f360ddc66c8b5f1596361405287ed0d4a04fc0e54dbd8532304456583731b6e245c1b28c0f190e0e0c3d788fc9b6f02846614d8596be271465547ed8b16161c3f641cb8e720b8c32181ca99bf029c5ab4b17897a4c62562c34b04a5278e392872319911fb61b28ac511fa27145a9466386ca23f2050ccdf162e198c0c3837501420e5c153872b240232a41ec89e30e4a497c3338b0e8143198c09b83750fda336439582b301422d7c6078c6b0706326424f81b7164a337406887bb0f7e205c3cc82cb020a3614643412d870e3372094c16107d2145a001c12d000604a265bc31911252ab62a5855b08fd1fb658b872b05660dcc0509201195231ac392839f1932127c3318187026e06dc3f68d4d164a303c64380d1087e2ab41408cb68cc71cac15980a118d6480464c849f09660d9c4d18c0f053202041c183190cc63c34063817111b606fa6b4c1c91ad1368e6d181be9b6b0e0c3d749a3934606fa6d6c54925952c5e3958b172401368e0c4839902b60c245588c7d8e52084c1ae477f8b4631f2331c31901020e9c3bf810682b305643314d9f80d2022258bcb17054e0e6c6548d958d960c1a6a6c0bb1a992c5e6ca80e7162e1cac15980a10966209c6358c99093e0a7c7de4d959b2a2eac0698c989b2b2eac4138d3b06ce36541d38319181d365669d88270fe23a2c60786b104c5364634c82e09b1b46543df4d8b9b020f5c2a185029b0b02746a64d81893e0f5c24742638fca1f5c0ef831904c535f61c881aa9ae3062c154884881bb037c06e4d6d83aa04ec1714d6782e206d26b0c0cf07222f0a6a3d2fb1a871f543d94d17818e236a608c32306323042131c2f90676098a5feca9b11fa2ff2668c06d02fd2fd635382e0974b039446d48219042192a3a0c7b3014e206422e42cb8aee19145fa40a19952028490082cb0e81209e1488baa8e83497c69d80c506ce2eac5928c0f0522033c41386c9196e16743a04827a4be303c0628b250e8e16443a0c1ab0f721fc4236c319074d0b2e9008bd71a2e0284165846d19b2197c5af8b251756033c1068d57193111b674586cb1a76336432f8b5f1756083464c80d304d21f643cd8b49036e2b2a165c2cb0c4a0a7c3a0829f05322c945d580cf01ce3eec6a3831908da303a3a0c2991d161b2c31acbab181e11ce0ef831921ad0b2e38c86990e2e1d0c3a08827059511b61b98725054e0e6c668835c85971b2430a86a309720dcc3928637042618f41ae8d4305520b2c26482530aca11cc2368d02814332a431a920117ae345c0504af986a20d0c1ab8b0e93c3038c14140dd81ba00924efc13100490286050839f0e921b1c92f80c525e60f6457d85910aaa15241b38b5f09720f6c10b86410f76190c3cd888916922b2c4c78af919561a0c2b9872e8c6b18d465449dd85561a0231ad20117ae12ee1cf83d90cca199c25cc9e313be17a21ecc2ab0d3247e2050cd6107b202821edcc99174a2c921ecc373073e1c9497987490ab2468c4f183d90ca235b21ecc0c5073e1c946b381be814335846b88643073e0d9c38d872525e603142ac85910b561fb44248afb054632646438b250142) (ReplayFast.packedGroup 6 0x3147458189054236143928b7f004634ac0be832d0e1a025c6ef8acb06fd2dfe703822c86ff0dfc927467d8cfa0ac25a9c2a505f70e3417d4acb801a075a2cfc59f01a642ba0ccc36b0aea06623f6c58709c91f8635182fc845b08b466243db86f23532116c0a117ae08b4620829907120d846f5920106f60fcc18f8cab074e1fc43f987b90f36086c1ed8aca8eff07ac794459b871e166a15fc3930efd08b60508bd718820d841c48d851bd648045af81cd063e0e9c3f9879b0fa61f843f68a3725b61a0c32182bf067608b23f6cb5f15962d4c05287ed0d3e2dfc1175191854a0b021edc1b707b544de36184c30a210bde78084071df9096612c82f6a1ab186491350cd8f7643061068369067942be3308bf6a1270db43974db59b6a337281fc37b21993dde66e8f5b8626347a729c01d002e394a4f2d1a306f627927a5c37b06b919be189866e9bdf161423f8def08f90b061b582c09dbb031c5dc42c18582086a070c01d002e0382748c64f0db5374e1d087250312468c6e991ba81cb006c00a80e49c8f1b249384e0795b6279a6f7c3c50965374e3278dd29b7f49542744d3b871646e2566c36b043646cc5664cc986f6194c76e4cc7872e46aa12ac71704aa1c62621c4bf09d1166e2cd8e469827190c341872e980f0a94189903e97fb1e6c10d491786f6245a1f9c58707e52fde21f849b09250b0609282c086130ab41844acf8f722b3a5eccbd90e7d209e0618d85104d2fa61a1827a97b71a7c3894bd98cbe0a0a5dfc0c504e62ee60ad88da824315e422e410f8242043a5d6c58b0e6e1cd43268f4a9757184c2f44b998d3e1cc25bfc6430e612dce00480e4968b0e6470342b5856a08aa567c7f113f925ee33e8ace84eb0e0c4fe409784ea025a10fc7ad0f6205443f1821e8feb083c74891a08cf31a5c923426b866e08aa133c26b066e099a277c16309dd0be672b855b241d008e607802305f202847d287f50cf23d6a4bcc4b3005919e614281bf06be279c9008e8b018a1ac4139866511b605144bc83830cdf19e4337497992f625e44744acd824a4bb254dc69718d11fd601181bf05f2279c1a192011d1636fc06286c10cca12e23f2c1d9212919e63fa83a685f30a7c0508b7f1756303a10dc36b0aea04940ca4107871a2e62011ccc301423e940df81070cf2008c6c2826d02a62efc6c280a1168a073410d80a505f21cb43f2426d83b22f6c5eb4023814206fc08380232402054e1ce826d018a3a2c139867d11b6054c1584023841e0e740c480a11f4a378c6fc89e723460d7490080c51d16199436082b1004623a23fbc6110dd51f967bb925d215d1f7e08b82b085f302946f78b48820f19e405081bf16fe3e940838bd9175a2b346098c43054a0e2c1b283a70fe21f9417c86b11d16332435b8713198d041e0508fa516fe19e48498bb916e62a6c5f4836d1a760e9c3f987f70f361e645fe87df023e04946038b2f17ee0204083509381422dfc14f8baa977f02845df5041809e07725d5cfa517550af63d887e305790bee0a4859d05f649ac0d44acf801a0ac233ccc0f0cf22b3a81fc3a723220afa5edd095039a2d7a567ccc30d063d6c1b68315054a2b2c5af81cd16924b9c3d84679837e2b3c0508fa51bc619e4900839d04da16bc06290c1022e09cc0da4679873a083c0c48df906ba19e408990c10236045c356800d002a077413c817f0496022472b924a959f0a7c81f421b84362b3a5dfcbdb0eaa2efa81fc1bf16fe02847d292011d16435c4f387091fcf44640fb81eb1df240ec84a4fa59f4a2ee418f8be89f4b0c5418c8bbe858346cc1604ba5803600545d24f5b81422f5a447c57b06e2223c4a14edd84a23a461268e8d808e0772349c01d001e02fa347c55508f1171e34985c70d1d08b61b1822c98d319946344435a3ee01c40348434904f12c47b68827190d3a26009800901813a162d1839503513a060f490ea92470e5449143db964a168c1ed4e7b8bb218a2136c1890e4a09b40624e759a121cb46804e6d87ce10e2734c383074d396e2ef85d70dcd395e1e291cc9ca7038c98a4e4b80d247da723c6bb0e7d2bce1538af29c731ca49414e35871a3372693c7271a4d361614a8b5e96a736145654abb86ee4b5a4f3c9e718812a8e2c291b495172aec54580a716a5086e3aa8aa2812f025c10d4ceba34638ba654cca919d603b407a8f6c9c5f163c0c392db1ba618dc0624e2b8b161cdc3268dd29577029455d4d17828a345a5b0c6850ed12d165b087551689388e26285649c3f4bbc22e4e1b87364b7a5f9c49b17e5350e44b873e8463350c1184e0f9bd63102705c39301a64bc2703c5ad02ce06d2701cd4304550bae3dd87bf067a1f6c1754dff8402437a447c7b7111d040605281009bf73ba476a82011de137de38b86a69be715742a784e69bdf1ecc3ea822e9bd7268c6624c158c1e30526f3c49b01a604126f1c2991881377e6e7909d245e3c026e7cdcf03ee080c8414ddb871a265a42ac85d10a9375e0af92529ba71c8c74580c50b5e18546e04b7f85320a3c5bf423b86e60b1411d4dcf9dae07ac7734baba1ae077c5d54dcd86e223f26e5c205041207bc8764dc783da3baa6e1c3710fbd36f6073809a9b6f130c361869913b9368e2d592f29b2b03141398d2a99ff0dcc09b8d4c911f223c397423b84760d72050c0a11881)) (q (ReplayFast.packedGroup 6 0xbcc12f8b70a593036c0f68e30a57b38240be8de503da38a2601c2e500321ca439381c50bd10b961fc8c0285a70fe41698c3f05c9217e0be8e28907b4b1437bcde503de3822377c5610a9e1eac917847c85a7106c96292c91c8a37941fc904723ca410437782d31cf91bbe16a862085a71574341886f05a618860f98e288c3f1bb437b86ef1c3a4acc72742e5a58a33f430f92c519fa4af417285d3259233c467283f9208e132c82082b3258a33f4968885f10e218840fa869119da0b5468442e5838a4b246788ce5038649bc30b8d050aae0ecc2a787290ac20d6c86a8d0d0bfa0fe402792c519fa105c67c82e525a2340442e8633107a19cc684907f03ea33b2968d26f0c2e34148f284491472087417292b51a014b2620892c8a59733940f88ce8a5934b142098cfd07f230fa962c1c517554ace393872325654af620b8cf8a5771d645c052b385aa1aa25d5c7290e4e0ecc5d55251808e08fc92852ad8e5215841ad85570a9e394471e83b321a94a860fa8de8a53f09745c6529b88ae0efa336c7290e4619b294ac7290fff1c943ff528da51a33c42048e3ca51b0ff42098cf4a513101c7105283880e104471e528182e2368293fce2100ce375293acde100ce3952937c7290e4e07141d885e8a4db18043018ddca4d717bc2f68e4ea4c7411c25690b28d7f13e430486bea4ab1c2492a526194320a4c5274d4385a649721c9c5a30726482c33087c11a8509263928248a49f1844315524786ee160496b523f805e17cc1e0523d806e17e40e9523985aa3a3291ac373109231f4335523386a60d341825231888211f2917c23f147148ae217862aa44f183491c52178076074a902c21d0541447688e84d1222547f63aa8c728a5314a461c51e18eb62f828efc1e71ddd42b62d2921aa11f423c7708f1103ce3bca847d0ad03fe07cc84750ada15a07a487751c58b0a13928dcc4d1257946d62bf92750b8146ce2be918ea32b370c94281a8a1bf0a9c19282fca15f1a24745864d11d142ae1cf8748a11b184c1f74ff78c9a0ba27f9c5b321893f9e1b581949c5f0df471749a38eb6268a5cdc38d17352ede10b8bb6944f163c51344ff872a13fa50bc36f142d3e960fe81e522053c3e1b781969e13058c9574c4183aa3102154c1310551371e6e390e703de3c226e3c2051b8d3b1677d90d903e6444a6bec0cf1af903be65480f301de03dc7514e9781fe03f474b4e9f8026002405e4e9188ea346a59ac20303d2440a10cc2190c811ce61bb873881830a4414b8b348037006c00680c09c57163c39c4e079bbe2cb47048dfb99d232fe0fb8dd0996f32fc65b414186ea05026f5c1d500a1378e26081689b9715bc4274cc1a08e08fc23d4cbf998208141048e28943f32fc50f4d9580920f426c2c56b0ad2308a154c4c50551353677f81f321b934ae74f8ef901fa3c32685c36f0526285a675c377261e1ce265fcdcb197e07c41038ee8997f372c77881ed1e1d0aa61548ff299330b8c170837303b5277e02289de98d71e6c50d4c418276014261fc06d180701040444b998082367a596c2cf197d13d639282a709e92c965928b99165a07ac1018dfa97332c9410581f51bf52cb676c81f721092c965928b2d03ce07fc6fd4b2da1da07a47874b25a15642340f98ede943f287c86b90df04163b9a50fca1f1e0207d477c4a1f83ee07cc88c4a11942230fc2958c36941f0aa4098811c850f283c1438b2d052a287a507c299141d2a2e037806902fd2846292851d1875283e1468293141d0a1e14782871421298610d9285020d279600a8009028525ee34b85e8904f0e8454546898b0e2e6210fc181024a087c10d42f783120bdc0da467da5264b6a337c587240e1cd215ec125057a086a160c6890581008e05080231bc631045928bd719320d8418f83871a3e3372181c15f06150bfe262867c85ef045c1ae422d8742061c392837d19d5008e0db802282b7039433e41178606045a0a9c3830cdd025e34581251d89008e0df8de302a6028404b822d0e4a062474580c50742185401189e70e560dec4f28c0302b60cb417f8acb0daa31f40ee80110bd1056e39283a103121cac4f2815b1f4a3f9c86b415b922e0dec0628e8b02b6258446d8351104e488c17b482786f6077400880471d22094217bcddf0496037e01e924a804708b474583a10312378c0a980a1012e1c941408adb1f4a008c395837b13ca25ec06f870d1595037e86b88272129008e11680c51d16185456d80a107420a046f18153004634ac3868acb038a05f4685866501be472417b8c6b14c223a2685c1dd16e7002c5b94acb82fa377a4bdc97b159623a2662c1dd1957002c00480e285ef020417b4b7f98fa01524bdcc7d12f607720a9c22d02a62dfc14f4bbf9166342c2b24153837e025c116829f177e054a5e9d005204207ac7fb4b7f9b2a06fa565c01103b9054e050802306f6054a3f2c1cd212909b606e8054812f06fc05080971f4a0a846c2822d1d160e843f2832d04d91f9605082810fca1c340be81d91bbd1f9686b87e5104f07ac0f491191df23f94384817102ee445488e9055202213ec15d8bd2812f06fc116839b054202846c28adb012e05f40ec8c031bbd025e116839b012e209c545834112c12a2e0c48725234638aa413c2a11516209a1bfc7032139045e08b867c812f06fc050822d0742) (ReplayFast.packedGroup 6 0x196e39487230482196a601c1f11bb12dbe034841496c337640fa81f715f738740be8cf095bf19547244a478caa39aa50ece87014634da38ac035253512d62288453030b360c0518d1280a7014c3938723030a12d467e8715217637cc35682d50c41274e0f98de48e2b014c25a8e45030a33f41ea843701b6153c391855d09ca39f42688c631bca07bc704866d0e5a39da25ac185096a1bb437f8793129512d60c284b519e21afe0fb8dd8896b1afc300805307aa061421b87270e4612d438a89c1a176201616a8df30d591c56029818507aa10dc30086bf096a17bc06d87150cda43244e08d09100a336a4e0c2091162385238ac601030a1c5474388b11a011c562ae854f09ca014c0c283d5086e1c544a5c2d31a111c5606d87230a6b13443968c62896b32dc676866d096a14d44588e328a6b036c2b0854f217645cc6f98d7308fe14d469046bf830a1ace105868783ea339229ac4d308ae31420c2c05301b6061485d879323f614d435986871ae607d46b546b381b6014c0c290bb0f2647ec35985348d0f036c029818521761e4c29a86010dda17bc04887ee8a6b1bb47228d7f09a605c46d084fb1f5a170c85a400189f20004200418580a6036c2a7855d09ca1afc7228e7d030a4a0471487010bee13ec85a81771afd061626885f707aa036c2ab87230aba05ec6bf818510061e848ed81750a26368427d853525721a1c65346bf81b6180493586bf1c9e252c7a98da902ea1afc38a494b81b6202c41781851b1205ec38ace3303ea37c235fd26b0c02036c37f86bf13823d4a35fc6bf0dfe1c540b887859b1e07d46cb471581b61ca4392871502ea363c0f8894b02f635943f7882f10a6297c8d68da68e2b05d46cc46bf8d7e1c542688d9902ea1aca38ac6bf0aae0f542ae85110dfe153c27280530e2a1e1427c89d28f0b05d46d547158aae0f542ae85110dfe153c27287150f0a32940fa883f89f237d235fc55707aa157428886ff0c02153c272805301b613ec7a9880f107e1afc26889d28d7f39446ec867305ea1afa4e9c71119491e162ab83d50aba144471b8e1d09f21e124e0c81110b2188a4a5cd930cda3692402c0910b611ace6ec81f51c3918863108de48be334043368ce8896b38b41058d0085a707dc6f84053896a0b4c2f880530d661e4c4e080db09f22014405880f105e476c102894b0de20b347fe8e1d219235d24a5c0530be212d435882d30d661e4c4e08205100a202c41780db1c9e38cc4a590c909a636224a5c02f247e0ef44a5844905c927062ae854f09ca155c1ea86b10a2237f44e08e148f0b134465246b38e521c9c0e286250bd2155c1ea855d0d6238fa2f8c2d300a61acc03b85f10e1a322410281ef1ba91ace169884b00a617c670c81ef1be90b4e02983ab0a9e1c8c2ae866d05a6488c31485fd0c221e143c984e5129618cc2f886b31ca23a546fa84d1059a070c6578cb116c21ff22f8c5f30be2393a359c6330aae0f542ae86110a2217f439283ab09f2201465c8cbd13a6204435985d4929715742a784e50aae0f542888e871c92270402f47938e4e1c8c85d8df30d4d1e1606d8e4d1d063a4c01785f3100a202c4179273030a3a3c85d8d8685a70b4c33684b50e521c9c0e286250bd200440ed81dd047e0f542ab855d119e26a43c2851113b213e4728805f08ae34e23c2c32b0e4627cc1aa8709148e23d40538d350e5a34da25ac4b50f0a0b4c2574785a44a036c1ac834f249e09ec5c6872518e62974147873d1c3112d69128053096a146e70881ef1bd912d6912805300b6036c169862f249e12d43768e930b6616d2029c0530a3619b405187290e4a334c4a5920919d2036c39483590e4e0d3c0e28d050f26335c3c2827b1a651e161ea85570e4a157431286111a1a14443c2494b99d2036c1ac834f244a3414672868d84f64a7a28dc0530d1a3402029c041085e07745cc808900a601ac2ab83d5244a036c1ac834f0aba18bc92786ed05060cac25784b30a360b4c2d98d510b6a3862346c3d50aae153c2ae8cf10be6252c684868d0c52184427285111a1a270626886f109f23292346cd0919e21ca4393854f0e4615740e2868d1a1a18442f484e51cea13444e8468d9a1233c406d86730d1a336c8648afa8d1b1bb468485b109ae200c4388e750d19252e67880db0e4e1c8c85d8cdb1be61a9c37687091a1a13e485a42e58e521c8c32a42d38ac2153c336917308fd036e06d82d307f20b94823928c90bf15842a7847788f2028c23b42e585ca012c09f81dc85cb0b941fc862f01b60b4c3e7904125191f3e2a7855d13810b9617280db05a633f42048e5885cb036c169841b080e33d206dc0db2075096e37791e481b70d3c17280690aae01ac0da801905a61ca41ac872706aa071406d8d551bba366c3e78e59180617a413c8e010c22096c1878e6305ea2dbc50e80d115bd1f3e1698ddd03ea1f3a06dc40701b51f3e16983f90a9e15749419289208e47ec4a540db85ca01ac02980db180637946d0829f04ae217c30682ef03c61f3c93281771a7a35fa601c2e500d20fe41ac834f244a0a0c14f40db85ca0d3c034855700d606d4169835906aa157413c8c03257a1844307830f0a3605f46a88e111a96374406d8d929aa30d3c1aa830f0aae06d46a88d8f03da365a6a8d2c91a8a07b46a852c9a59237546fa8ded0a02))) (q (q (ReplayFast.packedGroup 6 0x39dc72280a30cb634c42f48e0908a6379430b80fd1cf209ec12e8a2282f70ecc3948727038a05ec26b84e504be39e2272c4e51bda05f40fa8e3089cb0ecc3948727038a097a176c2ed1be1135e0bd83b30e521c9c0e28d0504bf185c2f4417b815a036c319817b19fa33c42f585ff08a2097c674917319a626543fe8801105e2174429864718a6339467883a9038607d43b48ced0d0a2704684425f815a05ec67884510cbe125c42f8359069e0a14408827b172905ee05683b3092e217c1aa855d038a0104036817b09ca300c228825f0a6a135a12fc2850cbe0d641a7827f172a097c62745358126492c012812f09db05c408e44e582f60104056865f092e217c1a7872503b6135c11f8dfd235611446478b950cc231e226bc04103b608742f580ad00a6036c0e284d7255a349430f845514be215495a44d78082076c10e8557076607142a787290ac20d6c86a85ff0bd602b406d8451256a218442d91e310a6265462986f51a7105ee02080ad0c66036c72285f308a205ec70481db22e608744108d3085db153c391855d09ca13443968c8082f7036c056849710be3154142865f069e2cc46f291ab04ba2e52056c053015a05ec17684d715be396226bd2c519ea10bc91288051cbd0bb60bd80ad0cda014c06d87290e4e153c391855d038a0bb471e8e59075217cc29a90c9138235e42768e610b62135c3fe864913a217a2324c5fd0c1e184472f8e631bba18cc33981c30ed114d60298e2100a614d22e3ce210a6b07cc6ee42ed82f64b1431080ad0cda4b140bd92951cf218cc72285f3138239f416684d11002200c42e88710e5a1bf432386490b8e115c10e82b324ba34c20bdc05305da05ec71e92951c9905ee17680ad0a6a014c0bd868d1c4207d46ee417b82f61a363c792951a0905ee4e0866d0bd6014c06d8cf51cc205ec41788530dfe49b431145358c3a02b4336805301b601dc34688b1138239842a787230aba10dc27285349163014c510468d85da1a344e092951d1e37b430188b08d1b0bb494a820b1c610bb6056861d0d1a0bb44a58cb7015a1a344a585ff05da3294653c1f704163752652c66d0bd6036c6768ca510a61c1c3114ca599e219b42f580db105e1c548b98cd292970bb42ff866d0bd6036c4a58853105e37ec4e08ca719e2342438a85b119a6329466d4ca7938220bc33685eb01b607dc6ec8df10e2a16c468c8d6b194b08fc6a149c18e4e1c8c4e0494b8cda17ac06d86230dda4acc37d894a971307dc6ee4a2184163882176c66d0bd6014c06d878f1c7a38045108e210e0e297c429882f24861c543f78d291af208fc85d925d1cc20acc26882ec944319b402980db23f605ec730882f0dfe214c52f48058082197c06d83590aae0d3c6cf80891bba3554141806b04c22e2451081b501a22b8a346c0ad100a1a32644c61d196d204612e8ce482f7014c71e80db23f639842d8817b1af11a360298c628cdb014c4088e5d0cda38043468e5918c707c46ee468d8cda38043468cf516df07bc6ee468d9c02036c1ac834f085e48946ee868d1cbd204696288111cee19b47048de503de2b7e3c78cfc90232044336878f1a02291e0fb8de8902320146e881f70f1e17c2402c1f1041233943c7c425187d02b6394872310be02b45234789840e3812056c0531caa4b1473380ad1bc2014c72a87891ce239049628e670c06070c2f783a90766036c39485610e4e0d6c2ab854f038a435486485e91ce635ec30b86730b62461c737478980a639549628e670e4e1c8c85d8805015b38940fa8de080a72b7c02980ad1cce37840fb81f519f205f471240ad80a6217c1728adf1022014c42f83d501b61ca41ac8727069e153c2ae81c51cd62bec737878f0bd218447398de124ea2dbc6968789047e381413d825d03de07b467c8e2516c247ec8648d591ce235ec276848b01592dbe2f987150ffa487c93e478f95be014c7358afb1cde18cc40885f301b600440ed821d0f1e45cc69684571043208438a478f95be014c7358e050022076c1ac834704a22dbc3c78e2496df2b7c40880530a9e1c8c2ae90c9247235ec2768e7109ae274639689d095f71ca430787250cd12b7e394872515be482456f881115f61144229805310be0b9473b8d3522e62dbc6284afb80a6217c1ea80db15f531461ac834f0e4a09e40744b6f80a60f54628804718c637441048b6f19c9318e023805307aa07dc0f88b6f19d1314668e81f11a31313e6ae8d4b03e235125b0c0690082492c0db91f695bf2b7c1ea80531022217c06d87290e4e155c392855d038a0b94741845116c239e44d48c8f18aa17a430886251d26322c35a851119092d864088adf00a6217c1728e8308a20f5406d861d15f710c462a4adf80a6217c40883d515be120c06d843118b12b7e24187290e4e0714628848301b61ca439387230caa2bec6f4923b10162b7c41791731a6a00d422983bd189e0efc31284cb0bee1a9c7434adf86b20d3c13d8ade95f7114463c4adf9bd23834434c25d17392046029885f0e521c8c56f80531c822bec726848301b6318c43488112476376257dcb611c8a014c720885f0e521c9c0e2860f0bd22bec692845513512bee6ec91731bfa07bc0f68afa98c72d8472280531c82217c0e28c7908aa34948b98dfd18c617f43078e4d1bb218cc9484c638e521c9c628c9b90bd1) (ReplayFast.packedGroup 6 0x1fa2169c2d306561c8c0fb87e91bd1097e2a7855d09d21c8c6bf8e7d1cee135437e872d065632d20c2c053030a411c215842904be38a417ec9d319f9097e0298185208e10ac653868719d909760fb8dd4830b014c820834706aa0bf20bdc7ab1c0902b60bd8185015a014c202825d0f56105212ecde903ea38b20bdc25d02f6153c2ae91fb04bd097624b805321661bbc0bd8519030a09741ad8e011ba238440fa84831bf2324c8fd90c91c2a13546b7435b80a6061412e817b0a3207c42028ddd1bda47ec86484831be214d46b5425d80a649bc30a849721661bbc0c2825d06b60eec8648405082909762ab805302f614642ae926f0c2a144424b90b30dde061430e90410566036c393872308aa09721adc05302f6125c85986ef030a1874393872309aa0d6c22ad1fb1bed10566fc81f51ba110160f882071ba90eee6b781f11ad50d6e70a81f11be109761ad825d1c290d6e2f686ff04ba38046e88e1900ce0bb6339927d248a1a4212ecca303e220fc6ee418582f602b4029926f0aae153c2ae851b030a10b473b8e5901461eac6988e0901fa0bb48fd90c91cfa13a46bf84d504ba185473f851109f229ca12ecde51c120d641a7827b1cf209745d342ed82f6014c0c2842d015a39dc3d582ec830b125c0299041208e096c0c2813f068e0d5417086a30c5e0bb67148e0903da37920c2c053208e47940bd855d23f60eea0bdc0ad00a60614202817b05da4b1441e87ab1ced0bb60298e5d0f562dbc700417b86b6125c02982ed00a618740bd840580a606140568d0119ea1eac20a435b830a0d6c2028cf5082b4b1426b440586b60614202883d1c020814710440599120d6e0c280ad00a61eac72e8e2d258a4a8473b4185815a014c0c287ab1a020d6c71681f31bd10d6e029849705db1bbc17690b2830b02b4029926f06b610540c28e0d1c12028c3078d1d080a38420c2c05324de0d6c20a84550c1e061222ac0ad03de37a46f680a3080a346220ac359069e33a46728cfd0c1e09ec682848310d105ee0bd904086b71874029904102f64b2a056c0ad06b6105422a84d7a59633f222ac05308aa28e43218359068e02b412884e518a111560298a390c860d641a380ad04a2155c1a784d709ca09fc22a8b9d14da0a3c6a580cf1ace2c62272c0532082013c1d883550aba071427244d78a36135c72f451b80a6108461f44d7815a1054321805314720d641a382510a9e157426b84211cb2380428d82071c4247ec8648e611af213a429ac4d51925146e02984d70842410402783b106aa15740e284871aaa1396034809323ee479c0ac89df0239135e61f8804882b014c056835b24de17f482080db258a183c20a842d208e04fc25ac7cf0c5d115624284831ac5105667a8ce91a0a3394319848304ba48a491d40ad86b6125c029926f04b648bc37780ad085a4b143078cf519a6341422a848318f102b624b85570a9e17040299041092e1bbc85982ed015a1a8c38c40ad80a6125c37780ac86b701dc321849700a649bc1ad84b5107a135c21c841489af155c2ae860f0c22144428d84d703de380470c848309f2325a26bc5570aba14446ee8483107e325a25ac053092e1bbc85982ed04b60d6c93785570a9e188431285c101590d6e03b8643092e155c2a7861d082a17041ad441580a615842a7855d23ca411c12d847d196e48e41ddd0c910dd0d6e30e805320820d6c917817a86b7155c02983b1038a153c394856106b601dc24b861d08724354321904108fa42cc176883501590bb6029804f0a9e15744c6425fa19213a20bdc07706b20d6c1a78cb70412381a056c7230e4a02b46658ccf0eae330a056d2030eba4602029c17b00a64b1405686f703ee08246e8418583de3792056c18500a64b140bd80ad092e217c12f8e451bca114417681f31c52270473e87230e5a299a176c053258a05ec056849710be03d407d8d5d24a234c212fc17b0d7e02b40c2817b092e217c22881f7041637544e082ec830b014c962817b015a125c42f81850cb6291c73b4185830a014c962817b197e38220c2c053258a05ec056849710be08241728e7680a7014c0c28e59171205ea0c2c17b00a638f401780ad092e217c06d81c5077639742f98451077e200442e8185043a10520c2c0531c7a02b41dd8e5d08a205ec01780db0be60efc3fe83a90e521c9c0e281d903b600442f486491bba39840f982d51c4105ee056849710be014c1ac8347038a05ec9628e3d19ea40d425a83bb1cba0944228825f1cbe31e45b0818484bf1ca4393825e896b05ec02992c519ea40d410e8e3d015a125c42f80db038a196c8b98e5d1a5217cc22887151002217420ac7290e4e4ad472f825f8c1e26a42f4417b80a605ec67a8e5904be34a402983bb1cba377493684b484bf097c02080ad092e217c11f8e89082912d605680531c7a036c4ca882f03ea214c7108c5313821bec730425f80a639646318e00830b121c6aa417b815a125c42f817b04be06141728d00830b06141dd87290ffe3a0a1ddc0ad092e217c1724185815a125c42f81851c92196c6018dfc830b17fc05680db0bde135c3118853105e26543f783bb143a42ec0c243bb81b617fc05685ef09ae188c429882f0b6213441dd81770969135e056849710be1bb43c986ff05ca3a1a12fc17b076602b424b885f0e520d64393834f038a)) (q (ReplayFast.packedGroup 6 0x7bc76c44b9a1ae07ac88c448980020932172cd8d035508964c0876313d9007e112801f13b227cc172851d1395121e14c8996882b0dec8dd440187420a021dbc0d317ed0ed6905843f01b212648e943b3896210ca1d8c1cd052642521abc7f313f90d561448353841a0d0e06c8d5685a74a1410d427f86fa068212ec58b157506ce15283170d720bea0cdc6ab146d05ee2c384e6803f007c4c040118022008c46440ad97ee20743d6409f8d462d2a00fc0110bc2176c2f28761097100663db89908023233c0bd80110b021c8c1da83b70801004604f8535095a26a44dc817b0e460064008801f01c62434068825d030e492468780a711e9027e1da817b0b020ec404f8479003e00441698653037a02f204fc0ad133606f40bd851b013e16042e085a50bc2066c32c837b0e6a21f400883b3076210cc0d985db02fa05c40bb8629248e0774047830b0bb6027c31486ed02f616042e081b30b4a146c2d9834304fe27621a1c5db0bc219a41a181e706a625cc18c895886a70d4c24584831f690d4e88384851f710d0e0f385e10bb619a41d990fb1f6643fc24389b884ff02b41d983b104fe0d0c1a984fd20c50d4e03385b486874094574914084ff43a487885012095066e0bd85810b8206cc2d485a50bc2176c28d866923760cfc1a1837b054209fc4dc89f9119e26a44ec9211121a23d44a48579087e126c27f417b833605ec39280ad0032004400f899b137227cc38d88f506e2233c1a984ad04ba26a405f8189235e029c3c6890c86a7233c0bd88f5030202b44cd85a7076600441d8801f0866170403b857d0afe272c4d480bf014e126c47e8f7b1efe1ecc3db84cd0f322644244810282f7061c2c1817a833727cc4fc87551301027e1d883b30a6a10dc0be85350bc20ec41d98431095a027c1a9825d0e4619542df817b00020d641a383550bca007c26589f309ae094c0cd841505ba1ab438c84e513d90d4e0c388f4813f0ec41d98535086216fc21b83530e4609741a2809f23750d4e1d883b30a6a10c42568437003e063c49e85e10caa27cc1a9825d068e0d64000825309ae157469a435387620ecc29a8431095a10dc00f818f127a27cc2f086550b6600442f28353068a0d5c003817d09ae094c0bb81dd082a2fd4376854f0abb26a405388ce8a9f0ec46918d2f14d2344229ac0ad1335146e2c092ce8803062420044e58ea227e226bc9a90c8a24ca265c0011b9239dc1008e2c896b1694289445582e2144a20ac3b1076e2952206c581080b16942e044018b5215920d9c019003e06ca056c0ad07f200640088088877726043ad89f886b7102420d841322ad0bf61fe84071e2d0b9634f83b1076e1fb2056c3f9015908962d58224815b02b425983b107664a3405682e507fa1024677825c85db104479042e5815a0ec41d9928d05ca33cc12e42e5815a0ec41d9928d1c2609761da83b704b90b4e2bf931284bb16fc2de8564815b02b41d983b104ba3c4c2018f1484bb102c1fe8f1e815b104c056425b81a2248a112c3b3076e08920c2c0a7236105ee39285a71165036e6e38ec4815b0ecc1d8841908124552048c995081a0242041c5d70cb1014e1e784e6800710b49124001800202b40298003099642cc3778e0505a638940f68de08007000405682d31c4a014c93780db0006399c96286110105000e00080ad05a63894029926f01b6000c73786170c2a020e72a9275080239ca001c0ad00020b4c7128789015a00040bd90bb1af606140299041056628e410e80db245e1eac6968e6b006217ac52f885310b2216c3cf878b256a000c09580a7000a04340418d9d02e233e20bdc001015a0b4c712818500a649bc82082b301b639c42f6825d1cde096c52f820702f639aa12dc0ad0002036c029926f20820acc0c28e710bda0d1c169835505c218742fe885324861a443398e730c3239546f08fad03e23674702816d0872096a169c0ad0002014c820854f0aba0b548648e7109d235ec26a87230e4a097e6598cb10eaa30e212ec6170c2a395493a82ed1ce50616056800100a649bc820825d1c4a0b5473886ff0de2061212ec6f90e0e061673986111ccd000602990410e4e1c8c0c290bb05aa000437686a704ba12d4169425d80a60614000904105aa1012000c25f00021acc12e425f800209740299041030a0b5402780db0aae0d3c2a783550aba10ac5cc8c3f0112411c4c5806b24360c143c281b518ce2fec0a48af680030004029904101b6153c39187250aba0b9421590471316097a172c25d00a60b9417e904685cb09740299041030a1a8c17282fd88520bf2172c00101b61c8c392825e84bb014c820818505aa49bc06d82e519da097471492c50c2210a42e38e3724fe411c265877085cb014c820818505aa49bc2fe804f01b610ac61f8089208e388403584cb1f5a365a12ec18500a6410416a825c8003014c820818505aa42ec93780db24c61a8c1ad91e5085610a420e82e5082a0eec26585b305660bf41058cdb19ea340400085391a1a20dc30a885914be341220ac0db00a641040c290bb05aa498c351835b23ca1016214842b0e0a0eee714825d84ba33b21adc4ad096a31bc169c7050e0638a212fcc6d18ee1d4c63a418580a6410451c81852192153c2ae84e9208e10ac21490b308d611a41ac834704a2097c142870305a634242f8832b0e46) (q (ReplayFast.packedGroup 6 0x5c00e81bb01c6003c48b80bd02fa177415080ef095a18ac0e2829915950f7e0dd800f038a007446f88ab06d60f7c1948953071a25bc71a8db50f7625ac3cd891710e202f448e83f30d12073414a80a50dee3d521efc8ab11be003c00b801d01c625bc06883df122e02fc4b580a71e850f7e45588df001e007405e891d014a3d0a179c3f507bd0afe4a782bf063e240215fc94f057e1bc443742bf862222cc4a78723001e00840e2801d118a0afc95b891706f61a7c05f91a3028625f418988b105e6217c05388f090bf07244aa89ad060a051474242f39a220adc68a42bf918a071c42f88c90b460e5446788df123a254c1b580a5110a1eb43dc88911d0a248c15f82f3018e2f6449b48cf91920d84189891b11ba029444287ad0f72096c4ab48858622003c4428193023e182a464c987062625a242fc8c506220724182830702e2003c00e80bd06220a8442f85810bc6177400b801d0c56315c39880e30cb212b407748c58622003c0e488ab11a60c4c1c385a311520c140a2816b0352182c45848b3929e0cfc1f98381116622ac4388cd912dd22ce18f894e91631eec3cd89c7043623c2442c8710626237410d895a90e3237c10d897490df072c189897c90d31a7c8c7460b8b021a2434f84eb0e3213a4305874490bf0714592485d8b56391a42ac1870e460df48d1485391d6034446b483f867e0c1241ec31316a520d631091f090431b643c7481186264642402c6131f4d03be65480ef1d2e3ad407c8f4490030bf478947ff8ac21b9c30784308ffb004c00480be8fdb0a9c92947e98afa0f148e3855b09cd1f7609f91b28ed31c6c2b9876e8a772fac3b0875f181e072c60b40ad815a23f21aac599093e0f5c24a41cb822a2a745f583650a7630342d38afd0b3a0e1c52483550f761efc3de87b90ed21e6c3be877b0fe23024331857d17fe170424b84ad180a2fe40688d8107ae14f42a18495032a197c08f92f30e8e2dd435882910a060e9c4cb81450622072a3b4c53b181a292408a8a9d0b4e1eec3cd866317fe15fc2e084ad0a3e2fe229dc5a70d923a2c140839f07020d3419f878f0fba292438987170c1e19ac29d857d162d14ee08a8a9d181215d43078beb15fa0d945ba8c05044619ac9058db50a76177c31e87bb17fe1e6c2bf8737032e06542e086ad013a047c256876905bd1f765ba8afd1492033c5f58291022a2a74195817902e62eec14f927101ce30240928f8e8fb33fac27d90148f9f258c37a85e90f9e305a3c4c2171fed04566028789037a303c5f58115094229223c4c1bd181e2fac04e87d915fa0e1c3c48a49180a18d666e84a10c691e260de8c0f17d61d6c3b08c1b18322924148829716ea2cfc1cf87888fb306f46078beb12c61d6c3b08c1b1c5e30623e7c3211775116e3638667215500fe21f849b0f3220643be810308b6123c03b83b9007d06960a281a482cb13140b285148f271b6436985608a772fac1488b3f041a2bf4067838506c62a74052853b037e30149058e0b0f761efc60d879b0f322d240828c19092e146a29dc7d90fba1e6c3e081970a7606aa3c2c5971af908c6052823126110d5666e8c04822b1e4c59f875b1836258c3b08c191c5e2bf41be8763182e0fcc6048a370d2a4b6c2c78723030e068408a8bff0d0e1b1c28e8c0d0f1e197c333835516e9045660484490f0a196431b86390e8e159436481148f271d6c60d89630ec230647178afd06fa1d8c60b83f318124b6c3278789122e187c1cf8bff16ea10fc06c878511f51e3e2d587468f1b163c96d86f50cb11e163c68afd0b5216b43c28c0e8f1b301421f85710b22060c3c78c0f0b4e169460d8c0d0e3a1e323c7c78f183616ac3c2478f8eb62faa3c6c4b70ede1eec12d8a488b8b16042d285c10d121a7c8d99215243601342e2478b86ee1cd23c4c37b12c61dc46078763182e0fcc1408c090f0b147460647718b4e16043a585c723a11da6823847e8e2b169c07446ff85e60bbc87246fda0be0bc482446fb8046231232ac0030c1e48ac32a468f810e021401246558c6e183c3348223073e2bec91186550dee195c38486950e9619b42ac91a28caf1cd42a485510e96468c30f46558caa195c1228247243a468c30f874b0a921a3a37bc24505410046049804500211bd61bd903f2376193c2b045c78c2a46ec31b85c68de31b2c50046ef80e20fc2373c6370c2e1582370d21909be1ab236dc5a5257d044637384f50dc1004600881108d7f004485746b9802233aa359c0111ad109b6008826c8cdf0044337468d802225ea0acc01102b11a1e0088bac8d0b0044579466d802231a232dc0111535037600880dc8493004412446498022357a323c011161d18ce0088af88c43004436d461f802223a22f8c011144d17b60088ab08267004409945e980224c3a2f2c01124d1178600892408bb7004490345c7802247fa2b0c0110bd100960088024888f475c2eb84468abb16ac36487468a9f00042ae854f1b751576000820103ea36ba2a7c20103d6375229ac05b081216d2280c00103ee080c6d743bb83ca07ec672422f800237446d981e919d108960278a391ff6077200fc1cd045d004600883bb003e089227fc5a70e8d02462f7809089cb0e6c8e844b9910a12e40fc81fd03ca43b225cc4b903ce37fa244c3590911135e0fd81e503fa3bc2265d085212a) (ReplayFast.packedGroup 6 0x1bec4f7876112f904060de810089eb0dcc27a400f801e232a45cc1770dfd22ce2c481be8ecf043402e8766916301a47c548ab8aaa154c90789e31cad222e2e081791115228e2bb843f0a8d22461be8e2a8cd70e5c943463386c219aa193c3270c65098e1c58262839712840e542fd88120bf2202c57d080921a62c3886882cb16b40b2485f8afa485242ac5fb242d214e15d923c86b30d2c1ac484d822a2a72244c34709111fe63288bca8fcb00046d747e1800233823e7c0011b891a4e0008db2843f0dbc10f42eb87160baa342c7231b811a062cc8d8a86630cc445c466b8706301a319c3970d09098e14682628bcf0904660415386c2054a11dc0010475178e2cc8d808bbb000459644cb86561f821efc37b1ba50d661ac8632857f16ac8f987890f250ab62d587930e9509fe157868084a7130427341c9851621c20e3c13907b50716156815524a506763918f4a82130e7c1ae40bf899607940fd8ee880430e1c7ad8106802f029c438400f84a6003c1bd80bf10be245c00b839f0df622ac010809d12fa24244a280e1852221c2010c00f06f6005c1cf81c7038a007614f824a802f003c1bd885f017e21540df400f801e071400e80e1017a06740e4810904a622ec42a839f0736217c05f85dd002e008451b92db18ae4a3c31486fb0f1e1c3c34981690df9042614e800f003a038405e8855017e0e7c13f802281c302fc37d80e1094226d2070c92f02120afc070839d10aa23c215fc0e10bc6177433580c504fd04264be829701c24c2405287b30f32042403b82bf053a214a15fc2971b96031c0e3839d054209e20e5c28b01a6372a070c0bf037e1bfc09b813902d605e40bb837d10aa03842c585e70e6a1aac01181cb057e0f7c349c27f073604521efc1c50dfa1c246ef42bf817e008c42a829d073e09fa129c25304ff22444be40e185420382129c0bf0df508862cb8a9283370dac47e40e18392066c0bb817d04421bfc0704221838a3d547af81e71ed1066e0e4819b0b1e08820cdc1c9033609fc110c0e110a5066e05f819b02f205ac0e4800f038a214c25c80e1026e04e41e98221015225ac4a6831f0fc90886496891d1256246448d831f0a56447437e87091269072614c82951239066e05f81c9033606fc0bc8960833721541cb813702f204e40b5830b033608843848a3684430a1c0e28dde8337179c0cd40bf837a02fc4be40e191460f7a05fc2bf017e1c8c2ee81c70392071445880e1073e08841bd825306ba18a44264221817e22c42d380e125e60884139839f11e20d9415f88b30e4606ec4f48909125e26d41c380a519ba03443e087f91a1e0e9c8d1832106ee253a110c0bf116203841cf81bb1ca503860dd82bf116602fc2ee81c501c2245c14e86291175038611080e1017e23c41b288b1057e22cc2c087230bc617740e381c913d224244d286930cc6029c6878f410f360a743f9837b074e1cd41ae831b07361f3a45fccdf0cc522ee56584b8817f491c05f48b3838e071414281cb06f6092a458c9f50eb227a2455c4a5134921c63c280cf1b1915c677681eb1e4113be19484ee899f4bac2e0410190e2040426785a50d9215c2454c16b0a2d228e05280a712410406080887084430e1c1c281bb11fd040626785a711e227bc0dd80bf0042005c70d8169065608841b9810102fe047c6e187ad0f72258c48488cb1c6a26d2080c1cb00ee2424465892f136a03440804221838a072416e811f1b861eb43dc89631212041c4ea415183021fc43f981510f360884787489f83d63392144c289074d217e0c4885e91370e1450b48918eb627d2442c0a5032521c64f7875f13d1217e39283a123451bfe2c7827e839725f40e588ca8dfb217c37f86fd20a91bfe17a86ff21ad217e88f86ff20bd1ade35b8fcc90a707147af8e9d03d23d523a3c1f11dbd1bde0f990828cb3132c77c81e921ad133e26789ee8ae3178c2ee874b0ae21d1a0e5c297125d02fe05f89ef039625f446586f703460a1414889450cb2133a37bc1bb1211072e4a781bb1212072c4be46939196033c4a241cb870e0db426786f11196072c7bb89b485f71aec17d4659873e394a305c2a5159915c61cf866a899f1d544fa43f58afa170205fc1bd017d0f7e46c80a911c90c1625685c0817f06ec48480bf11950afe007801d017a245c34940bf802e00740dd80e3129e0afc1fa83df070e0d8400780bf122e02f418284cf11d623645678cdc860b005c00e81bb01c60e1c2f185dd001e071c2f381c907e6182c5ed833f02d60c142e286eb0b4e47443358279050a0e9c3f887b919ba26d2267c00f0042050c26780d1135e249409280a51e91133e7a18f91014a049449540bf802e00740dd80e3129e0afc1fa83df001e008405f8659028626941c38361030621c42b886f711d6214c2d08cdd087e353c2678f908def0e1c1b0885f0dee36d44fe892490e323bc6da89ae8cb3178c1f9868906f619621fac32907be0e1c1b085810376005c00e80e307ea226c45488bb10e21cd495b833f113e0a4c1d387f10f720a849059315114521c6341869f102222fa1fac32907be0e1c1b083f510e223744758e350532347a438c38706c2217c437c299074d217e1c387f10fe61ee43cd8cdd0cc6267237bc38706c2071c0e292b706f6092c34f8285074e1fc43f987b90f36337410d89ae87eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b34361856087670c441d343af898627721d6c63923750c5e152831705810eae1958712816f02dc3f543a989fa457205bc0b711e50cce3518c5e816f02dc19981b711fe139a199c8ad0eb602de05b81b7131223544df84a1113902de49088a113e20ccc05b43398aba4b6c30b83a886670ccc497822d146e4b6c48386950dce497c1d585bb067225741c6876f11810ce60c185690a3a0ce446143ab936614744d843a986fa157434386370f190cce96d890d030a18dc2ae41858f26003c3c7839f006502de1be80b7125e08b451b92db120e0614466846906661a1c31286c70e2e05f421c41858b2e060c96d8643146e1a0c1d483af07560eb471d85b90b761e748aa8815105611640c286ff023e13644e44185830611bc4968339133d02de05b818506fa24ac19988910dfd06160c283a907560eca0c2c0b7030a12ca1d9c5bb22a902de36c85ab030a02dc46683b3226e4b6c2ae863709621ffa1d9c3ab07521b6405b88cd1c7624940c288d1036e24142cb83870a8e051428b86dd076605f4879913905de0c8c4b346d98b5613140ab8512816f02dc36480b10a2d02de2d588b90162144c28b855b016d02c60b080b10be305ac37f40b78e46061c2d5858f0aca130c36c85f1016e243c2358c57086d243e37f81370d5522e604280b1117102de62b8438816302c405b8024920b243c48248d1930614ac4bb48a192422434982898511a206dc4508910911b223426c490f8a56243a497c92f13b614ac4e1492f8a4a14744e6492d918614744604907920e1474482492b809a0f42448ce91112123e609c86fe918f27c40c288f90ec2231a47cc76111f1249e1d09212924b15a42b589a092431d844bf48a1870e26f425088a08fd706143f54913852e0082486c97f0ec627aa47fc4a1136d23e60c28022919b346c37f804d07a51fae01188c686730ebc1d583ad0ede03442d083390fd506160c2897e89cf242c46684e7136d23b6220856089cf0e543b74185830a26640dd890b09ce26da40fc65f0d6213fa273c81f119904ce09980250792139a473c6a52335207e24f881e91c30fc445ec009079d22de1e7885e914b01cc8eb48a192221dbc4de489d922626fc40fc3870edf0344473473f81b2239a35ec34d068a1dc22e9c39f0ee106160dd8185121517262c085c0891b0a9c1928a52830b060c2e48185115a123424b84ad0d7a25b44b885a1121a034449c88e7073e0ce43b8876f06fa2382246c5c90ba6061428d8988830b17241d583ad0d7a146c24b84ad0e7e061445b88bd0b422434452839f25ea1dc432f837d06f6123444e88a118d6207a0c2c0d1019e267c4a08185073e23b447bc37d0ee11cfe1c388e7133e22f439f818587520eb433185790309239e1d583ad0b4247540d546bd93ee174e2e985a307560eb44738497095a267c45b80d10d79239e2e985a3072a1c740c188cd11ee23e44cf8cdd0f7623fc0de857511cd23e647b88cd0b92168c38e8183075e0eb448b88f90e7e249c2ba8bf1138923e646688f7037a168c1ca871d030633743dd88ff0aea23ca47bc5c911ee245c2c085c10b4a15542a981bd13920f1472b920f02ee3a7c98548f78ba623342d1839507560eb44cf80d119ba1efc3be8921091d174e2e988cc8edf0ebc1d685790f3a1eb4331897e8e7f06f447645d38892168c1d583ad1242174c4db86bd891e208c3e189228ba703444db454783060ebc1d685470f8606a22e7c5a30e7d172647b897f037a17242e785a70e36060c1d783ad0ba61dbc3dd88cd070e33744db45d38ace15ec2bb85c1095a239a2e7c8f70b9206f44bf83870eaa1c6c0c183af075a235447c857b0ede1eec66e89be8b9316842d189bf0b3a168c2d0897f07f216cc2e983a90b9e17241d589250dda14dc4188837254e216435e89b3117a0a04364839f036225040678fd51fba107c3118fe2924b1d7c4dd4921936e269c24d88cc91ef26f40c183af075a168449085a713f61c741ca81bd0b7a234447b898519ba0d943dd8db50f361dbc4d585751156273a490c1bd11a223dc4c2838706ca36d44d583058afe0c1248ec38712370d946da47eba2ce1faa48cc39b0ee124362d080d907560eb424b848f10461f0c90549099212034c0678b1892132e740688aea920303740da48ff875a0ebc3b748f58c9a1582478cb271936034453d48ef8b0223ac8dd8731067e0ddc374890291d711a41e548e989fa13e483148e5a0821a8c82348df841e0a0a46ec3492349236683184f920cd0ab6308922a801f003c15642bf801e0afa008c00f002120d600788348d1f003c34746e7801e1b9a3c9c00f0f251ffe00787fe8b8f003c2e346f5801e1bd23c6c00f0f191dc600787708d7f003c35f48d7801e2eaa35cc00f0d7109b6007826c9103003c5df466f801e19ba346c00f0d19056600781588d0f003c3434327801e0c9a336c00f0cd9196e007865a81bb003c06e4621801e1882342c00f0d09187e007861e8be3003c2f845ed801e17b2099c00f026517a600785e88bcb003c2f24845801e21122edc00f0bb515860078560804b003c0124101809e41fa007c00f02011bee44081ef03f63e720fcc1ed03f23b52080c6fb020225f2469c32b05b9233e97f88cf221207a479748cf840607ac77948cb86ee1aaa010c3610041232618f8d0a918b02ac6a38a1a8df7) (ReplayFast.packedGroup 6 0x2e043c28b048a5731142958c38928f128461842ff928e0bfc580494781a2034c570490d8a962d4235cc90d12bd1a1630c8611087109b625e851100e649c2072c9271d1603140728b7304d919061c4838315fd16b616a8ab889330a4454843e18b161ae21d6c595087e126424743998cda0afa1a8c3ad0d09059e3688399168a059c98d92af018e08cc26183d507ce0f8424a890d0ac20d4432f864085ff033c5bc41af8a2a14440b0927882cb0dec2a584c30d561cd20aec15d0b5a0624107839d242606740b281af1e120bfc289416589de0b9c2ec86cd02ca0ac2499c6ad0e2106be0d78516921f066c7f38125184523fe0c58e228f1f0cfc125460b8626182a0cfc8ff01660092084ca6d0932298a05ac725041e042200ec6c9036e16ac1bc81871b6e04dc1548cff0f1e05840b880b5015e152c2a68511033e0f9c2b08213003a09248f9401d81ce007404d8deb0ee5067e3c783cb033d1e3e19581370d92145c6688134833f0aa40b08171016a02bc620819e8ecf0c7c18c8a308bc33c3487581ef222d0076859801c8bbf1c942ef928f06961d9a0cfc6c9036e16ac2a5854d033e24dc288816102ae1dcc93c85e11aee36f2369c93515590ce62f883388ce3033c0688b96826b1b242d5872506f2061c49b8515046602d426184c5015e068409a80250bc2026c0d8835d09de3cea2efc5df121e19c22efc5d90bbe19c22f8c16102ae02bc2f843db970614ac5bd412f80aa474205dc1b70b560de40c3858d01760f6c67f8135025e05ac369839f25e619943c9874a8da748342d5872501ce23fc4a3834b0da61d0c094823312651b4e3c788210da624d43b349478e9647449718b7e928b0a445d849418ec2323249ecba101a22bba49cc58f0d9a1bd205ac379026e0aa405a49378a96400249ac6510ac123fe47f80248eeb1b7c36b8774926712cc26e8478926312842528c78925f2e9c2958bb085af1c4416b871685930004164492d8c4a1582480c39d120124ae2618514921f0ac463e4905a6321fe247fc5e124cd23ce11a91aa8ee705843b940b5834202be05780b48ad715a42b548c789421294610456b8ad6320a449c4a1094a31ea41ac4bd0b0a262a3b9c15700490ce636483390a2d17561b58db48037163c00d45b981a20b9200bc0170dba29dc2ea8c3d0ee62c8c1c388c70f761ee43cd87f1106a32e42dc8ac906ca245c4828b5d074e27141908ca310822f5241ac387248e245c5ea8b5d13fa0c441898c0d037a2b2410d8ca3066b1a245ed864d0bd90b0619089c505821e6c19a88928ee706ec00b45d5987a1b7400b858114ee321464b849b037a2b2405386630af21ecc3cc881908ba190c8dd837b120a041406888f28b7306f400b42b586f60fca13ac0d30159074632f8834839f1f4c1b08385041a0ad486040b5816a009200bc773002e242a089c1cf03a2175200bc6dd14ee044c00b9221187a1d8c5648c97197216e44828b5d2612372c3cd80d10fe62c8c56d8c0d063209d22dcc76319722484487401791fe005c5648ba90b722d740e58c968b732ea45648917190a198c05387b3192e1e646f3401795422df400b8b43039630ba00bcb7d154223fc00b891703120e840628e8b184a197c2dc8c2f177a1654069836b0159248606288d11d15044e36e858f14ee30f43b18cb90226006e492801a822728dc3508bd506c206dc591838711fe2ea43c287b90fe20c7c1d3401b873e0df40c3872310fe248451b92db0d2a020c336864724be044c158801b0dfd24861be8a370d0e1a5449049258dea40fc490c66d0d8e42aa48ec67b12230464264490f922e2b245918c97123a3212486c64f0ac1242e61e875b1979005e5be8aa11606005c48b8c24920f30f43b18cb88dbb1b7453b82991879241614a8b5c91ff2ea41488c3c84cf077c13348b986d6065a00bc4a5002d1b7636e8cba90cf1c4c92787188edf1ff48fb46dd8dba1dbc43388d5117230f246ac39f25ea240c468c6650c3d230606988d08edf1dbc433c8c118791dbe46a86dd14ee30f445c86f115921dbc433857f10564b3c0dd8c65192e125c59189090b4202044cb48678de230343b78367190a219c6e648f383762c8a46ac1bd0dbb1b743b9c02314ed1dbe1c2876e8bab1dcc2ea47e7893603443f348d1814e1ffa466c72723d5231e64b8cdd1645230e1b98767853e094205bc0b70ecd1dde05b87768bab02dc2ea4773816e1dca3b5c0b70ed523063aa8cbc91731d7c65c48ad81fa3042450c64308b922762d080d1015922462b9868b212520ae2bf84ad259d1ffe5ab89428fd7444408147e79b1a248a3c6c4310c32340a3b7c38316e11cfe1488385041a2abc4fe46dd8ec230f236ccd2702210cf632188c484b31eec3de833d0fce096235fc37b0ee116e630a8723251e015491a895f054e396a2a3c5c70dce1442273c5ab067e0d148e89319001d11be2d584bd0b0e1c8c8dd833f068a003c98b91d0816f02dc48687ea816f02dc4bf42af855e2e4a05bc7eb0eb602dc1c1838713ee259456d890a816f1fac3ad89f7016e1fac140839f128e100448585bb0e7e26da05bc0b70fd6275c28e89c8816f1fac3ad89f70fd602dc46383f310821a241bd89d712a2190c498846f17b6187c32689b7150e269a237c3f306f624c405b8311065225946858293134e008435f890a88b3)) (q (ReplayFast.packedGroup 6 0x268c26689869347102c20b84191e2d26868a68f1103ee43ba453cf29080e3c7a41fcf890d591d260bc8dbe8b8f18542b0459b8aa215642e388a68a7f0d0441f43e18b32166a1d7c6f321450e661f9869f0d120d0419f91f90c9a187c2b087490c1e1c4219ac3290669073e3cd8f0f032614fc0e742bf857e19341cc87930d3a0eba15fcbb707c2199c15f499fa5ba49622edc6650bb51e261cf845b0d0e0d044cf866d0f1215824cfc69523f1188632686208b8f171c3a5430fa50e0c3a3e9c43f0fa50a26144920a93230d944c8413b8a2e24dc37391ba826304c409d80248d97497c36583290cb61c4a4cec95f0d420cac32789258c3e1c4a468c39f124a152497988d10e95266e33692f2933305cc82441d583aa00923e9c59925f11dc61bb87708b3706048c284b7003111b614c846c89d315f427443578b36041a131c2630fe20e14146846c803f007c18f87d306ad26164c283ee85f70a9417d4995887e034c24d859922fd264610d831f0f5d263635d883c931302ac7018a1a930f457c2098f28930b1bbc4c2480186b620024c2c61704f9260e21d8613086526060c38379016925fe36484fe928325046134289a3160d8c1c2828892fb2424514459b8f82225c2cd497b852229f239ac32f11f9195e1b987250d42257c3278656842b085439a495992b2309a4bbc965149d25d64ae840102b925ce552876315a125c66188763193525be5a3876316c525b62618b9292d70a5400f496996ce259e3ad8b4692cb1d6c53f4735872e48da2c7c58f25b6020c39a4963960a1d6c5954961964e1d8c582495197d61d8c60b49318b661d5c4d18763199923fe47f8024900f1ddc40343b58b2e0ed2454c0a9014e2a3a451cac11522198456a45698ad22542406c71b11451bee37d880c85b322a4317410992620422164c2d9059102c60ab80b082bb05744f3495d81764802294c3610a5119061c386408d8b007400b42af8d8a0aba4adc709238505461b7815084630dbc11849598ec6322a39ac3770bd21cd24abc8c515a91fee04e83b90ff525563b18bb092a702a41458de6888b36dc2b04219888a08620ebca59052e2cca025c1d70096011c37f4951945e283406c8a70929f28ac06c8a6e82eb05d4016494da3ca284c126494b82e624fa478cc9b17621984666416f82de2ec23aec8f10a2d151e2a38b9f01a22bb20bacfa521ba07ac896416f8eba2eca076cfbf1e0203b47b7405182ea05bc028877282f712f40bd493f87ce184428b4939a44610e2487cfc9222e03cc78648fb8dbe0c2a478c4c30dc5230e035806d243509fe261827e8be345ec185427f8dae09fa2b4c5f1019e15a22f8cb1f01a62bc22f0c5e11a9a08142f844898e4e24d424448b3805a22cc7408f0c916707fc8ef48a98d9a18aa450c04307a5208601688210402079c8814821a29207ac87547a78f4e14423a9c5d90c551d1e3e485168e830a3c43846b981a62c5234dc7471da919e675281f11d3517c60f68eee8bbf3bfc77781f11e5115ae22c87168ad303445d1454781a6033c58d452986da0dac55444cd8836104478a4167870e0a444a6401d803a059c1d5ca4f06731d8c53d4167803a02bc52789170eb6298c53f85ab08024bf43648a09145229b40848165887e036447d40af949e1d8453e401d803a245c05d80af02bb253c072c7630ec2332a05dc7530eb61d8466740af8b66100400e80bb037d007600e84bd015e03943ab894f0b560dec2c3846f0e6a193c34d85db0a8e2082072c0af003a12f42d982b50ea616ac20086c9050215742888349069a185c33c856111664c62057c01d097a1d8c3ad8761015e224c6668ccb0e4a16ac2c3846f07be193c593800f0f260d341cf8565121224fc64d40af8ec21d6c00e82b50672333a00ec0e50a56039400e8753015e04d66db86a10d721b341d540af81ca00740578d851872309c6188bc118922a942ca843f0e3a060448780a70f5a1ecc3ce8819099a1fea057c0e5003a1d4c0db8939184e2c146188c4901a2096c2f887bf0a2e1df41ea83ac803b16cc20081bf003a02bc2948c1e815f0a041a6833f0aba1b2497e920d0b5604a409a817302ae1c5c05786250bbd039649887630eb61d840ae8c9b195e322c6668ccb087e15a49068c17070605940b38ad106ca36d45938189018a09240724167999633342d58c9b11864b6c4788b270c9e1e4c47d4165a41a305c1bd85ab193610fc6578bdd02ca059c5688663014e20443d9868306a32064450873282cf1c9464d8187045a163c51b88f1164e1594986835111f505763b0875b067215ac64f8c8f199e0574350895f146e190c56a87410cc505763b0875b0672333c1bd8c8f193e15ac5f0836102ba2cac1c38cdd01a236d43dd87bf15aa205c3be89390b1e4b6c1d6864307aa117404e88a882bb1d6c19c8be1193e16543b08ccf191e32cc49881b712962b5433180a70f5a1ecc40e88190ff613440ae881102ce306a19cc7610b6616ac20092fd0d9206fc19c89091262250464e8b29087e23ea4a7cc450eba311a3a9cc490ea6311a3abcc490eae3112461c8c3080221fc667494d9a3e1e12454c8a90341252e5f08cb3191e2b545da8361043612940538291070a1ecc3cd87990fe604141d380c706262d1460d48c3999608b466640e5818a249c0728b732496084c31b88c29293) (ReplayFast.packedGroup 6 0x25bc4a486471701032e1c582a506d6060498480a5041a0a2c3d687b31a761f5c3ea85450e3e1c8408a82650456031c06580cd0386078446d8113028a043a0e8cc9b16c62ec4568820d04420a2c96d8c8b068619340e8431794ea0c5c52449cda41629b2498c4f11261272e28e8b7a926324c428e833903962a7a4e4c297109d271e18981668f07054c68b8782932b164c1b083850522271c25080d30f0627240e5820d132a2a624e4cb3d015a2a123c1c59306261e0c19b49c7938e147460049c785220c4c19b81530fe605143cd88db018e1cfc5a7866315111e0e0a987830fe1255e27d849490df0d8418f886e91931b2438b478389f61e0a06cc18324161efc3e1877d01b10cde1b08e6884630a041a48231067e1b2409d855c85270a4c46481cd066e255a4e1cad50eb62a924cdcbc10ec62f724c7c39f07b2263c4cd49ab93562f024e0cc390ec632ba4dfcbeb0ec230624decc390ec232c24ddc523183d0eb64268a81107a2a5206cc59301b20eb24dcc9b9193a0d4c5d949b98ec22e041a98c30936f2d1c3b08b6492bb16cc4ae89b58a7630624d9caa50ec22b4a279c71b21810966083814903060d840108313054a09621d6c80d09e60eb24d8c7571781191e1c88646935b32cc0928be0893b0c7c5f042f9823e125c24e82f9196204945ef449d993a1274638498986e6132a498cc2f0a3a30b242ec7591781003e6d18665001d13861c6838717d906be36481af0ab9058639285ab097a21740ab8161026713840994131864a04c23abc7571261224e4498930857b0dac15e496d870e23224abc36f1311222e2be888a918b24c4707459b870e23121a2c3450b3508c6361896c81570acc055411b823608c2108c0b3042109661c5825885830d94160435581a20d520fec1790dfd07ee0fe81fb1e5124be33e855c920f14742928cae91f70cfc5f448c5872a0e445c348658aa64bca335c4fd002d191e15290cc8b0b0e5c335864689c306342c243b1863e0ec2184c14303161382181c32906060e5c184802490032afc43247b5955a47322c2c5850aca110c099475d8c323e9a36cd05b09f6449a31dd07909f645b22a8c0c519aa18dc34443b5863a32b21adc87f037d0ce65a0851d16850bf6590851d164504c61538dd7026208560c6821485db460c33442a390020d6c17e82ec832f152c96141358eba144a08ac28b24b102ae0b78055022a02ac4858c3d0ec232ec12e895f10fe32143218ac9118a26745ae40ab8db20ce405580bb1282157432f81350ec20ed464e4135876a30c2055c6d906720e441958db70e460ddc3508abb12be04d42778929146e15442b3864301060e8c4b48561041a18ec1ae82a301561d6c4ab8c8e8157060c6138c49154a02ac38e836f0f6a065a19cc32b12c60ce432b46d98eae09742ae865f0cae1b643b0801d14b232741a98b648db31d5c12e86570aba197c00e828718620d4c5a34657960a1d8459443398d4224a2175c0d914d904560b78055120e16cc0df801d12de0834143829d12c2165c0c18931241a045432b833906c635f4067816705d619fe0738d488caf16cc0ae88410a5505be0b78b6a87331474362416f82de1d845c0416f80aa16cc0df816f10fe26845c2416f82de210449740e5864a058c47d405580aa03945c042b18b5e06241cc405580aa03945e042318cfe0ac202ac6d901ca08c44d680551362195c05749b1928e26c44d6805506561a8c04f829f018a3a2c38c86150c5610b421485e080ab0dcc02a49b1935a25564aa80168db3039436c49ad803a1b660db8aa51862293c0e58b4680ab0e840c480c51d16015430a82130db1259e3308c308eaf02ec2c58892846303943ab80e5189208c400e8017017621044aac51d187108c64aa82870176259c4af8231149d26a634286ea92ab06dc55248a9851626b2118c20d0c8608c21ccc58b07320314745861f1f122b923fbc3730fed224e55d80ba84c70c6460d42118422499a072c0e504c6255219ec4a11739039613180e5067a1d6c3b18be5147e08b40628bcf152e197c2ca80d306ca072c0568b3b122e2f2219ec0e504c61d8c3b08be281cb098c19c80e504c60cf436288410ec61474657433d852203941bb82630b6606dc3b182750186224c14e84b112b222a47b64275904e24c2072c0e504c7098c19e8275147a195c4b24275867a098c13a8b6b0cae26ca13ac6c5136226a42c983650eb62f840628917179a197c13a8bc693631b1432b875b10821474659433d936228a44d88263147a06dc4ff837714322594413895f067a298a4d8c26313622dac4da8017108214745d349b5880226ce3ad8bb49363098c4d889a904c626c459c81cb179926c60db875b1576257c2c589b1135e2b524d8cabb0b16257c321875b052226b45b389afa52603124d6c20d0461098e13189a18ec22eca131c263015d1fde19586a30996437c38c871305561fda131c1b70b661d6c3b08ccf13422b4c7458c1906ca1ac464e80d304c526ae3b08bde935306dc54a46578742195a4d0c9a112b904ce2c281328cf319e40f782091ec9269e1c38990934b07dc7ce430982aa0c224d1c8ed23d1261e4c38ee321a207dc84845b7868216da006c00d001205a24d0cadb02b9261e4c381eb04063bd24c3d10b03d23cca105c9a1130e07d41058ef2930f44240f98f2e899b))) (q (q (ReplayFast.packedGroup 6 0x57400f899b06ee1cdc321891710820eac4b7815312e604dc37f809d039202b40b7415391520f6c056c2bf1421012e51e801f815a007c4b4801d121602ec2d988c5056a14740b3401f815a007c4b1804b036e270a025c153015a0da42d988c50176029498487b30f621e6c3ea87e30fe6012c3ad81cd052a25ac115864306761a240b38125057a0b0c18883150d062fac38986d112a9012e1b48c49052e0734135886e803f02b42d988c501763fcc1be83f302ce4b6c32182b3043a012c51b818702a60a8400f81cd052a06240fe81791d223fd426990968313054c14a81cd072a1d6c05685b3118a02ec34a8597043a1c8c84a831517d6062461388c7010602a411082e51702031c2c241898c9a1a1c2f690a30e7a427c30784b8803f0acc10e804b18920a5c1c383b1003e02740fe4167815a30e43ad8cb282a702b44bb4139865217b4183411b81a21fac71a411389fa3b1c82181f7206d03661898336819b0ca42f68716815b02b406680d9003624848f7410994da28644ff8a63150e190c28e868914e9036606680d90802005c062865f1d161ac456d80ad045a0e842d78189022604e439282b319aa154408d863f0212054c0eb81cb132a1e0c5ce40d9822604e405680cd019716cc07389090196245c08484b1053e0a647de40cb9212039c2d981bf019616ec06c4113815a03340b38401002e15440894167941204e405680cd14da059c36282b50225059e514920b0f721fc41c28361050e28641d383530626197c92f8a48827302b406682b30272293a0adc1730e3104e60588401002e2b6c11683a1018a3a2c2d781890e4a33542a8863f0272054e1bd819d02b60bda09cc9311395046e0628cd50c7a3a2c363928f0aa210042d781890e4a162c158873110d62e9206cc29d050e3ef2065d2db06fa12c42598d070d0e07f436386250e2d02c68f7930512aa08c400e80b1125d02b606c8e8b019a0314360866d01b206dc06586c5015e26cc294811b0ec2147461c8947019a2e042b780d9018a197c74586c701961b142c980af0b6633549478c310c7a034c05689411bde02741478264823726cc2b78529019a036456d89bf018a197c74586b101961b1405782b3188e2ecc148838306260e9c3f9879b11723f9c0cd809d12820be43c18c9c81b3036432b80cb0d8a164c05780cd02361d841c38c9d19ba128406887bf0efa47bc0b3895d107a1ac4855865f09f2125208dc0d90cae032c362801d019a0acc618815313660de44c0816712ba046c08387bb102e25540e38139123e1fec4a0416786f2061c107839f24be23343364153988e0db42b680d91862033422d865701961b142c980af0a3a30e4365895d071a041c0a48db50f7626ec8ca89410f360f1408f88b9165e395c04e86970da504e62c4891481b3032c09c86c50cae1d845c0801d0b6630c44aa80d91282071c0df41398cae02bc6238bb306c20c7c0b340cb8b6604e44ba8017018a197c0668e8b0d622b6c4db80af137e032c0a9856d0ec20a540db80af128e16cc4ba80c5136e26cc42780c712aa236c0b981e082a7311c64e829709421e0a065c0cd02722b6c4df80c50cbe3a2c35889b7015e0a1c0a987611702032c0db89b282a7311c5d9831302a6345c39f41398cae26dc05780cd03a20a2c4ae81a725fa005c08387bb102e244c6238c3113760b2c4a0895502722cbc72b865b10c9069e4db80af019a0a1c1a186dd0aba197c0d3820c86870e341528183020e00843dd8c4709e62e02145c0cd241a497c00b865f05161b2c19ec51d13790a2e32b89b7050e26e20e8c657136e02bc06689b326121eb43dc878503a2257408386dd25fa08364d08b8083a3195c05789b713664c243d687b90f0a0294066920d002e0744143897d067a08320e5cb3f109a2dd40e58c0484d31ae457341a78f0a033c1c8899e820b03440829111034d09965ab88b8841b21c43ff8bb283c3199432d892483a30744365820d03c21474590420d8a3a2d6a0f0d25f0cbe078428e8ac683c3164c28e8b4919261eb425080d10f7220744ab81a683a32d945948ad326121eb428e87b91962041c3658c188227147453a40cd819a16cc0ae822d0226005c49380c7075625cc362836b018a197c2d781890e4a25bc98480a50f5a1ecc40e879912e212842ca80ad092604144ac843d052e2a8c29541138226164c2d9815d019a08b44b9836b0756031432f83a11d1616bc39282b312e2074448b837b041e256417b80c7015907461d58971094216cc0ae80cd045a25cc2b780c50cbe3a2c358896f0a4a311414b884f0f06031c5dc8950822716cc0ae80cd02260f7c2c38906822716cc0ae80cd045a25cc062865f07560a1c4b793090f5a1f5c2928bb1188a032c106838512a23b7413440cd819a0e7c089800f002d044e2928961075631144b88387025a1ee43f8886e819b47bc0c789610756044c00b86c5241a03346228bb1109a0d844e340cd850e0a744b083ab0ec603345c080cf0cfd044e8f78961075616cc0ae8113122e25642528525188a2ec4070809d11f2241a089c113050e16cc0ae91ef031e25841d58c45004207444a841138b6605748f792db12c20eac3b181b312de25245c08beb04421efc067839112b21f6c31081150cbe47c2087c56f075631144b8896f094203444e440cd92c2060c1d5876317d6) (ReplayFast.packedGroup 6 0x17045e680d10f7e1df45f0836511562f142f1853d260e0b0c59c42cb947a2f040ef8a950446169c17587bb0f36198c5e3887303be2a543dd879b0cc62f1c3de877b0f7e1df411185a7095a2f345e280d10596197c27f84e50d622eec0a4868085d728f40eb8bc085971efc3be835517990b0e15a82b18eaa2f7a00dc01b0a690a3600d91b88517006c85f4275803616d2135c01b14d109a600d8b6c84cf006c2984265803614ca12ec01b0a6d08b600d852e8457006c29c422380362f5a110c01b16bd085e00d84a8842b006c643420d8036296a0fec36f1109078600d81bb17ad077e00d81bd17ad075e0968bcc83ab07540eb81eb20ca13ec8a1415d82ba4bd40a941d7a1d213ec82541d59e7e429a0dcc0691a7d059e63891fd183d0566569875f15a1054e0b3815902a50316289908b0a2902ae39387290ac1012e0dd804b11aa031450486f101ce29240ef829f01560bac7d740d383be052482440c591aa28a2055c28d149d012e31288d5009602ac92381cb0b02146c15081d9085e031417f80e70df5031674580c50e12088c39840ab8096235441580ab0372100406286dd0cbe2e046138c3101a616641db88230f020a3c13341b98372012c46a8b80837302ac02588d5160a033c073828f03be0a7c7d740ab80961bc45f5404b91aa0a64378882b0c4a02ac5ba831903aa10bc2148b9d003623543788b7506320a6414f873b0dda012c395924703961d945b581d9166622640e6882f1dae18cc166909680971bc45ba838317660d9c1d387f10fe61ee43cd812d009606e457541d58de22dd41c1882b259e146c2c18bb300960d9c3d740ab91aa0a6414f86f11056075496780ab03be11cc40990e502e6412449b866a815702ac4268bff0f66029c3cc8de7180907561c288d505320a7c378882b092e075448480e71f5e077c6028afd109a246c5ff41d58de23a2c06287090e1a088c60e8473180a21345ff88c11831074627d80168397160437a41c9873e240a0e3c33f1ead06de0af8024834f0fbc44a81a38c261c5a0a0c1411889068677c911701f63da20cec0f51f75062688c91130822006c88c911320221fbc26991be830f243c07b80ff1d5d05be4bd8a2c82cf332c6228755199905663af87511891054e6678759188d050614b8b62820b0a5c08240a18036028209bc755165504c62b9868b0e3604c441d879d105a221c26c8451112104c62b9868b089a112c446889082230a441c28d1f1ac1043e0de810981c2008e00d802281c3006c53c40dd8cc2327205dc2ff1f8102c64b38b80815f198c5e340ad948a034460040ab909a29245f5866317fd026e1b98325042a04c41538d411bae0752041c2691409015614b8adc80972a443318b94803f29d414b8b5a803b24f406980cf1639006e2d9801f003a02ec462801b10fe47845e0401b803e00742d988c50176006c3ad896523c2270c3ab895f0ade0d94647864311fa029c3d9881908ba327a00dc01f003600744b18055073a02ec39185b3118a2f0444986a112be15242a6832b0096083c6b88d6d1202037413c8159048e026a025c01d154a007c4d88c27017616cc4628bc112be190c4b48a871861007600d801f003a012c041822d10fe2bd2041c01d003606dc32b401d803a02ac041825d12be26744d780ab003a020c350832b1252210400d82fc8107007400d801f01062bd2055c01d0036007c32b80839242015200ec01d0036007c2d983ab02ba266c4b0897306ee015406282750ade0d944b886650cce256447e85e9014e0d443d9401d803a006c0db8b048097006c2d9815d045a258200ec01d0156012c0418841015a4bf44688338815b012c00e801f00aa02c2055caa5009600740418abb0a92257c3218a4f003e22a40b7839f25e60f643364083803e2f02025c01d0036007c2d989ab160a01544ba810e803b006c00f85b302ba266c4b0897306ee210402a80c5104e199433389590bd21ccc3218c31150e007200dc01f0b66068c00d80bb118a012c1ad91e08097007c00d8bc10b66231405d887f2189006e2dd8083034616cc00d835b015e012c00d8083015a26cc05592fd131e0cf400b40ab803e05bc05580e10a3a02740a089bc815b02b44a080af070e1d840258365019736d464e40af8096006c0418ff30222007c0b780ab0a3a30e40a0809d0e81006e02580830346007c4d580af02122a5400d80ca8213007c05680af178e0e1c02583651b6a2f32057c01f1356020c0d180b0809702b404180af009621fc350899d065624a40848016815b020c056825d015e054c3b083871fe60dd467f858d026e26dc0d08297013a18d464e4153815a020c12e80af003e059c1ba8cff0b1a04dc4db81a1013a054a0b3c0ad010609744d98167136e1b1428e852318720ccc60f4167815a020c12e80af003e02940a9c1c902de044697e810f931e2552056c0830346007c4d587890096032c05840838756020c2508970810716cc0ae801f133621040568959021e2704088897301060e644b74111870e0eac1b28db512e1043e05685b302ba007c4cd88411fe6020c00ec96f003a2842041c5b302ba007c4cd8a370d3a4b6c0c3895906ee0eac10e82210b1e19f4041816f042e368c08890aa815b0eac00f899b0b66057448b80ad0ec60e1c4b78297021e25cc09b86ff013a18d44b840ad8b66)) (q (ReplayFast.packedGroup 6 0x4b3456c41a5834a08c21b6c789095d0da6637875f18e10836011820c805f00bc146435b80e2049a0e7c18106c202940e74355a22a13ec82a41bf821e06fa1a9c7e50d2607bc3f0430f872e0c3a165c72305950d4645b834390be01348d9410589a6041219ec04324f50cee3b683cd008605fa19cc629130618ba199cc9d062f1d5464f42fd8aaa170217dc2fb1d6e3edc0f48fa885f70bec75581eb1d510bee10189a485f30be487e81e921790be610181f721110bb648b815285d700b459a877f1ddd0af615e8419082e100c790407580ea067a165c72502a50af6453841b081245a2152d319030902c60588c48842b23a48a34213867e2b1209bc137165106ce59381af8ebe2ca20d4c1a9015e309c0d78c850366084c1758bfe8427309c18c82a48367309c6458759191e084c0d9852118fd084e10a81a9015e0e6c3b88212835f00cc61381af19160af43ac8c8e857b322c10a81a9015e06f455e8c2706ca12345ff838306361d7c64683770376174c5888b9505220be20d7c2150b4a06a4057832b057a323c464804b095e06bc2a592ce857b08540d482cb015d06a61598c27015e08540d482ed057a322c190803306c20e1c17cc3a70fe21ee466e8c7885db0af4645821500660a5c1488b55172a0bb4647839f0d7e084a176c75919150af61528313057a2ffa175c2150de2323c165d2470eaa323215ec2150de2323c15e80af248e32343aa8c26857b0c7c61342a5842a06f455e8c27042a0d940dd8b11070e0a241d387f10f7208540dd8b11006604b463c4289853200ca12cc38308d9087e2e2816b10d106ce6138bff1916087c057875f191a08540dd8b110eb206cc64781df1909087e6138c8b1082084e3af8c8c835306ec588412f8b4e0d2c1078213025e240a070c3ef112a185c27f4033806628240dd80e08067293c0198a7f03521d6453d41a984b229f408789ff006629fc38e8a4f070e0bac070828914920c4c17d8a770352171453a88110d06054495b8a1882a30c4c15282bd0aea087c0a880d88353096453e82eb006629fc1448a49149e0c4c17d8a77021e27fc2d18387028a05ac0d488690f762ff453a428984b229f408789ff149e0bac1448a75056a0cd450c896d14c50a26070825914fa160408789ff006629fc175821b0f5a1ee474281450512043c4ff8a4f05d649844d3428986521bd4367830a84b300cc53f8755149d00ce52782eb01c2169c12c8a7705da29ec37892fd12fe1b240de8281149227fc1a6831305120be453e82cb14ea15f425e92bf263200ca17cc0e105020cfc97e8a290b4e16042e491bb092e0cca176c25914ee293c17580e1021e27fc3af8a7d241a077c18b425981c2169c52782eb04b229ec3af8321036629f452485e51402139436a866d0513286452782891451096608789ff01c2169c17586f1149220f453086b114ea1d2c0e4833f14520fcc12c871b14f90bae52782eb14fe0bb405742eb85d629ec52782fd01c202bc52782f90b4e0bac53d858106ee174c8dd86a5123228a453a8a490a420c6c53b85c1092e0ccc50c8289851229b2199c0e10b4e245c3278a630f26059453642fd8ebe29f217cca4f01c202bc17c8a7d05d61d7c53d42f98b021e2a175c0af030603849238a7d149e0d9c0de832b13fe15ec3aa8a7f0de2292417587bb0f36250c17c8a770b3a0bf438987190d8e012c31542fd911203849238a7d0d061a8c3978a75096e1da42278a631056147c52e42f981c2491c53e8a4f06561d5453f897f11920bde025922485db03843aa875914fa491c53d42eb949e041c53b875f14f64bf44e68a288597182c3af87551836305c200853a8587387c096422184420b0c0dd8adc85872d1c0878a8d16ba286416182cb167d0b0e1b2859d0442041c0a487bb0f7e1ef43cd877d0ef623f45aa857f05862d9c967882b092e2d345ac83d701a2125440f8680858708844c68755058602ba165ca19168e0e1c11086f116ce0b2c5b28221248e02bc14c886f13221fcc5ad879b066a066c5aa42cb8eaa2d1a161d24716c90ac68e782ec855744ec87a81ed22490996155832b1b21088e21681e180860f420ebc70704d5058626a88530f8a0992082c4110fde46dc13340af815e078457a40af9782088c0eb8bd5020a2f740b08bdf015e2f440ef875917c1077e25e85810e46169435e846f0aca18e427387930cde13fc30b92be815f088c0b08bdf0b0204145ee81d717aa169451e81df152a2f041b283870aea0ac45f0920d17760c6c2e0849705862dac14880cf074e213c3f98b390f36245c05742c38446075c5ea85a502c22f7c2c081df152a2f0408282b117c2170424b8575147a0e7c5e686bf01a2272459c42b190ba2f720b0c10517ba1d7c5e041058446075c5ea8a3d03be2a545e08365070e0bac3dd87b90f361fc43318bc7020a2f7c1618be125fa25fc0b08b6b107e0a441d98928820b088c0eb8bd5147a2f040ef8a9505d61eec3cd8663178e2f342d085a50afe170424b891705622ce40a280a502090b0e3aa8bc08563088c2e2891717a2271459c41d7947a2f040eb82cb17c228f45e081df152a1eec3cd8663178e0b0c59c891705610b0e5e0838705962f843ac8bdd147a077c54a87bb0f362f34068859d014a0a5c4e282e517a2125c1118a3d1782077c54a87bb0f36198c5e3857f0596) (q (ReplayFast.packedGroup 6 0xfce507899306590f8e7a684fb1ed50f7e27d84f921010f76892828d22510f6e15e9120851f0a3c019430d89f621ec186909887b30fe4311426787f2099a12ec3f904b90f061fc83c0877b0fe41de43bf87f20efa116c3f9045908ae1fc822a87af0fe41f143cd87f20f7210bc3f9042d00862098020876f104401040818102008203fc07f00410ece25180208743127c01043458a5a008217bc41900410b5e293802085ab147c01042c18812008215ec40700410ae62018020854b0ffc010428d87fa0082145c41b00410a0620b802082730e5c09c40dd81ba333a070c04b01c109d6284891c84e70d341a24269857a1ce2118d2470141074614b82c082af02ac440404b82ae25fc17b81570d921c4438b81d125fa25fc025883f02e608c20e8c15705020d344bf85ab0d9215f436d84bd054906fe205802082af10040df4133892a1504248404b80960282095d271097a1e9a025c6c902560b5c025922512fd04ae140833f0692234c4bf86c902560bdc38b412b85aa0bdc3884047a376232c398403b897a09b49388157026500be017805f07f23cac01d92ab1e32011c76984fd06f2005a023c1bd0dda05ac761828b0072134c2fd82691dc211242298ea7008e492c8b98eb91e06042e07b803280770fe43768f2304ea019c779402f800e189405583f90dda1c34384802f076e0ecc79c810900660744795803b02d6423c7798ec303da135415c8f03045645cc14f82a110663a9c417879f01e200c42d88eb902563c64037827304de042c82091e70432192201dc3f902fe3b4c01d8f19083e0cf4791924d09f617042d2801680773cac1dc828d236a00d401d8ea71dc23d748b98eb901ee3c0a0e8c02f07661c2479c83f90dda108c2148f231e3217dc1458ec302d63b4c1d081d0876700bc384870d0dda0e8400b817702e2109c21683b322b213ec83643a1805e1c2438686ed07410ece1fc83cd076641f4819828b09a6170c7d643cd884e0fe42fb828b205a3fc427d83a1002d0ede1fc91511e2210b489e81770bee0a2c811402f8e1a01dc017842900660edc8a580fb01fe3dd488d9173211d0ede0f9820500ee423c870910522e603ec7b343ab80960422017c7090e1a0fe437683ab03e600bc384910e805f00bc87b43aba2a200bc89e43a189e20fe41d5825d1062487c91383b307423c44213914487673ce4213917087573bcc084842f084e16941c58454874313c41fc825d1062487c419882f244e0e84216842722b216c40bb902c874313c412e8831243e489c03c8f232556143c78c8ed3051a0bbc031929687371b0c495439189f613e482f4385a2ea41d428b866a86db416427e912a86d3062c2bf85650b5247b219cc49915490cde7578ea903ce3aaa190c5070a1a11c2106c57d021106761c58108830f061c487819d1df106860d0820d1a550a3e14c828e8637151c4a78a0a851f0a3c5c0431386720b0e266843b00410af62c080a0854700048f2904708be2a8a113c3d70041083607f80f91ee5073e21c82bd00410696039812682f70a8c01040a1814200ca0b3cd71013504862d284bd080a28940bd40218042307a060c0a70241008610681bd018200841b440c195660e44060802118de089c1068917034a005c1b6838511c629745a681670f761fcc6b089fd161a0c841d08771015d06961138b8d0182245c0d2802118de0e449068bf90636089c3e58ab306ca0e9c3f98a5d02cf030448b8b4d0f36073c4e280af10823182060c20d062600cc1d58bf9004231bc11381a901820b0c01086630f661e640538c6f0522379c3af8c5a8183059c10680c10bca31ca060c6630f661e64053822702ce0e6c5c880c1066d0e6e0108c6f044e08341cd8771015e238c5c68b4d0642226a1d5c36507060084637831b06da0a441d387f30f360e6633181a886db089c5c64021876e08341c8822700422e3219bcde718b90b0e3af8b8e844f08340de8ab3066e31c41068391073e1dc45e2839105861e24637822700660db41c3832113fa0e643f8433780660cdc24b836d044e0a5c05287ff01a2316219bc36d044e0cdc01983b715662d243d683998f7204b462c4337841a0e4428d8c7085870e441cf820d06da0e1c1138363058600cc0d48c7111ee0cda161c2c30aee06a2161c36d044e00cc0d480a90c8a0b0c62c439182ce31ca1b6c20d03762c32113c3b3161a059c6398b4d006608341cf86bf18e231641b3875f025a31bc3dc86f10fe209645fc4167844e1cec0b34227844e0d8c1068391169a245c1b64227841a0eac1cc83b3076e2acc10685810712245c5a68a5d233e2c3405285a318b204b406887bb05ca1e6c24b8193138a0e2c08f822718c10ede0de820c876706ec10643ab86da0e663ac8c6e872331bc3ac8c1e86db06ec586836d00650e2e2a5874486f3169426743759dee13f4764436d8352043c92380af06c20e1c19bcab31b6a3162189c1bd1565033e6da80328043008455a86f117f206ec62c8033161a482c3dc87f104b1008655992470a361bc45fc81bb019e0db45b48ae311c62ddc06c80210fe6005c3cd81df04362e2a0d2c291166d033e12b9247015e307c47181bb0de22fe418983370fe61e6c10d80cf1406295c010821f002d033e3788bf906260cdc3f9879b04361fc43dc838b0376073c1ba8021019e069400b43759616) (ReplayFast.packedGroup 6 0xa54147829918622c145528beb03520e3471a8db50f760d7c40b91a103cb190c060411b9fae13ec7cb40db85023a9202bc2850236015c14a80db01de0794147820f04f60d2419f839f038e092c17082c3129a07c4329815285c30a3c14a820f050a046c02b80db01de079413d833f0496071c0dd862f0c560b84441823119890b861478285052a083c08d805701b603bc0f2827b06920cfc125862f03e2008c2bf82fd238107c6820904711ca04fc19582e083cb08d424840db851e0a541078057023606ec14281e501b60cfc13b824b244a30fc237849281b70a1414a828f041e466413c405780ae036a0f2c20f04fa09ec5cc878e82973cd41db8f1c81f33c6c1db8f3081b706ec01181bd0236052c0f282cd03e2493c315861305aa005c28b80f901b6134c146816b1d7d036e142817301b503e607c802105823de21a7c299189107c6237828f02960a141a791ed19560a54147820f059a0a140f8838b0042134c2688ec11e66050c85d919287173c5c07c8f7c83e30a2c1db81f11dd50d3e2368eb1076e3ada02bc1bb0046046c0a581e5050a015c0be9199052a0a3c257820f0afe09e41a4833f069e071c2de81770496194c328846120761594170827d0cee1a9c912840b0e2d052e0a58285052a12bc234824e82970a1451c904102963fec14741e5895e008c08d81bd03760a5448b829918622c145528beb188e38d42bd83710f761e6c4448195023e1ed460984ea8237008c0de81bb079a1dbc1e681bb195602740dd81e5092e0a640408c31160a046c5f541e5879a008c0de9257037611548fb807101ce083c0378285039e0e2c25a8017092a23ec13d8349249e126405181e505e5126631791b50fea132c1e84495879a06ec8fb807108aa124691281ce88ab00f46cf43cd804606f40dd845502fa00f404487fd092211bc036849300d612547cb8fd7051a13ec7e88017079a088a24ac2b91f6607b47e3449389263f7c15c8fd889270a0415e8fd6892300f4044806d050a11ac147846f04fa4894242c4851f9e0edc7ec4485851a0af47e9445588aa11ce0dd846f8532116e61880d11609115622a80ff050a0a54147845b00420b041458fd11fae4aac7ef445b88b611b6010828b08da3f4a22ac285052a0a3c22a8eb508b63ac41db8eb708db489413e445b841e11ac4a6833f04f1115615c81bf05023acc75892ab1d6d113e2278f81051a3df2227c2bd076e3de221dcf7b076e3e12214d1b31bc613a2024c04908d6492a20dc2c902850ef64a28c44837706ec084429585320a545a343af9e4e0a3478e42cd853230e20f2c08103ca0dd20b6c40502110246202838b0b4a11c41e5408f811e3b5c04886ed00b60a2c1608021213a426494e909680b702441d7808f1dae016c0b6909d0122106c0478ed7083e425c1de90a1059a134440191db04cd0ef60b68c5721390dfe865825c8123024484a808f0dee3b5a048c08f1dae0dfc145909d0042425c04892ab21310dfe0478ed7012242641bf8613083e425c22590a10e1e18a21bfc08f1bbd0c362d2830480b7016c84c416d811e373a048c08f00b63b5a047c30d0122108484c842d213a1804047816d212a1c1c12e8831243e10a20b6c455061a02442109099085a023c032844e81230c34048816d084e0dfa0b6d099077a05b2211c06707ad05b6186816d2132425c047802d02e240e451d880f23b6108a214c08f061a0f5c0339082884708b423743cd8b4a230a116c4d304cd024684b808f061a02447aa822d2132108c1e6846d101d0f36047816d005a0c3451d83cd2072121411e8f9e8847425c1169099077b1834841422d861a109c84e817702fa3fd40eb90948123425c186808f006a05b401684530122134c2374091812208b21adc22b012346dc1de408f884605b4278808f005a0c3422d9099084e10841ad909d212e427c38381d70bfe02447fa8f55002240e43c6887a82db0c3421784250856427484c909702fa42540eb8ff508520c34217909d02fa4254383842b212e109484c860103ae3fd40b6903904ba019421d446da3b60972214c4fb02da40e2186c42921320c3415c8978861b10a484c82bd213a0a3484b8a3504460ae4016845f0d2636c420c830d002d10662d28aa2861b0c3420c4429a562184c84e908303ea108e0be9094861b13c4186441b86fe042416b84f108da10a481c84fb2132109c2118ed7083605e484a8701214221f428d895b027e4952236d0a310f61be42369038832703ec07a8d53032511be0bb8ff4885305c42148ed688b713ec20c441b8852016c84c861300ee20240bf405b8582016c27d84292071016e02d844f083610a684181f308d9106e20d9097085204241ea845b002d11b60b9909488bb042422dc38b096911560b99038889f42741bf844d8c02097421dc85107ad106e21d841b214510ee1ea8077077210dc21d86ed0e124284225c4d1059a46dc115443b87aa01dc1dc884b086d106e379801a883305c481c4417893600ca10ac8d909f608521efc3a100650e161ef8384882728e452180a32381059e1cb816688234934967440b8cea171a204c27d04f21d0c253418b831a062c347440795aa1d5456944038a9624dc8bd84b48207029c068849b02061e543cb87b90f36100639a8cdc87ff13f47a740538afa014a1fed0bd051a42da1fcc37304a1))))) (q (q (q (ReplayFast.packedGroup 6 0x10162d38108880716a408443dd895a04221edc5c102110f362df8108877b16f408443bb8b0604221d9c58102110e862bf810887230a2c1db8efa871b3e9c13e42b1821215fc30782b084d30dcc2d682688717003c0a941b9837247da093c06d024d081609b8b0482f710dc0bd41ff83aa08040f3905083f31f8444f8cfc82530e2c0949120801f0e7c00740bf817e023c0ff8658817f02fc10281f8871704a40108efc83ff079c0ff8ee686870b0c51c8dde86730a2c894409980e24762049c0990126471a17fc3a10b710b6e26284b484ff223c0de416f82de0a445d941bd867200ca0c3caa5111e311a0b1c2ff006504d614582811dfd048678082f72259014e14a8032808f04d409084b30242011c27781630686217c029923306a2117c1658418826b058c2778047024212cc0c3817d0be204d20c3c1870242011c2778163241a04d48eb86df0b6e4a8c0a94135a41a09fc28b86df0269061e9068121008e09fc277862f030e05ec1f68135895e04d40a9418791d630740a94121821216940c385c081cb0bdc15c81bf1e2502860508e65051633da050c2f7050233ea023c10909de058c2d28047014215f4202927124361b5c36f91d70012014c0bf813f0a7e1aa48dd88f5095d014e25e85a502c649c42be83250e9205e409080528143011c277816301420c94854930d10f2039428b884502f5039698690a90b4a039428a84c30d5503963ba91d68143011c277816302fe06f427180a102f60c2c36f91d713ca0b6c59240a1814246a428b40a18c26189a023c0a102c605f42f885170dbe1b5c856840309de039447a804681cb058c2d28403095e1702050c16302fa17c485684ef0d5e058c19285f10a2e1b5c05080e50b4a170427784af071623d48de438b891a054a1b6d1dd169e029455b401d803a151a1b4c20f11e609e21b1c363037e0edc8964363a2460a04892435387220db219dc45f09b90c362bf927685ff0ecc0d4401d803a1d7c17f42fd85fa3c54160915485fb00841468f1e85c3142c44a42cd877a00ca154c15915490a6664d875f186104ae927812a84a70ccc618424da0863b440f490508497456c1608f1a847b4b1c44a874e845f08bc15e828b1e4508be79782c122dd07c60f88f19076e3cba0f8c021051645920f6c1ed1e460a3478c41ed80420b048ac41a186ca0d8c5464187a41a061c084858102a5061e3688163126d0286050857d0a96058c2a485150b7e15fc192833b030e0b0c36880e50c59061e05081630805050e1a983bb045d04d647a8c1c82530b041468efa81e70f741db83da81bf0cfc43a406f82fa0b0a034c0f301ea44ba02bd17d018100be31d84fd09f241c2011c14309fa13e47ca401181be008c0de81bb00ae0044170882b0edd004609480df005e06ec02b828500d20b848f6806f01261a3c03884390e1a00442f040698252037c017802300ae1b942d2806900df06ec0d040698dca01a403780710d0a04d2094c0df004606f40dd8057095a1dbc0f840df805e008c0de81bb00ae0b8404e80df095a0f34237829918622a945f581a90b4238d42bc81290f7e212c01f40df80ae061c043808502fa00bc0dd8285052a0a3c237820f04fa09e4204861506920cfc1cf91cf049a469c0ee86e3055226240cf80df071a07b47da402f847a0a3c0178023037605c40b9818708de072414c812917d631241c5840b0d6d08f601781bb00de06868fb82e082873f7427d8f9a805f00bc01181bd03760a5414783cd08de07241a7829912462a9461887bb102e054c2c0891706f646ec0f281a8805f00bc094c1bb079a0a3c1708023037a015c14284ad0ede0bf414c8381154a30c40d485d51b6a02bc1b88231188d00be011828f039206ec237829500ae00bc1bc8187002e05f409487170c4a072a017c057005e005c0638023037a06ec170876f1956024c41580bd122e04a2017c1bb005e024c170412983760f3401181bd05322fac6248c47154a05245cd86bb0f7622b483c402f8252038a008c023092e061c02b802f0afa0b840498285052a050c1e280b90866260c16180710912009412984c1002247141b4930b18ae08ca0a1c497030e0b840dd81bd0edd00be170802301be125c0c3809301fe015c0dd802f12763c2c11e81a11d9900be24b81870376039c20581bb092e061c04980e3050a037c02b8497052a083c48b80b9030e06f407f801500e22a2c21981cf02863a4414c81ed005e46246188c4719c63bb416490bb09061cb413b8f3c834313ec186801681bf03dc24b8023037a092c0d082e101be0b340bb8f9109a622847e241a1804606f40dd8285030e1dbc0d0424b804606f40dd84970496061c3b782e088170e2c14c831d17d5092e02b8023037a06ec1258023037a037c07b81ed081605dc7c6440b81ee0b340f684d311423ec21e6c29916090e362378fc887170a646224187850a03bc147827d08e60e2c0c388af0df6183c2af8e8c87170e2c0f68eab01ee3bba1c5c0f301fe07bc7da42fda45a030a170c2e10376008c0de8057050a0a6414a828f18622c145f58e350f760e2c55282fd188d0e2e1078cc90ca63fea17ec8890f360a3c14a8023050a15ec1b88dc3023e1fa4166821b015e3fec32184d50e5d0b860dd8023037a015c125c1f1053230c45828aa50352040c24d80a703de3d8a0f8c285095a) (ReplayFast.packedGroup 6 0xf440b8800500ca10ac22e4065808601b4210808880c7168417f40358ed61f340f1402781fa00ca002c17102fa05dc0dd84f1000a00d4032806720364184873802705ea45ec8a0402780c630fc85281c1021a01b4044803d1ee2009c94c87a50f521dac3e8808d1f8a2ebc11a8257017a44fa033c065000a01b401a8089007a009c61f817702e206ec2788067016e421c81e8f590386018c08682ef029e1e943d4876b0fa202347d18baf046a095c85c80bd8c0e078a05bc00500ca08040f3848121e901e611880ae80cf3fe40f3900680cb001401a8c3f02ee0edc032806700f240340f38ffe80f300d40028177008e019403384e702fa13c4269807922f61c5a03cc10906460c64605406789020012032c005090200d41db81bf000a011c0bb84e702e205f48a490ed1c4e38a48109065079a144c269850b0e2e453c37982f5181500d6002817102fa05dc08781bb09e2109c043842500ae00d40338065203e408c22880791f2202dc04580bd0216062205ec23f17a502de7a4809581e200ca03cc1b9087206a2033c03502fa0014213913b084a015c89e85eb09e21c0c12e883710b20f6430190e6806b00142128057010e109c0b88177021e06ec278803500ce01e4835810d21ea0bbc031870506fd01e603c81f521ed01e62f584f10e0e0974100883710b220c403c842507b2081c0fa85d10bfe421c82690f921b204344218fb10956017418c814d012a02dc0188f61047e022a04ac0c901ae2932033d02903ea401a01ac005084a015c043842702ee05c408784f100ca019c383825d106620bc0fa900f006a0354805403589e21c1c12e883710b207d4419885b006a402c2f7845107b21734325821d1e8e022e05e80c3012a1372033c17709e205c42138087084a015c032902f206211447f790310be613c480682ef00c6019c382825c80cf20cc418882f00f24a5c1df406589a6041401c8267106620bc3cf83c10bf617cc83d8065219d00160b8817709e20aac04384b50116019c0c384d3020a00e41338833105e1e7c1e085fb000a41cc85e8065845a4ae2002c03909a6099c419882f078217ec2e18831243e1e7c08283d7000a01949529043045b0acc0ee418789e2061c8158fef0e0a019412e8831243e0f5c306900c830f13c4383825d1062487c0fa90090c020f5c0328fe880cf022c15584b502e205dc278806720523fb4813870500ca1132033c08b055612d40b884f100ce455c8358705021a01941bf82ef21e9019e04582ab096a05f4278870704ba20c490f818702e213c430083d700ce0194826408b855612d40b882db0d1e022c0be817709e208b4381825d1062487c2118105030e4184300806507ad108e802901d0c06108a116d13b2286408483284d3007208b40868065106620e43bb882f0b960f021b3c367164e00cc64d8487870e03442d08486896b05c415584b50a96102421783da855705c428b82d905550c0618082810a210c0618082b9037e455a180c51d22bd0aae0b881770a4e011c273817d037613c48cc84850a52061c15e806121ea44ec835860d021a0bbc18082aa830f061c8ab4529851a134c1db907322862c8405682ef21f9004e00580130111149e293828d076e40aa293d029057a409a292c6fd182d148e20483da8a3f0af489c427f857a061e89c81f521e505be13f816f030d0d9e1b38b068a27156c289451d851a45a2288c2bd076e455227fd1151dfa07cc86d418d909610240ce851081970e840c6919c80af102427f81a90066032c61880cb00ae190c0878aa50803030440a881b0f721edc200451b835200cc24d8c3086cf30a45288aa7020630ca065c0570196043c019840d035205641c383651b6a326c3af8c9c80af00cc28a83670376190c087851b16122a0c5898b1f00ae198a28dc0cb037612240d9c1b31609145620484fe8a2710248bd879086cf06ec20484cf0e760812065c1bb0812133c025820506ce00cc0258409099e043c0658ad7189a0e1c1b28ca11b6a13fc64840cb86ce10242678c470812133c01983670a260f6c1d0839506ca032c0d4451386ce1024267810f15a50d9e019810f0a260d9c3aa8aa5072a10241b883db18620e846da81a886cf144c019804b0812043c1ed83a10a2a0d9c1c381a915aa36d464f451580963122289c04b0812133c287c1bb0409139e25e84e68a1b0bac17d80f101ea3a9474c81eb1d3513fe1d083da89e713cc15c81bf224113ce893828d2245042661d8c37063a011c5f340938126042216dc2db02110c36186810889df46f4084409181220422274d0ad0211104e20981088823104408444b5896a0422273ca550211106620c8108885310a408444e3a382042226eca43021113662748108860b0c14084435186a204221bcc37902110fd61fa810881c30384084421f843e0422206c40d0211077e0ef8108825f04bc08444cf8b920422266c8d50211072e0e581088393072408444cb8d7e0422262c82b0211130e27f81088967246408444b18ba60422256c8ef021112a69678108894b307408444a391160422250c9030211127e97a810889331f7408444958de20422249c6db0211124638a8108891b217c08444898a360422239d1b3021111be8da810888db498c08444619402042222ad24d021110e692d8108886f1d34084440ba38e0422204c5a50211)) (q (ReplayFast.packedGroup 6 0x1ee444487f1080e0d940c882590e5e306217fc2c3143e22ec1a19047216641041828917065610140a94169881200140b683db058622ec1d090b2827b01cc0dd816881af129427786e88077035c09e840900750bf612684fd1e6a44340f490d285f3101c55242f582fa0c2a166c2cd193902ee0738491053e0a3c05d803281af102427383c90077035c01d42ef865618ba174c0e9063623c475d8fcb03e63ee20b7c2c302de073a141c283051e0044663829485c3197c35884c30e7a06ec16dc033193e312459583df090d0b662ec88a507350a0e0c48f930251025e246804b0812125c1d0828510ce0a840be8179122e0a7c019820f010205cc16c871102f6020c366850505ce24140dd8669040a0a0c1c08a071926327404b8ac085b30b647c9851685a302bc1d88220859b1d5461842c7a16213e485341f1876607c48dd42bb88e20f4a155c2ab09f20ffa155cf5109f63e0a152c44505a20b1c71c429988aa07743d5917308fa29aa13ac6430801099e0b881d484c30dcc132411982320a2c126415785f2055a12ed073076e41a2125c2f704960a0427e8ed081b70bac06d82fa84af095c7bf82c11d45095e17b82b91d4108be21d8281037e3df210ccf0b1dda079c76d40c588120312105c76714820c5451940db81e203d406d41fb83f60c8c18c8a4a83f7294418e8a4083e30cfc25040bd817a03de20b81a8817b125c0ba851b0376122408781a900662c645608c9f072a0d9433187ad0f361ee43f9892301ee0e9c3ac80bd04620c7c05741758352105c28d8c9d02ea30140f88495062d07c620b81e1853232720bac033021e105c56086630f5a1ee464e875f017a06ec58c81070eaa1b740258c9e8087010c036800507e1010e26d83a10952010c0ba83df02ee327c6188755033a32741e881c18d3e13620bac17108ba005c021802f02ea184430a83d1037605f46cf811b019209f446e8821054226248204175802e00bc0bb81e10382136c1d084a902ee05d40dd89a3002e392c08d868903db00cc10281b781a2094a0bac4db074212a402183d1239e06dc81a862b054205d20e0c4bf0cea13620dbc3a10ff224d43468c4282af15c476d412b83f63bfc101912c82473b0415e8ebe82333b3c1db8ed0821b0a74143818881ab014c0c4408381060a2c0108e42810733ec1db8cee80ff1104221856107da0092030c4090255017e338808280bb24d423740598542237c14f400b80ba043440383c2800f016416080590016001c17b916a80b3001c0058f2305723caa01aca8b0851001e0038031810200ca003c00b1e4607b41178007006a1bb4387870d1e72017c01886730c1213e482383d11dc201342fc8ec309aa0aec348886d244a4a9c9458f36806b002c317822e8063017c24984f9002d001e25780071a02002c0f6822f077a00d402c8f3702fe06ec0878ec3079a4114753845f0aca01fc01891d1098618bc1a582e90c3d00c60038d010aca00c40058f230c0a035482383d104ea3b84655805f03823ae427c8061091602341f28ac3192a202c091876a81ab2a8c00b8227193d01fe08c80070e761cf402f861104ea142433d815707921bac10c81b680b3002c912822e806b0cec8bb400b80160ee47c981f08017095c12e8267001644240e1805903de01fc467820b2262411c08090c9245e11cc8188f8707de454c37792c7112a17f483d8fe101aa017c17a810d011a00d2005c2670016095c1308007211a1f2400483d10832117c0b6426784ae3e4c8b2400b84ae098412e800700160bdc25791608017238420483cf0016002422383cb09be0d42130c8d71ced097612b8f191e5e184c13083a11a02001c84687c9081200241e8841908be0f6a12bc28b1e320a047958d01000e095c02f825d0c32098645e91d684bb0e8422f82e084af0a04795861d000e095c20482a3119d095e00b915309fa3b4a125c28105ee3cd211acdad07b508b611682c1067108b677e82bd1e01088e39184df0e61078e2d0822723aa2e6a09cc139051a092a0dcc3b3237503f6143829d01e502de07e80b683130e4489280211e01061e0c384f909f641ba0c3c3a920d105be1e5816d11c1004e00981bb23190276072817107420f6c23784050562493c1d083db0806392c321809d021e05f484d83a107b6102400b827d06a6061c14389170e261a0c0b7418786a60b5c16640e581ca0bf20a7c91705410536035800d011104e612580211e49042e0a6810b0212411430786110c5e130c24b81bb053e0a840a78493002e1fdc15a9041027211a4441413985420a7c107860f0c22130c2eb82851572084c1a082830272031c4588f270066081427b89971bb60e1c5f5414f841e411430788eb07a2411c0058009042627820a6c62f021618441d7817d000a05c400b830b042a053416a81e705e640ec04f8c09063230e20a6d05309f64402085c61100420b04880915d03d207cc31790c3228e0cac820410982120f7c30881bf05720bdc880915d1e4e010c044817d00d6451c185907705de3012084c61122da0b041468f2d22c6088c7c58493002e01ac0174105899a18ba07ec0fd051a44ea07ec3d5054a147a06bc4090ee6142406540b7816e450a06ad1091fc209848bc40c9921200ca05ec0330352126c64d40b7876e44e2033ca39216602cc186400582e2001403284e90086) (q (ReplayFast.packedGroup 6 0x774855813c810730fc50f83a10542090411f847f088215ac44a871680ff014461f8f93004e0e8403f82c301060cac0ec8091048208fc087847f02e608cc3858097015d0246015818906d20e5c06d408387e2002419581dc80ff014461f8f93004e01fc1f88895258e002401581dd03b626148558241047e09a40a9407f80a230fc0008f93004e011c041802b065a0b1416781730142186406a86e280a3009c7c98091000a009c7c9807f012210241d08147164a0b0c165802b01d6038428380cb0aca118c02840eb85960e8430c88ed0a1503561cf80b5108e0352070c047065a02860e481530066245c1bb813b05420a0a015c29f005501fe7c9802700fe024696c889522a6005c08c82fd09fa0edc1458f1c80ff3e4c013807f0c2e186400280330102024203fc0e11f26009c1d092b123ae0b9c0558561028e2c9403984410a1602840c4807f01d20c3c06dc0110065028605585610882106415089170ff20a7c3888271054a1ab2048c14b05c203e203fc27d00570a3c0c44027a5560194013802b0c2e4b1c93c86e7001201fc048814707a210244d184bd0156431a048d04722e6268a03fd27900124b1c204806500fe11b415180eb20fe4324239407fa52a117c93c8009258e01940a3841907a100ae0138065005601fc048889522a6005c17e828b06ea07ac0898ee4812301940a3846b08d2117c150821300b22ae41a381be80ff00ac22f8027000211b4027904103b61fe42b0861900fe102420c826d142901fe14f90ab11ce1fdc0a9402b804e0e84015807f22e608d203fc0650742024403f852322a50246291889480ff0bac1bc81b4805701943d582eb0c8600ac43b828105ee33f403f80910dde225406d824b14ed024617b8065050233f4048407f8642454a013c065028601fc321846908ca21dc0158027009e41040ed904711ce24d420c8619024204d48a986dd04960642013c0651bbe0bac013867880ff019403f80a1006602042ef81d71bbe135c09a8ede83af019450f804f208e41fc8648473112a454c0dac24b002d02860328a1f1f420284236804f03b641fc8648225038e136423985530dde454c45781b5019102867d0845f00ca050c0a3824f0142261413e81bf88122a8c1e881bb195502861438dde80ff49e40048015258e1024032814307a201fc551882501423e842074191a20607bc2ef413582420a0410485de824304d4090413d89de054a072c43301c9034e30e8037010e034c0c882c31bbe41040278a3921660cac535837308aa04fc24c898b09824b4c09e817e8323075c0c88087083a06fc0fb90d8837f187401b819103ae1bb40fb826b0896400c0df90e283af00dc06981d7017a3bfa0ebc0370322021c376861d083a3bec2f7826b1d7a075c1ec86031dcd075e42b91db0456134478281bfa176377a0c8c0d3006e12bc09a40d38c3a00dc069832b143d05a61d080ab2392158400a844114c9034e01b80d32082373a081c5d92391034e30e8391011f0f741614087806e034c081810f010e00dc30e822d039e0f7424b817b037605cc27490b3011e080c3818366820700dc30e817b02060cac8208dde820700dc069c61d143d021e01b80871dfa07dc86d40878c3a005c04381f7002e13ec01b8999143d021e01b84fb1d9605cc50f4037810e05f40c881690206125c01b81370a9e12e40df90411472071404d408782fa06440b48005002e040c24b8037026e01940b883530a9e06ec0438085031605dc25c90411472115405e83c5037e075c72591d923da11f497282bb080a034c37241d7833e09f42638249097506fe01981bb02fa24240738fbb03ea3eba0c8c1690206125c01b813700ca05c400281bf002d040e0b4817d006e05dc0c88103084a05c4002801706aa05c40bb816902fa00dc0c88103084a001400b87d905fe075c0dfd12909f641720c8c169085610840b880050db2005a0b4c037000a005c96c8169225213ec0b8905c82d3001496c82bd02fa44540fa90da806f06fc01b816904aa06420b4c4f11fca05c41a982ad0db100de2788fe5085e00dc0b886d8806f05c42168169085e13c47f282ff0db20d4c30886290dda02f42698449074211bc182855508f2028c047803706b50bfe89084fb20ad095624b8043885a010c31741bf800a005a0c8c497090213ca0b4c177202606fc2138177000a005c0b887d8826f0b0c0be8177026e404480c81f5200504de161817d02ee001409b8255032104de161817d02ee040c0028137224a00e4269816904ab1e348fa416986b608ac2288453106644c47b7882f01460f042fd808e826f075c0fa90d88207448c896911703ae405a069c17d02d200140dd817700ee043c01986ed0e3204dc45d804103ba08c4351846d0322034c12a861901e608141ee81a905f2040c12940d3800a005c0dd84cd136a0c640698b048323444c88c826b202104de0be8719000a005c0dd88bb0082077411886a303221b6417f88a1082204dc1028c3118922fac1ab81490906416217fc43106c5064645d817d000a05a461f80650f19034e0698b8082d31c5c8fa8524826f0e841ed8555117611dc1d083db0aaa22ec209891705fe01040be81bb080a19040bb817102d2005c0878033033a1464820904706a61f6450780850dca04dc347819f0e32019c05980c70d06190c1f18bc30f76) (ReplayFast.packedGroup 6 0x11ac2348373003a008e0978251053e19b424f401d91ce054c41a87f6800f000c004800d000e0074011817b027218ac13e8025821600cc04082e0804706ec03b800502fa05dc0a6801704fa01b403e82a1047e245c3da80250c560ab4085821500460b5427c84fd164202b4178904e804b06ec2428033040a034416682da803b00240068007244a05ec002817d016e007438b866d097500760fd8011006e0a8448b866d02a5001e004800d0006001c912817b008205f4044806b0fda0772006c29f051e00dc0944007872e016413e4003800e00740018037051e014c107800d07ba062c21681bb002609f406f827905620d2405a401381264632006d22504fa09ec1ce91988007001c00e800900060f7400983dd244a0034156829f000a005c0be8077037601641cb814d05e6061c10a81e70c56042c170828d21fd0036150846b07f622c410980588007000c0068611008606ec150829f000a005c0bb817d004a091c12284e3088646340b888dd00460bd4017821505560b74078820a804b06ec150829f02ee243423d8e4b016602740b888dd023a1a3a006c2a1001a1582001c655000611ba006c5d708821fe4328922b00061372003c01d00120e8400381bb01ca00341e383050a46155c2ac8405004a1894496802b0e1a1bac05f829f05420e5c0e287f90142026c11b8843022e01d202bcefd09f23c1a015c01d001a002400380250742148c00b802b017e0ca40b9804d81b60d4a015c009000e0e840068523002e0074012892d0c62189418284050ab2155c07283c70376112414f82a106b208743fc8917014224d41388843048602cc1ae83030066081401581730fbe22cc84782b3009a0b1c02b80f503e63e7202bc21909f23b92026c5f50c96218443188290ef2085c0e980d100f60cda015c033036e008a012c305080a009417682a0804b18a43088305080a00940a9891700a5009631480bf1296005c0b98352801b00740048007001a18ac3179225004a22cc08482b905ee0b8479240258e1e128a006c009003a001c012801701ca493c0dd83d11b2a32ac12b800d02e600bc04a8022801b0074004800701ca18bc012862b07a201342eb81bb02fe02fc433800d029e0a7c19386ac804b493c07283a100ae01849548d9508f9001e004801d000e0f749278031075e00741ee8009000e00c491282e10271001e1ee924f0c56009428b801705e6001c05f8215021613f427c81e7209d001e1ee924f004a145c00b8469000e11ac912862f0986125c194870f037612941c2802b050a0a841098059018e00cc102872d010216746ed8997070e2fba015c517002e093c0298352804b05cc1ee846908be11ac31783a10f0e02fc0a782a1077a05ac55c886705be0d1c370401d8012009400e81cf08d605ea00ec171000a005c0be800903aa00ac00e402580120054002817d002e00940b881d5005708040fa8db92111009600a817d000a005c133801502fa001400b8171003b00740ff81e709f643f200ed0bd09f6410a00ac1cf07ba05ec234800702ae0b0415e8edf1d4a135c114822d05422ae41b9837b002a073c1ee815705820af476f810f164a00ac0a3817b08be0e8436e84090832011c370832d130e1bb40b08123009a0c2200ac2bd164a13ec0b9824c80130e8400483dd002a0074012805d00ca06ec047861700de024423e824f0426026402c409180120f7400a801d004a0174032808f00de2c9430c861703760f1432980330a1a039c85581530e220cac356408f80120174032801d004a00541ee80a100dd0176004801d00fe102a012c613083e102c220892d0c5100760128015003a0174037c2a100a6377a02ec2a102fa12e2012c009083e184c00e801507ba0e842b091830c6e0a84309848107ba0e841828523080620141c680c90df5007600483dd003a0094309805c80db0a7c1cf8058804b007405980b9002a00241ee806f00da00940be8177000a06ec0938435097201641238349121a13b2037c01d011e0022015c1f90a021f3c0f48de4803b019400a8009083e0e841ee80b90166119c00e8147078a00ac1f581690806101403882fb122e07b2015c065002a002420f83a107ba02e40598467003a2c941e2802b02f2154c8e58025002a2c9403786b302e60472037c553002a2c94037832d02aa0fca037c917126500ae1828008803b102473683e9015623fa00ac0090742000403783c71472025c23380b3002a10241f488fe802b01bc51c8097245e11d40048091005604048cd9041078a0194000801d0ac2472400a84c90656054c2028bb7218e0a3c4128ce6803b466c30b83eb00660cac0dd91f704fa0074457409780de28e400483dd01420f9c1f5809681430e842b089352461025e0378a390012024401581012336432482083c707ba472450a832b02e6025c11d80a1042206c40a940a1804a067450740978742065c93b83f3004901be00483dd012201bc01540838742020a048c3dd0742184c20f8561010711048c180a309c501fe2aa8304805700241ee802b00da108402080050376049c0ed8051026e0a3c13e809301c500ae015800880a3090411f843880570f7416183c7143e00a68b980291b5a0c12013c5610ff2076a004c0271f26014403f8009010630fc50f802b0542245c1c54009810630fc50f83f1112a4b1c004802b0052)))) (q (q (ReplayFast.packedGroup 6 0x2d9c05289c500c60124659404f880a043c56a8c4906ca155c02783a700a2059c1314051880a1274624404f880a0d3a026c10f080a2aac61a80330a92245c20a82751855001e003803280930f7445540078812043c00b8007006a2b046188755193a08c4057898d180a012410d819b19260cd40d44049800e00d46188755193a08c4057839500871e6c3f9886e808318940664035880a1e8a003c10f080a152401c8153000e245c20a86430352100456887591549001e01c80d1072a33743dd879b0f7e1df401a810f0b22014c1508037000e02f40d491dd05c900e6068839519ba1eec3cd87bf0efa00d43dc87f10f3200e414a82a1006e102408784050aaa08845f981a907ba104c02d8041008627f418882d102fe08c408f81fd05f1010e1ee810f154a27141b788ab18710106204822102e605ac02081cd015d01061718699000100e6068839519ba1eec3cd87bf0efa00d4204810f002e100c2c88549007208c448b86f5082a193c05781a90c4a2fdc0cd80cd0e7a0eb45524039880a043c17c8cdd0f761e6c0018db503520f7400088ab04be15d410d8195015e047c13040358812043c00b84050b22089c1ef848f0a7a10fc0d482d7006a005400087531f5500d60a98ad1122e4c1c5b1402f821e10140a98ad106ca198c0d4891711562d8c4e28cae805700540d3401180221c62014c10702921efc3de88b50efa1dec2a181330a06197c35884c2802300bc0be8035002e06ec1618015021e0ca41959041007200ac020803304be081417c8011096e060c2ce8029035202bc0928a61134e04c45f740298066073c0148071036e0bea020c2c3208202f448b806e80730cac161904105d500d61618015081a00240b6817521660baa017c17d080a0fd41618015098a42cc244817505d500560178035002a05f40e74015806a00bc0be817b06564104257817b08d6005201ac039005e01041f780350bb20002020c03925b100960128032807300bc002840905b2000401ac4af02dd00be386802f211a00d401684ae805f1c343a98013002e05cc0008163095e00ba01ac19d08121e9c1bc402d8ea60002003c3dd000d000e1b2800280570f1405e402982060002013c40509c900965b382971891008e64f8759186100760ac8aa680370a7401b401382e6145a005c01702f605f405b80130016149c16a82d7074a006c6228c390d4602bc15b820702f640ec1fe401b8e3213ac61d401382ee05ea005c17b02fa02dc0bb801b0a4e03cc00b82d500160a3427d906b02e205ea005c17b22ae002c1fe82b7003a1f1c3d092b90025007615b920510a9002e8ab803902f601f402090fd22de0a845cc8089038617cc11f848500d6113c046825d08ae002a00dc311076e09fa009c17104b900365938b050eb22caa003c0011cf6004c00680071bbe00cc26b80ff0d35003615089170019004e18983c7005200041898a391cf60f1c50f907f23360036262815280130f7428a4007825600b2001c371188d00060048003000e0f740dd8001086203940419035125a004c0138051244609f2000c00707ba000c0008009009e410451c8373003a084401180a10036073c002817d02ee02140c5868f0d66326401380b5001a059c30a86e504fa01fc14c400d9472410401380011092001400b8025001a09c430d4027853e010a012c16702aa0a7c14783528037001c1ee80031472008c050801d2082013c000842d0c22006c0b382a7064a0c1c960834d004d006e0018a39000e007401183dd0142183c216801b00b203bc019401b8012001c1ee83a10376000c000804f14720f1400e8023014218940c680250746006c3d58234804b005c308860f080a3054855806d069a0a3c0e3835312220aea011c01d000e000c51c9041009e0e841ee81bb22e608e4012828f006e008c1a6802709520e8a013c3dd09ea0c9407480270d0a0c2c0aa815f033d008e00383dd000645cc012828f006e410402784c501d2008c01382a7064a1a141834023804a001c1ee8009000645cc1478037039e28e400e8211078a013c1d081bb004603a43b98027002e1a14312817309fe0ba402b84f9076a14847e18069148900960018a39047245cc00e8279000600048208a3902ce45cc00383dd0012006c00681ce80370e7c0018001208228e40b3801d0422013c1d0800707ba002421680db00461dcc13e80171272129c376832b09fe015c00d911f03e64392011c523002e26a41a9401d800e0f140018a392082013c1ee81bb000200248f680e70136083c00e81cf0046019c0719197004a45cc0158277004e1a1449f804d002d00ae087827b12720cac0bf841b0536338c70b8ce6804b083c1d0847d07f2158c13782c90bba2a2a011c00707ba06ec07380031472007400481cf126a194c307862502b900761d0800707ba06ec0738003000228e482091ed0136021472591d908fa1eac006c0db006d001e00180010012001c5cc800d2082411c51c810f06e606ec8f680e7013600940e7801d009211a40114025a08e41040dd813f173218bc17788e5006a05fa006c00d02f6489431580250252014c66380da804b05ec91280250271001e0018009000e00ac0728301001a48943179035207609f404f85e68057001c015800280870a3c01b402ba08e410451c83a107b6101400e40078006001c82090471472) (ReplayFast.packedGroup 6 0x311c4a187ad0f72312403b850e802b0044009800907660eec2b3820d03520be412f818104a6005400c8c4700da06a200cc599096e1eb43db87d3101a1c7462640158766004400981a9017a0eec17c82530512027402e850e802313340088015075600640ad401180320a7c24a80db002a0eac0088009006e034c780913320ba008427d9125083a44a200cc01507561254009800909e2036c14f8019021e00dc069905d09f613f489491350eba472c3fe80828033006414f849501b600541d58009006e021c89484f9226a1c2c50f4019801213c40d283f70985005600984af01260f2c00484f10056039426680bd05aa06ec0b8805f01ce046a009c013009200b2009c049002a013a004c009002e012c0188231043e004c0248015021e007c61c81bb000a00640bf8145015e31245528b0505a63a1200cc10f0012004c02480150062005c10f82310e460ecc00c401f821e00c400989170012005c10f8231006600bc030801f015e2a3410d87ad0f7202040dd8054805f043c0198009002601240188917002e087c118804b0376011c017401993ca05ac04c80c50ab6023419e8045006a193447a84590e8e0062017c641015e024438e802f1502016c426402f81462c8456e802f15f9028e04080630f7601943cd821b16b5024656a8b6716560194031405b8102462c06c40338062004c48b80090092005c10f8231009602bc5608c9f19262d6438e802f008e3012009c05b021e004c0198009006208c405781a915820a4c5ac405b8066004c08781a1001200c40038497002e087c118804b015e06ec0d480250712016c0308055019e2a3202dc389012e01f459089911501009656a80251656017404e4033801200c411880af035230c40198b470072190c0878aa506d601a2019c009002e00c40198043821e2a92019c231015e06a402d821f1872012c6248c3103321eb43dc807703762c12009c009002e00c400384af0072193c0e58043125a0f9c36680130ad500c60048017009606ec10280a5074201240208047092e02446188beb18920e3c06d803100650246004801700960ccc0048017014a012c0dd820501021ee43f8804b0092011c051810f05f2000c04840a58352002400b804b0376081408782f9000600fc1c380cf0665002600480a5021e0072052c0090dba02940dd81b2814b31140018c9b02a6483460b806f0f721fc40484009802e06ec64d8c45164e0e1c05389170012023c5b1806300ca0292053cc45193602043dd879b035201d4052c10f15a1006600a80190e2d028e60c87551835025607287c9058501a6034917d0129028603082208067281c019405f80be00ca04fc4010065001e00384ce813b22fc019409b86da00ca031c06300650266003839a812f47740194095818200ca049c00707e9024612c8032811f0504019405580aa00ca046c007061102264a98032810b001c0b2408381da00ca040c12d006501fe172803280fb1f9c019407b83a200ca03cc89d006501de12d803280eb198c019407397ee00ca037ce35006501b66e6803280d73374019406991fa00ca033c9fd00650196052803280c30a5c019405d81a200ca02dc0a900650166053803280af001c8e84053800e1592028c2910065010600383da807f00cc0d48579014e2c1405e8c3108b600fc62483951b6a175403c8002807f00cc21f85a10096125400b8beb1736078c3df83ab007d006e0e580390c9e0102005c00b0c5e006a026c007074209cc244804d08d2117c111404d874201340ef800a809b077c00d908d020a013200dc00702f604341cf823c8017001c96c800b0036305491584a880370e7c143801a809b0a1c14e81288093001c182402188960082021c3b3207d00e61d98414806b0e8423f402f8706054200cc6cd0c32002a003c403080a001c006800708061014102823100662cac58280af0712010c2018007080a081400c81a9122e2b7411880af021e2a040198553043607f4590811f038100662018007080a2cac38e8205046202bc204810f15022c1458c8033002e1644053866300321ecc590881903ca1a2200cc181096e00640cc4007809a102400b8405000e166c20180c917861eec3cd80490066043c451866303520d9401787b90fe200d42a9803904b2000416682af1809013e7d58000809b102400b8405000e166c20180c917861f0444b8035005e03a407385cf0d6213f427c8f991fb605cc03981a3239101262028007080602c405d4035806600bc003803525762ec201ac409080600bc00380c912461efc3be87db080a166c00b8153006a19841c9859f022a1ad40d4891716c500be20280070b36043c20185910ad206ac3dd879b005e0124019804d15aa3334331875f0352245c6674049806610140878ad5009201362028c4880930124017840308121014003859b0b2215a40d587bb0f36005c331836503522ed466781111b86047c02682b309390136057837304ca0002024c02f08061014003859b0b2215a40d587bb0f36013448b8398805f100c0878405000e166c2c8856903561ee43f887bb0f3603a4073829d050e3f0401b80330162228c75683bd0cc606847de81a9074e0bdc07d81930e0a2ed401780491286037411889ac800f00cc2028007193e043c202800718922b541c38365025a36d43dd87b903521e6c3f8804f004a)) (q (ReplayFast.packedGroup 5 0x16001800900020e840068011035e18bc48b804d00262b74590800b00f6001400a400d80120032003c0030012001c0d94011800200440b682d7002d0046000800303760d14590400f8012000c0d9400d801a000e0008011001e000c1c3836501021ee43f8870505120e9a00ac10d057e02ba001c0190092004400781a9013e0054321865f0036033c1af81b90005006e1c0839500ae312200cc019002e0b5c000401980120004165800f07be01742d0804717d601bc3df877d003212bc1d0801b187212f401d862f018a13a41ea8071091e10f402987031ab5006e1a28000803300040b6834518710056008800f00ba168403c8073065e208c3e1806a8027002448b80188023010c0008705001e0e1c04087590f721fc40338015109a043c0098ad5002212ca00ac0010e0a0e1c00780810f721fc403387bf0fb61d6402e810f00262b545468011122e00e425880f70352193c0de8a91066202140d68793002d003e007810f1581004e00482a880230df41bd8a8c801f003c0248c3100021c14009838716b2342c0d4400f802a003c0098011095d006602684ac802300040048023002207c402680d6802b003c009818f002a006423d8e9f011600f404a40198186026c004862f045d005602083a1041a0f2a007c0130002005402084af08d200443268023001218bc0058185001e03f200ac3a107661972009cc31070e0d9400980750f361fcc0008705004600441d384cb00a20e7c5ce40138352245c008c1e100131bb4000c10f0022004c0a9801d002a06ec0d980010352002403c80cf0cbe009c2704009821e0044009801d06ca0dc462540018742000424b8040800300540098011037606cc02e80090b32054c02482270052305c23086d5000100560088c9a802700440dd8b270022326c0098019122e00e432180148033017400c8011011e00242ce810f017a2004622838700fd0066008808f002631145b1838700ca01240314015813e06a2009c10f15a200460dd80110026043c01f8aa48023007c0088c9f003e00540dd8b18802b007c00c8021046202bc0098015008212bc004898d00363012010c019046202bc1c48021003e002427880a116b2043c560831f142d008600981a8803f004c0d4810f003208c405783610026005402084af002202f400481bb003e008400d80390c8601a44268ad5131a2a02010c4f1004a025c05082210e3a01f454083e11641007e0dd8019046202bc1b08011002602f400484f10d120ad43218025012e0284034807d1501006600980110352094c00c810f05f201d43d687b90102143a00cc0110032043c17c4019802606a4008825300b2) (q (ReplayFast.packedGroup 1 0x60008003001a003c0028365163206a403a80690f66190c3cc803909de07c425281b915ba02bc21b808900f6185457585db1641001600283dd000d) (ReplayFast.packedGroup 0 0xdd8003160a000c000810f1501)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33168 : (runProg 6 (evenMask 217) (s33168,get4 s33168 0) p33168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h72 h76 h80 h83 h96 h103 h108 h114 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7213,(R u1 Z3 1)⟩,⟨(R u20 Z1004 20),(R Z4765 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1822,(R Z5680 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6460,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u20 Z160 20),Z3861,Z7395,(R u20 Z160 20)⟩,⟨(R Z1199 u83 83),(R (R Z5069 u56 56) u120 120),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z1976,Z5800,Z1976,Z1976⟩,⟨Z2942,Z6674,Z2942,Z2942⟩⟩,⟨⟨(R Z374 u16 16),(R Z4210 u96 96),(R Z7603 u83 83),(R Z374 u16 16)⟩,⟨Z1396,(R (R Z5260 u96 96) u103 103),Z1396,Z1396⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨(R u44 Z3068 44),Z6823,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4540 u56 56) u96 96) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R (R (R Z5538 u56 56) u96 96) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6214,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7242,(R u65 Z31 65)⟩,⟨Z1101,(R Z4816 u72 72),Z1101,Z1101⟩,⟨Z1848,(R (R Z5717 u96 96) u103 103),Z1848,Z1848⟩,⟨(R u20 Z2648 20),Z6500,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z251,(R Z3991 u72 72),Z7509,Z251⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z5142 u96 96),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2039,(R Z5837 u103 103),Z2039,Z2039⟩,⟨Z2985,Z6722,Z2985,Z2985⟩⟩,⟨⟨Z465,Z4334,Z7643,Z465⟩,⟨Z1426,(R (R Z5294 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u44 Z2245 44),Z6060,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6850,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z722,Z4595,Z722,Z722⟩,⟨(R u93 Z1595 93),(R Z5564 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2397 45),Z6272,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3417,Z7084,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,Z7312,(R u65 Z64 65)⟩,⟨Z1134,(R (R Z4838 u72 72) u96 96),Z1134,Z1134⟩,⟨(R u109 Z1905 109),(R (R (R Z5743 u56 56) u96 96) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6540,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),(R Z4023 u72 72),Z7536,(R Z296 u72 72)⟩,⟨Z1330,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2116 109),(R (R Z5863 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3026,Z6758,Z3026,Z3026⟩⟩,⟨⟨Z504,(R Z4391 u103 103),Z7695,Z504⟩,⟨(R u93 Z1485 93),(R Z5457 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6115,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3254,Z6889,Z3254,Z3254⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4650,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1736,Z1736⟩,⟨(R (R Z2482 u108 108) u128 128),Z6368,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3465,Z7114,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,Z7343,(R u1 Z101 1)⟩,⟨Z1167,(R Z4869 u72 72),Z1167,Z1167⟩,⟨Z1953,(R (R Z5770 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2807,Z6592,Z2807,Z2807⟩⟩,⟨⟨(R Z347 u72 72),(R Z4147 u96 96),(R Z7573 u83 83),(R Z347 u72 72)⟩,⟨Z1356,(R Z5224 u96 96),Z1356,Z1356⟩,⟨Z2180,Z5976,Z2180,Z2180⟩,⟨Z3046,Z6801,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z547 76),Z4492,Z7743,(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),Z5502,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6154,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3280 64),(R Z6961 u83 83),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z954,(R (R Z4695 u56 56) u120 120),Z954,Z954⟩,⟨Z1788,(R (R Z5649 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2516 113),(R Z6420 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,Z7158,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7218 u83 83),(R u65 Z19 65)⟩,⟨(R u20 Z1008 20),(R (R (R Z4780 u56 56) u72 72) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1827 44),(R (R Z5689 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2589 49),Z6472,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3874,(R Z7492 u83 83),(R (R Z190 u72 72) u84 84)⟩,⟨Z1203,(R Z5094 u103 103),Z1203,Z1203⟩,⟨Z1995,Z5810,Z1995,Z1995⟩,⟨Z2962,Z6682,Z2962,Z2962⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4238 u56 56) u120 120),(R Z7618 u83 83),(R Z379 u16 16)⟩,⟨Z1409,(R Z5267 u96 96),Z1409,Z1409⟩,⟨Z2231,Z6020,Z2231,Z2231⟩,⟨Z3080,Z6829,Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4551 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5543 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z6224,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3355,Z7029,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,Z7251,(R u1 Z36 1)⟩,⟨Z1114,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1114,Z1114⟩,⟨Z1856,(R Z5722 u96 96),Z1856,Z1856⟩,⟨(R (R (R Z2676 u84 84) u114 114) u120 120),Z6512,(R (R (R Z2676 u84 84) u114 114) u120 120),(R (R (R Z2676 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z263,(R Z4002 u72 72),Z7514,Z263⟩,⟨(R u93 Z1286 93),(R Z5146 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2051 u56 56),Z5842,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2994 u114 114),Z6734,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4340 u103 103),Z7654,(R Z482 u12 12)⟩,⟨(R u76 Z1449 76),(R (R Z5308 u56 56) u120 120),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 Z2253 44),Z6068,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6857,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4608 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5573 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z6284,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3428,Z7089,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R Z7320 u83 83),(R u65 Z68 65)⟩,⟨Z1140,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1140,Z1140⟩,⟨Z1924,(R (R (R Z5749 u56 56) u96 96) u120 120),Z1924,Z1924⟩,⟨(R Z2756 u56 56),Z6552,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z302,(R Z4032 u72 72),Z7542,Z302⟩,⟨Z1341,(R (R Z5179 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2133,Z5868,Z2133,Z2133⟩,⟨Z3031,(R Z6766 u83 83),Z3031,Z3031⟩⟩,⟨⟨Z531,(R (R Z4408 u56 56) u120 120),Z7706,Z531⟩,⟨(R u93 Z1489 93),Z5464,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6123,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3259 u128 128),Z6906,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4659 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z5622,Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z6384,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3496,Z7120,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,Z7353,(R u65 Z115 65)⟩,⟨Z1172,(R (R Z4877 u72 72) u103 103),Z1172,Z1172⟩,⟨Z1962,Z5778,Z1962,Z1962⟩,⟨(R (R Z2834 u103 103) u120 120),Z6610,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4156,(R Z7579 u83 83),(R (R Z351 u72 72) u103 103)⟩,⟨Z1360,Z5230,Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z5984,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3050,(R Z6807 u83 83),Z3050,Z3050⟩⟩,⟨⟨Z564,Z4510,Z7770,Z564⟩,⟨(R u29 Z1505 29),Z5511,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R Z6182 u83 83),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,Z6971,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4710 u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1800,(R Z5658 u96 96),Z1800,Z1800⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z6432 u83 83),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3589,(R Z7175 u83 83),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7227,(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R Z4802 u72 72) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),Z5699,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),Z6480,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3880,(R Z7498 u83 83),(R u1 Z207 1)⟩,⟨Z1209,(R (R Z5111 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2000,Z5816,Z2000,Z2000⟩,⟨Z2970,Z6694,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z434 65),Z4247,(R Z7625 u83 83),(R u65 Z434 65)⟩,⟨Z1413,(R (R Z5281 u56 56) u120 120),Z1413,Z1413⟩,⟨(R Z2236 u108 108),Z6034,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6834,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z689,(R Z4560 u103 103),Z689,Z689⟩,⟨(R u29 Z1567 29),Z5550,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨Z3384,Z7042,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,Z7278,(R u1 Z40 1)⟩,⟨Z1119,(R Z4826 u72 72),Z1119,Z1119⟩,⟨(R Z1865 u108 108),(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,Z6520,Z2681,Z2681⟩⟩,⟨⟨Z282,(R Z4010 u72 72),Z7520,Z282⟩,⟨Z1304,Z5151,Z1304,Z1304⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5848 u56 56) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2999,Z6738,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4355 u56 56) u120 120),Z7673,(R u76 Z488 76)⟩,⟨(R u29 Z1469 29),(R Z5423 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6080,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R Z3205 u128 128),Z6870,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4623 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5581 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2433 u103 103),Z6354,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3454,(R Z7097 u83 83),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3793,(R Z7326 u83 83),Z87⟩,⟨Z1145,(R (R Z4856 u72 72) u96 96),Z1145,Z1145⟩,⟨Z1936,Z5754,Z1936,Z1936⟩,⟨Z2770,Z6564,Z2770,Z2770⟩⟩,⟨⟨Z309,(R Z4043 u72 72),Z7554,Z309⟩,⟨Z1346,(R (R Z5187 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u44 Z2150 44),Z5954,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3035,Z6773,Z3035,Z3035⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4455 u56 56) u120 120),Z7724,(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),Z5474,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6128,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3265 64),Z6930,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z901,Z4668,Z901,Z901⟩,⟨(R Z1762 u114 114),(R (R Z5634 u56 56) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u49 Z2498 49),(R Z6404 u83 83),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3505,Z7129,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,Z7362,(R u65 Z127 65)⟩,⟨Z1183,(R (R Z4882 u72 72) u103 103),Z1183,Z1183⟩,⟨Z1967,(R (R Z5784 u56 56) u120 120),Z1967,Z1967⟩,⟨(R Z2839 u103 103),Z6620,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z357,(R (R Z4174 u56 56) u120 120),(R Z7586 u83 83),Z357⟩,⟨Z1369,Z5234,Z1369,Z1369⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨(R u44 Z3055 44),(R Z6812 u83 83),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4523 u96 96) u103 103),Z7788,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1510 29),Z5526,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),Z6190,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3324,Z6982,Z3324,Z3324⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4715 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1813 u103 103),(R Z5664 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2527 49),(R Z6440 u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,Z7183,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7232,(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1836 44),(R (R Z5703 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2615 113),Z6488,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3888,Z7503,(R u65 Z233 65)⟩,⟨(R u20 Z1218 20),Z5129,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2032,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2032,Z2032⟩,⟨Z2976,Z6717,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),Z4318,Z7637,(R u65 Z447 65)⟩,⟨(R u20 Z1418 20),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2240 u108 108),(R Z6052 u83 83),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6843,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z696,(R (R Z4575 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1591 93),(R Z5560 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2393 45),Z6256,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3395,Z7064,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,Z7308,(R u1 Z44 1)⟩,⟨Z1127,(R Z4831 u72 72),Z1127,Z1127⟩,⟨(R Z1869 u108 108),(R (R (R Z5734 u56 56) u96 96) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z6534,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,(R Z4016 u72 72),Z7527,Z292⟩,⟨Z1323,Z5158,Z1323,Z1323⟩,⟨(R u45 Z2095 45),(R (R Z5857 u56 56) u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3009,Z6743,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z498 76),(R Z4379 u96 96),Z7688,(R u76 Z498 76)⟩,⟨(R u29 Z1476 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6096,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3209,Z6875,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u64 (R u44 Z2447 44) 64),Z6359,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3460,(R Z7103 u83 83),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,Z7334,(R u1 Z91 1)⟩,⟨Z1149,(R Z4862 u72 72),Z1149,Z1149⟩,⟨Z1945,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1945,Z1945⟩,⟨(R (R Z2783 u114 114) u120 120),Z6580,(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩⟩,⟨⟨Z320,Z4130,(R Z7568 u83 83),Z320⟩,⟨Z1350,Z5212,Z1350,Z1350⟩,⟨Z2161,Z5962,Z2161,Z2161⟩,⟨Z3042,Z6795,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z543 76),(R Z4484 u103 103),Z7736,(R u76 Z543 76)⟩,⟨(R u93 Z1497 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6140,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3271 64),Z6949,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R (R Z931 u84 84) u114 114),(R (R Z4680 u56 56) u120 120),(R (R Z931 u84 84) u114 114),(R (R Z931 u84 84) u114 114)⟩,⟨Z1782,Z5645,Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R Z6412 u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3538,Z7139,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3854,Z7375,(R u20 Z147 20)⟩,⟨(R Z1195 u83 83),(R (R (R Z4894 u56 56) u72 72) u120 120),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z1972,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1972,Z1972⟩,⟨(R u113 Z2928 113),Z6660,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z365,Z4187,(R Z7593 u83 83),Z365⟩,⟨Z1382,Z5252,Z1382,Z1382⟩,⟨(R u44 Z2197 44),Z6000,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3062 44),Z6818,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4534 u96 96),Z7833,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z5534 u96 96) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6200,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,Z6992,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4720 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1818,(R (R Z5668 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2531 49),Z6452,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,Z7205,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z7215 u83 83),(R u1 Z5 1)⟩,⟨(R u20 Z1005 20),(R Z4774 u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1823 44),(R Z5682 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2579 49),Z6462,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3866,(R Z7489 u83 83),(R Z163 u12 12)⟩,⟨(R Z1200 u83 83),Z5072,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z1983,Z5801,Z1983,Z1983⟩,⟨Z2946,Z6676,Z2946,Z2946⟩⟩,⟨⟨(R Z375 u16 16),(R Z4222 u103 103),(R Z7606 u83 83),(R Z375 u16 16)⟩,⟨Z1402,(R Z5262 u96 96),Z1402,Z1402⟩,⟨Z2215,Z6014,Z2215,Z2215⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6824,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4543 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R Z5539 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6216,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3341,Z7007,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,Z7243,(R u65 Z32 65)⟩,⟨Z1107,(R Z4817 u72 72),Z1107,Z1107⟩,⟨Z1850,(R Z5718 u96 96),Z1850,Z1850⟩,⟨(R Z2649 u56 56),Z6502,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z255,(R Z3994 u72 72),Z7510,Z255⟩,⟨Z1254,(R Z5143 u96 96),Z1254,Z1254⟩,⟨Z2043,(R (R Z5839 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2988,Z6723,Z2988,Z2988⟩⟩,⟨⟨Z466,Z4336,Z7644,Z466⟩,⟨(R u20 Z1431 20),(R (R Z5299 u56 56) u120 120),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u44 Z2247 44),Z6062,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6851,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨(R Z1604 u96 96),(R Z5565 u103 103),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2398 45),Z6274,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3422,Z7085,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,Z7314,(R u65 Z65 65)⟩,⟨Z1135,(R Z4839 u72 72),Z1135,Z1135⟩,⟨(R u109 Z1906 109),(R Z5745 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6546,Z2734,Z2734⟩⟩,⟨⟨(R Z297 u72 72),(R Z4027 u72 72),Z7537,(R Z297 u72 72)⟩,⟨Z1332,(R Z5171 u103 103),Z1332,Z1332⟩,⟨(R u109 Z2121 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3028,Z6759,Z3028,Z3028⟩⟩,⟨⟨Z510,(R Z4392 u103 103),Z7699,Z510⟩,⟨(R u93 Z1486 93),(R Z5458 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R Z6118 u83 83),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3255,Z6890,Z3255,Z3255⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z5608,Z1737,Z1737⟩,⟨(R u49 Z2490 49),Z6378,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3467,Z7116,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,Z7344,(R u1 Z102 1)⟩,⟨Z1169,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1169,Z1169⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨(R Z2810 u56 56),Z6596,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4150,(R Z7575 u83 83),(R (R Z348 u72 72) u103 103)⟩,⟨Z1357,Z5225,Z1357,Z1357⟩,⟨Z2182,(R Z5978 u83 83),Z2182,Z2182⟩,⟨Z3047,Z6803,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4498 u56 56) u120 120),Z7746,(R u76 Z548 76)⟩,⟨(R u29 Z1502 29),(R (R Z5503 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z6156,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3283 64),(R Z6963 u83 83),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z962,(R (R Z4696 u56 56) u120 120),Z962,Z962⟩,⟨Z1789,Z5650,Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R Z6426 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,Z7161,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7219 u83 83),(R u65 Z20 65)⟩,⟨(R u20 Z1009 20),(R Z4781 u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u44 Z1829 44),Z5690,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2590 49),Z6474,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3875,(R Z7493 u83 83),Z194⟩,⟨Z1204,Z5097,Z1204,Z1204⟩,⟨Z1996,(R (R Z5811 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2965,Z6684,Z2965,Z2965⟩⟩,⟨⟨Z406,(R (R Z4239 u56 56) u120 120),(R Z7620 u83 83),Z406⟩,⟨(R Z1410 u83 83),Z5270,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨Z3082,Z6830,Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4553,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5544,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6238,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3357,Z7039,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,Z7259,(R u1 Z37 1)⟩,⟨Z1116,(R Z4823 u72 72),Z1116,Z1116⟩,⟨Z1857,(R Z5724 u96 96),Z1857,Z1857⟩,⟨(R (R (R Z2677 u84 84) u114 114) u120 120),Z6514,(R (R (R Z2677 u84 84) u114 114) u120 120),(R (R (R Z2677 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4006 u72 72) u96 96),Z7516,Z267⟩,⟨(R u93 Z1287 93),(R Z5147 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u56 56),(R (R Z5843 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2996 u114 114),(R Z6735 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z483 u12 12),Z4342,Z7658,(R Z483 u12 12)⟩,⟨(R u76 Z1455 76),(R (R Z5309 u56 56) u120 120),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 Z2254 44),Z6070,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3158,Z6858,Z3158,Z3158⟩⟩,⟨⟨(R Z748 u16 16),Z4615,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5577 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),Z6288,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3430,Z7091,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R Z7321 u83 83),(R u65 Z69 65)⟩,⟨Z1142,(R Z4846 u72 72),Z1142,Z1142⟩,⟨Z1925,(R Z5750 u96 96),Z1925,Z1925⟩,⟨(R Z2757 u56 56),Z6554,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z303,(R (R (R Z4034 u56 56) u72 72) u120 120),Z7543,Z303⟩,⟨Z1342,(R (R Z5183 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2136,(R (R Z5869 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3032,Z6767,Z3032,Z3032⟩⟩,⟨⟨(R Z533 u12 12),Z4416,Z7707,(R Z533 u12 12)⟩,⟨(R u93 Z1490 93),Z5466,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6124,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3260 u128 128),Z6918,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z883,(R (R Z4660 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1759 u114 114),(R Z5626 u103 103),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u49 Z2494 49),Z6386,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3498,Z7124,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,Z7356,(R u65 Z116 65)⟩,⟨Z1173,(R (R Z4878 u72 72) u103 103),Z1173,Z1173⟩,⟨Z1963,(R (R Z5779 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),Z6612,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4158 u103 103),(R Z7580 u83 83),(R Z352 u103 103)⟩,⟨Z1362,(R (R Z5231 u56 56) u120 120),Z1362,Z1362⟩,⟨(R Z2186 u108 108),Z5986,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3051,(R Z6808 u83 83),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4518 u96 96),Z7771,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),(R Z6184 u83 83),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,Z6973,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4711 u56 56) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1801,(R (R (R Z5659 u56 56) u96 96) u120 120),Z1801,Z1801⟩,⟨(R u49 Z2523 49),(R Z6434 u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,Z7176,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7228,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z4803 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1833 44),Z5700,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2604 113),Z6482,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R Z7499 u83 83),(R u65 Z221 65)⟩,⟨(R u20 Z1212 20),Z5120,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2001,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2001,Z2001⟩,⟨Z2972,Z6696,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z440 65),Z4251,Z7633,(R u65 Z440 65)⟩,⟨Z1414,Z5284,Z1414,Z1414⟩,⟨(R Z2237 u108 108),Z6036,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6839,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4561,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1568 29),Z5552,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z6248,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3385,Z7054,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,Z7284,(R u1 Z41 1)⟩,⟨Z1121,(R (R Z4827 u72 72) u96 96),Z1121,Z1121⟩,⟨(R Z1866 u108 108),(R (R Z5729 u96 96) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),Z6524,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,(R Z4012 u72 72),Z7522,Z283⟩,⟨Z1307,(R (R Z5153 u56 56) u120 120),Z1307,Z1307⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5849 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3000,Z6739,Z3000,Z3000⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4356 u56 56) u120 120),Z7675,(R u76 Z489 76)⟩,⟨(R u29 Z1470 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6082,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R Z3206 u128 128),Z6871,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4627 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5582 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6356,Z2435,Z2435⟩,⟨Z3455,(R Z7098 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7330 u83 83),Z88⟩,⟨Z1146,(R Z4859 u72 72),Z1146,Z1146⟩,⟨Z1937,Z5755,Z1937,Z1937⟩,⟨Z2780,Z6570,Z2780,Z2780⟩⟩,⟨⟨Z310,(R Z4046 u72 72),Z7555,Z310⟩,⟨Z1347,(R (R Z5188 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u44 Z2151 44),Z5956,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3037,Z6774,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z539 76),(R Z4470 u96 96),Z7725,(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),Z5476,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6130,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3267 64),(R Z6946 u83 83),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z908,(R (R Z4677 u56 56) u120 120),Z908,Z908⟩,⟨(R Z1763 u114 114),Z5638,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u49 Z2502 49),(R Z6406 u83 83),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3528,Z7131,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,Z7364,(R u65 Z129 65)⟩,⟨Z1184,(R Z4883 u72 72),Z1184,Z1184⟩,⟨Z1968,(R (R Z5785 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u49 Z2895 49),Z6624,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z359,(R (R Z4175 u56 56) u120 120),(R Z7588 u83 83),Z359⟩,⟨Z1370,Z5240,Z1370,Z1370⟩,⟨(R u44 Z2191 44),Z5994,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),(R Z6813 u83 83),(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4524 u96 96) u103 103),Z7789,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1531 93),Z5527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6192,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,Z6984,Z3325,Z3325⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4716 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1814 u103 103),Z5665,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),(R Z6442 u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,(R Z7202 u83 83),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3679,Z7238,(R u65 Z28 65)⟩,⟨Z1091,(R Z4810 u72 72),Z1091,Z1091⟩,⟨(R u44 Z1838 44),(R (R Z5704 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2626 u83 83),Z6494,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨Z244,(R Z3978 u72 72),Z7504,Z244⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5133,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2034,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2034,Z2034⟩,⟨Z2978,(R Z6718 u83 83),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z4322,Z7638,(R u65 Z452 65)⟩,⟨Z1420,(R Z5289 u103 103),Z1420,Z1420⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6844,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4576 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),(R Z5561 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6260,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3397,Z7066,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7309,(R u1 Z45 1)⟩,⟨Z1128,(R Z4833 u72 72),Z1128,Z1128⟩,⟨(R Z1870 u108 108),(R Z5735 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),Z6535,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,(R (R Z4018 u72 72) u103 103),Z7531,Z293⟩,⟨Z1327,Z5160,Z1327,Z1327⟩,⟨(R u45 Z2096 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3018,Z6744,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z499 76),Z4386,Z7691,(R u76 Z499 76)⟩,⟨(R u29 Z1477 29),Z5440,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z6102,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,Z6876,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4639 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1733,(R (R Z5594 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6360,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3462,Z7107,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,Z7335,(R u1 Z92 1)⟩,⟨Z1154,(R Z4863 u72 72),Z1154,Z1154⟩,⟨Z1946,(R Z5766 u103 103),Z1946,Z1946⟩,⟨(R Z2785 u114 114),Z6582,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z323,Z4134,(R Z7569 u83 83),Z323⟩,⟨Z1353,Z5217,Z1353,Z1353⟩,⟨Z2170,Z5964,Z2170,Z2170⟩,⟨Z3043,Z6797,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z544 76),Z4486,Z7737,(R u76 Z544 76)⟩,⟨(R u93 Z1498 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6146,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3274 64),Z6950,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R Z932 u84 84) u114 114),Z4683,(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,⟨Z1783,Z5646,Z1783,Z1783⟩,⟨(R u113 Z2513 113),(R Z6414 u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,Z7141,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3855,Z7383,(R u20 Z153 20)⟩,⟨(R Z1196 u83 83),(R (R (R Z4898 u56 56) u72 72) u120 120),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z1973,(R Z5793 u103 103),Z1973,Z1973⟩,⟨(R u113 Z2933 113),Z6662,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,Z4194,(R Z7597 u83 83),Z366⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨(R u44 Z2198 44),Z6006,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u64 Z3063 64),Z6819,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4536 u96 96),Z7835,(R u76 Z605 76)⟩,⟨(R u93 Z1535 93),(R Z5535 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z6204,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,Z6993,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1001 20),Z4731,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1819,Z5669,Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6454,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3620,Z7206,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7216 u83 83),(R u1 Z9 1)⟩,⟨(R u20 Z1006 20),(R Z4777 u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1825,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z6464,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3868,(R Z7490 u83 83),(R u76 Z176 76)⟩,⟨Z1201,Z5090,Z1201,Z1201⟩,⟨Z1984,(R (R Z5803 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2947,Z6678,Z2947,Z2947⟩⟩,⟨⟨(R Z377 u16 16),Z4227,(R Z7607 u83 83),(R Z377 u16 16)⟩,⟨(R Z1407 u83 83),(R (R (R Z5264 u56 56) u96 96) u120 120),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2229,Z6016,Z2229,Z2229⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6826,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4547 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5540 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6218,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,Z7010,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7246,(R u65 Z34 65)⟩,⟨Z1108,(R (R Z4818 u72 72) u103 103),Z1108,Z1108⟩,⟨Z1851,(R Z5719 u96 96),Z1851,Z1851⟩,⟨Z2662,Z6504,Z2662,Z2662⟩⟩,⟨⟨Z261,(R Z3995 u72 72),Z7512,Z261⟩,⟨(R u29 Z1255 29),(R (R (R Z5144 u56 56) u96 96) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z5840,Z2045,Z2045⟩,⟨Z2991,Z6725,Z2991,Z2991⟩⟩,⟨⟨Z478,(R Z4338 u103 103),Z7646,Z478⟩,⟨(R u76 Z1442 76),(R (R Z5303 u56 56) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2248 44),Z6064,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6852,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4606 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u64 Z1624 64),Z5566,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2409 109),Z6276,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3424,Z7086,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7316,(R u65 Z66 65)⟩,⟨Z1136,(R Z4842 u72 72),Z1136,Z1136⟩,⟨(R u109 Z1917 109),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,Z6548,Z2754,Z2754⟩⟩,⟨⟨(R Z299 u72 72),(R Z4030 u72 72),Z7540,(R Z299 u72 72)⟩,⟨Z1335,Z5173,Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3029,Z6761,Z3029,Z3029⟩⟩,⟨⟨Z512,(R (R Z4406 u56 56) u120 120),Z7700,Z512⟩,⟨(R u93 Z1487 93),(R Z5459 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2307 45),(R Z6120 u83 83),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3256,Z6893,Z3256,Z3256⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4652,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,(R (R Z5613 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2491 49),Z6380,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,Z7118,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,Z7347,(R u1 Z103 1)⟩,⟨Z1170,(R Z4873 u72 72),Z1170,Z1170⟩,⟨Z1956,(R (R Z5775 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2828,Z6606,Z2828,Z2828⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4154,(R Z7576 u83 83),(R (R Z349 u72 72) u103 103)⟩,⟨Z1358,(R Z5227 u103 103),Z1358,Z1358⟩,⟨(R Z2183 u108 108),(R Z5980 u83 83),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3048,Z6804,Z3048,Z3048⟩⟩,⟨⟨Z551,(R (R Z4499 u56 56) u120 120),Z7754,Z551⟩,⟨(R u29 Z1503 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),Z6172,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z6965 u83 83),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R u20 Z990 20),Z4702,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1791,Z5651,Z1791,Z1791⟩,⟨(R u113 Z2518 113),(R Z6428 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,Z7165,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7221 u83 83),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z4783 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R Z5694 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6476,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R Z7495 u83 83),(R u1 Z195 1)⟩,⟨(R u20 Z1206 20),(R (R Z5098 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1998,(R (R Z5812 u56 56) u120 120),Z1998,Z1998⟩,⟨Z2967,Z6690,Z2967,Z2967⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4240 u56 56) u120 120),(R Z7621 u83 83),(R u1 Z408 1)⟩,⟨(R Z1411 u83 83),(R (R Z5273 u56 56) u120 120),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2233,Z6024,Z2233,Z2233⟩,⟨Z3087,Z6831,Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),(R Z6242 u83 83),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,(R Z7040 u83 83),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7260,(R u1 Z38 1)⟩,⟨Z1117,(R Z4824 u72 72),Z1117,Z1117⟩,⟨Z1860,(R (R Z5725 u96 96) u103 103),Z1860,Z1860⟩,⟨(R (R Z2678 u84 84) u114 114),Z6516,(R (R Z2678 u84 84) u114 114),(R (R Z2678 u84 84) u114 114)⟩⟩,⟨⟨Z270,(R (R Z4007 u72 72) u96 96),Z7517,Z270⟩,⟨(R u93 Z1292 93),Z5148,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z5846,Z2067,Z2067⟩,⟨(R Z2997 u114 114),Z6736,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z485 u12 12),Z4350,Z7661,(R Z485 u12 12)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5420 u96 96),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u44 Z2256 44),Z6072,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u64 Z3169 64),Z6861,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z750,Z4618,Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5579,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),(R Z6350 u83 83),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,Z7093,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R Z7322 u83 83),(R u65 Z70 65)⟩,⟨Z1143,(R (R (R Z4851 u72 72) u96 96) u103 103),Z1143,Z1143⟩,⟨Z1927,(R Z5752 u96 96),Z1927,Z1927⟩,⟨Z2768,Z6556,Z2768,Z2768⟩⟩,⟨⟨Z306,(R (R (R Z4035 u56 56) u72 72) u120 120),Z7544,Z306⟩,⟨Z1343,Z5185,Z1343,Z1343⟩,⟨(R u44 Z2138 44),(R (R Z5870 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3033,Z6768,Z3033,Z3033⟩⟩,⟨⟨(R Z534 u12 12),Z4434,Z7718,(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6126,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3261 u128 128),Z6920,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z4663,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1760,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1760,Z1760⟩,⟨(R u49 Z2495 49),Z6394,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3500,Z7126,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,Z7357,(R u65 Z118 65)⟩,⟨Z1178,(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),Z1178,Z1178⟩,⟨Z1965,Z5780,Z1965,Z1965⟩,⟨(R (R Z2837 u103 103) u120 120),Z6614,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z354,(R Z4159 u103 103),(R Z7582 u83 83),Z354⟩,⟨Z1366,Z5232,Z1366,Z1366⟩,⟨Z2187,Z5988,Z2187,Z2187⟩,⟨Z3052,(R Z6809 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z593 76),(R Z4519 u96 96),Z7774,(R u76 Z593 76)⟩,⟨(R u29 Z1507 29),Z5522,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6186,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,Z6974,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4712 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1811,(R Z5660 u96 96),Z1811,Z1811⟩,⟨(R u49 Z2524 49),(R Z6436 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3595,Z7178,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7229,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z4804 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5701,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6484,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,Z7501,(R u65 Z227 65)⟩,⟨(R u20 Z1213 20),(R (R Z5123 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2002,(R Z5822 u103 103),Z2002,Z2002⟩,⟨Z2973,Z6704,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z441 65),Z4314,Z7634,(R u65 Z441 65)⟩,⟨(R u20 Z1415 20),(R Z5285 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2238 u108 108),Z6046,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3102 u108 108),Z6840,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z694 u16 16),Z4565,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2384 45),Z6250,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3392,Z7059,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,Z7285,(R u1 Z42 1)⟩,⟨Z1122,(R Z4828 u72 72),Z1122,Z1122⟩,⟨Z1867,(R (R Z5731 u96 96) u103 103),Z1867,Z1867⟩,⟨(R u49 Z2694 49),Z6526,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z290,(R Z4014 u72 72),Z7523,Z290⟩,⟨Z1315,Z5155,Z1315,Z1315⟩,⟨(R (R Z2082 u72 72) u120 120),Z5850,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3005,Z6740,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z496 76),Z4358,Z7676,(R u76 Z496 76)⟩,⟨(R u29 Z1473 29),Z5430,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6084,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R Z3207 u128 128),Z6872,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z776,(R (R (R Z4634 u56 56) u103 103) u120 120),Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5583 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u44 Z2440 44),Z6357,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3456,(R Z7099 u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,Z7332,(R u1 Z89 1)⟩,⟨Z1147,(R (R Z4860 u72 72) u103 103),Z1147,Z1147⟩,⟨Z1940,(R (R Z5757 u56 56) u120 120),Z1940,Z1940⟩,⟨(R (R Z2781 u114 114) u120 120),Z6572,(R (R Z2781 u114 114) u120 120),(R (R Z2781 u114 114) u120 120)⟩⟩,⟨⟨Z314,(R Z4047 u72 72),Z7559,Z314⟩,⟨Z1348,(R (R Z5189 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u44 Z2152 44),Z5958,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3038,(R Z6793 u83 83),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z541 76),Z4478,Z7733,(R u76 Z541 76)⟩,⟨(R u93 Z1495 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6136,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3268 64),Z6947,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z926,(R (R Z4678 u56 56) u120 120),Z926,Z926⟩,⟨Z1765,(R (R Z5639 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2505 49),(R Z6408 u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,Z7135,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3850,Z7367,(R Z139 u83 83)⟩,⟨Z1190,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1190,Z1190⟩,⟨Z1969,Z5786,Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z6654,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,(R (R Z4176 u56 56) u120 120),(R Z7591 u83 83),Z360⟩,⟨Z1380,(R (R Z5243 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u44 Z2193 44),Z5996,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u44 Z3060 44),(R Z6815 u83 83),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4526 u96 96),Z7794,(R u76 Z599 76)⟩,⟨(R u93 Z1532 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6196,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,Z6987,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4718 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1815,Z5666,Z1815,Z1815⟩,⟨(R u49 Z2529 49),(R Z6444 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,Z7203,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,Z7239,(R u65 Z29 65)⟩,⟨Z1095,(R Z4814 u72 72),Z1095,Z1095⟩,⟨Z1845,(R (R Z5709 u96 96) u103 103),Z1845,Z1845⟩,⟨Z2628,Z6496,Z2628,Z2628⟩⟩,⟨⟨Z247,(R Z3979 u72 72),Z7506,Z247⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z5134 u56 56) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z2035,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2035,Z2035⟩,⟨Z2979,Z6719,Z2979,Z2979⟩⟩,⟨⟨Z455,(R Z4326 u96 96),Z7640,Z455⟩,⟨(R u20 Z1422 20),(R Z5290 u103 103),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u44 Z2243 44),Z6056,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6846,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4590 u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1593 93),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z6264,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3401,(R Z7082 u83 83),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7310,(R u65 Z62 65)⟩,⟨Z1132,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1132,Z1132⟩,⟨Z1871,(R (R (R Z5739 u56 56) u96 96) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6536,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4019 u72 72) u103 103),Z7533,(R Z294 u72 72)⟩,⟨Z1328,(R (R Z5161 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u109 Z2110 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3020,Z6752,Z3020,Z3020⟩⟩,⟨⟨(R u76 Z500 76),Z4388,Z7692,(R u76 Z500 76)⟩,⟨(R u29 Z1483 29),Z5445,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z6113,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3216 64),Z6878,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4643 u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1734,(R Z5602 u96 96),Z1734,Z1734⟩,⟨(R u80 Z2470 80),Z6362,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3463,Z7110,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,Z7337,(R u1 Z99 1)⟩,⟨Z1155,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1155,Z1155⟩,⟨Z1948,(R Z5767 u103 103),Z1948,Z1948⟩,⟨(R (R Z2786 u114 114) u120 120),Z6584,(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩⟩,⟨⟨Z340,Z4142,(R Z7570 u83 83),Z340⟩,⟨Z1354,(R (R Z5218 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2171,Z5966,Z2171,Z2171⟩,⟨Z3044,Z6798,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z545 76),Z4487,Z7739,(R u76 Z545 76)⟩,⟨(R u93 Z1499 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6148,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3276 64),Z6951,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R Z933 u84 84) u114 114),(R (R Z4693 u56 56) u120 120),(R (R Z933 u84 84) u114 114),(R (R Z933 u84 84) u114 114)⟩,⟨Z1786,(R (R Z5647 u56 56) u120 120),Z1786,Z1786⟩,⟨(R u113 Z2514 113),(R Z6416 u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3542,Z7143,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z154,Z3856,Z7389,Z154⟩,⟨(R Z1197 u83 83),(R (R (R Z4899 u56 56) u72 72) u120 120),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z1974,Z5797,Z1974,Z1974⟩,⟨(R u113 Z2934 113),Z6664,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z369,Z4196,(R Z7599 u83 83),Z369⟩,⟨Z1389,(R (R Z5254 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u44 Z2199 44),Z6008,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6820,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z4538 u56 56) u96 96) u120 120),Z7844,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1536 93),(R Z5536 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z6210,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,Z6995,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4758 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u44 Z1820 44),Z5675,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2575,Z6456,Z2575,Z2575⟩,⟨Z3632,Z7207,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7217 u83 83),(R u1 Z18 1)⟩,⟨(R u20 Z1007 20),(R Z4778 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u44 Z1826 44),Z5688,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2588 49),Z6470,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3873,(R Z7491 u83 83),(R u76 Z182 76)⟩,⟨(R u20 Z1202 20),Z5093,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1987,(R (R Z5807 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2959,Z6680,Z2959,Z2959⟩⟩,⟨⟨(R Z378 u16 16),Z4231,(R Z7608 u83 83),(R Z378 u16 16)⟩,⟨(R Z1408 u83 83),(R Z5265 u96 96),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨(R u44 Z3072 44),Z6827,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4550 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5541 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z6220,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3352,Z7022,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7248,Z35⟩,⟨Z1111,(R Z4819 u72 72),Z1111,Z1111⟩,⟨Z1854,(R (R (R Z5721 u56 56) u96 96) u120 120),Z1854,Z1854⟩,⟨(R (R Z2675 u114 114) u120 120),Z6510,(R (R Z2675 u114 114) u120 120),(R (R Z2675 u114 114) u120 120)⟩⟩,⟨⟨Z262,(R Z3996 u72 72),Z7513,Z262⟩,⟨(R u93 Z1281 93),(R Z5145 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z5841,Z2048,Z2048⟩,⟨(R Z2993 u114 114),Z6726,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4339 u103 103),Z7652,(R Z481 u12 12)⟩,⟨Z1443,(R (R Z5307 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u44 Z2250 44),Z6066,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6854,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4607 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z5568 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2411 109),Z6280,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3427,Z7087,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7318,(R u65 Z67 65)⟩,⟨Z1137,(R Z4843 u72 72),Z1137,Z1137⟩,⟨(R Z1920 u103 103),(R (R (R Z5748 u56 56) u96 96) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2755 u56 56),Z6550,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z300,(R Z4031 u72 72),Z7541,Z300⟩,⟨Z1337,(R (R Z5174 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u109 Z2128 109),Z5866,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3030,Z6765,Z3030,Z3030⟩⟩,⟨⟨Z529,(R (R Z4407 u56 56) u120 120),Z7703,Z529⟩,⟨(R u93 Z1488 93),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z6122,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3258 u128 128),(R Z6904 u83 83),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4658 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,(R (R Z5621 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u49 Z2492 49),Z6382,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3493,Z7119,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7351,(R u1 Z104 1)⟩,⟨Z1171,(R Z4874 u72 72),Z1171,Z1171⟩,⟨Z1957,Z5776,Z1957,Z1957⟩,⟨Z2831,Z6608,Z2831,Z2831⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4155,(R Z7578 u83 83),(R (R Z350 u72 72) u103 103)⟩,⟨Z1359,Z5228,Z1359,Z1359⟩,⟨(R Z2184 u108 108),Z5982,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3049,(R Z6806 u83 83),Z3049,Z3049⟩⟩,⟨⟨Z557,Z4503,Z7761,Z557⟩,⟨(R u29 Z1504 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z6178,Z2329,Z2329⟩,⟨Z3317,(R Z6966 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z991 20),Z4708,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1799,(R Z5656 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2519 113),(R Z6430 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,Z7174,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7222 u83 83),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R Z4799 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R (R Z5698 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z6478,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R Z7496 u83 83),(R u1 Z201 1)⟩,⟨(R u20 Z1207 20),Z5099,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1999,(R (R Z5813 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2969,Z6692,Z2969,Z2969⟩⟩,⟨⟨Z429,Z4243,(R Z7624 u83 83),Z429⟩,⟨(R Z1412 u83 83),Z5274,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨Z3093,Z6833,Z3093,Z3093⟩⟩,⟨⟨Z671,(R Z4558 u103 103),Z671,Z671⟩,⟨(R u29 Z1566 29),Z5549,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),(R Z6244 u83 83),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3373,Z7041,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7266,(R u1 Z39 1)⟩,⟨Z1118,(R Z4825 u72 72),Z1118,Z1118⟩,⟨Z1863,(R (R Z5726 u96 96) u103 103),Z1863,Z1863⟩,⟨(R (R (R Z2680 u84 84) u114 114) u120 120),Z6518,(R (R (R Z2680 u84 84) u114 114) u120 120),(R (R (R Z2680 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z281,(R Z4009 u72 72),Z7519,Z281⟩,⟨(R u93 Z1293 93),Z5150,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5847 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2998 u114 114),Z6737,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4354 u56 56) u120 120),Z7665,(R u76 Z486 76)⟩,⟨(R u29 Z1468 29),Z5422,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2263 44),Z6078,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3183,Z6869,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z755 80),(R Z4622 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),(R Z6352 u83 83),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,(R Z7095 u83 83),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R Z7323 u83 83),(R u65 Z71 65)⟩,⟨Z1144,(R (R (R (R Z4855 u56 56) u72 72) u96 96) u120 120),Z1144,Z1144⟩,⟨Z1934,(R Z5753 u103 103),Z1934,Z1934⟩,⟨Z2769,Z6560,Z2769,Z2769⟩⟩,⟨⟨Z308,(R (R (R Z4036 u56 56) u72 72) u120 120),Z7552,Z308⟩,⟨Z1344,Z5186,Z1344,Z1344⟩,⟨(R u44 Z2140 44),(R (R Z5871 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3034,Z6769,Z3034,Z3034⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4454 u56 56) u120 120),Z7721,(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5473 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6127,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z6923,Z3263,Z3263⟩⟩,⟨⟨Z900,Z4667,Z900,Z900⟩,⟨(R Z1761 u114 114),(R Z5629 u103 103),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u49 Z2497 49),(R Z6402 u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3503,Z7128,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,Z7360,(R u65 Z125 65)⟩,⟨Z1182,(R (R Z4880 u72 72) u103 103),Z1182,Z1182⟩,⟨Z1966,(R (R Z5783 u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2838 u103 103) u120 120),Z6616,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z356,Z4162,(R Z7583 u83 83),Z356⟩,⟨Z1368,Z5233,Z1368,Z1368⟩,⟨(R Z2188 u108 108),Z5990,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3054,(R Z6810 u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4522 u96 96) u103 103),Z7782,(R u76 Z594 76)⟩,⟨(R u29 Z1508 29),(R Z5524 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6188,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4714 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1812 u103 103),(R Z5661 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),(R Z6438 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,Z7182,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,Z7230,(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R (R Z4805 u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1835 44),(R (R Z5702 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2613 113),Z6486,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,Z7502,(R u65 Z232 65)⟩,⟨Z1215,Z5124,Z1215,Z1215⟩,⟨Z2030,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2030,Z2030⟩,⟨Z2975,Z6713,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z446 65),Z4316,Z7635,(R u65 Z446 65)⟩,⟨Z1417,(R Z5287 u103 103),Z1417,Z1417⟩,⟨(R Z2239 u108 108),(R Z6050 u83 83),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6842,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4568,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5559 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z6252,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3393,Z7060,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3730,(R Z7307 u83 83),(R u1 Z43 1)⟩,⟨Z1124,(R (R Z4830 u72 72) u103 103),Z1124,Z1124⟩,⟨(R Z1868 u108 108),(R Z5732 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),Z6528,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,(R Z4015 u72 72),Z7525,Z291⟩,⟨Z1321,(R Z5157 u103 103),Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3006,Z6742,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z497 76),(R Z4378 u96 96),Z7680,(R u76 Z497 76)⟩,⟨(R u29 Z1474 29),Z5434,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6092,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R Z3208 u128 128),Z6874,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5591,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u44 Z2446 44),Z6358,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3458,(R Z7101 u83 83),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,Z7333,(R u1 Z90 1)⟩,⟨Z1148,(R Z4861 u72 72),Z1148,Z1148⟩,⟨Z1943,(R Z5762 u103 103),Z1943,Z1943⟩,⟨(R (R Z2782 u114 114) u120 120),Z6578,(R (R Z2782 u114 114) u120 120),(R (R Z2782 u114 114) u120 120)⟩⟩,⟨⟨Z315,Z4122,(R Z7567 u83 83),Z315⟩,⟨Z1349,Z5192,Z1349,Z1349⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨Z3041,Z6794,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z542 76),(R Z4482 u103 103),Z7735,(R u76 Z542 76)⟩,⟨(R u93 Z1496 93),Z5478,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6138,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3270 64),Z6948,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4679 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1770,(R (R Z5643 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R Z6410 u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3536,Z7137,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3852,Z7368,Z141⟩,⟨Z1194,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1194,Z1194⟩,⟨Z1971,Z5787,Z1971,Z1971⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z363,Z4183,(R Z7592 u83 83),Z363⟩,⟨Z1381,Z5248,Z1381,Z1381⟩,⟨(R u44 Z2194 44),Z5998,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3061,(R Z6816 u83 83),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4527 u96 96),Z7810,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5532 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z6198,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3327,Z6989,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4719 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1817 u103 103),Z5667,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z6450,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,Z7204,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,Z7240,(R u65 Z30 65)⟩,⟨Z1096,(R (R Z4815 u72 72) u96 96),Z1096,Z1096⟩,⟨Z1847,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1847,Z1847⟩,⟨(R u20 Z2644 20),Z6498,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z249,(R Z3990 u72 72),Z7508,Z249⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R Z5141 u96 96),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2037,(R (R (R Z5834 u56 56) u103 103) u120 120),Z2037,Z2037⟩,⟨Z2984,Z6720,Z2984,Z2984⟩⟩,⟨⟨Z459,Z4330,Z7641,Z459⟩,⟨(R u20 Z1424 20),(R Z5291 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2244 44),Z6058,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6848,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4591 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),(R Z5563 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2396 45),Z6270,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3413,Z7083,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7311,(R u65 Z63 65)⟩,⟨Z1133,(R Z4835 u72 72),Z1133,Z1133⟩,⟨(R u45 Z1873 45),(R Z5740 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),Z6538,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4022 u72 72),Z7535,(R Z295 u72 72)⟩,⟨Z1329,Z5162,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z5861,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3023,Z6755,Z3023,Z3023⟩⟩,⟨⟨(R u76 Z501 76),(R Z4390 u103 103),Z7693,(R u76 Z501 76)⟩,⟨(R u93 Z1484 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),Z6114,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,Z6887,Z3237,Z3237⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4647 u103 103),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1735,(R Z5603 u96 96),Z1735,Z1735⟩,⟨(R u80 Z2476 80),Z6366,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3464,Z7112,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,Z7341,(R u1 Z100 1)⟩,⟨Z1158,(R (R Z4868 u72 72) u103 103),Z1158,Z1158⟩,⟨Z1951,Z5768,Z1951,Z1951⟩,⟨Z2787,Z6588,Z2787,Z2787⟩⟩,⟨⟨Z343,(R Z4146 u96 96),(R Z7572 u83 83),Z343⟩,⟨Z1355,Z5223,Z1355,Z1355⟩,⟨Z2179,Z5974,Z2179,Z2179⟩,⟨Z3045,Z6800,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z546 76),Z4490,Z7742,(R u76 Z546 76)⟩,⟨Z1500,(R (R Z5499 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6150,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3277 64),(R Z6959 u83 83),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4694 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1787,(R (R Z5648 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2515 113),(R Z6418 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3543,Z7146,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3857,Z7390,(R u20 Z157 20)⟩,⟨Z1198,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1198,Z1198⟩,⟨Z1975,(R (R Z5798 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2939 113),Z6668,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z372,Z4198,(R Z7601 u83 83),Z372⟩,⟨Z1390,Z5257,Z1390,Z1390⟩,⟨Z2205,Z6010,Z2205,Z2205⟩,⟨(R u44 Z3066 44),Z6821,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z4539 u56 56) u96 96) u120 120),Z7846,(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1552 u96 96),(R Z5537 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2357 109),Z6212,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,Z7001,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z1003 20),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1821,(R (R Z5676 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z6458,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,Z7209,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33168 ok33168)
